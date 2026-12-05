module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. A. Rozikov, S. K. Shoyimardonov, R.
   Varro, "Gonosomal algebras and associated discrete-time dynamical systems", arXiv:2304.01540,
   https://arxiv.org/abs/2304.01540v1, DOI: https://doi.org/10.1016/j.jalgebra.2023.09.021.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01540.RecessiveLethalZeroSet

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Recessive-Lethal Type `(2, 1)` Algebras: Trajectories with Infinite Zero-`x₂` Set

Formalization of Section 5.2, lines 1483–1638 (Theorem 3) of U. A. Rozikov,
S. K. Shoyimardonov, and R. Varro, *Gonosomal algebras and associated discrete-time dynamical
systems* (`arXiv:2304.01540v1`).

Assuming `(zeroX2Set z₀).Infinite` and `∀ t, y^{(t)} ≠ 0` on a stochastic type-`(2, 1)`
recessive-lethal algebra `RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂`, we establish the closed-form
iterates and full asymptotic behavior of `gonosomalOp` (`W`) and `normalizedOp` (`V`) for both
`γ₂ = 0` (quadratic-exponential power law around `(γ₁(1 - γ₁))⁻¹`) and `γ₂ ≠ 0` (`4^t`-exponential
laws around the cube-root thresholds `c₁⁻¹`, `c₂⁻¹` and exact 2-cycles for `V`).

## Main declarations

- `Papers.arxiv_2304_01540.iterate_add_two_pow_form_of_gamma2_eq_zero`,
  `Papers.arxiv_2304_01540.tendsto_gonosomalOp_zero_of_gamma2_eq_zero`,
  `Papers.arxiv_2304_01540.tendsto_gonosomalOp_fixedPt_of_gamma2_eq_zero`,
  `Papers.arxiv_2304_01540.tendsto_l1Norm_atTop_of_gamma2_eq_zero`,
  `Papers.arxiv_2304_01540.iterate_normalizedOp_of_gamma2_eq_zero`,
  `Papers.arxiv_2304_01540.iterate_normalizedOp_of_gamma2_eq_zero_of_mem_nonnegCone`.
- `Papers.arxiv_2304_01540.recessiveLethalC1`, `Papers.arxiv_2304_01540.recessiveLethalC2`.
- `Papers.arxiv_2304_01540.iterate_odd_and_even_of_gamma2_ne_zero_case1`,
  `Papers.arxiv_2304_01540.tendsto_gonosomalOp_zero_of_gamma2_ne_zero_case1`,
  `Papers.arxiv_2304_01540.tendsto_l1Norm_atTop_of_gamma2_ne_zero_case1`,
  `Papers.arxiv_2304_01540.iterate_of_abs_eq_inv_c1_case1`,
  `Papers.arxiv_2304_01540.iterate_normalizedOp_of_gamma2_ne_zero_case1` (and `case2` duals).

## Source correspondence

- `main.tex` (`arXiv:2304.01540v1`):
  - Theorem 3(a) (lines 1488–1496, proof lines 1541–1560): `Section Gamma2Zero`.
  - Theorem 3(b) Case 1 (lines 1501–1517, proof lines 1563–1619) and Case 2 (lines 1520–1536,
    proof lines 1621–1638): `Section Gamma2NeZero`.

## Formalization Notes

1. In Theorem 3(a) (`main.tex` line 1495, `arXiv:2304.01540v1`), on signed `z₀ ∈ ℝ^3`, `V(z₀)`
   requires `ϖ(W(z₀)) ≠ 0`, i.e. `x₁^{(0)} + x₂^{(0)} ≠ 0` (e.g. `γ₁ = 1/2, δ₁ = 1/4, γ₂ = δ₂ = 0`
   at `z₀ = (1, -1, 4)` has `∀ t, y^{(t)} ≠ 0` and infinite `zeroX2Set`, yet `ϖ(W(z₀)) = 0`). On
   `nonnegCone` (`ℝ₊^3`), `x₁^{(0)} + x₂^{(0)} ≠ 0` holds automatically.
2. In Theorem 3(b) (`main.tex` lines 1510–1511 and 1529–1530 vs. proof lines 1605 and 1607,
   `arXiv:2304.01540v1`), the `W^{2t+2}` denominators are `c₁^2` and `c₂^2` as derived in lines
   1605 and 1607 (the statement display omitted the square under the cube root). Moreover, on
   signed `ℝ^3` when `x₂^{(0)} y^{(0)} = -c₁⁻¹` (or `x₁^{(0)} y^{(0)} = -c₂⁻¹`), `4^t` is even for
   `t ≥ 1` while `4^0 = 1` is odd, so `W^{2t+1}(z₀)` equals the positive vector for `t ≥ 1` (and
   for all `t ≥ 0` when the product is `+c₁⁻¹` / `+c₂⁻¹`, in particular on `ℝ₊^3`).
-/

@[expose] public section

namespace Papers.arxiv_2304_01540

/-! ### 1. Subsequence and exponential-power limit helpers -/

section LimitHelpers

private lemma tendsto_two_pow_atTop :
    Filter.Tendsto (fun t : ℕ ↦ 2 ^ t) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (fun _ ↦ Nat.lt_two_pow_self.le) Filter.tendsto_id

private lemma tendsto_four_pow_atTop :
    Filter.Tendsto (fun t : ℕ ↦ 4 ^ t) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (fun t ↦ le_trans Nat.lt_two_pow_self.le
    (Nat.pow_le_pow_left (by decide) t)) Filter.tendsto_id

private lemma tendsto_two_mul_four_pow_atTop :
    Filter.Tendsto (fun t : ℕ ↦ 2 * 4 ^ t) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (fun t ↦ Nat.le_mul_of_pos_left _ (by decide)) tendsto_four_pow_atTop

private lemma tendsto_of_even_and_odd {α : Type*} {f : ℕ → α} {l : Filter α}
    (hev : Filter.Tendsto (fun k ↦ f (2 * k)) Filter.atTop l)
    (hodd : Filter.Tendsto (fun k ↦ f (2 * k + 1)) Filter.atTop l) :
    Filter.Tendsto f Filter.atTop l := by
  rw [Filter.tendsto_atTop'] at hev hodd ⊢
  intro s hs
  obtain ⟨N₀, hN₀⟩ := hev s hs
  obtain ⟨N₁, hN₁⟩ := hodd s hs
  refine ⟨max (2 * N₀) (2 * N₁ + 1), fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact hN₀ k (by omega)
  · exact hN₁ k (by omega)

end LimitHelpers

/-! ### 2. Infinite `zeroX2Set` with `γ₂ = 0` -/

section Gamma2Zero

variable {γ₁ γ₂ δ₁ δ₂ : ℝ} {z₀ : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂}

/-- Under stochasticity, `γ₂ = 0`, `∀ t, y^{(t)} ≠ 0`, and `(zeroX2Set z₀).Infinite`, the parameter
`γ₁` satisfies `0 < γ₁ < 1` and `x₁^{(1)} ≠ 0`. -/
theorem gamma1_mem_Ioo_of_zeroX2Set_infinite
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic) (hγ2 : γ₂ = 0)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0)
    (hinf : (zeroX2Set z₀).Infinite) :
    0 < γ₁ ∧ γ₁ < 1 ∧ x1Coord ((gonosomalOp (K := ℝ))^[1] z₀) ≠ 0 := by
  subst hγ2
  obtain ⟨hγ1_nn, _, _, _, hγ_le, _⟩ := isStochastic_recessiveLethalBasis_iff.mp hst
  have hsub := (zeroX2Set_infinite_iff_Ici_subset_of_gamma2_eq_zero rfl hy).mp hinf
  have hx2_1 : x2Coord ((gonosomalOp (K := ℝ))^[1] z₀) = 0 := hsub (le_refl 1)
  have hx2_2 : x2Coord ((gonosomalOp (K := ℝ))^[2] z₀) = 0 := hsub (by decide)
  have hy2 := hy 2
  rw [Function.iterate_succ_apply' _ 1, yCoord_gonosomalOp, hx2_1, mul_zero, add_zero, sub_zero]
    at hy2
  have h1g_ne : 1 - γ₁ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hy2)
  have hx1_1_ne : x1Coord ((gonosomalOp (K := ℝ))^[1] z₀) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul hy2)
  have hy3 := hy 3
  rw [Function.iterate_succ_apply' _ 2, yCoord_gonosomalOp, hx2_2, mul_zero, add_zero,
    Function.iterate_succ_apply' _ 1, x1Coord_gonosomalOp, hx2_1, mul_zero, add_zero] at hy3
  have hγ1_ne : γ₁ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul
    (right_ne_zero_of_mul (left_ne_zero_of_mul hy3)))
  exact ⟨lt_of_le_of_ne hγ1_nn hγ1_ne.symm,
    lt_of_le_of_ne (by linarith) fun h ↦ h1g_ne (by linarith), hx1_1_ne⟩

/-- Exact ratio form of `W^[t + 2](z₀)` when `γ₂ = 0` and `(zeroX2Set z₀).Infinite`. -/
theorem iterate_add_two_of_gamma2_eq_zero
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic) (hγ2 : γ₂ = 0)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0)
    (hinf : (zeroX2Set z₀).Infinite) (t : ℕ) :
    let u₁ := x1Coord ((gonosomalOp (K := ℝ))^[1] z₀) * yCoord ((gonosomalOp (K := ℝ))^[1] z₀)
    let r := γ₁ * (1 - γ₁) * u₁
    (gonosomalOp (K := ℝ))^[t + 2] z₀ =
      recessiveLethalPt γ₁ γ₂ δ₁ δ₂ ((1 / (1 - γ₁)) * r ^ (2 ^ t)) 0 ((1 / γ₁) * r ^ (2 ^ t)) := by
  obtain ⟨hγ1_pos, hγ1_lt, _⟩ := gamma1_mem_Ioo_of_zeroX2Set_infinite hst hγ2 hy hinf
  subst hγ2
  have hγ1_ne : γ₁ ≠ 0 := hγ1_pos.ne'
  have h1g_ne : 1 - γ₁ ≠ 0 := sub_ne_zero.mpr hγ1_lt.ne'
  have hx2_1 : x2Coord ((gonosomalOp (K := ℝ))^[1] z₀) = 0 :=
    (zeroX2Set_infinite_iff_Ici_subset_of_gamma2_eq_zero rfl hy).mp hinf (le_refl 1)
  dsimp only
  induction t with
  | zero =>
    rw [Nat.zero_add, Function.iterate_succ_apply' _ 1, eq_recessiveLethalPt_iff]
    simp only [x1Coord_gonosomalOp, x2Coord_gonosomalOp, yCoord_gonosomalOp, hx2_1, pow_zero,
      pow_one]
    exact ⟨by field_simp [h1g_ne]; ring, by ring, by field_simp [hγ1_ne]; ring⟩
  | succ t ih =>
    rw [show t + 1 + 2 = (t + 2) + 1 by omega, Function.iterate_succ_apply', ih,
      eq_recessiveLethalPt_iff]
    simp only [x1Coord_gonosomalOp, x2Coord_gonosomalOp, yCoord_gonosomalOp,
      x1Coord_recessiveLethalPt, x2Coord_recessiveLethalPt, yCoord_recessiveLethalPt, pow_succ,
      pow_mul]
    exact ⟨by field_simp [hγ1_ne, h1g_ne]; ring, by ring, by field_simp [hγ1_ne, h1g_ne]; ring⟩

/-- Closed-form polynomial-power formula for `W^[t + 2](z₀)` when `γ₂ = 0` and
`(zeroX2Set z₀).Infinite`. -/
theorem iterate_add_two_pow_form_of_gamma2_eq_zero
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic) (hγ2 : γ₂ = 0)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0)
    (hinf : (zeroX2Set z₀).Infinite) (t : ℕ) :
    let u₁ := x1Coord ((gonosomalOp (K := ℝ))^[1] z₀) * yCoord ((gonosomalOp (K := ℝ))^[1] z₀)
    (gonosomalOp (K := ℝ))^[t + 2] z₀ =
      recessiveLethalPt γ₁ γ₂ δ₁ δ₂
        (γ₁ ^ (2 ^ t) * (1 - γ₁) ^ (2 ^ t - 1) * u₁ ^ (2 ^ t)) 0
        (γ₁ ^ (2 ^ t - 1) * (1 - γ₁) ^ (2 ^ t) * u₁ ^ (2 ^ t)) := by
  obtain ⟨hγ1_pos, hγ1_lt, _⟩ := gamma1_mem_Ioo_of_zeroX2Set_infinite hst hγ2 hy hinf
  have hγ1_ne : γ₁ ≠ 0 := hγ1_pos.ne'
  have h1g_ne : 1 - γ₁ ≠ 0 := sub_ne_zero.mpr hγ1_lt.ne'
  dsimp only
  rw [iterate_add_two_of_gamma2_eq_zero hst hγ2 hy hinf t, recessiveLethalPt_eq_iff]
  have h1 : (1 - γ₁) ^ (2 ^ t) = (1 - γ₁) ^ (2 ^ t - 1) * (1 - γ₁) := by
    rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]
  have h2 : γ₁ ^ (2 ^ t) = γ₁ ^ (2 ^ t - 1) * γ₁ := by
    rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]
  exact ⟨by rw [mul_pow, mul_pow, h1]; field_simp [h1g_ne], rfl,
    by rw [mul_pow, mul_pow, h2]; field_simp [hγ1_ne]⟩

/-- Subcritical case `|x₁^{(1)} y^{(1)}| < 1 / (γ₁(1 - γ₁))` when `γ₂ = 0`: `W^[t](z₀) → 0`. -/
theorem tendsto_gonosomalOp_zero_of_gamma2_eq_zero
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic) (hγ2 : γ₂ = 0)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0)
    (hinf : (zeroX2Set z₀).Infinite)
    (hlt : |x1Coord ((gonosomalOp (K := ℝ))^[1] z₀) * yCoord ((gonosomalOp (K := ℝ))^[1] z₀)| <
      1 / (γ₁ * (1 - γ₁))) :
    Filter.Tendsto (fun t ↦ (gonosomalOp (K := ℝ))^[t] z₀) Filter.atTop (nhds 0) := by
  obtain ⟨hγ1_pos, hγ1_lt, _⟩ := gamma1_mem_Ioo_of_zeroX2Set_infinite hst hγ2 hy hinf
  have hprod_pos : 0 < γ₁ * (1 - γ₁) := mul_pos hγ1_pos (sub_pos.mpr hγ1_lt)
  set r := γ₁ * (1 - γ₁) *
    (x1Coord ((gonosomalOp (K := ℝ))^[1] z₀) * yCoord ((gonosomalOp (K := ℝ))^[1] z₀))
  have hr : |r| < 1 := by
    rw [abs_mul, abs_of_pos hprod_pos]; rwa [lt_div_iff₀' hprod_pos] at hlt
  have hpow0 : Filter.Tendsto (fun t : ℕ ↦ r ^ (2 ^ t)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).comp tendsto_two_pow_atTop
  rw [← Filter.tendsto_add_atTop_iff_nat 2]
  simp_rw [iterate_add_two_of_gamma2_eq_zero hst hγ2 hy hinf, tendsto_recessiveLethalAlgebra_iff]
  simp only [x1Coord_recessiveLethalPt, x2Coord_recessiveLethalPt, yCoord_recessiveLethalPt,
    x1Coord_zero, x2Coord_zero, yCoord_zero]
  exact ⟨by simpa only [mul_zero] using hpow0.const_mul (1 / (1 - γ₁)), tendsto_const_nhds,
    by simpa only [mul_zero] using hpow0.const_mul (1 / γ₁)⟩

/-- Critical case `|x₁^{(1)} y^{(1)}| = 1 / (γ₁(1 - γ₁))` when `γ₂ = 0`:
`W^[t](z₀) → (1 / (1 - γ₁), 0, 1 / γ₁)`. -/
theorem tendsto_gonosomalOp_fixedPt_of_gamma2_eq_zero
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic) (hγ2 : γ₂ = 0)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0) (hinf : (zeroX2Set z₀).Infinite)
    (heq : |x1Coord ((gonosomalOp (K := ℝ))^[1] z₀) * yCoord ((gonosomalOp (K := ℝ))^[1] z₀)| =
      1 / (γ₁ * (1 - γ₁))) :
    Filter.Tendsto (fun t ↦ (gonosomalOp (K := ℝ))^[t] z₀) Filter.atTop
      (nhds (recessiveLethalPt γ₁ γ₂ δ₁ δ₂ (1 / (1 - γ₁)) 0 (1 / γ₁))) := by
  obtain ⟨hγ1_pos, hγ1_lt, _⟩ := gamma1_mem_Ioo_of_zeroX2Set_infinite hst hγ2 hy hinf
  have hprod_pos : 0 < γ₁ * (1 - γ₁) := mul_pos hγ1_pos (sub_pos.mpr hγ1_lt)
  set r := γ₁ * (1 - γ₁) *
    (x1Coord ((gonosomalOp (K := ℝ))^[1] z₀) * yCoord ((gonosomalOp (K := ℝ))^[1] z₀))
  have hr_sq : r ^ 2 = 1 := by
    rw [← sq_abs, abs_mul, abs_of_pos hprod_pos, heq, mul_one_div_cancel hprod_pos.ne', one_pow]
  rw [← Filter.tendsto_add_atTop_iff_nat 3]
  refine tendsto_const_nhds.congr fun s ↦ ?_
  rw [show s + 3 = (s + 1) + 2 by omega,
    iterate_add_two_of_gamma2_eq_zero hst hγ2 hy hinf (s + 1), recessiveLethalPt_eq_iff]
  have hpow1 : r ^ (2 ^ (s + 1)) = 1 := by rw [pow_succ', pow_mul, hr_sq, one_pow]
  change 1 / (1 - γ₁) = 1 / (1 - γ₁) * r ^ (2 ^ (s + 1)) ∧ 0 = 0 ∧
    1 / γ₁ = 1 / γ₁ * r ^ (2 ^ (s + 1))
  rw [hpow1, mul_one, mul_one]; exact ⟨rfl, rfl, rfl⟩

/-- Supercritical `γ₂ = 0` case (`1 / (γ₁(1 - γ₁)) < |x₁^{(1)} y^{(1)}|`): `‖W^[t](z₀)‖₁ → +∞`. -/
theorem tendsto_l1Norm_atTop_of_gamma2_eq_zero
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic) (hγ2 : γ₂ = 0)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0) (hinf : (zeroX2Set z₀).Infinite)
    (hgt : 1 / (γ₁ * (1 - γ₁)) <
      |x1Coord ((gonosomalOp (K := ℝ))^[1] z₀) * yCoord ((gonosomalOp (K := ℝ))^[1] z₀)|) :
    Filter.Tendsto
      (fun t ↦ (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).l1Norm ((gonosomalOp (K := ℝ))^[t] z₀))
      Filter.atTop Filter.atTop := by
  obtain ⟨hγ1_pos, hγ1_lt, _⟩ := gamma1_mem_Ioo_of_zeroX2Set_infinite hst hγ2 hy hinf
  have h1g_pos : 0 < 1 - γ₁ := sub_pos.mpr hγ1_lt
  have hprod_pos : 0 < γ₁ * (1 - γ₁) := mul_pos hγ1_pos h1g_pos
  set r := γ₁ * (1 - γ₁) *
    (x1Coord ((gonosomalOp (K := ℝ))^[1] z₀) * yCoord ((gonosomalOp (K := ℝ))^[1] z₀))
  have hr : 1 < |r| := by rw [abs_mul, abs_of_pos hprod_pos]; rwa [div_lt_iff₀' hprod_pos] at hgt
  have hc_pos : 0 < 1 / (1 - γ₁) + 1 / γ₁ :=
    add_pos (one_div_pos.mpr h1g_pos) (one_div_pos.mpr hγ1_pos)
  rw [← Filter.tendsto_add_atTop_iff_nat 2]
  refine (Filter.Tendsto.const_mul_atTop hc_pos
    ((tendsto_pow_atTop_atTop_of_one_lt hr).comp tendsto_two_pow_atTop)).congr fun t ↦ ?_
  dsimp only [Function.comp_apply]
  rw [iterate_add_two_of_gamma2_eq_zero hst hγ2 hy hinf t, l1Norm_recessiveLethalBasis]
  simp only [x1Coord_recessiveLethalPt, x2Coord_recessiveLethalPt, yCoord_recessiveLethalPt,
    abs_zero, add_zero]
  change (1 / (1 - γ₁) + 1 / γ₁) * |r| ^ (2 ^ t) =
    |(1 / (1 - γ₁)) * r ^ (2 ^ t)| + |(1 / γ₁) * r ^ (2 ^ t)|
  rw [abs_mul (1 / (1 - γ₁)), abs_mul (1 / γ₁), abs_pow,
    abs_of_pos (one_div_pos.mpr h1g_pos), abs_of_pos (one_div_pos.mpr hγ1_pos)]; ring

/-- Normalized trajectory when `γ₂ = 0`, `(zeroX2Set z₀).Infinite`, and `x₁^{(0)} + x₂^{(0)} ≠ 0`:
`V^[t + 2](z₀) = (γ₁, 0, 1 - γ₁)` for all `t : ℕ`. -/
theorem iterate_normalizedOp_of_gamma2_eq_zero
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic) (hγ2 : γ₂ = 0)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0)
    (hinf : (zeroX2Set z₀).Infinite) (hx : x1Coord z₀ + x2Coord z₀ ≠ 0) (t : ℕ) :
    (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).normalizedOp^[t + 2] z₀ =
      recessiveLethalPt γ₁ γ₂ δ₁ δ₂ γ₁ 0 (1 - γ₁) := by
  obtain ⟨hγ1_pos, hγ1_lt, hx1_1_ne⟩ := gamma1_mem_Ioo_of_zeroX2Set_infinite hst hγ2 hy hinf
  subst hγ2
  have hγ1_ne : γ₁ ≠ 0 := hγ1_pos.ne'
  have h1g_ne : 1 - γ₁ ≠ 0 := (sub_pos.mpr hγ1_lt).ne'
  have hx2_1 : x2Coord (gonosomalOp (K := ℝ) z₀) = 0 :=
    (zeroX2Set_infinite_iff_one_mem_of_gamma2_eq_zero rfl hy).mp hinf
  have hx1_1_ne' : x1Coord (gonosomalOp (K := ℝ) z₀) ≠ 0 := hx1_1_ne
  let B := recessiveLethalBasis γ₁ 0 δ₁ δ₂
  have hwt1 : B.weight (gonosomalOp (K := ℝ) z₀) ≠ 0 := by
    rw [B.weight_gonosomalOp, femaleWeight_recessiveLethalBasis, maleWeight_recessiveLethalBasis]
    exact mul_ne_zero hx (hy 0)
  have hV2 : B.normalizedOp^[2] z₀ = recessiveLethalPt γ₁ 0 δ₁ δ₂ γ₁ 0 (1 - γ₁) := by
    rw [Function.iterate_succ_apply' _ 1, Function.iterate_one,
      GonosomalBasis.normalizedOp_def B z₀, B.normalizedOp_smul (inv_ne_zero hwt1)]
    have hx_w1 : x1Coord (gonosomalOp (K := ℝ) z₀) + x2Coord (gonosomalOp (K := ℝ) z₀) ≠ 0 := by
      rw [hx2_1, add_zero]; exact hx1_1_ne'
    rw [normalizedOp_recessiveLethalBasis_eq hx_w1 (hy 1 : yCoord (gonosomalOp z₀) ≠ 0),
      recessiveLethalPt_eq_iff, hx2_1, add_zero]
    exact ⟨by field_simp; ring, by ring, by field_simp; ring⟩
  induction t with
  | zero => simpa using hV2
  | succ t ih =>
    rw [show t + 1 + 2 = (t + 2) + 1 by omega, Function.iterate_succ_apply', ih,
      normalizedOp_recessiveLethalBasis_eq (by simp [hγ1_ne]) (by simp [h1g_ne]),
      recessiveLethalPt_eq_iff]
    simp only [x1Coord_recessiveLethalPt, x2Coord_recessiveLethalPt]
    exact ⟨by field_simp; ring, by ring, by field_simp; ring⟩

/-- Unconditional form of `iterate_normalizedOp_of_gamma2_eq_zero` on `ℝ₊^3`. -/
theorem iterate_normalizedOp_of_gamma2_eq_zero_of_mem_nonnegCone
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic) (hγ2 : γ₂ = 0)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0) (hinf : (zeroX2Set z₀).Infinite)
    (hz₀ : z₀ ∈ (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).nonnegCone) (t : ℕ) :
    (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).normalizedOp^[t + 2] z₀ =
      recessiveLethalPt γ₁ γ₂ δ₁ δ₂ γ₁ 0 (1 - γ₁) := by
  refine iterate_normalizedOp_of_gamma2_eq_zero hst hγ2 hy hinf (fun hsum ↦ ?_) t
  obtain ⟨hx1_nn, hx2_nn, _⟩ := mem_nonnegCone_recessiveLethalBasis_iff.mp hz₀
  exact hy 1 (by simp [show x1Coord z₀ = 0 by linarith, show x2Coord z₀ = 0 by linarith])

end Gamma2Zero

/-! ### 3. Infinite `zeroX2Set` with `γ₂ ≠ 0`: cube-root thresholds and 2-cycle dynamics -/

section Gamma2NeZero

/-- First cube-root threshold constant `c₁ = (γ₂ δ₁^2 (1 - γ₁ - γ₂) (1 - δ₁ - δ₂)^2)^{1/3}`. -/
noncomputable def recessiveLethalC1 (γ₁ γ₂ δ₁ δ₂ : ℝ) : ℝ :=
  (γ₂ * δ₁ ^ 2 * (1 - γ₁ - γ₂) * (1 - δ₁ - δ₂) ^ 2) ^ ((1 : ℝ) / 3)

theorem recessiveLethalC1_def (γ₁ γ₂ δ₁ δ₂ : ℝ) :
    recessiveLethalC1 γ₁ γ₂ δ₁ δ₂ =
      (γ₂ * δ₁ ^ 2 * (1 - γ₁ - γ₂) * (1 - δ₁ - δ₂) ^ 2) ^ ((1 : ℝ) / 3) := rfl

/-- Second cube-root threshold constant `c₂ = (γ₂^2 δ₁ (1 - γ₁ - γ₂)^2 (1 - δ₁ - δ₂))^{1/3}`. -/
noncomputable def recessiveLethalC2 (γ₁ γ₂ δ₁ δ₂ : ℝ) : ℝ :=
  (γ₂ ^ 2 * δ₁ * (1 - γ₁ - γ₂) ^ 2 * (1 - δ₁ - δ₂)) ^ ((1 : ℝ) / 3)

theorem recessiveLethalC2_def (γ₁ γ₂ δ₁ δ₂ : ℝ) :
    recessiveLethalC2 γ₁ γ₂ δ₁ δ₂ =
      (γ₂ ^ 2 * δ₁ * (1 - γ₁ - γ₂) ^ 2 * (1 - δ₁ - δ₂)) ^ ((1 : ℝ) / 3) := rfl

/-- Under the female parameter swap `(γ₁, γ₂, δ₁, δ₂) ↦ (δ₂, δ₁, γ₂, γ₁)`, `c₁` maps to `c₂`. -/
theorem recessiveLethalC1_swap (γ₁ γ₂ δ₁ δ₂ : ℝ) :
    recessiveLethalC1 δ₂ δ₁ γ₂ γ₁ = recessiveLethalC2 γ₁ γ₂ δ₁ δ₂ := by
  rw [recessiveLethalC1_def, recessiveLethalC2_def]; congr 1; ring

private lemma c1_pos_and_cube {γ₂ δ₁ : ℝ} (hγ2 : 0 < γ₂) (hγ2_1 : γ₂ < 1)
    (hδ1 : 0 < δ₁) (hδ1_1 : δ₁ < 1) :
    0 < recessiveLethalC1 0 γ₂ δ₁ 0 ∧
      (recessiveLethalC1 0 γ₂ δ₁ 0) ^ 3 = γ₂ * δ₁ ^ 2 * (1 - γ₂) * (1 - δ₁) ^ 2 := by
  have hbase : 0 < γ₂ * δ₁ ^ 2 * (1 - 0 - γ₂) * (1 - δ₁ - 0) ^ 2 := by
    have h1 : 0 < 1 - 0 - γ₂ := by linarith
    have h2 : 0 < 1 - δ₁ - 0 := by linarith
    positivity
  refine ⟨Real.rpow_pos_of_pos hbase _, ?_⟩
  rw [recessiveLethalC1_def, ← Real.rpow_natCast, ← Real.rpow_mul hbase.le]
  norm_num [sub_zero]

section Trajectories

variable {γ₁ γ₂ δ₁ δ₂ : ℝ} {z₀ : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂}

/-- When `γ₂ ≠ 0` and `(zeroX2Set z₀).Infinite` on a stochastic recessive-lethal algebra with
`∀ t, y^{(t)} ≠ 0`, either `x₁^{(0)} = 0` or `x₂^{(0)} = 0`. -/
theorem x1Coord_eq_zero_or_x2Coord_eq_zero_of_gamma2_ne_zero
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic) (hγ2 : γ₂ ≠ 0)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0)
    (hinf : (zeroX2Set z₀).Infinite) :
    x1Coord z₀ = 0 ∨ x2Coord z₀ = 0 := by
  rcases (zeroX2Set_infinite_iff_init_of_gamma2_ne_zero hst hγ2 hy).mp hinf with
    ⟨hx1, _, _⟩ | ⟨_, hx2, _⟩
  · exact Or.inl hx1
  · exact Or.inr hx2

/-- Exact odd and even iterate formulas in Case 1 (`γ₂ ≠ 0`, `x₁^{(0)} = 0`). -/
theorem iterate_odd_and_even_of_gamma2_ne_zero_case1
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic) (hγ2 : γ₂ ≠ 0)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0)
    (hinf : (zeroX2Set z₀).Infinite) (hx1 : x1Coord z₀ = 0) (t : ℕ) :
    let c₁ := recessiveLethalC1 γ₁ γ₂ δ₁ δ₂
    let q := c₁ * x2Coord z₀ * yCoord z₀
    (gonosomalOp (K := ℝ))^[2 * t + 1] z₀ =
        recessiveLethalPt γ₁ γ₂ δ₁ δ₂
          ((δ₁ / c₁) * q ^ (4 ^ t)) 0 (((1 - δ₁ - δ₂) / c₁) * q ^ (4 ^ t)) ∧
      (gonosomalOp (K := ℝ))^[2 * t + 2] z₀ =
        recessiveLethalPt γ₁ γ₂ δ₁ δ₂ 0
          ((γ₂ * δ₁ * (1 - δ₁ - δ₂) / c₁ ^ 2) * q ^ (2 * 4 ^ t))
          (((1 - γ₁ - γ₂) * δ₁ * (1 - δ₁ - δ₂) / c₁ ^ 2) * q ^ (2 * 4 ^ t)) := by
  obtain ⟨hγ1_0, hδ2_0, hγ2_pos, hγ2_lt, hδ1_pos, hδ1_lt⟩ :=
    params_of_zeroX2Set_infinite_of_gamma2_ne_zero hst hγ2 hy hinf
  subst hγ1_0; subst hδ2_0
  obtain ⟨hc1_pos, hc1_cube⟩ := c1_pos_and_cube hγ2_pos hγ2_lt hδ1_pos hδ1_lt
  have hc1_ne : recessiveLethalC1 0 γ₂ δ₁ 0 ≠ 0 := hc1_pos.ne'
  dsimp only
  induction t with
  | zero =>
    have h1 : (gonosomalOp (K := ℝ))^[2 * 0 + 1] z₀ =
        recessiveLethalPt 0 γ₂ δ₁ 0
          ((δ₁ / recessiveLethalC1 0 γ₂ δ₁ 0) *
            (recessiveLethalC1 0 γ₂ δ₁ 0 * x2Coord z₀ * yCoord z₀) ^ (4 ^ 0)) 0
          (((1 - δ₁ - 0) / recessiveLethalC1 0 γ₂ δ₁ 0) *
            (recessiveLethalC1 0 γ₂ δ₁ 0 * x2Coord z₀ * yCoord z₀) ^ (4 ^ 0)) := by
      simp only [Nat.mul_zero, Nat.zero_add, Function.iterate_one, pow_zero, pow_one,
        eq_recessiveLethalPt_iff, x1Coord_gonosomalOp, x2Coord_gonosomalOp, yCoord_gonosomalOp, hx1]
      exact ⟨by field_simp; ring, by ring, by field_simp; ring⟩
    refine ⟨h1, ?_⟩
    rw [show 2 * 0 + 2 = (2 * 0 + 1) + 1 by omega, Function.iterate_succ_apply', h1,
      eq_recessiveLethalPt_iff]
    simp only [x1Coord_gonosomalOp, x2Coord_gonosomalOp, yCoord_gonosomalOp,
      x1Coord_recessiveLethalPt, x2Coord_recessiveLethalPt, yCoord_recessiveLethalPt, pow_zero,
      pow_one, Nat.mul_one]
    exact ⟨by ring, by field_simp; ring, by field_simp; ring⟩
  | succ t ih =>
    obtain ⟨_, ih2⟩ := ih
    set Q := recessiveLethalC1 0 γ₂ δ₁ 0 * x2Coord z₀ * yCoord z₀
    have hodd : (gonosomalOp (K := ℝ))^[2 * (t + 1) + 1] z₀ =
        recessiveLethalPt 0 γ₂ δ₁ 0
          ((δ₁ / recessiveLethalC1 0 γ₂ δ₁ 0) * Q ^ (4 ^ (t + 1))) 0
          (((1 - δ₁ - 0) / recessiveLethalC1 0 γ₂ δ₁ 0) * Q ^ (4 ^ (t + 1))) := by
      rw [show 2 * (t + 1) + 1 = (2 * t + 2) + 1 by omega, Function.iterate_succ_apply', ih2,
        eq_recessiveLethalPt_iff]
      simp only [x1Coord_gonosomalOp, x2Coord_gonosomalOp, yCoord_gonosomalOp,
        x1Coord_recessiveLethalPt, x2Coord_recessiveLethalPt, yCoord_recessiveLethalPt]
      have hpow : Q ^ (4 ^ (t + 1)) = (Q ^ (2 * 4 ^ t)) ^ 2 := by
        rw [← pow_mul, show 2 * 4 ^ t * 2 = 4 ^ (t + 1) by rw [pow_succ']; ring]
      exact ⟨by rw [hpow]; field_simp; rw [hc1_cube]; ring, by ring,
        by rw [hpow]; field_simp; rw [hc1_cube]; ring⟩
    refine ⟨hodd, ?_⟩
    rw [show 2 * (t + 1) + 2 = (2 * (t + 1) + 1) + 1 by omega, Function.iterate_succ_apply', hodd,
      eq_recessiveLethalPt_iff]
    simp only [x1Coord_gonosomalOp, x2Coord_gonosomalOp, yCoord_gonosomalOp,
      x1Coord_recessiveLethalPt, x2Coord_recessiveLethalPt, yCoord_recessiveLethalPt]
    have hpow2 : Q ^ (2 * 4 ^ (t + 1)) = (Q ^ (4 ^ (t + 1))) ^ 2 := by rw [← pow_mul, mul_comm]
    exact ⟨by ring, by rw [hpow2]; field_simp; ring, by rw [hpow2]; field_simp; ring⟩

/-- Subcritical Case 1 (`γ₂ ≠ 0`, `x₁^{(0)} = 0`, `|x₂^{(0)} y^{(0)}| < 1 / c₁`):
`W^[t](z₀) → 0`. -/
theorem tendsto_gonosomalOp_zero_of_gamma2_ne_zero_case1
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic) (hγ2 : γ₂ ≠ 0)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0)
    (hinf : (zeroX2Set z₀).Infinite) (hx1 : x1Coord z₀ = 0)
    (hlt : |x2Coord z₀ * yCoord z₀| < 1 / recessiveLethalC1 γ₁ γ₂ δ₁ δ₂) :
    Filter.Tendsto (fun t ↦ (gonosomalOp (K := ℝ))^[t] z₀) Filter.atTop (nhds 0) := by
  obtain ⟨hγ1_0, hδ2_0, hγ2_pos, hγ2_lt, hδ1_pos, hδ1_lt⟩ :=
    params_of_zeroX2Set_infinite_of_gamma2_ne_zero hst hγ2 hy hinf
  have hc1_pos : 0 < recessiveLethalC1 γ₁ γ₂ δ₁ δ₂ := by
    subst hγ1_0; subst hδ2_0; exact (c1_pos_and_cube hγ2_pos hγ2_lt hδ1_pos hδ1_lt).1
  set c₁ := recessiveLethalC1 γ₁ γ₂ δ₁ δ₂
  set q := c₁ * x2Coord z₀ * yCoord z₀
  have hq : |q| < 1 := by
    rw [show q = c₁ * (x2Coord z₀ * yCoord z₀) by ring, abs_mul, abs_of_pos hc1_pos]
    rwa [lt_div_iff₀' hc1_pos] at hlt
  have hq4 : Filter.Tendsto (fun t : ℕ ↦ q ^ (4 ^ t)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq).comp tendsto_four_pow_atTop
  have hq24 : Filter.Tendsto (fun t : ℕ ↦ q ^ (2 * 4 ^ t)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq).comp tendsto_two_mul_four_pow_atTop
  have hodd : Filter.Tendsto (fun t ↦ (gonosomalOp (K := ℝ))^[2 * t + 1] z₀)
      Filter.atTop (nhds 0) := by
    simp_rw [(iterate_odd_and_even_of_gamma2_ne_zero_case1 hst hγ2 hy hinf hx1 _).1,
      tendsto_recessiveLethalAlgebra_iff]
    simp only [x1Coord_recessiveLethalPt, x2Coord_recessiveLethalPt, yCoord_recessiveLethalPt,
      x1Coord_zero, x2Coord_zero, yCoord_zero]
    exact ⟨by simpa only [mul_zero] using hq4.const_mul (δ₁ / c₁), tendsto_const_nhds,
      by simpa only [mul_zero] using hq4.const_mul ((1 - δ₁ - δ₂) / c₁)⟩
  have hev_shift : Filter.Tendsto (fun t ↦ (gonosomalOp (K := ℝ))^[2 * (t + 1)] z₀)
      Filter.atTop (nhds 0) := by
    simp_rw [show ∀ t, 2 * (t + 1) = 2 * t + 2 by intro t; ring,
      (iterate_odd_and_even_of_gamma2_ne_zero_case1 hst hγ2 hy hinf hx1 _).2,
      tendsto_recessiveLethalAlgebra_iff]
    simp only [x1Coord_recessiveLethalPt, x2Coord_recessiveLethalPt, yCoord_recessiveLethalPt,
      x1Coord_zero, x2Coord_zero, yCoord_zero]
    exact ⟨tendsto_const_nhds,
      by simpa only [mul_zero] using hq24.const_mul (γ₂ * δ₁ * (1 - δ₁ - δ₂) / c₁ ^ 2),
      by simpa only [mul_zero] using hq24.const_mul ((1 - γ₁ - γ₂) * δ₁ * (1 - δ₁ - δ₂) / c₁ ^ 2)⟩
  exact tendsto_of_even_and_odd ((Filter.tendsto_add_atTop_iff_nat 1).mp hev_shift) hodd

/-- Supercritical Case 1 (`γ₂ ≠ 0`, `x₁^{(0)} = 0`, `1 / c₁ < |x₂^{(0)} y^{(0)}|`):
`‖W^[t](z₀)‖₁ → +∞`. -/
theorem tendsto_l1Norm_atTop_of_gamma2_ne_zero_case1
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic) (hγ2 : γ₂ ≠ 0)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0)
    (hinf : (zeroX2Set z₀).Infinite) (hx1 : x1Coord z₀ = 0)
    (hgt : 1 / recessiveLethalC1 γ₁ γ₂ δ₁ δ₂ < |x2Coord z₀ * yCoord z₀|) :
    Filter.Tendsto
      (fun t ↦ (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).l1Norm ((gonosomalOp (K := ℝ))^[t] z₀))
      Filter.atTop Filter.atTop := by
  obtain ⟨hγ1_0, hδ2_0, hγ2_pos, hγ2_lt, hδ1_pos, hδ1_lt⟩ :=
    params_of_zeroX2Set_infinite_of_gamma2_ne_zero hst hγ2 hy hinf
  subst hγ1_0; subst hδ2_0
  obtain ⟨hc1_pos, _⟩ := c1_pos_and_cube hγ2_pos hγ2_lt hδ1_pos hδ1_lt
  have hc1_ne : recessiveLethalC1 0 γ₂ δ₁ 0 ≠ 0 := hc1_pos.ne'
  set c₁ := recessiveLethalC1 0 γ₂ δ₁ 0
  set q := c₁ * x2Coord z₀ * yCoord z₀
  have hq : 1 < |q| := by
    rw [show q = c₁ * (x2Coord z₀ * yCoord z₀) by ring, abs_mul, abs_of_pos hc1_pos]
    rwa [div_lt_iff₀' hc1_pos] at hgt
  have hδ_pos : 0 < 1 - δ₁ - (0 : ℝ) := by linarith
  have hγ_pos : 0 < 1 - (0 : ℝ) - γ₂ := by linarith
  have hodd : Filter.Tendsto
      (fun t ↦ (recessiveLethalBasis 0 γ₂ δ₁ 0).l1Norm ((gonosomalOp (K := ℝ))^[2 * t + 1] z₀))
      Filter.atTop Filter.atTop := by
    refine (Filter.Tendsto.const_mul_atTop (one_div_pos.mpr hc1_pos)
      ((tendsto_pow_atTop_atTop_of_one_lt hq).comp tendsto_four_pow_atTop)).congr fun t ↦ ?_
    dsimp only [Function.comp_apply]
    rw [(iterate_odd_and_even_of_gamma2_ne_zero_case1 hst hγ2 hy hinf hx1 t).1,
      l1Norm_recessiveLethalBasis]
    simp only [x1Coord_recessiveLethalPt, x2Coord_recessiveLethalPt, yCoord_recessiveLethalPt,
      abs_zero, add_zero]
    change (1 / c₁) * |q| ^ (4 ^ t) =
      |(δ₁ / c₁) * q ^ (4 ^ t)| + |((1 - δ₁ - 0) / c₁) * q ^ (4 ^ t)|
    rw [abs_mul (δ₁ / c₁), abs_mul ((1 - δ₁ - 0) / c₁), abs_pow,
      abs_of_pos (div_pos hδ1_pos hc1_pos), abs_of_pos (div_pos hδ_pos hc1_pos)]
    field_simp; ring
  have hev_shift : Filter.Tendsto
      (fun t ↦ (recessiveLethalBasis 0 γ₂ δ₁ 0).l1Norm ((gonosomalOp (K := ℝ))^[2 * (t + 1)] z₀))
      Filter.atTop Filter.atTop := by
    have hc_even : 0 < δ₁ * (1 - δ₁) / c₁ ^ 2 :=
      div_pos (mul_pos hδ1_pos (by linarith)) (sq_pos_of_pos hc1_pos)
    refine (Filter.Tendsto.const_mul_atTop hc_even
      ((tendsto_pow_atTop_atTop_of_one_lt hq).comp tendsto_two_mul_four_pow_atTop)).congr fun t ↦ ?_
    dsimp only [Function.comp_apply]
    rw [show 2 * (t + 1) = 2 * t + 2 by ring,
      (iterate_odd_and_even_of_gamma2_ne_zero_case1 hst hγ2 hy hinf hx1 t).2,
      l1Norm_recessiveLethalBasis]
    have hc_a : 0 < γ₂ * δ₁ * (1 - δ₁ - 0) / c₁ ^ 2 :=
      div_pos (mul_pos (mul_pos hγ2_pos hδ1_pos) hδ_pos) (sq_pos_of_pos hc1_pos)
    have hc_b : 0 < (1 - 0 - γ₂) * δ₁ * (1 - δ₁ - 0) / c₁ ^ 2 :=
      div_pos (mul_pos (mul_pos hγ_pos hδ1_pos) hδ_pos) (sq_pos_of_pos hc1_pos)
    simp only [x1Coord_recessiveLethalPt, x2Coord_recessiveLethalPt, yCoord_recessiveLethalPt,
      abs_zero, zero_add]
    change (δ₁ * (1 - δ₁) / c₁ ^ 2) * |q| ^ (2 * 4 ^ t) =
      |(γ₂ * δ₁ * (1 - δ₁ - 0) / c₁ ^ 2) * q ^ (2 * 4 ^ t)| +
        |((1 - 0 - γ₂) * δ₁ * (1 - δ₁ - 0) / c₁ ^ 2) * q ^ (2 * 4 ^ t)|
    rw [abs_mul (γ₂ * δ₁ * (1 - δ₁ - 0) / c₁ ^ 2),
      abs_mul ((1 - 0 - γ₂) * δ₁ * (1 - δ₁ - 0) / c₁ ^ 2), abs_pow, abs_of_pos hc_a,
      abs_of_pos hc_b]
    field_simp; ring
  exact tendsto_of_even_and_odd ((Filter.tendsto_add_atTop_iff_nat 1).mp hev_shift) hodd

/-- Critical Case 1 (`γ₂ ≠ 0`, `x₁^{(0)} = 0`, `|x₂^{(0)} y^{(0)}| = 1 / c₁`): `W^[2t+2](z₀)` is
constant for all `t : ℕ`, and `W^[2t+1](z₀)` is constant for all `t ≥ 1`. -/
theorem iterate_of_abs_eq_inv_c1_case1
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic) (hγ2 : γ₂ ≠ 0)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0) (hinf : (zeroX2Set z₀).Infinite)
    (hx1 : x1Coord z₀ = 0) (heq : |x2Coord z₀ * yCoord z₀| = 1 / recessiveLethalC1 γ₁ γ₂ δ₁ δ₂) :
    let c₁ := recessiveLethalC1 γ₁ γ₂ δ₁ δ₂
    (∀ t : ℕ, (gonosomalOp (K := ℝ))^[2 * t + 2] z₀ =
        recessiveLethalPt γ₁ γ₂ δ₁ δ₂ 0 (γ₂ * δ₁ * (1 - δ₁ - δ₂) / c₁ ^ 2)
          ((1 - γ₁ - γ₂) * δ₁ * (1 - δ₁ - δ₂) / c₁ ^ 2)) ∧
      (∀ t : ℕ, 1 ≤ t → (gonosomalOp (K := ℝ))^[2 * t + 1] z₀ =
        recessiveLethalPt γ₁ γ₂ δ₁ δ₂ (δ₁ / c₁) 0 ((1 - δ₁ - δ₂) / c₁)) := by
  obtain ⟨hγ1_0, hδ2_0, hγ2_pos, hγ2_lt, hδ1_pos, hδ1_lt⟩ :=
    params_of_zeroX2Set_infinite_of_gamma2_ne_zero hst hγ2 hy hinf
  have hc1_pos : 0 < recessiveLethalC1 γ₁ γ₂ δ₁ δ₂ := by
    subst hγ1_0; subst hδ2_0; exact (c1_pos_and_cube hγ2_pos hγ2_lt hδ1_pos hδ1_lt).1
  set c₁ := recessiveLethalC1 γ₁ γ₂ δ₁ δ₂
  set q := c₁ * x2Coord z₀ * yCoord z₀
  have hq_sq : q ^ 2 = 1 := by
    rw [← sq_abs, show q = c₁ * (x2Coord z₀ * yCoord z₀) by ring, abs_mul, abs_of_pos hc1_pos,
      heq, mul_one_div_cancel hc1_pos.ne', one_pow]
  refine ⟨fun t ↦ ?_, fun t ht ↦ ?_⟩
  · rw [(iterate_odd_and_even_of_gamma2_ne_zero_case1 hst hγ2 hy hinf hx1 t).2]
    have h1 : q ^ (2 * 4 ^ t) = 1 := by rw [pow_mul, hq_sq, one_pow]
    simp [c₁, q, h1]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [(iterate_odd_and_even_of_gamma2_ne_zero_case1 hst hγ2 hy hinf hx1 (k + 1)).1]
    have h1 : q ^ (4 ^ (k + 1)) = 1 := by
      rw [show 4 ^ (k + 1) = 2 * (2 * 4 ^ k) by rw [pow_succ']; ring, pow_mul, hq_sq, one_pow]
    simp [c₁, q, h1]

/-- Positive critical Case 1 (`x₂^{(0)} y^{(0)} = 1 / c₁`, e.g. on `ℝ₊^3`): `W^[2t+1](z₀)` is
constant for all `t : ℕ` including `t = 0`. -/
theorem iterate_of_eq_inv_c1_case1
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic) (hγ2 : γ₂ ≠ 0)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0) (hinf : (zeroX2Set z₀).Infinite)
    (hx1 : x1Coord z₀ = 0) (heq : x2Coord z₀ * yCoord z₀ = 1 / recessiveLethalC1 γ₁ γ₂ δ₁ δ₂)
    (t : ℕ) :
    let c₁ := recessiveLethalC1 γ₁ γ₂ δ₁ δ₂
    (gonosomalOp (K := ℝ))^[2 * t + 1] z₀ =
      recessiveLethalPt γ₁ γ₂ δ₁ δ₂ (δ₁ / c₁) 0 ((1 - δ₁ - δ₂) / c₁) := by
  obtain ⟨hγ1_0, hδ2_0, hγ2_pos, hγ2_lt, hδ1_pos, hδ1_lt⟩ :=
    params_of_zeroX2Set_infinite_of_gamma2_ne_zero hst hγ2 hy hinf
  have hc1_ne : recessiveLethalC1 γ₁ γ₂ δ₁ δ₂ ≠ 0 := by
    subst hγ1_0; subst hδ2_0; exact (c1_pos_and_cube hγ2_pos hγ2_lt hδ1_pos hδ1_lt).1.ne'
  rw [(iterate_odd_and_even_of_gamma2_ne_zero_case1 hst hγ2 hy hinf hx1 t).1]
  have hq : recessiveLethalC1 γ₁ γ₂ δ₁ δ₂ * x2Coord z₀ * yCoord z₀ = 1 := by
    rw [mul_assoc, heq, mul_one_div_cancel hc1_ne]
  simp [hq]

/-- Exact 2-cycle of `normalizedOp` in Case 1 (`γ₂ ≠ 0`, `x₁^{(0)} = 0`): for every `z₀ ∈ ℝ^3` and
`t : ℕ`, `V^[2t+1](z₀) = (δ₁, 0, 1 - δ₁)` and `V^[2t+2](z₀) = (0, γ₂, 1 - γ₂)`. -/
theorem iterate_normalizedOp_of_gamma2_ne_zero_case1
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic) (hγ2 : γ₂ ≠ 0)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0)
    (hinf : (zeroX2Set z₀).Infinite) (hx1 : x1Coord z₀ = 0) (t : ℕ) :
    (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).normalizedOp^[2 * t + 1] z₀ =
        recessiveLethalPt γ₁ γ₂ δ₁ δ₂ δ₁ 0 (1 - δ₁) ∧
      (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).normalizedOp^[2 * t + 2] z₀ =
        recessiveLethalPt γ₁ γ₂ δ₁ δ₂ 0 γ₂ (1 - γ₂) := by
  obtain ⟨hγ1_0, hδ2_0, hγ2_pos, hγ2_lt, hδ1_pos, hδ1_lt⟩ :=
    params_of_zeroX2Set_infinite_of_gamma2_ne_zero hst hγ2 hy hinf
  subst hγ1_0; subst hδ2_0
  have hγ2_ne : γ₂ ≠ 0 := hγ2_pos.ne'
  have h1γ2_ne : 1 - γ₂ ≠ 0 := (sub_pos.mpr hγ2_lt).ne'
  have hδ1_ne : δ₁ ≠ 0 := hδ1_pos.ne'
  have h1δ1_ne : 1 - δ₁ ≠ 0 := (sub_pos.mpr hδ1_lt).ne'
  have hx2_0_ne : x2Coord z₀ ≠ 0 := fun h0 ↦ hy 1 (by simp [hx1, h0])
  have hV_p1 : (recessiveLethalBasis 0 γ₂ δ₁ 0).normalizedOp
      (recessiveLethalPt 0 γ₂ δ₁ 0 δ₁ 0 (1 - δ₁)) = recessiveLethalPt 0 γ₂ δ₁ 0 0 γ₂ (1 - γ₂) := by
    rw [normalizedOp_recessiveLethalBasis_eq (by simp [hδ1_ne]) (by simp [h1δ1_ne]),
      recessiveLethalPt_eq_iff]
    simp only [x1Coord_recessiveLethalPt, x2Coord_recessiveLethalPt]
    exact ⟨by ring, by field_simp; ring, by field_simp; ring⟩
  have hV_p2 : (recessiveLethalBasis 0 γ₂ δ₁ 0).normalizedOp
      (recessiveLethalPt 0 γ₂ δ₁ 0 0 γ₂ (1 - γ₂)) = recessiveLethalPt 0 γ₂ δ₁ 0 δ₁ 0 (1 - δ₁) := by
    rw [normalizedOp_recessiveLethalBasis_eq (by simp [hγ2_ne]) (by simp [h1γ2_ne]),
      recessiveLethalPt_eq_iff]
    simp only [x1Coord_recessiveLethalPt, x2Coord_recessiveLethalPt]
    exact ⟨by field_simp; ring, by ring, by field_simp; ring⟩
  induction t with
  | zero =>
    have hV1 : (recessiveLethalBasis 0 γ₂ δ₁ 0).normalizedOp^[2 * 0 + 1] z₀ =
        recessiveLethalPt 0 γ₂ δ₁ 0 δ₁ 0 (1 - δ₁) := by
      have hy0 : yCoord z₀ ≠ 0 := by simpa using hy 0
      rw [Nat.mul_zero, Nat.zero_add, Function.iterate_one,
        normalizedOp_recessiveLethalBasis_eq (by simpa [hx1] using hx2_0_ne) hy0,
        recessiveLethalPt_eq_iff, hx1, zero_add]
      exact ⟨by field_simp; ring, by ring, by field_simp; ring⟩
    exact ⟨hV1, by rw [show 2 * 0 + 2 = (2 * 0 + 1) + 1 by omega, Function.iterate_succ_apply',
      hV1, hV_p1]⟩
  | succ t ih =>
    have hodd : (recessiveLethalBasis 0 γ₂ δ₁ 0).normalizedOp^[2 * (t + 1) + 1] z₀ =
        recessiveLethalPt 0 γ₂ δ₁ 0 δ₁ 0 (1 - δ₁) := by
      rw [show 2 * (t + 1) + 1 = (2 * t + 2) + 1 by omega, Function.iterate_succ_apply', ih.2,
        hV_p2]
    exact ⟨hodd, by rw [show 2 * (t + 1) + 2 = (2 * (t + 1) + 1) + 1 by omega,
      Function.iterate_succ_apply', hodd, hV_p1]⟩

/-! ### 4. Case 2 (`γ₂ ≠ 0`, `x₂^{(0)} = 0`) via `swapFemaleAlgEquiv` -/

private lemma eq_of_swapFemaleAlgEquiv_eq {a b c : ℝ} {z : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂}
    (h : swapFemaleAlgEquiv γ₁ γ₂ δ₁ δ₂ z = recessiveLethalPt δ₂ δ₁ γ₂ γ₁ a b c) :
    z = recessiveLethalPt γ₁ γ₂ δ₁ δ₂ b a c := by
  have h' := congrArg (swapFemaleAlgEquiv δ₂ δ₁ γ₂ γ₁) h
  rw [swapFemaleAlgEquiv_recessiveLethalPt] at h'
  exact RecessiveLethalAlgebra.ext_coords (by simpa using congrArg x1Coord h')
    (by simpa using congrArg x2Coord h') (by simpa using congrArg yCoord h')

private lemma swap_case2_setup (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic)
    (hγ2 : γ₂ ≠ 0) (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0)
    (hinf : (zeroX2Set z₀).Infinite) (hx2 : x2Coord z₀ = 0) :
    (recessiveLethalBasis δ₂ δ₁ γ₂ γ₁).IsStochastic ∧ δ₁ ≠ 0 ∧
      (∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] (swapFemaleAlgEquiv γ₁ γ₂ δ₁ δ₂ z₀)) ≠ 0) ∧
      (zeroX2Set (swapFemaleAlgEquiv γ₁ γ₂ δ₁ δ₂ z₀)).Infinite ∧
      x1Coord (swapFemaleAlgEquiv γ₁ γ₂ δ₁ δ₂ z₀) = 0 := by
  obtain ⟨hγ1_nn, hγ2_nn, hδ1_nn, hδ2_nn, hγ_le, hδ_le⟩ :=
    isStochastic_recessiveLethalBasis_iff.mp hst
  obtain ⟨hγ1_0, _, _, _, hδ1_pos, _⟩ :=
    params_of_zeroX2Set_infinite_of_gamma2_ne_zero hst hγ2 hy hinf
  have hst' := isStochastic_recessiveLethalBasis_iff.mpr
    ⟨hδ2_nn, hδ1_nn, hγ2_nn, hγ1_nn, by linarith, by linarith⟩
  have hy' : ∀ t, yCoord ((gonosomalOp (K := ℝ))^[t] (swapFemaleAlgEquiv γ₁ γ₂ δ₁ δ₂ z₀)) ≠ 0 :=
    fun t ↦ by rw [← algEquiv_iterate_gonosomalOp, yCoord_swapFemaleAlgEquiv]; exact hy t
  have hev : zeroX2Set z₀ = {t : ℕ | Even t} :=
    (zeroX2Set_eq_even_or_odd_of_gamma2_ne_zero hst hγ2 hy hinf).resolve_right fun h ↦ by
      have h0 : (0 : ℕ) ∈ zeroX2Set z₀ := hx2; rw [h] at h0; exact (by decide : ¬Odd 0) h0
  have hinf' : (zeroX2Set (swapFemaleAlgEquiv γ₁ γ₂ δ₁ δ₂ z₀)).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k + 1)
      (fun _ _ h ↦ by dsimp at h; omega) (fun k ↦ ?_)
    simp only [mem_zeroX2Set_iff, ← algEquiv_iterate_gonosomalOp, x2Coord_swapFemaleAlgEquiv]
    have hx2_even : x2Coord ((gonosomalOp (K := ℝ))^[2 * k] z₀) = 0 := by
      simpa using (hev ▸ ⟨k, by ring⟩ : 2 * k ∈ zeroX2Set z₀)
    rw [Function.iterate_succ_apply', x1Coord_gonosomalOp, hx2_even, hγ1_0]; ring
  exact ⟨hst', hδ1_pos.ne', hy', hinf', hx2⟩

/-- Exact odd and even iterate formulas in Case 2 (`γ₂ ≠ 0`, `x₂^{(0)} = 0`). -/
theorem iterate_odd_and_even_of_gamma2_ne_zero_case2
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic) (hγ2 : γ₂ ≠ 0)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0)
    (hinf : (zeroX2Set z₀).Infinite) (hx2 : x2Coord z₀ = 0) (t : ℕ) :
    let c₂ := recessiveLethalC2 γ₁ γ₂ δ₁ δ₂
    let q := c₂ * x1Coord z₀ * yCoord z₀
    (gonosomalOp (K := ℝ))^[2 * t + 1] z₀ =
        recessiveLethalPt γ₁ γ₂ δ₁ δ₂ 0
          ((γ₂ / c₂) * q ^ (4 ^ t)) (((1 - γ₁ - γ₂) / c₂) * q ^ (4 ^ t)) ∧
      (gonosomalOp (K := ℝ))^[2 * t + 2] z₀ =
        recessiveLethalPt γ₁ γ₂ δ₁ δ₂
          ((δ₁ * γ₂ * (1 - γ₁ - γ₂) / c₂ ^ 2) * q ^ (2 * 4 ^ t)) 0
          (((1 - δ₁ - δ₂) * γ₂ * (1 - γ₁ - γ₂) / c₂ ^ 2) * q ^ (2 * 4 ^ t)) := by
  obtain ⟨hst', hδ1_ne, hy', hinf', hx1'⟩ := swap_case2_setup hst hγ2 hy hinf hx2
  obtain ⟨h1, h2⟩ := iterate_odd_and_even_of_gamma2_ne_zero_case1 hst' hδ1_ne hy' hinf' hx1' t
  simp only [recessiveLethalC1_swap, x2Coord_swapFemaleAlgEquiv, yCoord_swapFemaleAlgEquiv,
    ← algEquiv_iterate_gonosomalOp] at h1 h2
  refine ⟨?_, ?_⟩
  · rw [eq_of_swapFemaleAlgEquiv_eq h1, recessiveLethalPt_eq_iff]; exact ⟨rfl, rfl, by ring⟩
  · rw [eq_of_swapFemaleAlgEquiv_eq h2, recessiveLethalPt_eq_iff]; exact ⟨by ring, rfl, by ring⟩

/-- Subcritical Case 2 (`γ₂ ≠ 0`, `x₂^{(0)} = 0`, `|x₁^{(0)} y^{(0)}| < 1 / c₂`):
`W^[t](z₀) → 0`. -/
theorem tendsto_gonosomalOp_zero_of_gamma2_ne_zero_case2
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic) (hγ2 : γ₂ ≠ 0)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0) (hinf : (zeroX2Set z₀).Infinite)
    (hx2 : x2Coord z₀ = 0) (hlt : |x1Coord z₀ * yCoord z₀| < 1 / recessiveLethalC2 γ₁ γ₂ δ₁ δ₂) :
    Filter.Tendsto (fun t ↦ (gonosomalOp (K := ℝ))^[t] z₀) Filter.atTop (nhds 0) := by
  obtain ⟨hst', hδ1_ne, hy', hinf', hx1'⟩ := swap_case2_setup hst hγ2 hy hinf hx2
  have htend := tendsto_gonosomalOp_zero_of_gamma2_ne_zero_case1 hst' hδ1_ne hy' hinf' hx1'
    (by simpa [recessiveLethalC1_swap] using hlt)
  simp only [← algEquiv_iterate_gonosomalOp, tendsto_recessiveLethalAlgebra_iff,
    x1Coord_swapFemaleAlgEquiv, x2Coord_swapFemaleAlgEquiv, yCoord_swapFemaleAlgEquiv,
    x1Coord_zero, x2Coord_zero, yCoord_zero] at htend
  exact tendsto_recessiveLethalAlgebra_iff.mpr ⟨htend.2.1, htend.1, htend.2.2⟩

/-- Supercritical Case 2 (`γ₂ ≠ 0`, `x₂^{(0)} = 0`, `1 / c₂ < |x₁^{(0)} y^{(0)}|`):
`‖W^[t](z₀)‖₁ → +∞`. -/
theorem tendsto_l1Norm_atTop_of_gamma2_ne_zero_case2
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic) (hγ2 : γ₂ ≠ 0)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0) (hinf : (zeroX2Set z₀).Infinite)
    (hx2 : x2Coord z₀ = 0) (hgt : 1 / recessiveLethalC2 γ₁ γ₂ δ₁ δ₂ < |x1Coord z₀ * yCoord z₀|) :
    Filter.Tendsto
      (fun t ↦ (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).l1Norm ((gonosomalOp (K := ℝ))^[t] z₀))
      Filter.atTop Filter.atTop := by
  obtain ⟨hst', hδ1_ne, hy', hinf', hx1'⟩ := swap_case2_setup hst hγ2 hy hinf hx2
  refine (tendsto_l1Norm_atTop_of_gamma2_ne_zero_case1 hst' hδ1_ne hy' hinf' hx1'
    (by simpa [recessiveLethalC1_swap] using hgt)).congr fun t ↦ ?_
  rw [← algEquiv_iterate_gonosomalOp, l1Norm_swapFemaleAlgEquiv]

/-- Critical Case 2 (`γ₂ ≠ 0`, `x₂^{(0)} = 0`, `|x₁^{(0)} y^{(0)}| = 1 / c₂`): `W^[2t+2](z₀)` is
constant for all `t : ℕ`, and `W^[2t+1](z₀)` is constant for all `t ≥ 1`. -/
theorem iterate_of_abs_eq_inv_c2_case2
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic) (hγ2 : γ₂ ≠ 0)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0) (hinf : (zeroX2Set z₀).Infinite)
    (hx2 : x2Coord z₀ = 0) (heq : |x1Coord z₀ * yCoord z₀| = 1 / recessiveLethalC2 γ₁ γ₂ δ₁ δ₂) :
    let c₂ := recessiveLethalC2 γ₁ γ₂ δ₁ δ₂
    (∀ t : ℕ, (gonosomalOp (K := ℝ))^[2 * t + 2] z₀ =
        recessiveLethalPt γ₁ γ₂ δ₁ δ₂ (δ₁ * γ₂ * (1 - γ₁ - γ₂) / c₂ ^ 2) 0
          ((1 - δ₁ - δ₂) * γ₂ * (1 - γ₁ - γ₂) / c₂ ^ 2)) ∧
      (∀ t : ℕ, 1 ≤ t → (gonosomalOp (K := ℝ))^[2 * t + 1] z₀ =
        recessiveLethalPt γ₁ γ₂ δ₁ δ₂ 0 (γ₂ / c₂) ((1 - γ₁ - γ₂) / c₂)) := by
  obtain ⟨hst', hδ1_ne, hy', hinf', hx1'⟩ := swap_case2_setup hst hγ2 hy hinf hx2
  obtain ⟨h2, h1⟩ := iterate_of_abs_eq_inv_c1_case1 hst' hδ1_ne hy' hinf' hx1'
    (by simpa [recessiveLethalC1_swap] using heq)
  refine ⟨fun t ↦ ?_, fun t ht ↦ ?_⟩
  · have h := h2 t; simp only [recessiveLethalC1_swap, ← algEquiv_iterate_gonosomalOp] at h
    rw [eq_of_swapFemaleAlgEquiv_eq h, recessiveLethalPt_eq_iff]; exact ⟨by ring, rfl, by ring⟩
  · have h := h1 t ht; simp only [recessiveLethalC1_swap, ← algEquiv_iterate_gonosomalOp] at h
    rw [eq_of_swapFemaleAlgEquiv_eq h, recessiveLethalPt_eq_iff]; exact ⟨rfl, rfl, by ring⟩

/-- Positive critical Case 2 (`x₁^{(0)} y^{(0)} = 1 / c₂`, e.g. on `ℝ₊^3`): `W^[2t+1](z₀)` is
constant for all `t : ℕ` including `t = 0`. -/
theorem iterate_of_eq_inv_c2_case2
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic) (hγ2 : γ₂ ≠ 0)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0) (hinf : (zeroX2Set z₀).Infinite)
    (hx2 : x2Coord z₀ = 0) (heq : x1Coord z₀ * yCoord z₀ = 1 / recessiveLethalC2 γ₁ γ₂ δ₁ δ₂)
    (t : ℕ) :
    let c₂ := recessiveLethalC2 γ₁ γ₂ δ₁ δ₂
    (gonosomalOp (K := ℝ))^[2 * t + 1] z₀ =
      recessiveLethalPt γ₁ γ₂ δ₁ δ₂ 0 (γ₂ / c₂) ((1 - γ₁ - γ₂) / c₂) := by
  obtain ⟨hst', hδ1_ne, hy', hinf', hx1'⟩ := swap_case2_setup hst hγ2 hy hinf hx2
  have h := iterate_of_eq_inv_c1_case1 hst' hδ1_ne hy' hinf' hx1'
    (by simpa [recessiveLethalC1_swap] using heq) t
  simp only [recessiveLethalC1_swap, ← algEquiv_iterate_gonosomalOp] at h
  rw [eq_of_swapFemaleAlgEquiv_eq h, recessiveLethalPt_eq_iff]; exact ⟨rfl, rfl, by ring⟩

/-- Exact 2-cycle of `normalizedOp` in Case 2 (`γ₂ ≠ 0`, `x₂^{(0)} = 0`): for every `z₀ ∈ ℝ^3` and
`t : ℕ`, `V^[2t+1](z₀) = (0, γ₂, 1 - γ₂)` and `V^[2t+2](z₀) = (δ₁, 0, 1 - δ₁)`. -/
theorem iterate_normalizedOp_of_gamma2_ne_zero_case2
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic) (hγ2 : γ₂ ≠ 0)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0)
    (hinf : (zeroX2Set z₀).Infinite) (hx2 : x2Coord z₀ = 0) (t : ℕ) :
    (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).normalizedOp^[2 * t + 1] z₀ =
        recessiveLethalPt γ₁ γ₂ δ₁ δ₂ 0 γ₂ (1 - γ₂) ∧
      (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).normalizedOp^[2 * t + 2] z₀ =
        recessiveLethalPt γ₁ γ₂ δ₁ δ₂ δ₁ 0 (1 - δ₁) := by
  obtain ⟨hst', hδ1_ne, hy', hinf', hx1'⟩ := swap_case2_setup hst hγ2 hy hinf hx2
  obtain ⟨h1, h2⟩ := iterate_normalizedOp_of_gamma2_ne_zero_case1 hst' hδ1_ne hy' hinf' hx1' t
  rw [iterate_normalizedOp_swapFemaleAlgEquiv] at h1 h2
  exact ⟨eq_of_swapFemaleAlgEquiv_eq h1, eq_of_swapFemaleAlgEquiv_eq h2⟩

end Trajectories

end Gamma2NeZero

end Papers.arxiv_2304_01540

end
