module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Lazzaretti, Zeljko Kereta, Luca
   Calatroni, Claudio Estatico, "Stochastic gradient descent for linear inverse problems in
   variable exponent Lebesgue spaces", arXiv:2303.09182, https://arxiv.org/abs/2303.09182.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Papers.arxiv_2303_09182.Defs

/-!
# Section 2: Optimization in Banach Spaces and Duality in `\ell^{(p_n)}(\mathbb{R})`

This module formalizes all definitions, propositions, and theorems of Section 2
(`Optimisation in Banach spaces`) and Subsection 2.1
(`Variable exponent Lebesgue spaces \ell^{(p_n)}(\mathbb{R})`) of Lazzaretti, Kereta, Estatico,
and Calatroni (`arXiv:2303.09182v1`):

* **Definition 2.1 (`\label{def:map_dual}`)**: The `p`-duality map `J_X^p : X → 2^{X^*}` with
  gauge `t ↦ t^{p-1}`, linked to the canonical carrier `NormedSpace.dualitySetP p x` (and its
  single-valued selector `NormedSpace.dualityMapP p x` on smooth spaces).
* **Theorem 2.1 (Asplund's Theorem, `\label{Theo:Asplund}`)**:
  `J_X^p(x) = \partial (\frac{1}{p} ‖·‖_X^p)(x)` on any real normed space `X` for `p > 1`,
  linking `NormedSpace.dualitySetP` and `TauCeti.subdifferential`.
* **Proposition 2.1 (`\label{pro:inverse_dual_map}`)**: For a smooth, strictly convex, reflexive
  (or uniformly convex) Banach space `X` and `p > 1`, the dual `p^*`-duality map
  `J_{X^*}^{p^*} : X^* → X` (`dualityMapPInv p`) satisfies `J_{X^*}^{p^*}(J_X^p(x)) = x` and
  `J_X^p(J_{X^*}^{p^*}(x^*)) = x^*`, and makes the dual Landweber step a fixed point when the
  gradient term vanishes (Section 2, line 301).
* **Proposition 2.2 (`\label{eq:jrhobarpn}`)**: Gateaux differentiability of the modular
  functionals `\rho_{(p_n)}` and `\bar{\rho}_{(p_n)}` on `\ell^{(p_n)}(\mathbb{R})`, with bounded
  linear functional derivatives `J_{\rho_{(p_n)}}(x), J_{\bar{\rho}_{(p_n)}}(x) ∈ (\ell^{(p_n)})^*`
  given by
  `\langle J_{\rho_{(p_n)}}(x), h \rangle = \sum_{n ∈ ℕ} p_n \mathrm{sign}(x_n) |x_n|^{p_n - 1} h_n`
  and
  `\langle J_{\bar{\rho}_{(p_n)}}(x), h \rangle =`
  `\sum_{n ∈ ℕ} \mathrm{sign}(x_n) |x_n|^{p_n - 1} h_n`.
* **Theorem 2.2 (`\label{eq:Jlpvar_succ}`) & Equation (5) (`\label{eq:duality_map_banach}`)**:
  Explicit representation of the `r`-duality map `J^r_{\ell^{(p_n)}}(x) ∈ (\ell^{(p_n)})^*` for
  `r > 1` and its constant-exponent specialization to `\ell^p(\mathbb{R})`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_09182

open Set Filter Topology BigOperators PaperLib PaperLib.MusielakOrliczSeq
open PaperLib.NormedSpace NormedSpace

/-! ### Definition 2.1 & Theorem 2.1: Duality Map and Asplund's Theorem -/

/-- **Definition 2.1 (`\label{def:map_dual}`)**:
The set-valued `p`-duality map `J_X^p(x) ⊆ X^*` with gauge function `t ↦ t^{p-1}` on a real
Banach space `X`, defined on the canonical carrier `NormedSpace.dualitySetP p x`. -/
abbrev banachDualitySet {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (p : ℝ) (x : X) : Set (StrongDual ℝ X) :=
  NormedSpace.dualitySetP p x

theorem mem_banachDualitySet_iff {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {p : ℝ} {x : X} {xStar : StrongDual ℝ X} :
    xStar ∈ banachDualitySet p x ↔ xStar x = ‖x‖ * ‖xStar‖ ∧ ‖xStar‖ = ‖x‖ ^ (p - 1) :=
  NormedSpace.mem_dualitySetP_iff

/-- The canonical evaluation pairing `(x, x^*) ↦ \langle x^*, x \rangle = x^*(x)` between a real
Banach space `X` and its topological dual `X^*` (Section 2, line 258). -/
def dualEvalPairing (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    X →ₗ[ℝ] StrongDual ℝ X →ₗ[ℝ] ℝ :=
  (ContinuousLinearMap.coeLM ℝ).flip

@[simp]
theorem dualEvalPairing_apply {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (x : X) (xStar : StrongDual ℝ X) :
    dualEvalPairing X x xStar = xStar x := by rfl

/-- The convex power-norm potential `h_p(x) := \frac{1}{p} ‖x‖_X^p` of Asplund's Theorem
(Section 2, Theorem 2.1, `\label{Theo:Asplund}`). -/
def normPowerPotential {X : Type*} [SeminormedAddCommGroup X] (p : ℝ) (x : X) : ℝ :=
  (1 / p) * ‖x‖ ^ p

theorem normPowerPotential_def {X : Type*} [SeminormedAddCommGroup X] (p : ℝ) (x : X) :
    normPowerPotential p x = (1 / p) * ‖x‖ ^ p := by rfl

@[simp]
theorem normPowerPotential_apply {X : Type*} [SeminormedAddCommGroup X] (p : ℝ) (x : X) :
    normPowerPotential p x = (1 / p) * ‖x‖ ^ p := by rfl

/-- Elementary weighted Young inequality in the form used for `p`-duality and modular bounds:
for `p > 1` and `a, b ≥ 0`, `a ^ (p - 1) * b ≤ \frac{p - 1}{p} a ^ p + \frac{1}{p} b ^ p`. -/
theorem rpow_sub_one_mul_le_young {p a b : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ (p - 1) * b ≤ ((p - 1) / p) * a ^ p + (1 / p) * b ^ p := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hw1 : 0 ≤ (p - 1) / p := div_nonneg (sub_nonneg.2 hp.le) hp_pos.le
  have hw2 : 0 ≤ 1 / p := one_div_nonneg.2 hp_pos.le
  have hw : (p - 1) / p + 1 / p = 1 := by
    field_simp [hp_pos.ne']; ring
  have hy := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (Real.rpow_nonneg ha p) (Real.rpow_nonneg hb p) hw
  have ha_pow : (a ^ p) ^ ((p - 1) / p) = a ^ (p - 1) := by
    rw [← Real.rpow_mul ha, mul_div_cancel₀ (p - 1) hp_pos.ne']
  have hb_pow : (b ^ p) ^ (1 / p) = b := by
    rw [← Real.rpow_mul hb, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  rw [ha_pow, hb_pow] at hy
  exact hy

/-- Consequence of Young's inequality: for `p > 1` and `a, b ≥ 0`,
`a ^ (p - 1) * b ≤ a ^ p + b ^ p`. -/
theorem rpow_sub_one_mul_le_add_rpow {p a b : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ (p - 1) * b ≤ a ^ p + b ^ p := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have h1 : (p - 1) / p ≤ 1 := by
    rw [div_le_iff₀ hp_pos]; linarith
  have h2 : 1 / p ≤ 1 := by
    rw [div_le_iff₀ hp_pos]; linarith
  have hy := rpow_sub_one_mul_le_young hp ha hb
  have ha_pow : 0 ≤ a ^ p := Real.rpow_nonneg ha p
  have hb_pow : 0 ≤ b ^ p := Real.rpow_nonneg hb p
  nlinarith

/-- Consequence of Young's inequality scaled by `p`: for `p > 1` and `a, b ≥ 0`,
`p * a ^ (p - 1) * b ≤ (p - 1) * a ^ p + b ^ p`. -/
theorem mul_rpow_sub_one_mul_le {p a b : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    p * a ^ (p - 1) * b ≤ (p - 1) * a ^ p + b ^ p := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hy := rpow_sub_one_mul_le_young hp ha hb
  have hmul := mul_le_mul_of_nonneg_left hy hp_pos.le
  calc
    p * a ^ (p - 1) * b = p * (a ^ (p - 1) * b) := by ring
    _ ≤ p * ((p - 1) / p * a ^ p + 1 / p * b ^ p) := hmul
    _ = (p - 1) * a ^ p + b ^ p := by
      field_simp [hp_pos.ne']

/-- **Theorem 2.1 (Asplund's Theorem, `\label{Theo:Asplund}`, lines 281-285)**:
For any real normed space `X`, `p > 1`, and `x ∈ X`, the duality map `J_X^p(x)` coincides with the
convex subdifferential `\partial (\frac{1}{p} ‖·‖_X^p)(x)` with respect to the canonical duality
pairing `dualEvalPairing X`. -/
theorem asplund_dualitySetP_eq_subdifferential {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {p : ℝ} (hp : 1 < p) (x : X) :
    NormedSpace.dualitySetP p x =
      TauCeti.subdifferential (dualEvalPairing X)
        (fun z : X ↦ ((normPowerPotential p z : ℝ) : EReal)) x := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  ext xStar
  rw [TauCeti.mem_subdifferential_coe_iff, NormedSpace.mem_dualitySetP_iff_norm_le_of_one_lt hp]
  simp only [dualEvalPairing_apply, normPowerPotential_apply]
  constructor
  · rintro ⟨hself, hnorm⟩ y
    have hxy : xStar (y - x) ≤ ‖x‖ ^ (p - 1) * ‖y‖ - ‖x‖ ^ p := by
      calc
        xStar (y - x) = xStar y - xStar x := map_sub xStar y x
        _ ≤ ‖xStar‖ * ‖y‖ - ‖x‖ ^ p := by
          linarith [le_of_abs_le (xStar.le_opNorm y), hself]
        _ ≤ ‖x‖ ^ (p - 1) * ‖y‖ - ‖x‖ ^ p := by
          nlinarith [norm_nonneg y]
    have hyoung := rpow_sub_one_mul_le_young hp (norm_nonneg x) (norm_nonneg y)
    have hsplit : (1 / p) * ‖x‖ ^ p + ((p - 1) / p) * ‖x‖ ^ p = ‖x‖ ^ p := by
      field_simp [hp_pos.ne']; ring
    linarith
  · intro hsub
    have hself : xStar x = ‖x‖ ^ p := by
      let g : ℝ → ℝ := fun t ↦ (1 / p) * t ^ p * ‖x‖ ^ p - t * xStar x
      have hmin : IsLocalMin g 1 := by
        refine Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun t ht ↦ ?_
        have hty := hsub (t • x)
        have hnorm_tx : ‖t • x‖ ^ p = t ^ p * ‖x‖ ^ p := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht,
            Real.mul_rpow ht.le (norm_nonneg x)]
        have hmap_tx : xStar (t • x - x) = t * xStar x - xStar x := by
          rw [map_sub, map_smul, smul_eq_mul]
        dsimp [g]
        rw [Real.one_rpow]
        rw [hnorm_tx, hmap_tx] at hty
        linarith
      have hderiv : HasDerivAt g (‖x‖ ^ p - xStar x) 1 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (1 / p) * t ^ p * ‖x‖ ^ p) (‖x‖ ^ p) 1 := by
          have hr := ((Real.hasDerivAt_rpow_const (p := p) (Or.inl one_ne_zero)).const_mul
            (1 / p)).mul_const (‖x‖ ^ p)
          convert hr using 1
          rw [Real.one_rpow]
          field_simp [hp_pos.ne']
        have h2 : HasDerivAt (fun t : ℝ ↦ t * xStar x) (xStar x) 1 := by
          simpa using (hasDerivAt_id (1 : ℝ)).mul_const (xStar x)
        exact h1.sub h2
      have hzero : ‖x‖ ^ p - xStar x = 0 := hmin.hasDerivAt_eq_zero hderiv
      linarith
    refine ⟨hself, ContinuousLinearMap.opNorm_le_bound xStar
      (Real.rpow_nonneg (norm_nonneg x) _) fun z ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_le]
    have hbound : ∀ w : X, ‖w‖ = ‖z‖ → xStar w ≤ ‖x‖ ^ (p - 1) * ‖z‖ := by
      intro w hw
      by_cases hz0 : ‖z‖ = 0
      · have hw0 : ‖w‖ = 0 := hw.trans hz0
        have : xStar w ≤ 0 := by
          by_contra hpos
          push Not at hpos
          set t : ℝ := (2 * ‖x‖ ^ p) / xStar w + 1
          have ht_pos : 0 < t := by
            dsimp [t]
            positivity
          have htw := hsub (t • w)
          have hnorm_tw : ‖t • w‖ ^ p = 0 := by
            rw [norm_smul, hw0, mul_zero, Real.zero_rpow hp_pos.ne']
          have hmap_tw : xStar (t • w - x) = t * xStar w - ‖x‖ ^ p := by
            rw [map_sub, map_smul, smul_eq_mul, hself]
          have hmul_t : t * xStar w = 2 * ‖x‖ ^ p + xStar w := by
            dsimp [t]
            field_simp [hpos.ne']
          rw [hnorm_tw, hmap_tw, hmul_t, mul_zero] at htw
          have hxp_nonneg : 0 ≤ ‖x‖ ^ p := Real.rpow_nonneg (norm_nonneg x) p
          have h1p_nonneg : 0 ≤ (1 / p) * ‖x‖ ^ p :=
            mul_nonneg (one_div_nonneg.2 hp_pos.le) hxp_nonneg
          linarith
        linarith [show ‖x‖ ^ (p - 1) * ‖z‖ = 0 by rw [hz0, mul_zero]]
      · have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0)
        by_cases hx0 : ‖x‖ = 0
        · rw [hx0, Real.zero_rpow (sub_pos.2 hp).ne', zero_mul]
          by_contra hpos
          push Not at hpos
          set ε : ℝ := (p * (xStar w / ‖z‖) / 2) ^ (1 / (p - 1))
          have hratio_pos : 0 < xStar w / ‖z‖ := div_pos hpos hz_pos
          have hε_pos : 0 < ε := Real.rpow_pos_of_pos (by positivity) _
          have hεw := hsub ((ε / ‖z‖) • w)
          have hnorm_εw : ‖(ε / ‖z‖) • w‖ = ε := by
            rw [norm_smul, hw, Real.norm_eq_abs, abs_of_pos (div_pos hε_pos hz_pos),
              div_mul_cancel₀ _ hz_pos.ne']
          have hmap_εw : xStar ((ε / ‖z‖) • w - x) = ε * (xStar w / ‖z‖) := by
            rw [map_sub, map_smul, smul_eq_mul, hself, hx0,
              Real.zero_rpow hp_pos.ne', sub_zero]
            ring
          rw [hnorm_εw, hmap_εw, hx0, Real.zero_rpow hp_pos.ne', mul_zero, zero_add] at hεw
          have hε_pow : (1 / p) * ε ^ p = (1 / 2) * ε * (xStar w / ‖z‖) := by
            have hsplit_p : ε ^ p = ε * ε ^ (p - 1) := by
              rw [← Real.rpow_one_add' hε_pos.le (by linarith)]
              ring_nf
            have hε_p1 : ε ^ (p - 1) = p * (xStar w / ‖z‖) / 2 := by
              dsimp [ε]
              rw [← Real.rpow_mul (by positivity),
                one_div_mul_cancel (sub_pos.2 hp).ne', Real.rpow_one]
            rw [hsplit_p, hε_p1]
            field_simp [hp_pos.ne']
          linarith [mul_pos hε_pos hratio_pos]
        · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
          have hscaled := hsub ((‖x‖ / ‖z‖) • w)
          have hnorm_sc : ‖(‖x‖ / ‖z‖) • w‖ = ‖x‖ := by
            rw [norm_smul, hw, Real.norm_eq_abs, abs_of_pos (div_pos hx_pos hz_pos),
              div_mul_cancel₀ _ hz_pos.ne']
          have hmap_sc : xStar ((‖x‖ / ‖z‖) • w - x) = (‖x‖ / ‖z‖) * xStar w - ‖x‖ ^ p := by
            rw [map_sub, map_smul, smul_eq_mul, hself]
          rw [hnorm_sc, hmap_sc] at hscaled
          have hle1 : (‖x‖ / ‖z‖) * xStar w ≤ ‖x‖ ^ p := by linarith
          have hpow_split : ‖x‖ ^ p = ‖x‖ * ‖x‖ ^ (p - 1) := by
            rw [← Real.rpow_one_add' hx_pos.le (by linarith)]
            ring_nf
          rw [hpow_split] at hle1
          have hmul := mul_le_mul_of_nonneg_left hle1 (div_nonneg hz_pos.le hx_pos.le)
          have hleft : (‖z‖ / ‖x‖) * ((‖x‖ / ‖z‖) * xStar w) = xStar w := by
            field_simp [hx_pos.ne', hz_pos.ne']
          have hright : (‖z‖ / ‖x‖) * (‖x‖ * ‖x‖ ^ (p - 1)) = ‖x‖ ^ (p - 1) * ‖z‖ := by
            field_simp [hx_pos.ne']
          linarith
    refine ⟨?_, hbound z rfl⟩
    have hneg := hbound (-z) (norm_neg z)
    rw [map_neg] at hneg
    linarith

/-! ### Proposition 2.1: Inverse of the `p`-Duality Map and Fixed-Point Property -/

/-- The dual `p^*`-duality map `J_{X^*}^{p^*} : X^* → X` (`1 / p + 1 / p^* = 1`), defined via the
normalized duality map inverse `NormedSpace.dualityMapInv` as
`J_{X^*}^{p^*}(x^*) = ‖x^*‖_{X^*}^{p^* - 2} J_{X^*}^{-1}(x^*)`
(Section 2, Proposition 2.1, `\label{pro:inverse_dual_map}`). -/
def dualityMapPInv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [IsSmoothNorm X] (p : ℝ) (xStar : StrongDual ℝ X) : X :=
  ‖xStar‖ ^ (conjExponent p - 2) • NormedSpace.dualityMapInv xStar

theorem dualityMapPInv_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [IsSmoothNorm X] (p : ℝ) (xStar : StrongDual ℝ X) :
    dualityMapPInv p xStar =
      ‖xStar‖ ^ (conjExponent p - 2) • NormedSpace.dualityMapInv xStar := by rfl

@[simp]
theorem dualityMapPInv_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [IsSmoothNorm X] (p : ℝ) :
    dualityMapPInv p (0 : StrongDual ℝ X) = 0 := by
  rw [dualityMapPInv_def, NormedSpace.dualityMapInv_zero, smul_zero]

@[simp]
theorem dualityMapPInv_two {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [IsSmoothNorm X] (xStar : StrongDual ℝ X) :
    dualityMapPInv 2 xStar = NormedSpace.dualityMapInv xStar := by
  have h2 : conjExponent 2 - 2 = 0 := by
    rw [conjExponent_def]; norm_num
  rw [dualityMapPInv_def, h2, Real.rpow_zero, one_smul]

@[simp]
theorem dualityMapPInv_neg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [IsSmoothNorm X] [StrictConvexSpace ℝ X] (p : ℝ) (xStar : StrongDual ℝ X) :
    dualityMapPInv p (-xStar) = -dualityMapPInv p xStar := by
  rw [dualityMapPInv_def, dualityMapPInv_def, norm_neg,
    NormedSpace.dualityMapInv_neg, smul_neg]

/-- **Proposition 2.1, Part 1 (`\label{pro:inverse_dual_map}`, Equation (4a))**:
In a smooth, strictly convex Banach space `X` with `p > 1`, for all `x ∈ X`,
`J_{X^*}^{p^*}(J_X^p(x)) = x`. -/
@[simp]
theorem dualityMapPInv_dualityMapP {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [IsSmoothNorm X] [StrictConvexSpace ℝ X] {p : ℝ} (hp : 1 < p) (x : X) :
    dualityMapPInv p (NormedSpace.dualityMapP p x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [dualityMapPInv_def, NormedSpace.norm_dualityMapP hp x,
      NormedSpace.dualityMapP_def,
      NormedSpace.dualityMapInv_smul (‖x‖ ^ (p - 2)) (NormedSpace.dualityMap ℝ x),
      NormedSpace.dualityMapInv_dualityMap, smul_smul,
      ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
    have hexp : (p - 1) * (conjExponent p - 2) + (p - 2) = 0 := by
      have h1 := sub_one_mul_conjExponent_sub_one hp
      linarith
    rw [hexp, Real.rpow_zero, one_smul]

/-- **Proposition 2.1, Part 2 (`\label{pro:inverse_dual_map}`, Equation (4b))**:
In a smooth, strictly convex, reflexive Banach space `X` with `p > 1`, for all `x^* ∈ X^*`,
`J_X^p(J_{X^*}^{p^*}(x^*)) = x^*`. -/
@[simp]
theorem dualityMapP_dualityMapPInv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [IsSmoothNorm X] [StrictConvexSpace ℝ X]
    (h_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {p : ℝ} (hp : 1 < p) (xStar : StrongDual ℝ X) :
    NormedSpace.dualityMapP p (dualityMapPInv p xStar) = xStar := by
  rcases eq_or_ne xStar 0 with rfl | hxStar
  · simp
  · have hpos : 0 < ‖xStar‖ := norm_pos_iff.2 hxStar
    rw [dualityMapPInv_def,
      NormedSpace.dualityMapP_smul_of_nonneg hp (Real.rpow_nonneg hpos.le _),
      NormedSpace.dualityMapP_def, NormedSpace.norm_dualityMapInv h_refl xStar,
      NormedSpace.dualityMap_dualityMapInv h_refl xStar, smul_smul,
      ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
    have hexp : (conjExponent p - 2) * (p - 1) + (p - 2) = 0 := by
      have h1 := conjExponent_sub_one_mul_sub_one hp
      linarith
    rw [hexp, Real.rpow_zero, one_smul]

/-- Uniformly convex specialization of Proposition 2.1, Part 2
(`J_X^p(J_{X^*}^{p^*}(x^*)) = x^*`). -/
@[simp]
theorem dualityMapP_dualityMapPInv_of_uniformConvex {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [IsSmoothNorm X] [UniformConvexSpace X]
    {p : ℝ} (hp : 1 < p) (xStar : StrongDual ℝ X) :
    NormedSpace.dualityMapP p (dualityMapPInv p xStar) = xStar := by
  rcases eq_or_ne xStar 0 with rfl | hxStar
  · simp
  · have hpos : 0 < ‖xStar‖ := norm_pos_iff.2 hxStar
    rw [dualityMapPInv_def,
      NormedSpace.dualityMapP_smul_of_nonneg hp (Real.rpow_nonneg hpos.le _),
      NormedSpace.dualityMapP_def, NormedSpace.norm_dualityMapInv_of_uniformConvex xStar,
      NormedSpace.dualityMap_dualityMapInv_of_uniformConvex xStar, smul_smul,
      ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
    have hexp : (conjExponent p - 2) * (p - 1) + (p - 2) = 0 := by
      have h1 := conjExponent_sub_one_mul_sub_one hp
      linarith
    rw [hexp, Real.rpow_zero, one_smul]

/-- Under the canonical embedding into the bidual `X ↪ X^{**}`, `dualityMapPInv p xStar` lies in
the `p^*`-duality set `J_{X^*}^{p^*}(x^*)` (Section 2, Proposition 2.1). -/
theorem inclusionInDoubleDual_dualityMapPInv_mem_dualitySetP {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [IsSmoothNorm X] [StrictConvexSpace ℝ X]
    (h_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {p : ℝ} (hp : 1 < p) (xStar : StrongDual ℝ X) :
    (NormedSpace.inclusionInDoubleDual ℝ X (dualityMapPInv p xStar) :
        StrongDual ℝ (StrongDual ℝ X)) ∈
      NormedSpace.dualitySetP (conjExponent p) xStar := by
  rw [NormedSpace.mem_dualitySetP_iff_of_one_lt (one_lt_conjExponent hp)]
  rcases eq_or_ne xStar 0 with rfl | hxStar
  · have h1 : (0 : ℝ) ^ conjExponent p = 0 := Real.zero_rpow (conjExponent_pos hp).ne'
    have h2 : (0 : ℝ) ^ (conjExponent p - 1) = 0 :=
      Real.zero_rpow (sub_pos.2 (one_lt_conjExponent hp)).ne'
    simp only [dualityMapPInv_zero, map_zero, norm_zero]
    exact ⟨h1.symm, h2.symm⟩
  · have hpos : 0 < ‖xStar‖ := norm_pos_iff.2 hxStar
    have hnorm : ‖dualityMapPInv p xStar‖ = ‖xStar‖ ^ (conjExponent p - 1) := by
      rw [dualityMapPInv_def, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hpos _),
        NormedSpace.norm_dualityMapInv h_refl xStar,
        ← Real.rpow_add_one hpos.ne']
      ring_nf
    refine ⟨?_, ?_⟩
    · change xStar (dualityMapPInv p xStar) = ‖xStar‖ ^ conjExponent p
      rw [dualityMapPInv_def, map_smul, smul_eq_mul,
        NormedSpace.apply_dualityMapInv_self h_refl xStar, ← Real.rpow_natCast,
        Nat.cast_ofNat, ← Real.rpow_add hpos]
      ring_nf
    · change ‖NormedSpace.inclusionInDoubleDualLi ℝ (dualityMapPInv p xStar)‖ = _
      rw [(NormedSpace.inclusionInDoubleDualLi ℝ).norm_map, hnorm]

/-- **Fixed-Point Corollary of Proposition 2.1 (Section 2, lines 301-302)**:
If the gradient term `A^* J_Y^q(A x^k - y)` vanishes in the dual Landweber iteration (Equation (4),
`\label{eq:gd_banach}`), then `x^{k+1} = J_{X^*}^{p^*}(J_X^p(x^k)) = x^k`. -/
theorem dualLandweberStep_eq_self_of_grad_eq_zero {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [IsSmoothNorm X] [StrictConvexSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : ℝ} (hp : 1 < p) (JqY : Y → StrongDual ℝ Y) (A : X →L[ℝ] Y) (y : Y) (μ : ℝ) (x : X)
    (hgrad : (JqY (A x - y)).comp A = 0) :
    dualLandweberStep (NormedSpace.dualityMapP p) (dualityMapPInv p) JqY A y μ x = x := by
  rw [dualLandweberStep_apply, hgrad, smul_zero, sub_zero, dualityMapPInv_dualityMapP hp]

/-! ### Proposition 2.2: Gateaux Derivatives of `\rho_{(p_n)}` and `\bar{\rho}_{(p_n)}` -/

/-- Derivative of `u ↦ |u|^p` at any `s ∈ ℝ` for `p > 1`:
`\frac{d}{du} |u|^p |_{u = s} = p \mathrm{sign}(s) |s|^{p-1}`. -/
theorem hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ |u| ^ p) (p * signedRpow (p - 1) s) s := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have h_ev : (fun u : ℝ ↦ |u| ^ p) =ᶠ[𝓝 s] fun u : ℝ ↦ (-u) ^ p :=
      Filter.eventually_of_mem (Iio_mem_nhds hs) fun u hu ↦ by simp [abs_of_neg hu]
    have hd : HasDerivAt (fun u : ℝ ↦ (-u) ^ p) (p * (-s) ^ (p - 1) * (-1)) s :=
      (Real.hasDerivAt_rpow_const (Or.inl (neg_pos.2 hs).ne')).comp s (hasDerivAt_neg s)
    have hval : p * (-s) ^ (p - 1) * (-1) = p * signedRpow (p - 1) s := by
      rw [signedRpow_def, realSign_of_neg hs, abs_of_neg hs]; ring
    exact (hd.congr_of_eventuallyEq h_ev).congr_deriv hval
  · rw [signedRpow_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hp1 : 0 < p - 1 := sub_pos.2 hp
    have hcont : ContinuousAt (fun t : ℝ ↦ realSign t * |t| ^ (p - 1)) 0 := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε ^ (1 / (p - 1)), Real.rpow_pos_of_pos hε _, fun t ht ↦ ?_⟩
      simp only [dist_zero_right, Real.norm_eq_abs, realSign_zero, zero_mul] at ht ⊢
      rcases eq_or_ne t 0 with rfl | ht0
      · simpa [Real.zero_rpow hp1.ne'] using hε
      · rw [abs_mul, abs_realSign_of_ne_zero ht0, one_mul,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
        calc
          |t| ^ (p - 1) < (ε ^ (1 / (p - 1))) ^ (p - 1) :=
            Real.rpow_lt_rpow (abs_nonneg t) ht hp1
          _ = ε := by
            rw [← Real.rpow_mul hε.le, one_div_mul_cancel hp1.ne', Real.rpow_one]
    have hlim : Tendsto (fun t : ℝ ↦ realSign t * |t| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : realSign 0 * |(0 : ℝ)| ^ (p - 1) = 0 := by simp
      simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' (eventually_nhdsWithin_iff.2 <| Eventually.of_forall fun t ht ↦ ?_)
    simp only [mem_compl_iff, mem_singleton_iff] at ht
    simp only [zero_add, abs_zero, Real.zero_rpow hp_pos.ne', sub_zero, smul_eq_mul]
    have hinv : t⁻¹ = realSign t * |t|⁻¹ := by
      rcases lt_or_gt_of_ne ht with hlt | hgt
      · rw [realSign_of_neg hlt, abs_of_neg hlt]; ring
      · rw [realSign_of_pos hgt, abs_of_pos hgt]; ring
    rw [hinv, mul_assoc, ← Real.rpow_neg_one |t|,
      ← Real.rpow_add (abs_pos.2 ht)]
    ring_nf
  · have h_ev : (fun u : ℝ ↦ |u| ^ p) =ᶠ[𝓝 s] fun u : ℝ ↦ u ^ p :=
      Filter.eventually_of_mem (Ioi_mem_nhds hs) fun u hu ↦ by simp [abs_of_pos hu]
    have hd : HasDerivAt (fun u : ℝ ↦ u ^ p) (p * s ^ (p - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs.ne')
    have hval : p * s ^ (p - 1) = p * signedRpow (p - 1) s := by
      rw [signedRpow_def, realSign_of_pos hs, abs_of_pos hs, one_mul]
    exact (hd.congr_of_eventuallyEq h_ev).congr_deriv hval

/-- Derivative of `u ↦ \frac{1}{p} |u|^p` at any `s ∈ ℝ` for `p > 1`:
`\frac{d}{du} (\frac{1}{p} |u|^p) |_{u = s} = \mathrm{sign}(s) |s|^{p-1}`. -/
theorem hasDerivAt_div_abs_rpow {p : ℝ} (hp : 1 < p) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (1 / p) * |u| ^ p) (signedRpow (p - 1) s) s := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hd := (hasDerivAt_abs_rpow hp s).const_mul (1 / p)
  convert hd using 1
  field_simp [hp_pos.ne']

namespace VarExpSeq

variable {p : VariableExponentSeq}

/-- Summability of the unweighted modular derivative pairing series
`\sum_{n ∈ ℕ} |\mathrm{sign}(x_n) |x_n|^{p_n - 1} h_n| < ∞` for all
`x, h ∈ \ell^{(p_n)}(\mathbb{R})`. -/
theorem summable_abs_signedRpow_mul (x h : VarExpSeq p) :
    Summable (fun n : ℕ ↦ |signedRpow (p n - 1) (x n) * h n|) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
    ((summable_rpow x).add (summable_rpow h))
  rw [abs_mul, abs_signedRpow (p.sub_one_pos n)]
  exact rpow_sub_one_mul_le_add_rpow (p.one_lt n) (abs_nonneg (x n)) (abs_nonneg (h n))

/-- Summability of `\sum_{n ∈ ℕ} \mathrm{sign}(x_n) |x_n|^{p_n - 1} h_n` for all
`x, h ∈ \ell^{(p_n)}(\mathbb{R})`. -/
theorem summable_signedRpow_mul (x h : VarExpSeq p) :
    Summable (fun n : ℕ ↦ signedRpow (p n - 1) (x n) * h n) :=
  (summable_abs_signedRpow_mul x h).of_abs

/-- Summability of `\sum_{n ∈ ℕ} |p_n \mathrm{sign}(x_n) |x_n|^{p_n - 1} h_n|` for all
`x, h ∈ \ell^{(p_n)}(\mathbb{R})`. -/
theorem summable_abs_mul_signedRpow_mul (x h : VarExpSeq p) :
    Summable (fun n : ℕ ↦ |p n * signedRpow (p n - 1) (x n) * h n|) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
    ((summable_abs_signedRpow_mul x h).mul_left p.pMax)
  rw [abs_mul, abs_mul, abs_of_pos (p.pos n), mul_assoc, ← abs_mul]
  exact mul_le_mul_of_nonneg_right (p.le_pMax n) (abs_nonneg _)

/-- Summability of `\sum_{n ∈ ℕ} p_n \mathrm{sign}(x_n) |x_n|^{p_n - 1} h_n` for all
`x, h ∈ \ell^{(p_n)}(\mathbb{R})`. -/
theorem summable_mul_signedRpow_mul (x h : VarExpSeq p) :
    Summable (fun n : ℕ ↦ p n * signedRpow (p n - 1) (x n) * h n) :=
  (summable_abs_mul_signedRpow_mul x h).of_abs

/-- Uniform norm bound for the weighted modular derivative pairing:
`\sum_{n ∈ ℕ} |\mathrm{sign}(x_n) |x_n|^{p_n - 1} h_n| ≤ (\rho_{(p_n)}(x) + 1) ‖h‖`. -/
theorem tsum_abs_signedRpow_mul_le (x h : VarExpSeq p) :
    (∑' n : ℕ, |signedRpow (p n - 1) (x n) * h n|) ≤
      (seqModularRho p x + 1) * ‖h‖ := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · have hh_pos : 0 < ‖h‖ := norm_pos_iff.2 hh
    let u : VarExpSeq p := (‖h‖⁻¹ : ℝ) • h
    have hpoint : ∀ n : ℕ,
        |signedRpow (p n - 1) (x n) * h n| ≤
          (|x n| ^ p n + |u n| ^ p n) * ‖h‖ := by
      intro n
      have hu_n : |h n| = |u n| * ‖h‖ := by
        change |h n| = |‖h‖⁻¹ * h n| * ‖h‖
        rw [abs_mul, abs_of_pos (inv_pos.2 hh_pos)]
        field_simp [hh_pos.ne']
      rw [abs_mul, abs_signedRpow (p.sub_one_pos n), hu_n, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (rpow_sub_one_mul_le_add_rpow (p.one_lt n) (abs_nonneg (x n)) (abs_nonneg (u n)))
        hh_pos.le
    have hsum_rhs : Summable (fun n : ℕ ↦ (|x n| ^ p n + |u n| ^ p n) * ‖h‖) :=
      ((summable_rpow x).add (summable_rpow u)).mul_right ‖h‖
    have hle := Summable.tsum_le_tsum hpoint (summable_abs_signedRpow_mul x h) hsum_rhs
    have hu_mod : seqModularRho p u = 1 := by
      have hfun : (u : ℕ → ℝ) = fun n ↦ h n / ‖h‖ := by
        ext n
        change ‖h‖⁻¹ * h n = h n / ‖h‖
        rw [div_eq_inv_mul]
      rw [hfun, seqModularRho_div_norm_eq_one hh]
    calc
      (∑' n : ℕ, |signedRpow (p n - 1) (x n) * h n|)
          ≤ ∑' n : ℕ, (|x n| ^ p n + |u n| ^ p n) * ‖h‖ := hle
      _ = ((∑' n : ℕ, |x n| ^ p n) + (∑' n : ℕ, |u n| ^ p n)) * ‖h‖ := by
        rw [tsum_mul_right, (summable_rpow x).tsum_add (summable_rpow u)]
      _ = (seqModularRho p x + 1) * ‖h‖ := by
        rw [← seqModularRho_def, ← seqModularRho_def, hu_mod]

/-- **Proposition 2.2 (`\label{eq:jrhobarpn}`, second formula)**:
The continuous linear functional `J_{\bar{\rho}_{(p_n)}}(x) ∈ (\ell^{(p_n)}(\mathbb{R}))^*` defined
by `\langle J_{\bar{\rho}_{(p_n)}}(x), h \rangle =`
`\sum_{n ∈ ℕ} \mathrm{sign}(x_n) |x_n|^{p_n - 1} h_n`. -/
def jRhoBarCLM (x : VarExpSeq p) : StrongDual ℝ (VarExpSeq p) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ ∑' n : ℕ, signedRpow (p n - 1) (x n) * h n
      map_add' := fun h₁ h₂ ↦ by
        simp only [LargeModularSeq.coe_add, mul_add]
        exact (summable_signedRpow_mul x h₁).tsum_add (summable_signedRpow_mul x h₂)
      map_smul' := fun c h ↦ by
        simp only [LargeModularSeq.coe_smul, RingHom.id_apply, smul_eq_mul]
        have hrew : (fun n : ℕ ↦ signedRpow (p n - 1) (x n) * (c * h n)) =
            fun n : ℕ ↦ c * (signedRpow (p n - 1) (x n) * h n) := by
          ext n; ring
        rw [hrew, tsum_mul_left] }
    (seqModularRho p x + 1)
    (fun h ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hnorm : ‖∑' n : ℕ, signedRpow (p n - 1) (x n) * h n‖ ≤
          ∑' n : ℕ, ‖signedRpow (p n - 1) (x n) * h n‖ :=
        norm_tsum_le_tsum_norm (f := fun n : ℕ ↦ signedRpow (p n - 1) (x n) * h n)
          (by simpa only [Real.norm_eq_abs] using summable_abs_signedRpow_mul x h)
      refine le_trans hnorm ?_
      simpa only [Real.norm_eq_abs] using tsum_abs_signedRpow_mul_le x h)

@[simp]
theorem jRhoBarCLM_apply (x h : VarExpSeq p) :
    jRhoBarCLM x h = ∑' n : ℕ, signedRpow (p n - 1) (x n) * h n := by rfl

@[simp]
theorem jRhoBarCLM_zero :
    jRhoBarCLM (0 : VarExpSeq p) = 0 := by
  ext h
  simp [jRhoBarCLM_apply]

@[simp]
theorem jRhoBarCLM_neg (x : VarExpSeq p) :
    jRhoBarCLM (-x) = -jRhoBarCLM x := by
  ext h
  simp [jRhoBarCLM_apply, neg_mul, tsum_neg]

theorem jRhoBarCLM_apply_self (x : VarExpSeq p) :
    jRhoBarCLM x x = seqModularRho p x := by
  rw [jRhoBarCLM_apply, seqModularRho_def]
  congr 1
  ext n
  exact signedRpow_mul_self (p.one_lt n) (x n)

theorem jRhoBarCLM_apply_single (x : VarExpSeq p) (n : ℕ) (c : ℝ) :
    jRhoBarCLM x (single n c) = signedRpow (p n - 1) (x n) * c := by
  rw [jRhoBarCLM_apply, tsum_eq_single n]
  · simp
  · intro m hm
    simp [single_apply_of_ne c hm]

/-- **Proposition 2.2 (`\label{eq:jrhobarpn}`, first formula)**:
The continuous linear functional `J_{\rho_{(p_n)}}(x) ∈ (\ell^{(p_n)}(\mathbb{R}))^*` defined by
`\langle J_{\rho_{(p_n)}}(x), h \rangle =`
`\sum_{n ∈ ℕ} p_n \mathrm{sign}(x_n) |x_n|^{p_n - 1} h_n`. -/
def jRhoCLM (x : VarExpSeq p) : StrongDual ℝ (VarExpSeq p) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ ∑' n : ℕ, p n * signedRpow (p n - 1) (x n) * h n
      map_add' := fun h₁ h₂ ↦ by
        simp only [LargeModularSeq.coe_add, mul_add]
        exact (summable_mul_signedRpow_mul x h₁).tsum_add (summable_mul_signedRpow_mul x h₂)
      map_smul' := fun c h ↦ by
        simp only [LargeModularSeq.coe_smul, RingHom.id_apply, smul_eq_mul]
        have hrew : (fun n : ℕ ↦ p n * signedRpow (p n - 1) (x n) * (c * h n)) =
            fun n : ℕ ↦ c * (p n * signedRpow (p n - 1) (x n) * h n) := by
          ext n; ring
        rw [hrew, tsum_mul_left] }
    (p.pMax * (seqModularRho p x + 1))
    (fun h ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hnorm : ‖∑' n : ℕ, p n * signedRpow (p n - 1) (x n) * h n‖ ≤
          ∑' n : ℕ, ‖p n * signedRpow (p n - 1) (x n) * h n‖ :=
        norm_tsum_le_tsum_norm (f := fun n : ℕ ↦ p n * signedRpow (p n - 1) (x n) * h n)
          (by simpa only [Real.norm_eq_abs] using summable_abs_mul_signedRpow_mul x h)
      simp only [Real.norm_eq_abs] at hnorm ⊢
      rw [mul_assoc]
      refine le_trans hnorm ?_
      have hle : (∑' n : ℕ, |p n * signedRpow (p n - 1) (x n) * h n|) ≤
          p.pMax * ∑' n : ℕ, |signedRpow (p n - 1) (x n) * h n| := by
        rw [← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun n ↦ ?_) (summable_abs_mul_signedRpow_mul x h)
          ((summable_abs_signedRpow_mul x h).mul_left p.pMax)
        rw [abs_mul, abs_mul, abs_of_pos (p.pos n), mul_assoc, ← abs_mul]
        exact mul_le_mul_of_nonneg_right (p.le_pMax n) (abs_nonneg _)
      exact le_trans hle
        (mul_le_mul_of_nonneg_left (tsum_abs_signedRpow_mul_le x h) p.pMax_pos.le))

@[simp]
theorem jRhoCLM_apply (x h : VarExpSeq p) :
    jRhoCLM x h = ∑' n : ℕ, p n * signedRpow (p n - 1) (x n) * h n := by rfl

@[simp]
theorem jRhoCLM_zero :
    jRhoCLM (0 : VarExpSeq p) = 0 := by
  ext h
  simp [jRhoCLM_apply]

theorem jRhoCLM_apply_self (x : VarExpSeq p) :
    jRhoCLM x x = ∑' n : ℕ, p n * |x n| ^ p n := by
  rw [jRhoCLM_apply]
  congr 1
  ext n
  rw [mul_assoc, signedRpow_mul_self (p.one_lt n)]

/-- Dominating sequence `(|x_n| + |h_n|)^{p_n}` is summable for any
`x, h ∈ \ell^{(p_n)}(\mathbb{R})`. -/
private lemma summable_abs_add_abs_rpow (x h : VarExpSeq p) :
    Summable (fun n : ℕ ↦ (|x n| + |h n|) ^ p n) := by
  have hx_abs : MemLargeModularSeq p.orliczFamily (fun n : ℕ ↦ |x n|) := by
    rw [memLargeModularSeq_iff_summable_rpow]
    simpa using summable_rpow x
  have hh_abs : MemLargeModularSeq p.orliczFamily (fun n : ℕ ↦ |h n|) := by
    rw [memLargeModularSeq_iff_summable_rpow]
    simpa using summable_rpow h
  have hadd : Summable (fun n : ℕ ↦ |(|x n| + |h n|)| ^ p n) :=
    (memLargeModularSeq_iff_summable_rpow (fun n : ℕ ↦ |x n| + |h n|)).1
      (hx_abs.add hh_abs)
  exact hadd.congr fun n ↦ by
    rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]

/-- **Proposition 2.2 (`\label{eq:jrhobarpn}`, Gateaux differentiability of `\rho_{(p_n)}`)**:
For any `x, h ∈ \ell^{(p_n)}(\mathbb{R})`, the modular functional `\rho_{(p_n)}` is Gateaux
differentiable at `x` along `h`, with derivative `\langle J_{\rho_{(p_n)}}(x), h \rangle`. -/
theorem hasDerivAt_seqModularRho_line (x h : VarExpSeq p) :
    HasDerivAt (fun t : ℝ ↦ seqModularRho p (x + t • h)) (jRhoCLM x h) 0 := by
  rw [jRhoCLM_apply]
  let u : ℕ → ℝ := fun n ↦ p.pMax * ((|x n| + |h n|) ^ p n + |h n| ^ p n)
  have hu : Summable u :=
    ((summable_abs_add_abs_rpow x h).add (summable_rpow h)).mul_left p.pMax
  have h0_mem : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by simp
  have hstep : ∀ n (t : ℝ),
      HasDerivAt (fun z : ℝ ↦ |x n + z * h n| ^ p n)
        (p n * signedRpow (p n - 1) (x n + t * h n) * h n) t := by
    intro n t
    have hlin : HasDerivAt (fun z : ℝ ↦ x n + z * h n) (h n) t := by
      simpa [one_mul] using ((hasDerivAt_id t).mul_const (h n)).const_add (x n)
    have hcomp := (hasDerivAt_abs_rpow (p.one_lt n) (x n + t * h n)).scomp t hlin
    exact hcomp.congr_deriv (by rw [smul_eq_mul]; ring)
  have hd := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (F := ℝ) (u := u)
    (g := fun n (t : ℝ) ↦ |x n + t * h n| ^ p n)
    (g' := fun n (t : ℝ) ↦ p n * signedRpow (p n - 1) (x n + t * h n) * h n)
    hu isOpen_Ioo isPreconnected_Ioo
    (fun n t _ ↦ hstep n t)
    (fun n t ht ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (p.pos n),
        abs_signedRpow (p.sub_one_pos n), mul_assoc]
      have h_abs_t : |t| ≤ 1 := abs_le.2 ⟨ht.1.le, ht.2.le⟩
      have h_tri : |x n + t * h n| ≤ |x n| + |h n| := by
        calc
          |x n + t * h n| ≤ |x n| + |t * h n| := abs_add_le _ _
          _ = |x n| + |t| * |h n| := by rw [abs_mul]
          _ ≤ |x n| + 1 * |h n| := by gcongr
          _ = |x n| + |h n| := by ring
      have h_rpow : |x n + t * h n| ^ (p n - 1) * |h n| ≤
          (|x n| + |h n|) ^ p n + |h n| ^ p n := by
        calc
          |x n + t * h n| ^ (p n - 1) * |h n|
              ≤ (|x n| + |h n|) ^ (p n - 1) * |h n| := by
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            exact Real.rpow_le_rpow (abs_nonneg _) h_tri (p.sub_one_pos n).le
          _ ≤ (|x n| + |h n|) ^ p n + |h n| ^ p n :=
            rpow_sub_one_mul_le_add_rpow (p.one_lt n)
              (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
      exact mul_le_mul (p.le_pMax n) h_rpow
        (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)) p.pMax_pos.le)
    h0_mem (by simpa using summable_rpow x) h0_mem
  simpa [seqModularRho_def] using hd

/-- **Proposition 2.2 (`\label{eq:jrhobarpn}`, Gateaux differentiability of `\bar{\rho}_{(p_n)}`)**:
For any `x, h ∈ \ell^{(p_n)}(\mathbb{R})`, the weighted modular functional `\bar{\rho}_{(p_n)}` is
Gateaux differentiable at `x` along `h`, with derivative
`\langle J_{\bar{\rho}_{(p_n)}}(x), h \rangle`. -/
theorem hasDerivAt_seqModularRhoBar_line (x h : VarExpSeq p) :
    HasDerivAt (fun t : ℝ ↦ seqModularRhoBar p (x + t • h)) (jRhoBarCLM x h) 0 := by
  rw [jRhoBarCLM_apply]
  let u : ℕ → ℝ := fun n ↦ (|x n| + |h n|) ^ p n + |h n| ^ p n
  have hu : Summable u := (summable_abs_add_abs_rpow x h).add (summable_rpow h)
  have h0_mem : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by simp
  have hstep : ∀ n (t : ℝ),
      HasDerivAt (fun z : ℝ ↦ (1 / p n) * |x n + z * h n| ^ p n)
        (signedRpow (p n - 1) (x n + t * h n) * h n) t := by
    intro n t
    have hlin : HasDerivAt (fun z : ℝ ↦ x n + z * h n) (h n) t := by
      simpa [one_mul] using ((hasDerivAt_id t).mul_const (h n)).const_add (x n)
    have hcomp := (hasDerivAt_div_abs_rpow (p.one_lt n) (x n + t * h n)).scomp t hlin
    exact hcomp.congr_deriv (by rw [smul_eq_mul]; ring)
  have hd := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (F := ℝ) (u := u)
    (g := fun n (t : ℝ) ↦ (1 / p n) * |x n + t * h n| ^ p n)
    (g' := fun n (t : ℝ) ↦ signedRpow (p n - 1) (x n + t * h n) * h n)
    hu isOpen_Ioo isPreconnected_Ioo
    (fun n t _ ↦ hstep n t)
    (fun n t ht ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_signedRpow (p.sub_one_pos n)]
      have h_abs_t : |t| ≤ 1 := abs_le.2 ⟨ht.1.le, ht.2.le⟩
      have h_tri : |x n + t * h n| ≤ |x n| + |h n| := by
        calc
          |x n + t * h n| ≤ |x n| + |t * h n| := abs_add_le _ _
          _ = |x n| + |t| * |h n| := by rw [abs_mul]
          _ ≤ |x n| + 1 * |h n| := by gcongr
          _ = |x n| + |h n| := by ring
      calc
        |x n + t * h n| ^ (p n - 1) * |h n|
            ≤ (|x n| + |h n|) ^ (p n - 1) * |h n| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          exact Real.rpow_le_rpow (abs_nonneg _) h_tri (p.sub_one_pos n).le
        _ ≤ (|x n| + |h n|) ^ p n + |h n| ^ p n :=
          rpow_sub_one_mul_le_add_rpow (p.one_lt n)
            (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
    h0_mem (by simpa using summable_div_rpow x) h0_mem
  simpa [seqModularRhoBar_def] using hd

/-! ### Theorem 2.2 & Equation (5): Duality Map of `\ell^{(p_n)}(\mathbb{R})` -/

/-- The denominator `\sum_{n ∈ ℕ} \frac{p_n |x_n|^{p_n}}{‖x‖_{\ell^{(p_n)}}^{p_n}}` appearing in
Theorem 2.2 (`\label{eq:Jlpvar_succ}`, Equation (9)). -/
def varExpDualityDenom (x : VarExpSeq p) : ℝ :=
  ∑' n : ℕ, (p n * |x n| ^ p n) / ‖x‖ ^ p n

theorem varExpDualityDenom_def (x : VarExpSeq p) :
    varExpDualityDenom x = ∑' n : ℕ, (p n * |x n| ^ p n) / ‖x‖ ^ p n := by rfl

theorem varExpDualityDenom_eq_jRhoCLM_unit {x : VarExpSeq p} (hx : x ≠ 0) :
    varExpDualityDenom x = jRhoCLM ((‖x‖⁻¹ : ℝ) • x) ((‖x‖⁻¹ : ℝ) • x) := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [varExpDualityDenom_def, jRhoCLM_apply_self]
  congr 1
  ext n
  change (p n * |x n| ^ p n) / ‖x‖ ^ p n = p n * |‖x‖⁻¹ * x n| ^ p n
  rw [abs_mul, abs_of_pos (inv_pos.2 hpos),
    Real.mul_rpow (inv_nonneg.2 hpos.le) (abs_nonneg _), Real.inv_rpow hpos.le]
  ring

theorem summable_varExpDualityDenom {x : VarExpSeq p} (hx : x ≠ 0) :
    Summable (fun n : ℕ ↦ (p n * |x n| ^ p n) / ‖x‖ ^ p n) := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  let u : VarExpSeq p := (‖x‖⁻¹ : ℝ) • x
  have hrew : (fun n : ℕ ↦ (p n * |x n| ^ p n) / ‖x‖ ^ p n) =
      fun n : ℕ ↦ p n * signedRpow (p n - 1) (u n) * u n := by
    ext n
    rw [mul_assoc, signedRpow_mul_self (p.one_lt n)]
    change (p n * |x n| ^ p n) / ‖x‖ ^ p n = p n * |‖x‖⁻¹ * x n| ^ p n
    rw [abs_mul, abs_of_pos (inv_pos.2 hpos),
      Real.mul_rpow (inv_nonneg.2 hpos.le) (abs_nonneg _), Real.inv_rpow hpos.le]
    ring
  rw [hrew]
  exact summable_mul_signedRpow_mul u u

theorem pMin_le_varExpDualityDenom {x : VarExpSeq p} (hx : x ≠ 0) :
    p.pMin ≤ varExpDualityDenom x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 : seqModularRho p (fun n ↦ x n / ‖x‖) = 1 := seqModularRho_div_norm_eq_one hx
  have hsum_unit : Summable (fun n : ℕ ↦ |x n / ‖x‖| ^ p n) := by
    have hsmul := (memLargeModularSeq_iff_summable_rpow ((‖x‖⁻¹ : ℝ) • (x : ℕ → ℝ))).1
      (x.memLargeModularSeq.smul ‖x‖⁻¹)
    simpa [div_eq_inv_mul] using hsmul
  calc
    p.pMin = p.pMin * ∑' n : ℕ, |x n / ‖x‖| ^ p n := by
      rw [← seqModularRho_def, h1, mul_one]
    _ = ∑' n : ℕ, p.pMin * |x n / ‖x‖| ^ p n := (tsum_mul_left).symm
    _ ≤ ∑' n : ℕ, (p n * |x n| ^ p n) / ‖x‖ ^ p n := by
      refine Summable.tsum_le_tsum (fun n ↦ ?_) (hsum_unit.mul_left p.pMin)
        (summable_varExpDualityDenom hx)
      rw [abs_div, abs_of_pos hpos, Real.div_rpow (abs_nonneg _) hpos.le, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (p.pMin_le n) (Real.rpow_nonneg (abs_nonneg _) _))
        (Real.rpow_nonneg hpos.le _)

theorem varExpDualityDenom_pos {x : VarExpSeq p} (hx : x ≠ 0) :
    0 < varExpDualityDenom x :=
  lt_of_lt_of_le p.pMin_pos (pMin_le_varExpDualityDenom hx)

/-- **Theorem 2.2 (`\label{eq:Jlpvar_succ}`, Equation (9))**:
The `r`-duality map `J^r_{\ell^{(p_n)}}(x) ∈ (\ell^{(p_n)}(\mathbb{R}))^*` on the variable exponent
sequence space `\ell^{(p_n)}(\mathbb{R})`. -/
def varExpDualityMapCLM (r : ℝ) (x : VarExpSeq p) : StrongDual ℝ (VarExpSeq p) :=
  (‖x‖ ^ (r - 1) / varExpDualityDenom x) • jRhoCLM ((‖x‖⁻¹ : ℝ) • x)

theorem varExpDualityMapCLM_def (r : ℝ) (x : VarExpSeq p) :
    varExpDualityMapCLM r x =
      (‖x‖ ^ (r - 1) / varExpDualityDenom x) • jRhoCLM ((‖x‖⁻¹ : ℝ) • x) := by rfl

@[simp]
theorem varExpDualityMapCLM_zero (r : ℝ) :
    varExpDualityMapCLM r (0 : VarExpSeq p) = 0 := by
  simp [varExpDualityMapCLM_def]

/-- **Theorem 2.2 (`\label{eq:Jlpvar_succ}`, Equation (9) pointwise series formula)**:
For every `r > 1` and `x, h ∈ \ell^{(p_n)}(\mathbb{R})`,
`\langle J^r_{\ell^{(p_n)}}(x), h \rangle` equals
`\frac{1}{\sum_{n ∈ ℕ} \frac{p_n |x_n|^{p_n}}{‖x‖^{p_n}}}` times
`\sum_{n ∈ ℕ} \frac{p_n \mathrm{sign}(x_n) |x_n|^{p_n - 1}}{‖x‖^{p_n - r}} h_n`. -/
theorem varExpDualityMapCLM_apply (r : ℝ) (x h : VarExpSeq p) :
    varExpDualityMapCLM r x h =
      (1 / ∑' n : ℕ, (p n * |x n| ^ p n) / ‖x‖ ^ p n) *
        ∑' n : ℕ, ((p n * signedRpow (p n - 1) (x n)) / ‖x‖ ^ (p n - r)) * h n := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [varExpDualityMapCLM_def, smul_apply, smul_eq_mul,
      jRhoCLM_apply, varExpDualityDenom_def, div_eq_inv_mul, one_div, mul_assoc]
    congr 1
    rw [← tsum_mul_left]
    congr 1
    ext n
    change ‖x‖ ^ (r - 1) * (p n * signedRpow (p n - 1) (‖x‖⁻¹ * x n) * h n) =
      ((p n * signedRpow (p n - 1) (x n)) / ‖x‖ ^ (p n - r)) * h n
    rw [signedRpow_def (p n - 1) (‖x‖⁻¹ * x n),
      realSign_mul_pos (inv_pos.2 hpos), abs_mul, abs_of_pos (inv_pos.2 hpos),
      Real.mul_rpow (inv_nonneg.2 hpos.le) (abs_nonneg _), Real.inv_rpow hpos.le]
    have hpow : ‖x‖ ^ (r - 1) * (‖x‖ ^ (p n - 1))⁻¹ = (‖x‖ ^ (p n - r))⁻¹ := by
      rw [← Real.rpow_neg hpos.le, ← Real.rpow_add hpos, ← Real.rpow_neg hpos.le]
      congr 1
      ring
    calc
      ‖x‖ ^ (r - 1) * (p n * (realSign (x n) * ((‖x‖ ^ (p n - 1))⁻¹ * |x n| ^ (p n - 1))) * h n)
          = p n * signedRpow (p n - 1) (x n) * (‖x‖ ^ (r - 1) * (‖x‖ ^ (p n - 1))⁻¹) * h n := by
        rw [signedRpow_def]; ring
      _ = ((p n * signedRpow (p n - 1) (x n)) / ‖x‖ ^ (p n - r)) * h n := by
        rw [hpow, div_eq_mul_inv]

/-- **Theorem 2.2 (`\label{eq:Jlpvar_succ}`, membership in `J^r_{\ell^{(p_n)}}(x)`)**:
For any `(p_n) ∈ \mathcal{P}`, `r > 1`, and `x ∈ \ell^{(p_n)}(\mathbb{R})`, the linear operator
`varExpDualityMapCLM r x` given by Equation (9) belongs to `NormedSpace.dualitySetP r x`. -/
theorem varExpDualityMapCLM_mem_dualitySetP {r : ℝ} (hr : 1 < r) (x : VarExpSeq p) :
    varExpDualityMapCLM r x ∈ NormedSpace.dualitySetP r x := by
  rw [NormedSpace.mem_dualitySetP_iff_norm_le_of_one_lt hr]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.zero_rpow (lt_trans zero_lt_one hr).ne',
      Real.zero_rpow (sub_pos.2 hr).ne']
  · have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hdenom_pos : 0 < varExpDualityDenom x := varExpDualityDenom_pos hx
    let u : VarExpSeq p := (‖x‖⁻¹ : ℝ) • x
    refine ⟨?_, ?_⟩
    · have hx_eq : x = ‖x‖ • u := by
        dsimp [u]
        rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      calc
        varExpDualityMapCLM r x x
            = (‖x‖ ^ (r - 1) / varExpDualityDenom x) * (‖x‖ * jRhoCLM u u) := by
          conv_lhs => rw [
            show varExpDualityMapCLM r x x =
              varExpDualityMapCLM r x (‖x‖ • u) by
                congr 1]
          rw [map_smul, smul_eq_mul, varExpDualityMapCLM_def,
            smul_apply, smul_eq_mul]
          ring
        _ = (‖x‖ ^ (r - 1) * ‖x‖) * (jRhoCLM u u / varExpDualityDenom x) := by ring
        _ = ‖x‖ ^ r := by
          rw [← varExpDualityDenom_eq_jRhoCLM_unit hx, div_self hdenom_pos.ne', mul_one,
            ← Real.rpow_add_one hpos.ne', sub_add_cancel]
    · refine ContinuousLinearMap.opNorm_le_bound _
        (Real.rpow_nonneg hpos.le _) fun h ↦ ?_
      rw [Real.norm_eq_abs]
      rcases eq_or_ne h 0 with rfl | hh
      · simp
      · have hh_pos : 0 < ‖h‖ := norm_pos_iff.2 hh
        let v : VarExpSeq p := (‖h‖⁻¹ : ℝ) • h
        have hv_eq : h = ‖h‖ • v := by
          dsimp [v]
          rw [smul_smul, mul_inv_cancel₀ hh_pos.ne', one_smul]
        have hu_mod : seqModularRho p u = 1 := by
          have hfun : (u : ℕ → ℝ) = fun n ↦ x n / ‖x‖ := by
            ext n; change ‖x‖⁻¹ * x n = x n / ‖x‖; rw [div_eq_inv_mul]
          rw [hfun, seqModularRho_div_norm_eq_one hx]
        have hv_mod : seqModularRho p v = 1 := by
          have hfun : (v : ℕ → ℝ) = fun n ↦ h n / ‖h‖ := by
            ext n; change ‖h‖⁻¹ * h n = h n / ‖h‖; rw [div_eq_inv_mul]
          rw [hfun, seqModularRho_div_norm_eq_one hh]
        have hj_bound : |jRhoCLM u v| ≤ varExpDualityDenom x := by
          rw [varExpDualityDenom_eq_jRhoCLM_unit hx, jRhoCLM_apply_self, jRhoCLM_apply]
          have hnorm_le : |∑' n : ℕ, p n * signedRpow (p n - 1) (u n) * v n| ≤
              ∑' n : ℕ, |p n * signedRpow (p n - 1) (u n) * v n| := by
            simpa only [Real.norm_eq_abs] using
              norm_tsum_le_tsum_norm (f := fun n : ℕ ↦ p n * signedRpow (p n - 1) (u n) * v n)
                (by simpa only [Real.norm_eq_abs] using summable_abs_mul_signedRpow_mul u v)
          refine le_trans hnorm_le ?_
          have hpoint : ∀ n : ℕ,
              |p n * signedRpow (p n - 1) (u n) * v n| ≤
                p n * |u n| ^ p n + (|v n| ^ p n - |u n| ^ p n) := by
            intro n
            rw [abs_mul, abs_mul, abs_of_pos (p.pos n), abs_signedRpow (p.sub_one_pos n)]
            have hy := mul_rpow_sub_one_mul_le (p.one_lt n) (abs_nonneg (u n)) (abs_nonneg (v n))
            linarith
          have hsum_u_p : Summable (fun n : ℕ ↦ p n * |u n| ^ p n) := by
            have := summable_mul_signedRpow_mul u u
            simpa [mul_assoc, signedRpow_mul_self (p.one_lt _)] using this
          have hsum_diff : Summable (fun n : ℕ ↦ |v n| ^ p n - |u n| ^ p n) :=
            (summable_rpow v).sub (summable_rpow u)
          calc
            (∑' n : ℕ, |p n * signedRpow (p n - 1) (u n) * v n|)
                ≤ ∑' n : ℕ, (p n * |u n| ^ p n + (|v n| ^ p n - |u n| ^ p n)) :=
              Summable.tsum_le_tsum hpoint (summable_abs_mul_signedRpow_mul u v)
                (hsum_u_p.add hsum_diff)
            _ = (∑' n : ℕ, p n * |u n| ^ p n) +
                ((∑' n : ℕ, |v n| ^ p n) - (∑' n : ℕ, |u n| ^ p n)) := by
              rw [hsum_u_p.tsum_add hsum_diff, (summable_rpow v).tsum_sub (summable_rpow u)]
            _ = ∑' n : ℕ, p n * |u n| ^ p n := by
              rw [← seqModularRho_def p v, ← seqModularRho_def p u, hv_mod, hu_mod,
                sub_self, add_zero]
        have h_eval : |varExpDualityMapCLM r x h| =
            (‖x‖ ^ (r - 1) / varExpDualityDenom x) * |jRhoCLM u v| * ‖h‖ := by
          conv_lhs => rw [hv_eq]
          rw [map_smul, smul_eq_mul, varExpDualityMapCLM_def,
            smul_apply, smul_eq_mul, abs_mul, abs_mul,
            abs_of_pos hh_pos,
            abs_of_pos (div_pos (Real.rpow_pos_of_pos hpos _) hdenom_pos)]
          ring
        rw [h_eval]
        have hdiv_le : (‖x‖ ^ (r - 1) / varExpDualityDenom x) * |jRhoCLM u v| ≤ ‖x‖ ^ (r - 1) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hdenom_pos]
          exact mul_le_mul_of_nonneg_left hj_bound (Real.rpow_nonneg hpos.le _)
        exact mul_le_mul_of_nonneg_right hdiv_le hh_pos.le

/-- Any unit supporting functional `g` at a unit vector `u ∈ \ell^{(p_n)}(\mathbb{R})`
(`‖u‖ = 1`, `g(u) = 1`, `‖g‖ ≤ 1`) satisfies
`g(h) ≤ J_{\rho_{(p_n)}}(u)(h) / J_{\rho_{(p_n)}}(u)(u)` for every direction `h`. -/
private lemma unit_supporting_apply_le {u : VarExpSeq p} (hu : ‖u‖ = 1)
    {g : StrongDual ℝ (VarExpSeq p)} (hgu : g u = 1) (hgnorm : ‖g‖ ≤ 1) (h : VarExpSeq p) :
    g h ≤ jRhoCLM u h / jRhoCLM u u := by
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu
    norm_num at hu
  have hD_eq : varExpDualityDenom u = jRhoCLM u u := by
    simpa [hu] using varExpDualityDenom_eq_jRhoCLM_unit hu_ne
  have hD_pos : 0 < jRhoCLM u u := hD_eq ▸ varExpDualityDenom_pos hu_ne
  have hu_mod : seqModularRho p u = 1 := by
    have hfun : (fun n : ℕ ↦ u n / ‖u‖) = (u : ℕ → ℝ) := by
      ext n
      simp [hu]
    simpa [hfun] using seqModularRho_div_norm_eq_one hu_ne
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set c : ℝ := jRhoCLM u h / jRhoCLM u u + ε
  set w : VarExpSeq p := h - c • u
  have hderiv_neg : jRhoCLM u w < 0 := by
    have hw_eval : jRhoCLM u w = jRhoCLM u h - c * jRhoCLM u u := by
      simp [w, map_sub, map_smul, smul_eq_mul]
    rw [hw_eval]
    have hcalc : c * jRhoCLM u u = jRhoCLM u h + ε * jRhoCLM u u := by
      dsimp [c]
      field_simp [hD_pos.ne']
    linarith [mul_pos hε hD_pos]
  have hslope := (hasDerivAt_seqModularRho_line u w).tendsto_slope_zero_right
  have hev_slope : ∀ᶠ s : ℝ in 𝓝[>] 0,
      s⁻¹ * (seqModularRho p (u + s • w) - seqModularRho p u) < 0 := by
    simpa [smul_eq_mul] using hslope.eventually (Iio_mem_nhds hderiv_neg)
  have hev_lin : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < 1 - c * s := by
    have hcont : ContinuousAt (fun s : ℝ ↦ 1 - c * s) 0 :=
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt
    exact nhdsWithin_le_nhds (hcont.eventually (Ioi_mem_nhds (by norm_num)))
  have hev_pos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨s, ⟨hs_pos, hs_lin⟩, hs_slope⟩ :=
    ((hev_pos.and hev_lin).and hev_slope).exists
  have hF_lt : seqModularRho p (u + s • w) < 1 := by
    have hneg : seqModularRho p (u + s • w) - seqModularRho p u < 0 := by
      nlinarith [inv_pos.2 hs_pos]
    linarith
  set t : ℝ := s / (1 - c * s)
  have ht_pos : 0 < t := div_pos hs_pos hs_lin
  have hlam_eq : 1 + c * t = (1 - c * s)⁻¹ := by
    dsimp [t]
    field_simp [hs_lin.ne']
    ring
  have hlam_pos : 0 < 1 + c * t := by
    rw [hlam_eq]
    exact inv_pos.2 hs_lin
  have hratio : t / (1 + c * t) = s := by
    rw [hlam_eq, div_inv_eq_mul]
    dsimp [t]
    exact div_mul_cancel₀ s hs_lin.ne'
  have hcoord :
      (fun n : ℕ ↦ (u + t • h) n / (1 + c * t)) = ((u + s • w : VarExpSeq p) : ℕ → ℝ) := by
    ext n
    simp only [LargeModularSeq.coe_add, LargeModularSeq.coe_smul, LargeModularSeq.coe_sub, w]
    have hmul :
        (u n + t * h n) / (1 + c * t) = u n + (t / (1 + c * t)) * (h n - c * u n) := by
      have hne : 1 + c * t ≠ 0 := hlam_pos.ne'
      rw [div_eq_iff hne]
      calc
        u n + t * h n = u n * (1 + c * t) + t * (h n - c * u n) := by ring
        _ = u n * (1 + c * t) + (t / (1 + c * t) * (1 + c * t)) * (h n - c * u n) := by
          rw [div_mul_cancel₀ t hne]
        _ = (u n + t / (1 + c * t) * (h n - c * u n)) * (1 + c * t) := by ring
    rw [hmul, hratio]
  have hnorm_le : ‖u + t • h‖ ≤ 1 + c * t := by
    rw [norm_le_iff_seqModularRho_le_one hlam_pos, hcoord]
    exact hF_lt.le
  have hg_bound : 1 + t * g h ≤ 1 + c * t := by
    calc
      1 + t * g h = g (u + t • h) := by
        rw [map_add, map_smul, smul_eq_mul, hgu]
      _ ≤ |g (u + t • h)| := le_abs_self _
      _ ≤ ‖g‖ * ‖u + t • h‖ := by
        simpa only [Real.norm_eq_abs] using g.le_opNorm (u + t • h)
      _ ≤ 1 * (1 + c * t) :=
        mul_le_mul hgnorm hnorm_le (norm_nonneg _) zero_le_one
      _ = 1 + c * t := one_mul _
  nlinarith

/-- **Theorem 2.2 (`\label{eq:Jlpvar_succ}`, single-valuedness)**:
For every `(p_n) ∈ \mathcal{P}`, `r > 1`, and `x ∈ \ell^{(p_n)}(\mathbb{R})`, the `r`-duality
set `NormedSpace.dualitySetP r x` is a singleton consisting solely of `varExpDualityMapCLM r x`. -/
theorem dualitySetP_eq_singleton {r : ℝ} (hr : 1 < r) (x : VarExpSeq p) :
    NormedSpace.dualitySetP r x = {varExpDualityMapCLM r x} := by
  ext f
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hf
    rw [NormedSpace.mem_dualitySetP_iff_norm_le_of_one_lt hr] at hf
    rcases hf with ⟨hfx, hfnorm⟩
    rcases eq_or_ne x 0 with rfl | hx
    · rw [varExpDualityMapCLM_zero]
      rw [norm_zero, Real.zero_rpow (sub_pos.2 hr).ne'] at hfnorm
      exact norm_le_zero_iff.1 hfnorm
    · have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hpow_pos : 0 < ‖x‖ ^ (r - 1) := Real.rpow_pos_of_pos hpos (r - 1)
      set u : VarExpSeq p := (‖x‖⁻¹ : ℝ) • x
      have hu_norm : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos), inv_mul_cancel₀ hpos.ne']
      set g : StrongDual ℝ (VarExpSeq p) := ((‖x‖ ^ (r - 1))⁻¹ : ℝ) • f
      have hgu : g u = 1 := by
        dsimp [g, u]
        rw [smul_apply, map_smul, smul_eq_mul, smul_eq_mul, hfx]
        have h1 : ‖x‖⁻¹ * ‖x‖ ^ r = ‖x‖ ^ (r - 1) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hpos]
          congr 1
          ring
        rw [h1, inv_mul_cancel₀ hpow_pos.ne']
      have hgnorm : ‖g‖ ≤ 1 := by
        dsimp [g]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpow_pos)]
        calc
          (‖x‖ ^ (r - 1))⁻¹ * ‖f‖ ≤ (‖x‖ ^ (r - 1))⁻¹ * ‖x‖ ^ (r - 1) :=
            mul_le_mul_of_nonneg_left hfnorm (inv_nonneg.2 hpow_pos.le)
          _ = 1 := inv_mul_cancel₀ hpow_pos.ne'
      ext h
      have hle : g h ≤ jRhoCLM u h / jRhoCLM u u :=
        unit_supporting_apply_le hu_norm hgu hgnorm h
      have hge : jRhoCLM u h / jRhoCLM u u ≤ g h := by
        have hneg := unit_supporting_apply_le hu_norm hgu hgnorm (-h)
        simp only [map_neg, neg_div] at hneg
        linarith
      have hgh : g h = jRhoCLM u h / jRhoCLM u u := le_antisymm hle hge
      have hfh : f h = ‖x‖ ^ (r - 1) * g h := by
        dsimp [g]
        rw [smul_apply, smul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hpow_pos.ne', one_mul]
      rw [hfh, hgh, varExpDualityMapCLM_def, smul_apply, smul_eq_mul,
        varExpDualityDenom_eq_jRhoCLM_unit hx]
      ring
  · rintro rfl
    exact varExpDualityMapCLM_mem_dualitySetP hr x

/-- The Luxemburg norm on `\ell^{(p_n)}(\mathbb{R})` is smooth (Gateaux differentiable away from
zero), since every duality set is a singleton by Theorem 2.2. -/
theorem isSmoothNorm : NormedSpace.IsSmoothNorm (VarExpSeq p) := by
  rw [NormedSpace.isSmoothNorm_iff_forall_dualitySetP_subsingleton (p := (2 : ℝ)) (by norm_num)]
  intro x
  rw [dualitySetP_eq_singleton (by norm_num) x]
  exact Set.subsingleton_singleton

/-- **Theorem 2.2 (`\label{eq:Jlpvar_succ}`, canonical single-valued duality map)**:
The canonical single-valued `r`-duality map `NormedSpace.dualityMapP r` on
`\ell^{(p_n)}(\mathbb{R})` coincides with `varExpDualityMapCLM r`. -/
theorem dualityMapP_eq_varExpDualityMapCLM
    {r : ℝ} (hr : 1 < r) (x : VarExpSeq p) :
    @NormedSpace.dualityMapP (VarExpSeq p) _ _ isSmoothNorm r x = varExpDualityMapCLM r x := by
  let _ : NormedSpace.IsSmoothNorm (VarExpSeq p) := isSmoothNorm
  have hmem := NormedSpace.dualityMapP_mem_dualitySetP hr x
  rw [dualitySetP_eq_singleton hr x] at hmem
  exact hmem

/-- **Equation (5) (`\label{eq:duality_map_banach}`, Constant-Exponent `\ell^p` Specialization)**:
When `(p_n)` is the constant sequence `p_n = q > 1`, the duality map formula of Theorem 2.2
simplifies to
`\langle J_{\ell^q}^r(x), h \rangle =`
`‖x‖_q^{r - q} \sum_{n ∈ ℕ} \mathrm{sign}(x_n) |x_n|^{q - 1} h_n`. -/
theorem varExpDualityMapCLM_const_apply {q r : ℝ} (hq : 1 < q)
    (x h : VarExpSeq (VariableExponentSeq.const q hq)) :
    varExpDualityMapCLM r x h =
      ‖x‖ ^ (r - q) * ∑' n : ℕ, signedRpow (q - 1) (x n) * h n := by
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hmod1 : seqModularRho (VariableExponentSeq.const q hq) (fun n ↦ x n / ‖x‖) = 1 :=
      seqModularRho_div_norm_eq_one hx
    have hdenom : varExpDualityDenom x = q := by
      rw [varExpDualityDenom_def]
      have hrew : (fun n : ℕ ↦ (VariableExponentSeq.const q hq n * |x n| ^
            VariableExponentSeq.const q hq n) / ‖x‖ ^ VariableExponentSeq.const q hq n) =
          fun n : ℕ ↦ q * |x n / ‖x‖| ^ q := by
        ext n
        simp [abs_div, abs_of_pos hpos, Real.div_rpow (abs_nonneg _) hpos.le, mul_div_assoc']
      have hmod1' : (∑' n : ℕ, |x n / ‖x‖| ^ q) = 1 := by
        simpa [seqModularRho_def] using hmod1
      rw [hrew, tsum_mul_left, hmod1', mul_one]
    rw [varExpDualityMapCLM_def, smul_apply, smul_eq_mul,
      hdenom, jRhoCLM_apply]
    have htsum : (∑' n : ℕ, VariableExponentSeq.const q hq n *
        signedRpow (VariableExponentSeq.const q hq n - 1) (((‖x‖⁻¹ : ℝ) • x) n) * h n) =
        (q * ‖x‖ ^ (1 - q)) * ∑' n : ℕ, signedRpow (q - 1) (x n) * h n := by
      rw [← tsum_mul_left]
      congr 1
      ext n
      simp only [VariableExponentSeq.const_apply, LargeModularSeq.coe_smul,
        signedRpow_def, realSign_mul_pos (inv_pos.2 hpos), abs_mul,
        abs_of_pos (inv_pos.2 hpos), Real.mul_rpow (inv_nonneg.2 hpos.le) (abs_nonneg _),
        Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le]
      have hneg : -(q - 1) = 1 - q := by ring
      rw [hneg]
      ring
    rw [htsum]
    have hpow : (‖x‖ ^ (r - 1) / q) * (q * ‖x‖ ^ (1 - q)) = ‖x‖ ^ (r - q) := by
      have h1 : (‖x‖ ^ (r - 1) / q) * (q * ‖x‖ ^ (1 - q)) =
          ‖x‖ ^ (r - 1) * ‖x‖ ^ (1 - q) := by
        field_simp [hq_pos.ne']
      rw [h1, ← Real.rpow_add hpos]
      congr 1
      ring
    rw [← mul_assoc, hpow]

end VarExpSeq

end Papers.arxiv_2303_09182

end
