module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janos Pintz, "A remark on density theorems
   for Riemann's zeta-function", arXiv:2310.04544, https://arxiv.org/abs/2310.04544. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04544.Defs
public import Papers.arxiv_2310_04544.ZeroDensityCore
public import PaperLib.NumberTheory.RiemannHypothesis.Lindelof

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HuxleyZeroDensity

/-!
# Corollaries 1–6, Remarks 1–5, and Theorem 2 (`arXiv:2310.04544v1`)

Deduces all corollaries, remarks, and Theorem 2 from Theorem 1 (`theorem_1`) and the general
two-abscissa bound (`exists_eta_density_bound_of_alphas`):

- `corollary_1_exponent_of_lh`, `corollary_1_of_lh` (`\label{cor:1}`, `\eqref{eq:2.8}`): Under the
  Lindelöf Hypothesis (`LH`), `A(σ) = 0` and `N(σ, T) ≪_ε T^ε` for all `σ > 3/4` (proved under
  standard Lean axioms; binder-free `RH`-pillar headline forms live in `Unconditional.lean`).
- `corollary_2` (`\label{cor:2}`, `\eqref{eq:2.9}`): For `ℓ ≥ 2` and `η < 2^{-ℓ}`,
  `B(η) ≤ 4 / ((ℓ + 2)(1 - 2^ℓ η))`.
- `corollary_3` (`\label{cor:3}`): Explicit logarithmic decay
  `B(η) ≤ 4 log 2 (1 + o(1)) / log(1/η)` as `η → 0⁺`.
- `corollary_4` (`\label{cor:4}`): `B(η) ≤ 1 / (1 - 4η)` for `η < 1/4`.
- `corollary_5` (`\label{cor:5}`): `B(η) ≤ 4 / (5(1 - 8η))` for `η < 1/8`.
- `corollary_6` (`\label{cor:6}`): `B(η) ≤ 3 / (2(1 - 2η))` for `η < 1/2`.
- `remark_1`–`remark_5` (`\label{rem:1}`–`\label{rem:5}`): Comparison thresholds, conditional
  `ℓ = 1` density bounds, Taylor expansion `2 / (1 - η) = 2 + 2η + O(η²)`, and independence
  of Theorem 2 on `(0, 1/5]` from Weyl–Hardy–Littlewood subconvexity.
- `theorem_2_on_third` (`\eqref{eq:3.18}`–`\eqref{eq:3.19}`), `theorem_2` (`\label{th:2}`),
  `theorem_2_sigma`, and `densityExponent_le_five_halves` (`\eqref{eq:3.20}`):
  `B(η) ≤ 2 / (1 - η)` for all `η ≤ 1/2` (`A(σ) ≤ 2 / σ` and `A(σ) ≤ 5/2` for all `σ ≥ 1/2`),
  combining Pintz's `α₁ = α₂ = 0` method on `(0, 1/5]` with Huxley's zero-density estimate
  `A(σ) ≤ 12/5` (`huxley_densityExponent_le`) on `[1/5, 1/3]` and the trivial bound
  `B(η) ≤ 1/η` on `[1/3, 1/2]`.
-/

open scoped Real Topology
open Filter Set

namespace Papers.arxiv_2310_04544

/-! ### Section 1: Corollaries 1–6 (`\label{cor:1}`–`\label{cor:6}`) -/

/-- **Corollary 1** (`\label{cor:1}`, exponent form, 0-axiom `LH`-conditional companion):
Assuming the Lindelöf Hypothesis (`LH`), `A(σ) = 0` for every `σ > 3/4`. -/
public theorem corollary_1_exponent_of_lh (hLH : LindelofHypothesis) {σ : ℝ} (hσ : 3 / 4 < σ) :
    densityExponent σ = 0 := by
  by_cases hσ1 : 1 ≤ σ
  · exact densityExponent_eq_zero_of_one_le hσ1
  · push Not at hσ1
    set η : ℝ := 1 - σ
    have hη_lt : η < (2 : ℝ) ^ (-(2 : ℤ)) := by dsimp only [η]; norm_num; linarith
    have hth1 := theorem_1 (ℓ := 2) (by norm_num) hη_lt
    have hα2 : 1 / 2 ≤ alphaSeq 2 := by rw [alphaSeq_two]; norm_num
    have hα1 : 1 / 2 ≤ alphaSeq 1 := by rw [alphaSeq_one]
    have hu0 : uSeq 2 η = 0 := by
      rw [uSeq_def, lindelofMu_eq_zero_of_lindelofHypothesis hLH hα2, zero_div]
    have hv0 : vSeq 2 η = 0 := by
      rw [vSeq_def, uSeq_def, show (2 : ℕ) - 1 = 1 from rfl,
        lindelofMu_eq_zero_of_lindelofHypothesis hLH hα1, zero_div]
    rw [hu0, hv0, mul_zero, mul_zero, max_self] at hth1
    have hσ_eq : densityExponent σ = densityExponentEta η := by
      rw [densityExponentEta_def]
      congr 1; dsimp only [η]; ring
    rw [hσ_eq]
    exact le_antisymm hth1 (densityExponentEta_nonneg η)

/-- **Corollary 1** (`\label{cor:1}`, `\eqref{eq:2.8}`, 0-axiom `LH`-conditional companion):
Assuming the Lindelöf Hypothesis (`LH`), `N(σ, T) ≪_ε T^ε` for all `σ > 3/4` and `ε > 0`. -/
public theorem corollary_1_of_lh (hLH : LindelofHypothesis) {σ : ℝ} (hσ : 3 / 4 < σ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → (zetaZeroCountBox σ T : ℝ) ≤ C * T ^ ε := by
  by_cases hσ1 : 1 ≤ σ
  · refine ⟨1, zero_lt_one, fun T _hT ↦ ?_⟩
    rw [zetaZeroCountBox_eq_zero_of_one_le hσ1 T, Nat.cast_zero]
    positivity
  · push Not at hσ1
    have hbd := isDensityExponentBound_densityExponent (by linarith : 0 ≤ σ) hσ1.le
    rw [corollary_1_exponent_of_lh hLH hσ] at hbd
    obtain ⟨C, hC, hC_bd⟩ := hbd ε hε
    refine ⟨C, hC, fun T hT ↦ ?_⟩
    simpa [zero_mul, zero_add] using hC_bd T hT

/-- **Corollary 2** (`\label{cor:2}`, `\eqref{eq:2.9}`): For `ℓ ≥ 2` and `η < 2^{-ℓ}`,
`B(η) ≤ 4 / ((ℓ + 2)(1 - 2^ℓ η))`. -/
public theorem corollary_2 {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {η : ℝ} (hη : η < (2 : ℝ) ^ (-(ℓ : ℤ))) :
    densityExponentEta η ≤ 4 / (((ℓ : ℝ) + 2) * (1 - (2 : ℝ) ^ ℓ * η)) := by
  have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  have h1_sub_pos : 0 < 1 - (2 : ℝ) ^ ℓ * η := by
    rw [zpow_neg, zpow_natCast] at hη
    have hmul : (2 : ℝ) ^ ℓ * η < 1 := by
      calc (2 : ℝ) ^ ℓ * η < (2 : ℝ) ^ ℓ * ((2 : ℝ) ^ ℓ)⁻¹ :=
            mul_lt_mul_of_pos_left hη h2l_pos
        _ = 1 := mul_inv_cancel₀ h2l_pos.ne'
    linarith
  have hth1 := theorem_1 (by omega : 1 ≤ ℓ) hη
  have hu_bd : 4 * uSeq ℓ η ≤ 4 / (((ℓ : ℝ) + 2) * (1 - (2 : ℝ) ^ ℓ * η)) := by
    calc 4 * uSeq ℓ η ≤ 4 * (1 / (((ℓ : ℝ) + 2) * (1 - (2 : ℝ) ^ ℓ * η))) :=
          mul_le_mul_of_nonneg_left (uSeq_le hη) (by norm_num)
      _ = 4 / (((ℓ : ℝ) + 2) * (1 - (2 : ℝ) ^ ℓ * η)) := by ring
  have hv_bd : 3 * vSeq ℓ η ≤ 4 / (((ℓ : ℝ) + 2) * (1 - (2 : ℝ) ^ ℓ * η)) := by
    have h34 : 3 / (((ℓ : ℝ) + 1) * (1 - (2 : ℝ) ^ ℓ * η)) ≤
        4 / (((ℓ : ℝ) + 2) * (1 - (2 : ℝ) ^ ℓ * η)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hℓ_real : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      nlinarith
    calc 3 * vSeq ℓ η ≤ 3 * (1 / (((ℓ : ℝ) + 1) * (1 - (2 : ℝ) ^ ℓ * η))) :=
          mul_le_mul_of_nonneg_left (vSeq_le (by omega) hη) (by norm_num)
      _ = 3 / (((ℓ : ℝ) + 1) * (1 - (2 : ℝ) ^ ℓ * η)) := by ring
      _ ≤ 4 / (((ℓ : ℝ) + 2) * (1 - (2 : ℝ) ^ ℓ * η)) := h34
  exact hth1.trans (max_le hu_bd hv_bd)

/-- Parametric form of **Corollary 3** (`\label{cor:3}`): for `ℓ ≥ 2`, `C > 0`, and
`η ≤ 2^{-(ℓ + C)}`, `B(η) ≤ 4 / ((ℓ + 2)(1 - 2^{-C}))`. -/
public theorem corollary_3_of_C {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {C η : ℝ} (hC : 0 < C)
    (hη_hi : η ≤ (2 : ℝ) ^ (-((ℓ : ℝ) + C))) :
    densityExponentEta η ≤ 4 / (((ℓ : ℝ) + 2) * (1 - (2 : ℝ) ^ (-C))) := by
  have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  have hη_lt : η < (2 : ℝ) ^ (-(ℓ : ℤ)) := by
    have hlt : (2 : ℝ) ^ (-((ℓ : ℝ) + C)) < (2 : ℝ) ^ (-(ℓ : ℤ)) := by
      rw [← Real.rpow_intCast]
      push_cast
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    exact lt_of_le_of_lt hη_hi hlt
  have h2l_eta : (2 : ℝ) ^ ℓ * η ≤ (2 : ℝ) ^ (-C) := by
    calc (2 : ℝ) ^ ℓ * η ≤ (2 : ℝ) ^ (ℓ : ℝ) * (2 : ℝ) ^ (-((ℓ : ℝ) + C)) := by
          rw [Real.rpow_natCast]
          exact mul_le_mul_of_nonneg_left hη_hi h2l_pos.le
      _ = (2 : ℝ) ^ ((ℓ : ℝ) + (-((ℓ : ℝ) + C))) :=
          (Real.rpow_add zero_lt_two _ _).symm
      _ = (2 : ℝ) ^ (-C) := by congr 1; ring
  have h1_sub_pos : 0 < 1 - (2 : ℝ) ^ (-C) := by
    have : (2 : ℝ) ^ (-C) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rw [Real.rpow_zero] at this
    linarith
  refine (corollary_2 hℓ hη_lt).trans ?_
  gcongr

/-- **Corollary 3** (`\label{cor:3}`): For every `ε > 0`, there exists `η₀ > 0` such that
for all `0 < η < η₀`, `B(η) ≤ 4 log 2 · (1 + ε) / log(1/η)`. -/
public theorem corollary_3 {ε : ℝ} (hε : 0 < ε) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      densityExponentEta η ≤ 4 * Real.log 2 * (1 + ε) / Real.log (1 / η) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set δ : ℝ := min (ε / 4) (1 / 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_eps : δ ≤ ε / 4 := min_le_left _ _
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  set C_nat : ℕ := max 2 (Nat.ceil (Real.log ((1 + δ) / δ) / Real.log 2))
  have hC_ge2 : 2 ≤ C_nat := le_max_left _ _
  have hC_pos : (0 : ℝ) < (C_nat : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2C_le : (2 : ℝ) ^ (-((C_nat : ℝ))) ≤ δ / (1 + δ) := by
    have hceil : Real.log ((1 + δ) / δ) / Real.log 2 ≤ (C_nat : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
    have hmul : Real.log ((1 + δ) / δ) ≤ (C_nat : ℝ) * Real.log 2 := by
      rwa [div_le_iff₀ hlog2_pos] at hceil
    have hexp : (1 + δ) / δ ≤ (2 : ℝ) ^ (C_nat : ℝ) := by
      calc (1 + δ) / δ = Real.exp (Real.log ((1 + δ) / δ)) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp ((C_nat : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hmul
        _ = (2 : ℝ) ^ (C_nat : ℝ) := by rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]
    calc (2 : ℝ) ^ (-((C_nat : ℝ))) = ((2 : ℝ) ^ (C_nat : ℝ))⁻¹ :=
          Real.rpow_neg zero_le_two _
      _ ≤ ((1 + δ) / δ)⁻¹ := inv_anti₀ (by positivity) hexp
      _ = δ / (1 + δ) := inv_div _ _
  have h1_sub_C : 1 / (1 + δ) ≤ 1 - (2 : ℝ) ^ (-((C_nat : ℝ))) := by
    have : 1 - δ / (1 + δ) = 1 / (1 + δ) := by field_simp [show 1 + δ ≠ 0 by linarith]; ring
    linarith
  set L₀ : ℝ := max ((C_nat : ℝ) + 4) (2 * ((C_nat : ℝ) + 2) / δ)
  have hL0_pos : 0 < L₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  set η₀ : ℝ := Real.exp (-L₀ * Real.log 2)
  refine ⟨η₀, Real.exp_pos _, fun η hη0 hη_lt ↦ ?_⟩
  have hinv_gt : Real.exp (L₀ * Real.log 2) < 1 / η := by
    rw [lt_one_div (Real.exp_pos _) hη0]
    calc η < η₀ := hη_lt
      _ = 1 / Real.exp (L₀ * Real.log 2) := by
          dsimp only [η₀]; rw [neg_mul, Real.exp_neg, one_div]
  have hlog_inv : L₀ * Real.log 2 < Real.log (1 / η) := by
    calc L₀ * Real.log 2 = Real.log (Real.exp (L₀ * Real.log 2)) := (Real.log_exp _).symm
      _ < Real.log (1 / η) := Real.log_lt_log (Real.exp_pos _) hinv_gt
  have hlog_inv_pos : 0 < Real.log (1 / η) := lt_trans (mul_pos hL0_pos hlog2_pos) hlog_inv
  set x : ℝ := Real.log (1 / η) / Real.log 2
  have hx_gt_L0 : L₀ < x := (lt_div_iff₀ hlog2_pos).mpr hlog_inv
  have hx_gt_C4 : (C_nat : ℝ) + 4 < x := lt_of_le_of_lt (le_max_left _ _) hx_gt_L0
  have hx_ge_δ : 2 * ((C_nat : ℝ) + 2) / δ ≤ x :=
    (le_max_right _ _).trans hx_gt_L0.le
  have hx_pos : 0 < x := by linarith
  have hfl_ge : C_nat + 4 ≤ Nat.floor x := by
    refine Nat.le_floor ?_
    push_cast; linarith
  set ℓ : ℕ := Nat.floor x - C_nat
  have hℓ_ge2 : 2 ≤ ℓ := by omega
  have hℓC_eq : (ℓ : ℝ) + (C_nat : ℝ) = (Nat.floor x : ℝ) := by
    dsimp only [ℓ]
    rw [Nat.cast_sub (by omega : C_nat ≤ Nat.floor x)]
    ring
  have hη_le_pow : η ≤ (2 : ℝ) ^ (-((ℓ : ℝ) + (C_nat : ℝ))) := by
    have hle_x : (ℓ : ℝ) + (C_nat : ℝ) ≤ x := by
      rw [hℓC_eq]; exact Nat.floor_le hx_pos.le
    have hmul : ((ℓ : ℝ) + (C_nat : ℝ)) * Real.log 2 ≤ Real.log (1 / η) :=
      (le_div_iff₀ hlog2_pos).mp hle_x
    have hexp : (2 : ℝ) ^ ((ℓ : ℝ) + (C_nat : ℝ)) ≤ 1 / η := by
      calc (2 : ℝ) ^ ((ℓ : ℝ) + (C_nat : ℝ))
          = Real.exp (((ℓ : ℝ) + (C_nat : ℝ)) * Real.log 2) := by
            rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]
        _ ≤ Real.exp (Real.log (1 / η)) := Real.exp_le_exp.mpr hmul
        _ = 1 / η := Real.exp_log (by positivity)
    calc η = (1 / η)⁻¹ := by field_simp [hη0.ne']
      _ ≤ ((2 : ℝ) ^ ((ℓ : ℝ) + (C_nat : ℝ)))⁻¹ := inv_anti₀ (by positivity) hexp
      _ = (2 : ℝ) ^ (-((ℓ : ℝ) + (C_nat : ℝ))) := (Real.rpow_neg zero_le_two _).symm
  have hℓ2_ge : x / (1 + δ) ≤ (ℓ : ℝ) + 2 := by
    have hfl_gt : x - 1 < (Nat.floor x : ℝ) := Nat.sub_one_lt_floor x
    have hstep1 : x - ((C_nat : ℝ) - 1) ≤ (ℓ : ℝ) + 2 := by linarith
    have hstep2 : x / (1 + δ) ≤ x - ((C_nat : ℝ) - 1) := by
      rw [div_le_iff₀ (by linarith)]
      have hδx : 2 * ((C_nat : ℝ) + 2) ≤ x * δ := (div_le_iff₀ hδ_pos).mp hx_ge_δ
      nlinarith
    exact hstep2.trans hstep1
  have hC3 := corollary_3_of_C hℓ_ge2 hC_pos hη_le_pow
  have hden_le : 4 / (((ℓ : ℝ) + 2) * (1 - (2 : ℝ) ^ (-((C_nat : ℝ))))) ≤
      4 * (1 + δ) ^ 2 / x := by
    have hprod_ge : (x / (1 + δ)) * (1 / (1 + δ)) ≤
        ((ℓ : ℝ) + 2) * (1 - (2 : ℝ) ^ (-((C_nat : ℝ)))) :=
      mul_le_mul hℓ2_ge h1_sub_C (by positivity) (by positivity)
    calc 4 / (((ℓ : ℝ) + 2) * (1 - (2 : ℝ) ^ (-((C_nat : ℝ)))))
        ≤ 4 / ((x / (1 + δ)) * (1 / (1 + δ))) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hprod_ge
      _ = 4 * (1 + δ) ^ 2 / x := by
          field_simp [hx_pos.ne', show 1 + δ ≠ 0 by linarith]
  have hsq_le : (1 + δ) ^ 2 ≤ 1 + ε := by nlinarith
  calc densityExponentEta η
      ≤ 4 / (((ℓ : ℝ) + 2) * (1 - (2 : ℝ) ^ (-((C_nat : ℝ))))) := hC3
    _ ≤ 4 * (1 + δ) ^ 2 / x := hden_le
    _ = 4 * Real.log 2 * (1 + δ) ^ 2 / Real.log (1 / η) := by
        dsimp only [x]; field_simp [hlog2_pos.ne']
    _ ≤ 4 * Real.log 2 * (1 + ε) / Real.log (1 / η) := by gcongr

/-- **Corollary 3** (`\label{cor:3}`, limit form): `B(η) → 0` as `η → 0⁺`. -/
public theorem corollary_3_tendsto_zero :
    Tendsto densityExponentEta (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨η₁, hη₁, hbd⟩ := corollary_3 (ε := 1) zero_lt_one
  set M : ℝ := 8 * Real.log 2 / ε
  set η₂ : ℝ := min η₁ (Real.exp (-M))
  have hη₂_pos : 0 < η₂ := lt_min hη₁ (Real.exp_pos _)
  refine ⟨η₂, hη₂_pos, fun {η} hη_pos hdist ↦ ?_⟩
  rw [mem_Ioi] at hη_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos] at hdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (densityExponentEta_nonneg η)]
  have hη_lt1 : η < η₁ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hη_lt2 : η < Real.exp (-M) := lt_of_lt_of_le hdist (min_le_right _ _)
  have hinv_gt : Real.exp M < 1 / η := by
    rw [lt_one_div (Real.exp_pos _) hη_pos]
    simpa [Real.exp_neg] using hη_lt2
  have hlog_gt : M < Real.log (1 / η) := by
    calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
      _ < Real.log (1 / η) := Real.log_lt_log (Real.exp_pos M) hinv_gt
  have hM_pos : 0 < M := div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) hε
  calc densityExponentEta η
      ≤ 4 * Real.log 2 * (1 + 1) / Real.log (1 / η) := hbd η hη_pos hη_lt1
    _ = 8 * Real.log 2 / Real.log (1 / η) := by ring
    _ < 8 * Real.log 2 / M :=
        div_lt_div_of_pos_left (mul_pos (by norm_num) (Real.log_pos (by norm_num))) hM_pos hlog_gt
    _ = ε := by dsimp only [M]; field_simp [hε.ne']

/-- **Corollary 4** (`\label{cor:4}`): `B(η) ≤ 1 / (1 - 4η)` for `η < 1/4`. -/
public theorem corollary_4 {η : ℝ} (hη : η < 1 / 4) :
    densityExponentEta η ≤ 1 / (1 - 4 * η) := by
  have hη2 : η < (2 : ℝ) ^ (-(2 : ℤ)) := by norm_num; linarith
  have hC2 := corollary_2 (ℓ := 2) le_rfl hη2
  refine hC2.trans_eq ?_
  have hpos : 1 - 4 * η ≠ 0 := by linarith
  push_cast
  norm_num
  field_simp [hpos]

/-- **Corollary 5** (`\label{cor:5}`): `B(η) ≤ 4 / (5(1 - 8η))` for `η < 1/8`. -/
public theorem corollary_5 {η : ℝ} (hη : η < 1 / 8) :
    densityExponentEta η ≤ 4 / (5 * (1 - 8 * η)) := by
  have hη3 : η < (2 : ℝ) ^ (-(3 : ℤ)) := by norm_num; linarith
  have hC2 := corollary_2 (ℓ := 3) (by norm_num) hη3
  refine hC2.trans_eq ?_
  push_cast
  norm_num

/-- **Corollary 6** (`\label{cor:6}`): Case `ℓ = 1` of Theorem 1 yields
`B(η) ≤ 3 / (2(1 - 2η))` for `η < 1/2`. -/
public theorem corollary_6 {η : ℝ} (hη : η < 1 / 2) :
    densityExponentEta η ≤ 3 / (2 * (1 - 2 * η)) := by
  have hη1 : η < (2 : ℝ) ^ (-(1 : ℤ)) := by norm_num; linarith
  have hth1 := theorem_1 (ℓ := 1) le_rfl hη1
  have hu_bd : 4 * uSeq 1 η ≤ 3 / (2 * (1 - 2 * η)) := by
    have hu := uSeq_le hη1
    push_cast at hu
    have h34 : 4 / (3 * (1 - 2 * η)) ≤ 3 / (2 * (1 - 2 * η)) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    calc 4 * uSeq 1 η ≤ 4 * (1 / ((1 + 2) * (1 - 2 ^ 1 * η))) :=
          mul_le_mul_of_nonneg_left hu (by norm_num)
      _ = 4 / (3 * (1 - 2 * η)) := by ring
      _ ≤ 3 / (2 * (1 - 2 * η)) := h34
  have hv_bd : 3 * vSeq 1 η ≤ 3 / (2 * (1 - 2 * η)) := by
    have hv := vSeq_le le_rfl hη1
    push_cast at hv
    calc 3 * vSeq 1 η ≤ 3 * (1 / ((1 + 1) * (1 - 2 ^ 1 * η))) :=
          mul_le_mul_of_nonneg_left hv (by norm_num)
      _ = 3 / (2 * (1 - 2 * η)) := by ring
  exact hth1.trans (max_le hu_bd hv_bd)

/-! ### Section 3: Remarks 1–3 (`\label{rem:1}`–`\label{rem:3}`) -/

/-- **Remark 1** (`\label{rem:1}`): For `2/7 ≤ η < 1/2` (i.e. `1/2 < σ ≤ 5/7`), Corollary 6 is
weaker than or equal to the trivial bound `1 / η`. -/
public theorem remark_1 {η : ℝ} (hlo : 2 / 7 ≤ η) (hhi : η < 1 / 2) :
    1 / η ≤ 3 / (2 * (1 - 2 * η)) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- **Remark 2** (`\label{rem:2}`): On `[1/4, 2/7)`, Corollary 6 yields a non-trivial bound
`3 / (2(1 - 2η)) < 1 / η`, while remaining weaker (larger) than Carlson's bound `4(1 - η)`
(`4(1 - η) ≤ 3 / (2(1 - 2η))`, with equality at `η = 1/4`) and Ingham's bound `3 / (1 + η)`. -/
public theorem remark_2 {η : ℝ} (hlo : 1 / 4 ≤ η) (hhi : η < 2 / 7) :
    3 / (2 * (1 - 2 * η)) < 1 / η ∧
    4 * (1 - η) ≤ 3 / (2 * (1 - 2 * η)) ∧
    3 / (1 + η) < 3 / (2 * (1 - 2 * η)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith
  · rw [le_div_iff₀ (by linarith)]
    nlinarith
  · exact div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)

/-- **Remark 3** (`\label{rem:3}`): At `ℓ = 1`, any bound `μ(1/2) ≤ 3/16` already yields the
inequality of Corollary 6, and any bound `μ(1/2) ≤ 1/4 - c₂` with `c₂ > 0` breaks the Density
Hypothesis (`B(η) < 2`) on `(0, c₃)` for `c₃ = min (1/8) (2 * c₂) > 0`. -/
public theorem remark_3 :
    (lindelofMu (1 / 2) ≤ 3 / 16 →
      ∀ {η : ℝ}, η < 1 / 2 →
        max (4 * uSeq 1 η) (3 * vSeq 1 η) ≤ 3 / (2 * (1 - 2 * η))) ∧
    (∀ {c₂ : ℝ}, 0 < c₂ → lindelofMu (1 / 2) ≤ 1 / 4 - c₂ →
      ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ {η : ℝ}, 0 < η → η < c₃ →
        densityExponentEta η < 2) := by
  refine ⟨?_, ?_⟩
  · intro hμ η hη_half
    have hη1 : η < (2 : ℝ) ^ (-(1 : ℤ)) := by norm_num; linarith
    have hu_eq : 4 * uSeq 1 η = 8 * lindelofMu (1 / 2) / (1 - 2 * η) := by
      rw [uSeq_def, alphaSeq_one]
      norm_num
      field_simp [show 1 - 2 * η ≠ 0 by linarith]
      ring
    have hv_le : 3 * vSeq 1 η ≤ 3 / (2 * (1 - 2 * η)) := by
      have hv := vSeq_le le_rfl hη1
      push_cast at hv
      calc 3 * vSeq 1 η ≤ 3 * (1 / ((1 + 1) * (1 - 2 ^ 1 * η))) :=
            mul_le_mul_of_nonneg_left hv (by norm_num)
        _ = 3 / (2 * (1 - 2 * η)) := by ring
    refine max_le ?_ hv_le
    rw [hu_eq, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · intro c₂ hc₂ hμ
    refine ⟨min (1 / 8) (2 * c₂), by positivity, fun {η} _hη0 hη_lt ↦ ?_⟩
    have hη_eighth : η < 1 / 8 := lt_of_lt_of_le hη_lt (min_le_left _ _)
    have hη_c2 : η < 2 * c₂ := lt_of_lt_of_le hη_lt (min_le_right _ _)
    have hη1 : η < (2 : ℝ) ^ (-(1 : ℤ)) := by norm_num; linarith
    have hth1 := theorem_1 (ℓ := 1) le_rfl hη1
    have hu_lt : 4 * uSeq 1 η < 2 := by
      have hu_eq : 4 * uSeq 1 η = 8 * lindelofMu (1 / 2) / (1 - 2 * η) := by
        rw [uSeq_def, alphaSeq_one]
        norm_num
        field_simp [show 1 - 2 * η ≠ 0 by linarith]
        ring
      rw [hu_eq, div_lt_iff₀ (by linarith)]
      linarith
    have hv_lt : 3 * vSeq 1 η < 2 := by
      have hv := vSeq_le le_rfl hη1
      push_cast at hv
      calc 3 * vSeq 1 η ≤ 3 * (1 / ((1 + 1) * (1 - 2 ^ 1 * η))) :=
            mul_le_mul_of_nonneg_left hv (by norm_num)
        _ = 3 / (2 * (1 - 2 * η)) := by ring
        _ < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
    exact lt_of_le_of_lt hth1 (max_lt hu_lt hv_lt)

/-! ### Section 4: Theorem 2 (`\label{th:2}`, `\eqref{eq:3.18}`–`\eqref{eq:3.20}`)
and Remarks 4–5 -/

/-- Pintz's `\eqref{eq:3.18}`–`\eqref{eq:3.19}`: taking `α₁ = α₂ = 0` (`μ(0) = 1/2`) in
`exists_eta_density_bound_of_alphas` gives `B(η) ≤ max (2 / (1 - η)) (3 / (2(1 - 2η)))`
for `0 < η < 1/3`, which equals `2 / (1 - η)` on `(0, 1/5]` and `3 / (2(1 - 2η))` on
`[1/5, 1/3)`. -/
public theorem theorem_2_on_third {η : ℝ} (hη0 : 0 < η) (hη3 : η < 1 / 3) :
    densityExponentEta η ≤ max (2 / (1 - η)) (3 / (2 * (1 - 2 * η))) := by
  have hbound := exists_eta_density_bound_of_alphas hη0 (by linarith)
    le_rfl (by linarith) le_rfl (by linarith)
  have hμ0 : lindelofMu 0 ≤ 1 / 2 := lindelofMu_zero_le_half
  have h1 : 4 * (lindelofMu 0 / ((1 - 0) - η)) ≤ 2 / (1 - η) := by
    calc 4 * (lindelofMu 0 / ((1 - 0) - η))
        ≤ 4 * ((1 / 2) / ((1 - 0) - η)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hμ0 (by linarith)) (by norm_num)
      _ = 2 / (1 - η) := by field_simp [show 1 - η ≠ 0 by linarith]; ring
  have h2 : 3 * (lindelofMu 0 / ((1 - 0) - 2 * η)) ≤ 3 / (2 * (1 - 2 * η)) := by
    calc 3 * (lindelofMu 0 / ((1 - 0) - 2 * η))
        ≤ 3 * ((1 / 2) / ((1 - 0) - 2 * η)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hμ0 (by linarith)) (by norm_num)
      _ = 3 / (2 * (1 - 2 * η)) := by field_simp [show 1 - 2 * η ≠ 0 by linarith]; ring
  exact hbound.trans (max_le_max h1 h2)

/-- Huxley's zero-density exponent bound (`\eqref{eq:1.15}`): `A(σ) ≤ 12 / 5` for all
`1 / 2 ≤ σ ≤ 1`, deduced from `RiemannZeta.exists_huxley_zero_density`. -/
public theorem huxley_densityExponent_le {σ : ℝ} (hσ_lo : 1 / 2 ≤ σ) (hσ_hi : σ ≤ 1) :
    densityExponent σ ≤ 12 / 5 := by
  obtain ⟨C, B, hC, hB, hhux⟩ := RiemannZeta.exists_huxley_zero_density
  refine densityExponent_le_of_isDensityExponentBound (by norm_num) fun ε hε ↦ ?_
  set nB : ℕ := Nat.ceil B
  obtain ⟨C_log, hC_log, hlog_bd⟩ := exists_log_add_two_pow_le_rpow nB hε
  set M₀ : ℝ := (zetaZeroCountBox σ 3 : ℝ)
  refine ⟨max (M₀ + 1) (C * C_log), by positivity, fun T hT2 ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  by_cases hT3 : T < 3
  · have hcount : (zetaZeroCountBox σ T : ℝ) ≤ M₀ := by
      dsimp only [M₀]
      exact Nat.cast_le.mpr (zetaZeroCountBox_mono_right hT3.le)
    have h1σ_nn : 0 ≤ 1 - σ := by linarith
    have hT_pow1 : (1 : ℝ) ≤ T ^ ((12 / 5 : ℝ) * (1 - σ) + ε) :=
      Real.one_le_rpow (by linarith) (by positivity)
    calc (zetaZeroCountBox σ T : ℝ) ≤ M₀ := hcount
      _ ≤ max (M₀ + 1) (C * C_log) * 1 := by
          rw [mul_one]; exact (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
      _ ≤ max (M₀ + 1) (C * C_log) * T ^ ((12 / 5 : ℝ) * (1 - σ) + ε) := by gcongr
  · push Not at hT3
    have hlogT_ge1 : 1 ≤ Real.log T := by
      have he_le : Real.exp 1 ≤ T := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) he_le
    have hlog_pow : (Real.log T) ^ B ≤ C_log * T ^ ε := by
      calc (Real.log T) ^ B ≤ (Real.log T) ^ (nB : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hlogT_ge1 (Nat.le_ceil B)
        _ = (Real.log T) ^ nB := Real.rpow_natCast _ _
        _ ≤ (Real.log (T + 2)) ^ nB :=
            pow_le_pow_left₀ (by linarith) (Real.log_le_log hT_pos (by linarith)) nB
        _ ≤ C_log * T ^ ε := hlog_bd T (by linarith)
    have hhux_app := hhux T hT3 σ hσ_lo hσ_hi
    rw [zetaZeroCountBox_eq]
    calc (RiemannZeta.zetaZeroCount σ T : ℝ)
        ≤ C * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ B := hhux_app
      _ ≤ C * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (C_log * T ^ ε) := by gcongr
      _ = (C * C_log) * (T ^ ((12 / 5 : ℝ) * (1 - σ)) * T ^ ε) := by ring
      _ = (C * C_log) * T ^ ((12 / 5 : ℝ) * (1 - σ) + ε) := by rw [← Real.rpow_add hT_pos]
      _ ≤ max (M₀ + 1) (C * C_log) * T ^ ((12 / 5 : ℝ) * (1 - σ) + ε) := by
          gcongr; exact le_max_right _ _

/-- **Theorem 2** (`\label{th:2}`, line 341): `B(η) ≤ 2 / (1 - η)` for all `η ≤ 1/2`
(i.e. all `σ = 1 - η ≥ 1/2`). Combines `theorem_2_on_third` on `(0, 1/5]`, Huxley's zero-density
estimate `B(η) ≤ 12/5` (`huxley_densityExponent_le`) on `[1/5, 1/3]`, and the trivial bound
`B(η) ≤ 1 / η` on `[1/3, 1/2]`. -/
public theorem theorem_2 {η : ℝ} (hη : η ≤ 1 / 2) :
    densityExponentEta η ≤ 2 / (1 - η) := by
  by_cases hη0 : η ≤ 0
  · rw [densityExponentEta_eq_zero_of_nonpos hη0]
    have h1η : 0 < 1 - η := by linarith
    positivity
  · push Not at hη0
    by_cases hη5 : η ≤ 1 / 5
    · refine (theorem_2_on_third hη0 (by linarith)).trans (max_le le_rfl ?_)
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    · push Not at hη5
      by_cases hη3 : 1 / 3 ≤ η
      · refine (densityExponentEta_le_inv hη0 (by linarith)).trans ?_
        rw [div_le_div_iff₀ hη0 (by linarith)]
        linarith
      · push Not at hη3
        have hhux_le : densityExponentEta η ≤ 12 / 5 := by
          rw [densityExponentEta_def]
          exact huxley_densityExponent_le (by linarith) (by linarith)
        refine hhux_le.trans ?_
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        linarith

/-- `σ`-parameterized formulation of **Theorem 2** (`\label{th:2}`, `\eqref{eq:3.20}`):
`A(σ) ≤ 2 / σ` for all `σ ≥ 1/2`. -/
public theorem theorem_2_sigma {σ : ℝ} (hσ_lo : 1 / 2 ≤ σ) :
    densityExponent σ ≤ 2 / σ := by
  have hη : 1 - σ ≤ 1 / 2 := by linarith
  have hth2 := theorem_2 hη
  rw [densityExponentEta_def, show 1 - (1 - σ) = σ by ring] at hth2
  exact hth2

/-- Pintz's uniform `\eqref{eq:3.20}` consequence: `A(σ) ≤ 5 / 2` for all `σ ≥ 1 / 2`
(from `A(σ) ≤ 2 / σ ≤ 5 / 2` on `[4 / 5, ∞)` and Huxley's `A(σ) ≤ 12 / 5 < 5 / 2` on
`[1 / 2, 4 / 5]`). -/
public theorem densityExponent_le_five_halves {σ : ℝ} (hσ_lo : 1 / 2 ≤ σ) :
    densityExponent σ ≤ 5 / 2 := by
  by_cases hσ45 : 4 / 5 ≤ σ
  · refine (theorem_2_sigma hσ_lo).trans ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · exact (huxley_densityExponent_le hσ_lo (by linarith)).trans (by norm_num)

/-- **Remark 4** (`\label{rem:4}`, `\eqref{eq:2.10}`): For `η ≤ 1/2`,
`2 / (1 - η) - (2 + 2η) = 2 η² / (1 - η)` and `0 ≤ 2 / (1 - η) - (2 + 2η) ≤ 4 η²`. -/
public theorem remark_4 {η : ℝ} (hη_half : η ≤ 1 / 2) :
    2 / (1 - η) - (2 + 2 * η) = 2 * η ^ 2 / (1 - η) ∧
    0 ≤ 2 / (1 - η) - (2 + 2 * η) ∧
    2 / (1 - η) - (2 + 2 * η) ≤ 4 * η ^ 2 := by
  have h1η : 0 < 1 - η := by linarith
  have hid : 2 / (1 - η) - (2 + 2 * η) = 2 * η ^ 2 / (1 - η) := by
    field_simp [h1η.ne']; ring
  refine ⟨hid, ?_, ?_⟩
  · rw [hid]; positivity
  · rw [hid, div_le_iff₀ h1η]
    nlinarith [sq_nonneg η]

/-- **Remark 5** (`\label{rem:5}`): Theorem 2 on `0 < η ≤ 1/5` (`B(η) ≤ 2 / (1 - η)`) uses
only the functional-equation bound `μ(0) ≤ 1/2` (`lindelofMu_zero_le_half`) without any `ℓ ≥ 1`
Weyl–Hardy–Littlewood subconvexity input. -/
public theorem remark_5 {η : ℝ} (hη0 : 0 < η) (hη5 : η ≤ 1 / 5) :
    densityExponentEta η ≤ 2 / (1 - η) :=
  (theorem_2_on_third hη0 (by linarith)).trans
    (max_le le_rfl (by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith))

end Papers.arxiv_2310_04544
