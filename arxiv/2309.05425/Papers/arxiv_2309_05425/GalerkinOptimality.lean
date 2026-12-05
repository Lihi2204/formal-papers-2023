module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. V. Semenova, S. G. Solodky, "On optimal
   recovering high order partial derivatives of bivariate functions", arXiv:2309.05425,
   https://arxiv.org/abs/2309.05425v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_05425/README.md.
-/

public import Papers.arxiv_2309_05425.GalerkinLowerBounds
public import Papers.arxiv_2309_05425.UniformErrorBounds
public import Papers.arxiv_2309_05425.L2ErrorBounds

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Order-Optimal Minimal Galerkin Information Radii for `(r, 0)` and `(0, r)` Derivatives

Formalizes the main optimality theorems of Section 5 in Y. V. Semenova and S. G. Solodky
(`arXiv:2309.05425v1`): Theorems 5.2, 5.4, and 5.5 for `(r, 0)` partial derivatives in `C(Q)`
and `L²(Q)`, together with their
`(0, r)` counterparts Theorems 5.6, 5.7, and 5.8 via exact coordinate-swap symmetry, plus joint
non-vacuity checks.

## Main declarations

* **`(r, 0)` optimality in `C(Q)`**:
  `minGalerkinRadiusC_order_of_one_lt`, `minGalerkinRadiusC_order_of_eq_one`
  (Theorem 5.2, `\label{Th5.2}` a, b).
* **`(r, 0)` optimality in `L²(Q)`**:
  `minGalerkinRadiusL2_order_of_two_le_one_lt`, `minGalerkinRadiusL2_order_of_two_le_eq_one`
  (Theorem 5.4, `\label{Th5.5}` a, b),
  `minGalerkinRadiusL2_order_of_lt_two_one_lt`, `minGalerkinRadiusL2_order_of_lt_two_eq_one`
  (Theorem 5.5, `\label{Th5.5+1}` a, b).
* **`(0, r)` optimality in `C(Q)` and `L²(Q)`**:
  `minGalerkinRadiusYC_order_of_one_lt`, `minGalerkinRadiusYC_order_of_eq_one`
  (Theorem 5.6, `\label{Th5.2.1}` a, b),
  `minGalerkinRadiusYL2_order_of_two_le_one_lt`, `minGalerkinRadiusYL2_order_of_two_le_eq_one`
  (Theorem 5.7, `\label{Th5.5.1}` a, b),
  `minGalerkinRadiusYL2_order_of_lt_two_one_lt`, `minGalerkinRadiusYL2_order_of_lt_two_eq_one`
  (Theorem 5.8, `\label{Th5.5.1+1}` a, b).
* **Joint non-vacuity**: `exists_order_optimal_galerkin_witness`.

## Source correspondence

* `Leg_r,0__Ver6.tex` (`arXiv:2309.05425v1`): Section 5,
  Theorem 5.2 (`\label{Th5.2}`, L1109–1158), Theorem 5.4 (`\label{Th5.5}`, L1266–1316),
  Theorem 5.5 (`\label{Th5.5+1}`, L1321–1344), Theorem 5.6 (`\label{Th5.2.1}`, L1390–1414),
  Theorem 5.7 (`\label{Th5.5.1}`, L1418–1442), and Theorem 5.8 (`\label{Th5.5.1+1}`, L1444–1468).

## Formalization Notes

None (Theorems 5.2 and 5.4–5.8 hold unconditionally for small `\delta` because
`N \asymp \delta^{-1/\beta}` and `N \asymp \delta^{-1/\beta} \ln(1/\delta)` enforce `r \leq N`).
-/

public section
noncomputable section
open scoped ENNReal
namespace Papers.arxiv_2309_05425

/-! ### 1. Abstract Order-Optimality Assemblers (`γ > 1` and `γ = 1`) -/

private lemma optimality_one_lt_abstract {r : ℕ} (hr : 1 ≤ r) {μ₁ s γ α : ℝ} (hγ : 1 < γ)
    (hα : 0 < α) {p : ℝ≥0∞} (hβ : 0 < μ₁ - invExponent p + 1 / s)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) {R E : ℕ → ℝ → ℝ≥0∞}
    (hR_lo : ∃ δ₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C₁ > 0,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ∀ ⦃N : ℕ⦄,
        c₁ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) ≤ (N : ℝ) →
        ENNReal.ofReal (C₁ * (N : ℝ) ^ (-α)) ≤ R N δ)
    (hR_le : ∀ ⦃N n : ℕ⦄ ⦃δ : ℝ⦄, (hyperbolicCross r n γ).card ≤ N → R N δ ≤ E n δ)
    (hE_hi : ∀ ⦃d₁ d₂ : ℝ⦄, 0 < d₁ → d₁ ≤ d₂ → ∃ K₂ > 0,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 → ∀ ⦃n : ℕ⦄, 1 ≤ n →
        d₁ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) ≤ (n : ℝ) →
        (n : ℝ) ≤ d₂ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) →
        E n δ ≤ ENNReal.ofReal (K₂ * δ ^ (α / (μ₁ - invExponent p + 1 / s)))) :
    let β := μ₁ - invExponent p + 1 / s
    ∃ δ₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C₁ > 0, ∃ C₂ > 0, ∃ K₁ > 0, ∃ K₂ > 0, ∃ d₁ > 0, ∃ d₂ ≥ d₁,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ∀ ⦃N : ℕ⦄,
        c₁ * δ ^ (-1 / β) ≤ (N : ℝ) → (N : ℝ) ≤ c₂ * δ ^ (-1 / β) →
        ENNReal.ofReal (C₁ * (N : ℝ) ^ (-α)) ≤ R N δ ∧
          R N δ ≤ ENNReal.ofReal (C₂ * (N : ℝ) ^ (-α)) ∧
          ENNReal.ofReal (K₁ * δ ^ (α / β)) ≤ R N δ ∧
          R N δ ≤ ENNReal.ofReal (K₂ * δ ^ (α / β)) ∧
          ∃ n : ℕ, 1 ≤ n ∧ d₁ * δ ^ (-1 / β) ≤ (n : ℝ) ∧ (n : ℝ) ≤ d₂ * δ ^ (-1 / β) ∧
            (hyperbolicCross r n γ).card ≤ N ∧ E n δ ≤ ENNReal.ofReal (K₂ * δ ^ (α / β)) := by
  let β := μ₁ - invExponent p + 1 / s
  have hβ_pos : 0 < β := hβ
  have hγ_pos : 0 < 1 + γ / (γ - 1) :=
    add_pos zero_lt_one (div_pos (zero_lt_one.trans hγ) (sub_pos.mpr hγ))
  let d₂ := c₁ / (1 + γ / (γ - 1)); let d₁ := d₂ / 2
  have hd₂ : 0 < d₂ := div_pos hc₁ hγ_pos
  have hd₁ : 0 < d₁ := half_pos hd₂
  have hd₁₂ : d₁ ≤ d₂ := by dsimp [d₁]; linarith
  obtain ⟨δ₁, ⟨hδ₁_pos, hδ₁_lt⟩, C₁, hC₁, hlo⟩ := hR_lo
  obtain ⟨K₂, hK₂, hhi⟩ := hE_hi hd₁ hd₁₂
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₂
  let δ₀ := min δ₁ ((2 / d₂) ^ (-β))
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₁_pos (Real.rpow_pos_of_pos (div_pos two_pos hd₂) _)
  have hδ₀_lt : δ₀ < 1 := (min_le_left _ _).trans_lt hδ₁_lt
  refine ⟨δ₀, ⟨hδ₀_pos, hδ₀_lt⟩, C₁, hC₁, K₂ * c₂ ^ α, by positivity, C₁ * c₂ ^ (-α),
    by positivity, K₂, hK₂, d₁, hd₁, d₂, hd₁₂, fun δ hδ0 hδ_le N hN_lo hN_hi ↦ ?_⟩
  let X := δ ^ (-1 / β)
  have hX_pos : 0 < X := Real.rpow_pos_of_pos hδ0 _
  have hd₂X : 2 ≤ d₂ * X := by
    have hpow : 2 / d₂ ≤ X := (Real.rpow_le_rpow_of_nonpos hδ0 (hδ_le.trans (min_le_right _ _))
      (div_neg_of_neg_of_pos neg_one_lt_zero hβ).le).trans_eq' (by
        rw [← Real.rpow_mul (div_pos two_pos hd₂).le,
          show -β * (-1 / β) = β * (1 / β) by ring, mul_one_div_cancel hβ_pos.ne',
          Real.rpow_one])
    exact ((div_le_iff₀ hd₂).mp hpow).trans_eq (mul_comm _ _)
  let n := ⌊d₂ * X⌋₊
  have hn_hi : (n : ℝ) ≤ d₂ * X := Nat.floor_le (by positivity)
  have hn_lo : d₁ * X ≤ (n : ℝ) := by
    have hlt := Nat.lt_floor_add_one (d₂ * X)
    change d₂ * X < (n : ℝ) + 1 at hlt
    have : d₁ * X ≤ d₂ * X - 1 := by dsimp [d₁]; linarith
    linarith
  have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ d₂ * X))
  have hcard_le : (hyperbolicCross r n γ).card ≤ N := by
    refine (Nat.cast_le (α := ℝ)).mp ?_
    calc ((hyperbolicCross r n γ).card : ℝ)
        ≤ (1 + γ / (γ - 1)) * (n : ℝ) := card_hyperbolicCross_le_of_one_lt hr hγ n
      _ ≤ (1 + γ / (γ - 1)) * (d₂ * X) := mul_le_mul_of_nonneg_left hn_hi hγ_pos.le
      _ = c₁ * X := by dsimp [d₂]; field_simp [hγ_pos.ne']
      _ ≤ (N : ℝ) := hN_lo
  have hN_pos : 0 < (N : ℝ) :=
    (mul_pos hd₂ hX_pos).trans_le ((mul_le_mul_of_nonneg_right (by
      have : 1 ≤ 1 + γ / (γ - 1) := by linarith [div_pos (zero_lt_one.trans hγ) (sub_pos.mpr hγ)]
      exact div_le_self hc₁.le this : d₂ ≤ c₁) hX_pos.le).trans hN_lo)
  have hE_bd : E n δ ≤ ENNReal.ofReal (K₂ * δ ^ (α / β)) :=
    hhi hδ0 (hδ_le.trans_lt hδ₀_lt) hn1 hn_lo hn_hi
  have hR_lo_N : ENNReal.ofReal (C₁ * (N : ℝ) ^ (-α)) ≤ R N δ :=
    hlo hδ0 (hδ_le.trans (min_le_left _ _)) hN_lo
  have hR_hi_K : R N δ ≤ ENNReal.ofReal (K₂ * δ ^ (α / β)) := (hR_le hcard_le).trans hE_bd
  have hdelta_le_N : c₂ ^ (-α) * δ ^ (α / β) ≤ (N : ℝ) ^ (-α) := by
    have hpow := Real.rpow_le_rpow_of_nonpos hN_pos hN_hi (neg_nonpos.mpr hα.le)
    refine hpow.trans_eq' ?_
    rw [Real.mul_rpow hc₂_pos.le hX_pos.le]
    dsimp [X]; rw [← Real.rpow_mul hδ0.le, show (-1 / β) * -α = α / β by ring]
  have hK₁_le : C₁ * c₂ ^ (-α) * δ ^ (α / β) ≤ C₁ * (N : ℝ) ^ (-α) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hdelta_le_N hC₁.le
  have hK₂_le : K₂ * δ ^ (α / β) ≤ K₂ * c₂ ^ α * (N : ℝ) ^ (-α) := by
    have h1 : δ ^ (α / β) ≤ c₂ ^ α * (N : ℝ) ^ (-α) := by
      have hmul := mul_le_mul_of_nonneg_left hdelta_le_N (Real.rpow_nonneg hc₂_pos.le α)
      rwa [← mul_assoc, ← Real.rpow_add hc₂_pos, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hK₂.le
  exact ⟨hR_lo_N, hR_hi_K.trans (ENNReal.ofReal_le_ofReal hK₂_le),
    (ENNReal.ofReal_le_ofReal hK₁_le).trans hR_lo_N, hR_hi_K,
    n, hn1, hn_lo, hn_hi, hcard_le, hE_bd⟩

private lemma optimality_eq_one_abstract {r : ℕ} (hr : 1 ≤ r) {μ₁ s α : ℝ} (hα : 0 < α)
    {p : ℝ≥0∞} (hβ : 0 < μ₁ - invExponent p + 1 / s)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) {R E : ℕ → ℝ → ℝ≥0∞}
    (hR_lo : ∃ δ₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C₁ > 0,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ∀ ⦃N : ℕ⦄,
        c₁ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) ≤ (N : ℝ) →
        ENNReal.ofReal (C₁ * (N : ℝ) ^ (-α)) ≤ R N δ)
    (hR_le : ∀ ⦃N n : ℕ⦄ ⦃δ : ℝ⦄, (hyperbolicCross r n 1).card ≤ N → R N δ ≤ E n δ)
    (hE_hi : ∀ ⦃d₁ d₂ : ℝ⦄, 0 < d₁ → d₁ ≤ d₂ → ∃ K₂ > 0,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 → ∀ ⦃n : ℕ⦄, 1 ≤ n →
        d₁ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) ≤ (n : ℝ) →
        (n : ℝ) ≤ d₂ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) →
        E n δ ≤ ENNReal.ofReal (K₂ * δ ^ (α / (μ₁ - invExponent p + 1 / s)))) :
    let β := μ₁ - invExponent p + 1 / s
    ∃ δ₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C₁ > 0, ∃ C₂ > 0, ∃ K₁ > 0, ∃ K₂ > 0, ∃ d₁ > 0, ∃ d₂ ≥ d₁,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ∀ ⦃N : ℕ⦄, (N : ℝ) ∈
        Set.Icc (c₁ * δ ^ (-1 / β) * Real.log (1 / δ)) (c₂ * δ ^ (-1 / β) * Real.log (1 / δ)) →
        ENNReal.ofReal (C₁ * (N : ℝ) ^ (-α)) ≤ R N δ ∧
          (2 ≤ N ∧ 0 < Real.log (N : ℝ)) ∧
          R N δ ≤ ENNReal.ofReal (C₂ * ((N : ℝ) / Real.log (N : ℝ)) ^ (-α)) ∧
          ENNReal.ofReal (K₁ * δ ^ (α / β) * Real.log (1 / δ) ^ (-α)) ≤ R N δ ∧
          R N δ ≤ ENNReal.ofReal (K₂ * δ ^ (α / β)) ∧
          ∃ n : ℕ, 1 ≤ n ∧ d₁ * δ ^ (-1 / β) ≤ (n : ℝ) ∧ (n : ℝ) ≤ d₂ * δ ^ (-1 / β) ∧
            (hyperbolicCross r n 1).card ≤ N ∧ E n δ ≤ ENNReal.ofReal (K₂ * δ ^ (α / β)) := by
  let β := μ₁ - invExponent p + 1 / s
  have hβ_pos : 0 < β := hβ
  let d₂ := min 1 (c₁ * β / 4); let d₁ := d₂ / 2
  have hd₂ : 0 < d₂ := lt_min zero_lt_one (by positivity)
  have hd₁ : 0 < d₁ := half_pos hd₂
  have hd₁₂ : d₁ ≤ d₂ := by dsimp [d₁]; linarith
  obtain ⟨δ₁, ⟨hδ₁_pos, hδ₁_lt⟩, C₁, hC₁, hlo⟩ := hR_lo
  obtain ⟨K₂, hK₂, hhi⟩ := hE_hi hd₁ hd₁₂
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₂
  let M_exp := 2 * β * max 0 (-Real.log c₁) + 2 * β
  let δ₀ := min δ₁ (min (1 / 4 : ℝ) (min ((2 / d₂) ^ (-β))
    (min ((2 / c₁) ^ (-β)) (Real.exp (-M_exp)))))
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₁_pos (lt_min (by norm_num) (lt_min
    (Real.rpow_pos_of_pos (div_pos two_pos hd₂) _) (lt_min
      (Real.rpow_pos_of_pos (div_pos two_pos hc₁) _) (Real.exp_pos _))))
  have hδ₀_lt : δ₀ < 1 := (min_le_left _ _).trans_lt hδ₁_lt
  refine ⟨δ₀, ⟨hδ₀_pos, hδ₀_lt⟩, C₁, hC₁, K₂ * (2 * β * c₂) ^ α, by positivity,
    C₁ * c₂ ^ (-α), by positivity, K₂, hK₂, d₁, hd₁, d₂, hd₁₂, fun δ hδ0 hδ_le N hN_mem ↦ ?_⟩
  rcases Set.mem_Icc.mp hN_mem with ⟨hN_lo, hN_hi⟩
  let X := δ ^ (-1 / β); let L := Real.log (1 / δ)
  have hX_pos : 0 < X := Real.rpow_pos_of_pos hδ0 _
  have hL_gt1 : 1 < L := by
    have h4 : (4 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ0).mpr (by
      linarith [hδ_le.trans ((min_le_right _ _).trans (min_le_left _ _))])
    have hexp : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    simpa [L, Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) (hexp.trans_le h4)
  have hL_pos : 0 < L := zero_lt_one.trans hL_gt1
  have hc₁X : 2 ≤ c₁ * X := by
    have hle := hδ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
    have hpow : 2 / c₁ ≤ X := (Real.rpow_le_rpow_of_nonpos hδ0 hle
      (div_neg_of_neg_of_pos neg_one_lt_zero hβ).le).trans_eq' (by
        rw [← Real.rpow_mul (div_pos two_pos hc₁).le,
          show -β * (-1 / β) = β * (1 / β) by ring, mul_one_div_cancel hβ_pos.ne',
          Real.rpow_one])
    exact ((div_le_iff₀ hc₁).mp hpow).trans_eq (mul_comm _ _)
  have hN_ge_cX : c₁ * X ≤ (N : ℝ) :=
    (le_mul_of_one_le_right (mul_nonneg hc₁.le hX_pos.le) hL_gt1.le).trans hN_lo
  have hN2 : 2 ≤ N := by exact_mod_cast hc₁X.trans hN_ge_cX
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hM_le_L : M_exp ≤ L := by
    have hδ_exp := hδ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
    have h1 : Real.exp M_exp ≤ 1 / δ := by
      rw [one_div, le_inv_comm₀ (Real.exp_pos _) hδ0, ← Real.exp_neg]
      exact hδ_exp
    simpa [L, Real.log_exp] using Real.log_le_log (Real.exp_pos M_exp) h1
  have hlogN_ge : (1 / (2 * β)) * L ≤ Real.log (N : ℝ) := by
    have hcXL_pos : 0 < c₁ * X * L := by positivity
    have hlog_le := Real.log_le_log hcXL_pos hN_lo
    have hlogX : Real.log X = (1 / β) * L := by
      dsimp [X, L]; rw [Real.log_rpow hδ0, one_div δ, Real.log_inv]; ring
    have hlogL : 0 ≤ Real.log L := (Real.log_pos hL_gt1).le
    have hlogc : -max 0 (-Real.log c₁) ≤ Real.log c₁ := by
      linarith [le_max_right (0 : ℝ) (-Real.log c₁)]
    have hstep : max 0 (-Real.log c₁) ≤ (1 / (2 * β)) * L := by
      have hdiv := mul_le_mul_of_nonneg_left hM_le_L
        (one_div_nonneg.mpr (by positivity : 0 ≤ 2 * β))
      have heq : (1 / (2 * β)) * M_exp = max 0 (-Real.log c₁) + 1 := by
        dsimp [M_exp]
        rw [show 2 * β * max 0 (-Real.log c₁) + 2 * β = (2 * β) * (max 0 (-Real.log c₁) + 1) by
          ring, ← mul_assoc, one_div_mul_cancel (by positivity : 2 * β ≠ 0), one_mul]
      linarith
    rw [Real.log_mul (mul_pos hc₁ hX_pos).ne' hL_pos.ne', Real.log_mul hc₁.ne' hX_pos.ne',
      hlogX] at hlog_le
    have hhalf : (1 / β) * L = (1 / (2 * β)) * L + (1 / (2 * β)) * L := by
      field_simp [hβ_pos.ne']; ring
    linarith [hhalf]
  have hd₂X : 2 ≤ d₂ * X := by
    have hle := hδ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
    have hpow : 2 / d₂ ≤ X := (Real.rpow_le_rpow_of_nonpos hδ0 hle
      (div_neg_of_neg_of_pos neg_one_lt_zero hβ).le).trans_eq' (by
        rw [← Real.rpow_mul (div_pos two_pos hd₂).le,
          show -β * (-1 / β) = β * (1 / β) by ring, mul_one_div_cancel hβ_pos.ne',
          Real.rpow_one])
    exact ((div_le_iff₀ hd₂).mp hpow).trans_eq (mul_comm _ _)
  let n := ⌊d₂ * X⌋₊
  have hn_hi : (n : ℝ) ≤ d₂ * X := Nat.floor_le (by positivity)
  have hn_lo : d₁ * X ≤ (n : ℝ) := by
    have hlt := Nat.lt_floor_add_one (d₂ * X)
    change d₂ * X < (n : ℝ) + 1 at hlt
    have : d₁ * X ≤ d₂ * X - 1 := by dsimp [d₁]; linarith
    linarith
  have hn2 : 2 ≤ n := Nat.le_floor (by exact_mod_cast hd₂X)
  have hcard_le : (hyperbolicCross r n 1).card ≤ N := by
    refine (Nat.cast_le (α := ℝ)).mp ?_
    have hn_le_X : (n : ℝ) ≤ X := hn_hi.trans (mul_le_of_le_one_left hX_pos.le (min_le_left _ _))
    have hlog_n : Real.log (n : ℝ) ≤ (1 / β) * L := by
      have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hn_le_X
      rwa [show Real.log X = (1 / β) * L by
        dsimp [X, L]; rw [Real.log_rpow hδ0, one_div δ, Real.log_inv]; ring] at h1
    have hd₂_le : d₂ ≤ c₁ * β / 4 := min_le_right _ _
    have h4n : 4 * (n : ℝ) ≤ c₁ * β * X := by
      calc 4 * (n : ℝ) ≤ 4 * (d₂ * X) := mul_le_mul_of_nonneg_left hn_hi (by norm_num)
        _ ≤ 4 * ((c₁ * β / 4) * X) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd₂_le hX_pos.le) (by norm_num)
        _ = c₁ * β * X := by ring
    calc ((hyperbolicCross r n 1).card : ℝ)
        ≤ 4 * (n : ℝ) * Real.log (n : ℝ) := card_hyperbolicCross_one_le hr hn2
      _ ≤ (c₁ * β * X) * ((1 / β) * L) :=
          mul_le_mul h4n hlog_n (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
            (by positivity)
      _ = c₁ * X * L * (β * (1 / β)) := by ring
      _ = c₁ * X * L := by rw [mul_one_div_cancel hβ_pos.ne', mul_one]
      _ ≤ (N : ℝ) := hN_lo
  have hE_bd : E n δ ≤ ENNReal.ofReal (K₂ * δ ^ (α / β)) :=
    hhi hδ0 (hδ_le.trans_lt hδ₀_lt) (by omega) hn_lo hn_hi
  have hR_lo_N : ENNReal.ofReal (C₁ * (N : ℝ) ^ (-α)) ≤ R N δ :=
    hlo hδ0 (hδ_le.trans (min_le_left _ _)) hN_ge_cX
  have hR_hi_K : R N δ ≤ ENNReal.ofReal (K₂ * δ ^ (α / β)) := (hR_le hcard_le).trans hE_bd
  have hK₁_le : C₁ * c₂ ^ (-α) * δ ^ (α / β) * L ^ (-α) ≤ C₁ * (N : ℝ) ^ (-α) := by
    have hpow := Real.rpow_le_rpow_of_nonpos hN_pos hN_hi (neg_nonpos.mpr hα.le)
    rw [Real.mul_rpow (mul_nonneg hc₂_pos.le hX_pos.le) hL_pos.le,
      Real.mul_rpow hc₂_pos.le hX_pos.le] at hpow
    have hX_pow : X ^ (-α) = δ ^ (α / β) := by
      dsimp [X]; rw [← Real.rpow_mul hδ0.le, show (-1 / β) * -α = α / β by ring]
    rw [hX_pow] at hpow
    exact (mul_le_mul_of_nonneg_left hpow hC₁.le).trans_eq' (by ring)
  have hC₂_le : K₂ * δ ^ (α / β) ≤ K₂ * (2 * β * c₂) ^ α * ((N : ℝ) / Real.log (N : ℝ)) ^ (-α) := by
    have hdiv : (N : ℝ) / Real.log (N : ℝ) ≤ (2 * β * c₂) * X := by
      calc (N : ℝ) / Real.log (N : ℝ)
          ≤ (c₂ * X * L) / ((1 / (2 * β)) * L) :=
            div_le_div₀ (by positivity) hN_hi (by positivity) hlogN_ge
        _ = (2 * β * c₂) * X := by field_simp [hβ_pos.ne', hL_pos.ne']
    have hpow := Real.rpow_le_rpow_of_nonpos (div_pos hN_pos hlogN_pos) hdiv (neg_nonpos.mpr hα.le)
    rw [Real.mul_rpow (by positivity) hX_pos.le,
      show X ^ (-α) = δ ^ (α / β) by
        dsimp [X]; rw [← Real.rpow_mul hδ0.le, show (-1 / β) * -α = α / β by ring]] at hpow
    have h1 : δ ^ (α / β) ≤ (2 * β * c₂) ^ α * ((N : ℝ) / Real.log (N : ℝ)) ^ (-α) := by
      have hmul := mul_le_mul_of_nonneg_left hpow
        (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * β * c₂) α)
      rwa [← mul_assoc, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero,
        one_mul] at hmul
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hK₂.le
  exact ⟨hR_lo_N, ⟨hN2, hlogN_pos⟩, hR_hi_K.trans (ENNReal.ofReal_le_ofReal hC₂_le),
    (ENNReal.ofReal_le_ofReal hK₁_le).trans hR_lo_N, hR_hi_K,
    n, by omega, hn_lo, hn_hi, hcard_le, hE_bd⟩

/-! ### 2. `(r, 0)` Order-Optimality in `C(Q)` -/

/-- **Theorem 5.2(a)**: order-optimality of `minGalerkinRadiusC` and
truncation realization `truncationAlgoC` for `N ≍ δ ^ (-1 / (μ₁ - invExponent p + 1 / s))` and
`1 < γ < (μ₂ + 1 / s - 3 / 2) / (μ₁ - 2 * r + 1 / s - 3 / 2)`. -/
theorem minGalerkinRadiusC_order_of_one_lt {r : ℕ} (hr : 1 ≤ r) {s μ₁ μ₂ γ : ℝ} (hs : 1 ≤ s)
    (hμ₁ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ₁) (hμ₂ : μ₁ - 2 * (r : ℝ) < μ₂) (hγ1 : 1 < γ)
    (hγ2 : γ < (μ₂ + 1 / s - 3 / 2) / (μ₁ - 2 * (r : ℝ) + 1 / s - 3 / 2))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    let α := μ₁ - 2 * (r : ℝ) + 1 / s - 3 / 2
    let β := μ₁ - invExponent p + 1 / s
    ∃ δ₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C₁ > 0, ∃ C₂ > 0, ∃ K₁ > 0, ∃ K₂ > 0, ∃ d₁ > 0, ∃ d₂ ≥ d₁,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ∀ ⦃N : ℕ⦄,
        c₁ * δ ^ (-1 / β) ≤ (N : ℝ) → (N : ℝ) ≤ c₂ * δ ^ (-1 / β) →
        ENNReal.ofReal (C₁ * (N : ℝ) ^ (-α)) ≤ minGalerkinRadiusC r N δ s μ₁ μ₂ p ∧
          minGalerkinRadiusC r N δ s μ₁ μ₂ p ≤ ENNReal.ofReal (C₂ * (N : ℝ) ^ (-α)) ∧
          ENNReal.ofReal (K₁ * δ ^ (α / β)) ≤ minGalerkinRadiusC r N δ s μ₁ μ₂ p ∧
          minGalerkinRadiusC r N δ s μ₁ μ₂ p ≤ ENNReal.ofReal (K₂ * δ ^ (α / β)) ∧
          ∃ n : ℕ, 1 ≤ n ∧ d₁ * δ ^ (-1 / β) ≤ (n : ℝ) ∧ (n : ℝ) ≤ d₂ * δ ^ (-1 / β) ∧
            (hyperbolicCross r n γ).card ≤ N ∧
            algoErrorC r s μ₁ μ₂ p δ (hyperbolicCross r n γ)
              (truncationAlgoC r (hyperbolicCross r n γ)) ≤ ENNReal.ofReal (K₂ * δ ^ (α / β)) := by
  have hα : 0 < μ₁ - 2 * (r : ℝ) + 1 / s - 3 / 2 := by linarith
  have hβ : 0 < μ₁ - invExponent p + 1 / s := by
    linarith [invExponent_le_one hp, show (1 : ℝ) ≤ r by exact_mod_cast hr]
  refine optimality_one_lt_abstract hr hγ1 hα hβ hc₁ hc₂
    (by
      simpa only [show -(μ₁ - 2 * (r : ℝ) + 1 / s - 3 / 2) =
          -μ₁ + 2 * (r : ℝ) - 1 / s + 3 / 2 by ring] using
        le_minGalerkinRadiusC_of_asymptotic_N hr μ₂ hs hμ₁ hp hc₁)
    (fun _ _ _ hcard ↦ minGalerkinRadiusC_le_algoErrorC hcard)
    (fun d₁ d₂ hd₁ hd₁₂ ↦ by
      obtain ⟨K₂, hK₂, hpt⟩ := norm_partialDerivC_sub_truncationHC_pert_le hr hp hs hμ₁ hμ₂
        hγ1.le hγ2 hd₁ hd₁₂
      exact ⟨K₂, hK₂, fun δ hδ0 hδ1 n hn hlo hhi ↦
        algoErrorC_truncationAlgoC_le_ofReal fun f hf g hg fδ hpert ↦ by
          rcases (inSmoothnessUnitBall_iff s μ₁ μ₂ f).mp hf with ⟨hf_mem, _⟩
          have huniq := hg.unique (hasPartialDerivC_partialDerivC hr hs hμ₁ (by linarith) hf_mem)
          rw [huniq]; exact hpt hδ0 hδ1 hn hlo hhi f hf fδ hpert⟩)

/-- **Theorem 5.2(b)**: logarithmic-gap bounds on `minGalerkinRadiusC` and
truncation realization at `γ = 1` for
`N ≍ δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) * log (1 / δ)`. -/
theorem minGalerkinRadiusC_order_of_eq_one {r : ℕ} (hr : 1 ≤ r) {s μ₁ μ₂ : ℝ} (hs : 1 ≤ s)
    (hμ₁ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ₁) (hμ₂ : μ₁ - 2 * (r : ℝ) < μ₂)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    let α := μ₁ - 2 * (r : ℝ) + 1 / s - 3 / 2
    let β := μ₁ - invExponent p + 1 / s
    ∃ δ₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C₁ > 0, ∃ C₂ > 0, ∃ K₁ > 0, ∃ K₂ > 0, ∃ d₁ > 0, ∃ d₂ ≥ d₁,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ∀ ⦃N : ℕ⦄, (N : ℝ) ∈
        Set.Icc (c₁ * δ ^ (-1 / β) * Real.log (1 / δ)) (c₂ * δ ^ (-1 / β) * Real.log (1 / δ)) →
        ENNReal.ofReal (C₁ * (N : ℝ) ^ (-α)) ≤ minGalerkinRadiusC r N δ s μ₁ μ₂ p ∧
          (2 ≤ N ∧ 0 < Real.log (N : ℝ)) ∧
          minGalerkinRadiusC r N δ s μ₁ μ₂ p ≤
            ENNReal.ofReal (C₂ * ((N : ℝ) / Real.log (N : ℝ)) ^ (-α)) ∧
          ENNReal.ofReal (K₁ * δ ^ (α / β) * Real.log (1 / δ) ^ (-α)) ≤
            minGalerkinRadiusC r N δ s μ₁ μ₂ p ∧
          minGalerkinRadiusC r N δ s μ₁ μ₂ p ≤ ENNReal.ofReal (K₂ * δ ^ (α / β)) ∧
          ∃ n : ℕ, 1 ≤ n ∧ d₁ * δ ^ (-1 / β) ≤ (n : ℝ) ∧ (n : ℝ) ≤ d₂ * δ ^ (-1 / β) ∧
            (hyperbolicCross r n 1).card ≤ N ∧
            algoErrorC r s μ₁ μ₂ p δ (hyperbolicCross r n 1)
              (truncationAlgoC r (hyperbolicCross r n 1)) ≤ ENNReal.ofReal (K₂ * δ ^ (α / β)) := by
  have hα : 0 < μ₁ - 2 * (r : ℝ) + 1 / s - 3 / 2 := by linarith
  have hβ : 0 < μ₁ - invExponent p + 1 / s := by
    linarith [invExponent_le_one hp, show (1 : ℝ) ≤ r by exact_mod_cast hr]
  have hγ2 : (1 : ℝ) < (μ₂ + 1 / s - 3 / 2) / (μ₁ - 2 * (r : ℝ) + 1 / s - 3 / 2) :=
    (one_lt_div hα).mpr (by linarith)
  refine optimality_eq_one_abstract hr hα hβ hc₁ hc₂
    (by
      simpa only [show -(μ₁ - 2 * (r : ℝ) + 1 / s - 3 / 2) =
          -μ₁ + 2 * (r : ℝ) - 1 / s + 3 / 2 by ring] using
        le_minGalerkinRadiusC_of_asymptotic_N hr μ₂ hs hμ₁ hp hc₁)
    (fun _ _ _ hcard ↦ minGalerkinRadiusC_le_algoErrorC hcard)
    (fun d₁ d₂ hd₁ hd₁₂ ↦ by
      obtain ⟨K₂, hK₂, hpt⟩ := norm_partialDerivC_sub_truncationHC_pert_le hr hp hs hμ₁ hμ₂
        le_rfl hγ2 hd₁ hd₁₂
      exact ⟨K₂, hK₂, fun δ hδ0 hδ1 n hn hlo hhi ↦
        algoErrorC_truncationAlgoC_le_ofReal fun f hf g hg fδ hpert ↦ by
          rcases (inSmoothnessUnitBall_iff s μ₁ μ₂ f).mp hf with ⟨hf_mem, _⟩
          have huniq := hg.unique (hasPartialDerivC_partialDerivC hr hs hμ₁ (by linarith) hf_mem)
          rw [huniq]; exact hpt hδ0 hδ1 hn hlo hhi f hf fδ hpert⟩)

/-! ### 3. `(r, 0)` Order-Optimality in `L²(Q)` (`\label{Th5.5}` and `\label{Th5.5+1}`) -/

private lemma algoErrorL2_truncation_of_two_le {r : ℕ} (hr : 1 ≤ r) {s μ₁ μ₂ γ : ℝ} (hs : 2 ≤ s)
    (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁) (hμ₂ : μ₁ - 2 * (r : ℝ) < μ₂) (hγ1 : 1 ≤ γ)
    (hγ2 : γ < (μ₂ + 1 / s - 1 / 2) / (μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2)) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₁₂ : d₁ ≤ d₂) :
    ∃ K₂ > 0, ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 → ∀ ⦃n : ℕ⦄, 1 ≤ n →
      d₁ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) ≤ (n : ℝ) →
      (n : ℝ) ≤ d₂ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) →
      algoErrorL2 r s μ₁ μ₂ p δ (hyperbolicCross r n γ)
        (truncationAlgoL2 r (hyperbolicCross r n γ)) ≤
        ENNReal.ofReal (K₂ * δ ^ ((μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2) /
          (μ₁ - invExponent p + 1 / s))) := by
  obtain ⟨K₂, hK₂, hpt⟩ := norm_partialDerivL2_sub_truncationHC_pert_le_of_two_le hr hs hμ₁ hμ₂ hγ1
    hγ2 hp hd₁ hd₁₂
  refine ⟨K₂, hK₂, fun δ hδ0 hδ1 n hn hlo hhi ↦
    algoErrorL2_truncationAlgoL2_le_ofReal fun f hf g hg fδ hpert ↦ ?_⟩
  rcases (inSmoothnessUnitBall_iff s μ₁ μ₂ f).mp hf with ⟨hf_mem, _⟩
  have huniq := hg.unique (hasPartialDerivL2_partialDerivL2_of_two_le hr hs hμ₁ hμ₂ hf_mem)
  rw [huniq]; exact hpt hδ0 hδ1 hn hlo hhi hf hpert

private lemma algoErrorL2_truncation_of_lt_two {r : ℕ} (hr : 1 ≤ r) {s μ₁ μ₂ γ : ℝ}
    (hs1 : 1 ≤ s) (hs2 : s < 2) (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁)
    (hμ₂ : μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2 ≤ μ₂) (hγ1 : 1 ≤ γ)
    (hγ2 : γ ≤ μ₂ / (μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₁₂ : d₁ ≤ d₂) :
    ∃ K₂ > 0, ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 → ∀ ⦃n : ℕ⦄, 1 ≤ n →
      d₁ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) ≤ (n : ℝ) →
      (n : ℝ) ≤ d₂ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) →
      algoErrorL2 r s μ₁ μ₂ p δ (hyperbolicCross r n γ)
        (truncationAlgoL2 r (hyperbolicCross r n γ)) ≤
        ENNReal.ofReal (K₂ * δ ^ ((μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2) /
          (μ₁ - invExponent p + 1 / s))) := by
  obtain ⟨K₂, hK₂, hpt⟩ := norm_partialDerivL2_sub_truncationHC_pert_le_of_lt_two hr hs1 hs2 hμ₁ hμ₂
    hγ1 hγ2 hp hd₁ hd₁₂
  refine ⟨K₂, hK₂, fun δ hδ0 hδ1 n hn hlo hhi ↦
    algoErrorL2_truncationAlgoL2_le_ofReal fun f hf g hg fδ hpert ↦ ?_⟩
  rcases (inSmoothnessUnitBall_iff s μ₁ μ₂ f).mp hf with ⟨hf_mem, _⟩
  have huniq := hg.unique (hasPartialDerivL2_partialDerivL2_of_lt_two hr hs1 hs2 hμ₁
    (by linarith) hf_mem)
  rw [huniq]; exact hpt hδ0 hδ1 hn hlo hhi hf hpert

/-- **Theorem 5.4(a)**: order-optimality of `minGalerkinRadiusL2` for `2 ≤ s`
and `1 < γ < (μ₂ + 1 / s - 1 / 2) / (μ₁ - 2 * r + 1 / s - 1 / 2)`. -/
theorem minGalerkinRadiusL2_order_of_two_le_one_lt {r : ℕ} (hr : 1 ≤ r) {s μ₁ μ₂ γ : ℝ}
    (hs : 2 ≤ s) (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁) (hμ₂ : μ₁ - 2 * (r : ℝ) < μ₂)
    (hγ1 : 1 < γ) (hγ2 : γ < (μ₂ + 1 / s - 1 / 2) / (μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    let α := μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2
    let β := μ₁ - invExponent p + 1 / s
    ∃ δ₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C₁ > 0, ∃ C₂ > 0, ∃ K₁ > 0, ∃ K₂ > 0, ∃ d₁ > 0, ∃ d₂ ≥ d₁,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ∀ ⦃N : ℕ⦄,
        c₁ * δ ^ (-1 / β) ≤ (N : ℝ) → (N : ℝ) ≤ c₂ * δ ^ (-1 / β) →
        ENNReal.ofReal (C₁ * (N : ℝ) ^ (-α)) ≤ minGalerkinRadiusL2 r N δ s μ₁ μ₂ p ∧
          minGalerkinRadiusL2 r N δ s μ₁ μ₂ p ≤ ENNReal.ofReal (C₂ * (N : ℝ) ^ (-α)) ∧
          ENNReal.ofReal (K₁ * δ ^ (α / β)) ≤ minGalerkinRadiusL2 r N δ s μ₁ μ₂ p ∧
          minGalerkinRadiusL2 r N δ s μ₁ μ₂ p ≤ ENNReal.ofReal (K₂ * δ ^ (α / β)) ∧
          ∃ n : ℕ, 1 ≤ n ∧ d₁ * δ ^ (-1 / β) ≤ (n : ℝ) ∧ (n : ℝ) ≤ d₂ * δ ^ (-1 / β) ∧
            (hyperbolicCross r n γ).card ≤ N ∧
            algoErrorL2 r s μ₁ μ₂ p δ (hyperbolicCross r n γ)
              (truncationAlgoL2 r (hyperbolicCross r n γ)) ≤ ENNReal.ofReal (K₂ * δ ^ (α / β)) := by
  have hα : 0 < μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2 := by linarith
  have hβ : 0 < μ₁ - invExponent p + 1 / s := by
    linarith [invExponent_le_one hp, show (1 : ℝ) ≤ r by exact_mod_cast hr]
  refine optimality_one_lt_abstract hr hγ1 hα hβ hc₁ hc₂
    (by
      simpa only [show -(μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2) =
          -μ₁ + 2 * (r : ℝ) - 1 / s + 1 / 2 by ring] using
        le_minGalerkinRadiusL2_of_asymptotic_N hr μ₂ (by linarith) hμ₁ hp hc₁)
    (fun _ _ _ hcard ↦ minGalerkinRadiusL2_le_algoErrorL2 hcard)
    (fun _ _ hd₁ hd₁₂ ↦ algoErrorL2_truncation_of_two_le hr hs hμ₁ hμ₂ hγ1.le hγ2 hp hd₁ hd₁₂)

/-- **Theorem 5.4(b)**: logarithmic-gap bounds on `minGalerkinRadiusL2` for
`2 ≤ s` and `γ = 1`. -/
theorem minGalerkinRadiusL2_order_of_two_le_eq_one {r : ℕ} (hr : 1 ≤ r) {s μ₁ μ₂ : ℝ} (hs : 2 ≤ s)
    (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁) (hμ₂ : μ₁ - 2 * (r : ℝ) < μ₂)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    let α := μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2
    let β := μ₁ - invExponent p + 1 / s
    ∃ δ₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C₁ > 0, ∃ C₂ > 0, ∃ K₁ > 0, ∃ K₂ > 0, ∃ d₁ > 0, ∃ d₂ ≥ d₁,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ∀ ⦃N : ℕ⦄, (N : ℝ) ∈
        Set.Icc (c₁ * δ ^ (-1 / β) * Real.log (1 / δ)) (c₂ * δ ^ (-1 / β) * Real.log (1 / δ)) →
        ENNReal.ofReal (C₁ * (N : ℝ) ^ (-α)) ≤ minGalerkinRadiusL2 r N δ s μ₁ μ₂ p ∧
          (2 ≤ N ∧ 0 < Real.log (N : ℝ)) ∧
          minGalerkinRadiusL2 r N δ s μ₁ μ₂ p ≤
            ENNReal.ofReal (C₂ * ((N : ℝ) / Real.log (N : ℝ)) ^ (-α)) ∧
          ENNReal.ofReal (K₁ * δ ^ (α / β) * Real.log (1 / δ) ^ (-α)) ≤
            minGalerkinRadiusL2 r N δ s μ₁ μ₂ p ∧
          minGalerkinRadiusL2 r N δ s μ₁ μ₂ p ≤ ENNReal.ofReal (K₂ * δ ^ (α / β)) ∧
          ∃ n : ℕ, 1 ≤ n ∧ d₁ * δ ^ (-1 / β) ≤ (n : ℝ) ∧ (n : ℝ) ≤ d₂ * δ ^ (-1 / β) ∧
            (hyperbolicCross r n 1).card ≤ N ∧
            algoErrorL2 r s μ₁ μ₂ p δ (hyperbolicCross r n 1)
              (truncationAlgoL2 r (hyperbolicCross r n 1)) ≤ ENNReal.ofReal (K₂ * δ ^ (α / β)) := by
  have hα : 0 < μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2 := by linarith
  have hβ : 0 < μ₁ - invExponent p + 1 / s := by
    linarith [invExponent_le_one hp, show (1 : ℝ) ≤ r by exact_mod_cast hr]
  have hγ2 : (1 : ℝ) < (μ₂ + 1 / s - 1 / 2) / (μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2) :=
    (one_lt_div hα).mpr (by linarith)
  refine optimality_eq_one_abstract hr hα hβ hc₁ hc₂
    (by
      simpa only [show -(μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2) =
          -μ₁ + 2 * (r : ℝ) - 1 / s + 1 / 2 by ring] using
        le_minGalerkinRadiusL2_of_asymptotic_N hr μ₂ (by linarith) hμ₁ hp hc₁)
    (fun _ _ _ hcard ↦ minGalerkinRadiusL2_le_algoErrorL2 hcard)
    (fun _ _ hd₁ hd₁₂ ↦ algoErrorL2_truncation_of_two_le hr hs hμ₁ hμ₂ le_rfl hγ2 hp hd₁ hd₁₂)

/-- **Theorem 5.5(a)**: order-optimality of `minGalerkinRadiusL2` for
`1 ≤ s < 2` and `1 < γ ≤ μ₂ / (μ₁ - 2 * r + 1 / s - 1 / 2)`. -/
theorem minGalerkinRadiusL2_order_of_lt_two_one_lt {r : ℕ} (hr : 1 ≤ r) {s μ₁ μ₂ γ : ℝ}
    (hs1 : 1 ≤ s) (hs2 : s < 2) (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁)
    (hμ₂ : μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2 ≤ μ₂) (hγ1 : 1 < γ)
    (hγ2 : γ ≤ μ₂ / (μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    let α := μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2
    let β := μ₁ - invExponent p + 1 / s
    ∃ δ₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C₁ > 0, ∃ C₂ > 0, ∃ K₁ > 0, ∃ K₂ > 0, ∃ d₁ > 0, ∃ d₂ ≥ d₁,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ∀ ⦃N : ℕ⦄,
        c₁ * δ ^ (-1 / β) ≤ (N : ℝ) → (N : ℝ) ≤ c₂ * δ ^ (-1 / β) →
        ENNReal.ofReal (C₁ * (N : ℝ) ^ (-α)) ≤ minGalerkinRadiusL2 r N δ s μ₁ μ₂ p ∧
          minGalerkinRadiusL2 r N δ s μ₁ μ₂ p ≤ ENNReal.ofReal (C₂ * (N : ℝ) ^ (-α)) ∧
          ENNReal.ofReal (K₁ * δ ^ (α / β)) ≤ minGalerkinRadiusL2 r N δ s μ₁ μ₂ p ∧
          minGalerkinRadiusL2 r N δ s μ₁ μ₂ p ≤ ENNReal.ofReal (K₂ * δ ^ (α / β)) ∧
          ∃ n : ℕ, 1 ≤ n ∧ d₁ * δ ^ (-1 / β) ≤ (n : ℝ) ∧ (n : ℝ) ≤ d₂ * δ ^ (-1 / β) ∧
            (hyperbolicCross r n γ).card ≤ N ∧
            algoErrorL2 r s μ₁ μ₂ p δ (hyperbolicCross r n γ)
              (truncationAlgoL2 r (hyperbolicCross r n γ)) ≤ ENNReal.ofReal (K₂ * δ ^ (α / β)) := by
  have hα : 0 < μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2 := by linarith
  have hβ : 0 < μ₁ - invExponent p + 1 / s := by
    linarith [invExponent_le_one hp, show (1 : ℝ) ≤ r by exact_mod_cast hr]
  refine optimality_one_lt_abstract hr hγ1 hα hβ hc₁ hc₂
    (by
      simpa only [show -(μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2) =
          -μ₁ + 2 * (r : ℝ) - 1 / s + 1 / 2 by ring] using
        le_minGalerkinRadiusL2_of_asymptotic_N hr μ₂ hs1 hμ₁ hp hc₁)
    (fun _ _ _ hcard ↦ minGalerkinRadiusL2_le_algoErrorL2 hcard)
    (fun _ _ hd₁ hd₁₂ ↦ algoErrorL2_truncation_of_lt_two hr hs1 hs2 hμ₁ hμ₂ hγ1.le hγ2 hp
      hd₁ hd₁₂)

/-- **Theorem 5.5(b)**: logarithmic-gap bounds on `minGalerkinRadiusL2` for
`1 ≤ s < 2` and `γ = 1`. -/
theorem minGalerkinRadiusL2_order_of_lt_two_eq_one {r : ℕ} (hr : 1 ≤ r) {s μ₁ μ₂ : ℝ}
    (hs1 : 1 ≤ s) (hs2 : s < 2) (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁)
    (hμ₂ : μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2 ≤ μ₂) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    let α := μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2
    let β := μ₁ - invExponent p + 1 / s
    ∃ δ₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C₁ > 0, ∃ C₂ > 0, ∃ K₁ > 0, ∃ K₂ > 0, ∃ d₁ > 0, ∃ d₂ ≥ d₁,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ∀ ⦃N : ℕ⦄, (N : ℝ) ∈
        Set.Icc (c₁ * δ ^ (-1 / β) * Real.log (1 / δ)) (c₂ * δ ^ (-1 / β) * Real.log (1 / δ)) →
        ENNReal.ofReal (C₁ * (N : ℝ) ^ (-α)) ≤ minGalerkinRadiusL2 r N δ s μ₁ μ₂ p ∧
          (2 ≤ N ∧ 0 < Real.log (N : ℝ)) ∧
          minGalerkinRadiusL2 r N δ s μ₁ μ₂ p ≤
            ENNReal.ofReal (C₂ * ((N : ℝ) / Real.log (N : ℝ)) ^ (-α)) ∧
          ENNReal.ofReal (K₁ * δ ^ (α / β) * Real.log (1 / δ) ^ (-α)) ≤
            minGalerkinRadiusL2 r N δ s μ₁ μ₂ p ∧
          minGalerkinRadiusL2 r N δ s μ₁ μ₂ p ≤ ENNReal.ofReal (K₂ * δ ^ (α / β)) ∧
          ∃ n : ℕ, 1 ≤ n ∧ d₁ * δ ^ (-1 / β) ≤ (n : ℝ) ∧ (n : ℝ) ≤ d₂ * δ ^ (-1 / β) ∧
            (hyperbolicCross r n 1).card ≤ N ∧
            algoErrorL2 r s μ₁ μ₂ p δ (hyperbolicCross r n 1)
              (truncationAlgoL2 r (hyperbolicCross r n 1)) ≤ ENNReal.ofReal (K₂ * δ ^ (α / β)) := by
  have hα : 0 < μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2 := by linarith
  have hβ : 0 < μ₁ - invExponent p + 1 / s := by
    linarith [invExponent_le_one hp, show (1 : ℝ) ≤ r by exact_mod_cast hr]
  have hγ2 : (1 : ℝ) ≤ μ₂ / (μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2) := (one_le_div hα).mpr hμ₂
  refine optimality_eq_one_abstract hr hα hβ hc₁ hc₂
    (by
      simpa only [show -(μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2) =
          -μ₁ + 2 * (r : ℝ) - 1 / s + 1 / 2 by ring] using
        le_minGalerkinRadiusL2_of_asymptotic_N hr μ₂ hs1 hμ₁ hp hc₁)
    (fun _ _ _ hcard ↦ minGalerkinRadiusL2_le_algoErrorL2 hcard)
    (fun _ _ hd₁ hd₁₂ ↦ algoErrorL2_truncation_of_lt_two hr hs1 hs2 hμ₁ hμ₂ le_rfl hγ2 hp
      hd₁ hd₁₂)

/-! ### 4. `(0, r)` Optimality -/

/-- **Theorem 5.6(a)**: order-optimality of `minGalerkinRadiusYC` and
truncation realization `truncationAlgoYC` for `N ≍ δ ^ (-1 / (μ₂ - invExponent p + 1 / s))` and
`1 < γ < (μ₁ + 1 / s - 3 / 2) / (μ₂ - 2 * r + 1 / s - 3 / 2)`. -/
theorem minGalerkinRadiusYC_order_of_one_lt {r : ℕ} (hr : 1 ≤ r) {s μ₁ μ₂ γ : ℝ} (hs : 1 ≤ s)
    (hμ₂ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ₂) (hμ₁ : μ₂ - 2 * (r : ℝ) < μ₁) (hγ1 : 1 < γ)
    (hγ2 : γ < (μ₁ + 1 / s - 3 / 2) / (μ₂ - 2 * (r : ℝ) + 1 / s - 3 / 2))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    let α := μ₂ - 2 * (r : ℝ) + 1 / s - 3 / 2
    let β := μ₂ - invExponent p + 1 / s
    ∃ δ₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C₁ > 0, ∃ C₂ > 0, ∃ K₁ > 0, ∃ K₂ > 0, ∃ d₁ > 0, ∃ d₂ ≥ d₁,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ∀ ⦃N : ℕ⦄,
        c₁ * δ ^ (-1 / β) ≤ (N : ℝ) → (N : ℝ) ≤ c₂ * δ ^ (-1 / β) →
        ENNReal.ofReal (C₁ * (N : ℝ) ^ (-α)) ≤ minGalerkinRadiusYC r N δ s μ₁ μ₂ p ∧
          minGalerkinRadiusYC r N δ s μ₁ μ₂ p ≤ ENNReal.ofReal (C₂ * (N : ℝ) ^ (-α)) ∧
          ENNReal.ofReal (K₁ * δ ^ (α / β)) ≤ minGalerkinRadiusYC r N δ s μ₁ μ₂ p ∧
          minGalerkinRadiusYC r N δ s μ₁ μ₂ p ≤ ENNReal.ofReal (K₂ * δ ^ (α / β)) ∧
          ∃ n : ℕ, 1 ≤ n ∧ d₁ * δ ^ (-1 / β) ≤ (n : ℝ) ∧ (n : ℝ) ≤ d₂ * δ ^ (-1 / β) ∧
            (hyperbolicCrossY r n γ).card ≤ N ∧
            algoErrorYC r s μ₁ μ₂ p δ (hyperbolicCrossY r n γ)
              (truncationAlgoYC r (hyperbolicCrossY r n γ)) ≤
                ENNReal.ofReal (K₂ * δ ^ (α / β)) := by
  simpa only [minGalerkinRadiusYC_eq_swap, algoErrorYC_truncationAlgoYC_eq,
    card_hyperbolicCrossY] using
    minGalerkinRadiusC_order_of_one_lt hr hs hμ₂ hμ₁ hγ1 hγ2 hp hc₁ hc₂

/-- **Theorem 5.6(b)**: logarithmic-gap bounds on `minGalerkinRadiusYC` for
`γ = 1`. -/
theorem minGalerkinRadiusYC_order_of_eq_one {r : ℕ} (hr : 1 ≤ r) {s μ₁ μ₂ : ℝ} (hs : 1 ≤ s)
    (hμ₂ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ₂) (hμ₁ : μ₂ - 2 * (r : ℝ) < μ₁)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    let α := μ₂ - 2 * (r : ℝ) + 1 / s - 3 / 2
    let β := μ₂ - invExponent p + 1 / s
    ∃ δ₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C₁ > 0, ∃ C₂ > 0, ∃ K₁ > 0, ∃ K₂ > 0, ∃ d₁ > 0, ∃ d₂ ≥ d₁,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ∀ ⦃N : ℕ⦄, (N : ℝ) ∈
        Set.Icc (c₁ * δ ^ (-1 / β) * Real.log (1 / δ)) (c₂ * δ ^ (-1 / β) * Real.log (1 / δ)) →
        ENNReal.ofReal (C₁ * (N : ℝ) ^ (-α)) ≤ minGalerkinRadiusYC r N δ s μ₁ μ₂ p ∧
          (2 ≤ N ∧ 0 < Real.log (N : ℝ)) ∧
          minGalerkinRadiusYC r N δ s μ₁ μ₂ p ≤
            ENNReal.ofReal (C₂ * ((N : ℝ) / Real.log (N : ℝ)) ^ (-α)) ∧
          ENNReal.ofReal (K₁ * δ ^ (α / β) * Real.log (1 / δ) ^ (-α)) ≤
            minGalerkinRadiusYC r N δ s μ₁ μ₂ p ∧
          minGalerkinRadiusYC r N δ s μ₁ μ₂ p ≤ ENNReal.ofReal (K₂ * δ ^ (α / β)) ∧
          ∃ n : ℕ, 1 ≤ n ∧ d₁ * δ ^ (-1 / β) ≤ (n : ℝ) ∧ (n : ℝ) ≤ d₂ * δ ^ (-1 / β) ∧
            (hyperbolicCrossY r n 1).card ≤ N ∧
            algoErrorYC r s μ₁ μ₂ p δ (hyperbolicCrossY r n 1)
              (truncationAlgoYC r (hyperbolicCrossY r n 1)) ≤
                ENNReal.ofReal (K₂ * δ ^ (α / β)) := by
  simpa only [minGalerkinRadiusYC_eq_swap, algoErrorYC_truncationAlgoYC_eq,
    card_hyperbolicCrossY] using
    minGalerkinRadiusC_order_of_eq_one hr hs hμ₂ hμ₁ hp hc₁ hc₂

/-- **Theorem 5.7(a)**: order-optimality of `minGalerkinRadiusYL2` for `2 ≤ s`
and `1 < γ < (μ₁ + 1 / s - 1 / 2) / (μ₂ - 2 * r + 1 / s - 1 / 2)`. -/
theorem minGalerkinRadiusYL2_order_of_two_le_one_lt {r : ℕ} (hr : 1 ≤ r) {s μ₁ μ₂ γ : ℝ}
    (hs : 2 ≤ s) (hμ₂ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₂) (hμ₁ : μ₂ - 2 * (r : ℝ) < μ₁)
    (hγ1 : 1 < γ) (hγ2 : γ < (μ₁ + 1 / s - 1 / 2) / (μ₂ - 2 * (r : ℝ) + 1 / s - 1 / 2))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    let α := μ₂ - 2 * (r : ℝ) + 1 / s - 1 / 2
    let β := μ₂ - invExponent p + 1 / s
    ∃ δ₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C₁ > 0, ∃ C₂ > 0, ∃ K₁ > 0, ∃ K₂ > 0, ∃ d₁ > 0, ∃ d₂ ≥ d₁,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ∀ ⦃N : ℕ⦄,
        c₁ * δ ^ (-1 / β) ≤ (N : ℝ) → (N : ℝ) ≤ c₂ * δ ^ (-1 / β) →
        ENNReal.ofReal (C₁ * (N : ℝ) ^ (-α)) ≤ minGalerkinRadiusYL2 r N δ s μ₁ μ₂ p ∧
          minGalerkinRadiusYL2 r N δ s μ₁ μ₂ p ≤ ENNReal.ofReal (C₂ * (N : ℝ) ^ (-α)) ∧
          ENNReal.ofReal (K₁ * δ ^ (α / β)) ≤ minGalerkinRadiusYL2 r N δ s μ₁ μ₂ p ∧
          minGalerkinRadiusYL2 r N δ s μ₁ μ₂ p ≤ ENNReal.ofReal (K₂ * δ ^ (α / β)) ∧
          ∃ n : ℕ, 1 ≤ n ∧ d₁ * δ ^ (-1 / β) ≤ (n : ℝ) ∧ (n : ℝ) ≤ d₂ * δ ^ (-1 / β) ∧
            (hyperbolicCrossY r n γ).card ≤ N ∧
            algoErrorYL2 r s μ₁ μ₂ p δ (hyperbolicCrossY r n γ)
              (truncationAlgoYL2 r (hyperbolicCrossY r n γ)) ≤
                ENNReal.ofReal (K₂ * δ ^ (α / β)) := by
  simpa only [minGalerkinRadiusYL2_eq_swap, algoErrorYL2_truncationAlgoYL2_eq,
    card_hyperbolicCrossY] using
    minGalerkinRadiusL2_order_of_two_le_one_lt hr hs hμ₂ hμ₁ hγ1 hγ2 hp hc₁ hc₂

/-- **Theorem 5.7(b)**: logarithmic-gap bounds on `minGalerkinRadiusYL2` for
`2 ≤ s` and `γ = 1`. -/
theorem minGalerkinRadiusYL2_order_of_two_le_eq_one {r : ℕ} (hr : 1 ≤ r) {s μ₁ μ₂ : ℝ} (hs : 2 ≤ s)
    (hμ₂ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₂) (hμ₁ : μ₂ - 2 * (r : ℝ) < μ₁)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    let α := μ₂ - 2 * (r : ℝ) + 1 / s - 1 / 2
    let β := μ₂ - invExponent p + 1 / s
    ∃ δ₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C₁ > 0, ∃ C₂ > 0, ∃ K₁ > 0, ∃ K₂ > 0, ∃ d₁ > 0, ∃ d₂ ≥ d₁,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ∀ ⦃N : ℕ⦄, (N : ℝ) ∈
        Set.Icc (c₁ * δ ^ (-1 / β) * Real.log (1 / δ)) (c₂ * δ ^ (-1 / β) * Real.log (1 / δ)) →
        ENNReal.ofReal (C₁ * (N : ℝ) ^ (-α)) ≤ minGalerkinRadiusYL2 r N δ s μ₁ μ₂ p ∧
          (2 ≤ N ∧ 0 < Real.log (N : ℝ)) ∧
          minGalerkinRadiusYL2 r N δ s μ₁ μ₂ p ≤
            ENNReal.ofReal (C₂ * ((N : ℝ) / Real.log (N : ℝ)) ^ (-α)) ∧
          ENNReal.ofReal (K₁ * δ ^ (α / β) * Real.log (1 / δ) ^ (-α)) ≤
            minGalerkinRadiusYL2 r N δ s μ₁ μ₂ p ∧
          minGalerkinRadiusYL2 r N δ s μ₁ μ₂ p ≤ ENNReal.ofReal (K₂ * δ ^ (α / β)) ∧
          ∃ n : ℕ, 1 ≤ n ∧ d₁ * δ ^ (-1 / β) ≤ (n : ℝ) ∧ (n : ℝ) ≤ d₂ * δ ^ (-1 / β) ∧
            (hyperbolicCrossY r n 1).card ≤ N ∧
            algoErrorYL2 r s μ₁ μ₂ p δ (hyperbolicCrossY r n 1)
              (truncationAlgoYL2 r (hyperbolicCrossY r n 1)) ≤
                ENNReal.ofReal (K₂ * δ ^ (α / β)) := by
  simpa only [minGalerkinRadiusYL2_eq_swap, algoErrorYL2_truncationAlgoYL2_eq,
    card_hyperbolicCrossY] using
    minGalerkinRadiusL2_order_of_two_le_eq_one hr hs hμ₂ hμ₁ hp hc₁ hc₂

/-- **Theorem 5.8(a)**: order-optimality of `minGalerkinRadiusYL2` for
`1 ≤ s < 2` and `1 < γ ≤ μ₁ / (μ₂ - 2 * r + 1 / s - 1 / 2)`. -/
theorem minGalerkinRadiusYL2_order_of_lt_two_one_lt {r : ℕ} (hr : 1 ≤ r) {s μ₁ μ₂ γ : ℝ}
    (hs1 : 1 ≤ s) (hs2 : s < 2) (hμ₂ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₂)
    (hμ₁ : μ₂ - 2 * (r : ℝ) + 1 / s - 1 / 2 ≤ μ₁) (hγ1 : 1 < γ)
    (hγ2 : γ ≤ μ₁ / (μ₂ - 2 * (r : ℝ) + 1 / s - 1 / 2)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    let α := μ₂ - 2 * (r : ℝ) + 1 / s - 1 / 2
    let β := μ₂ - invExponent p + 1 / s
    ∃ δ₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C₁ > 0, ∃ C₂ > 0, ∃ K₁ > 0, ∃ K₂ > 0, ∃ d₁ > 0, ∃ d₂ ≥ d₁,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ∀ ⦃N : ℕ⦄,
        c₁ * δ ^ (-1 / β) ≤ (N : ℝ) → (N : ℝ) ≤ c₂ * δ ^ (-1 / β) →
        ENNReal.ofReal (C₁ * (N : ℝ) ^ (-α)) ≤ minGalerkinRadiusYL2 r N δ s μ₁ μ₂ p ∧
          minGalerkinRadiusYL2 r N δ s μ₁ μ₂ p ≤ ENNReal.ofReal (C₂ * (N : ℝ) ^ (-α)) ∧
          ENNReal.ofReal (K₁ * δ ^ (α / β)) ≤ minGalerkinRadiusYL2 r N δ s μ₁ μ₂ p ∧
          minGalerkinRadiusYL2 r N δ s μ₁ μ₂ p ≤ ENNReal.ofReal (K₂ * δ ^ (α / β)) ∧
          ∃ n : ℕ, 1 ≤ n ∧ d₁ * δ ^ (-1 / β) ≤ (n : ℝ) ∧ (n : ℝ) ≤ d₂ * δ ^ (-1 / β) ∧
            (hyperbolicCrossY r n γ).card ≤ N ∧
            algoErrorYL2 r s μ₁ μ₂ p δ (hyperbolicCrossY r n γ)
              (truncationAlgoYL2 r (hyperbolicCrossY r n γ)) ≤
                ENNReal.ofReal (K₂ * δ ^ (α / β)) := by
  simpa only [minGalerkinRadiusYL2_eq_swap, algoErrorYL2_truncationAlgoYL2_eq,
    card_hyperbolicCrossY] using
    minGalerkinRadiusL2_order_of_lt_two_one_lt hr hs1 hs2 hμ₂ hμ₁ hγ1 hγ2 hp hc₁ hc₂

/-- **Theorem 5.8(b)**: logarithmic-gap bounds on `minGalerkinRadiusYL2`
for `1 ≤ s < 2` and `γ = 1`. -/
theorem minGalerkinRadiusYL2_order_of_lt_two_eq_one {r : ℕ} (hr : 1 ≤ r) {s μ₁ μ₂ : ℝ}
    (hs1 : 1 ≤ s) (hs2 : s < 2) (hμ₂ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₂)
    (hμ₁ : μ₂ - 2 * (r : ℝ) + 1 / s - 1 / 2 ≤ μ₁) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    let α := μ₂ - 2 * (r : ℝ) + 1 / s - 1 / 2
    let β := μ₂ - invExponent p + 1 / s
    ∃ δ₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C₁ > 0, ∃ C₂ > 0, ∃ K₁ > 0, ∃ K₂ > 0, ∃ d₁ > 0, ∃ d₂ ≥ d₁,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ∀ ⦃N : ℕ⦄, (N : ℝ) ∈
        Set.Icc (c₁ * δ ^ (-1 / β) * Real.log (1 / δ)) (c₂ * δ ^ (-1 / β) * Real.log (1 / δ)) →
        ENNReal.ofReal (C₁ * (N : ℝ) ^ (-α)) ≤ minGalerkinRadiusYL2 r N δ s μ₁ μ₂ p ∧
          (2 ≤ N ∧ 0 < Real.log (N : ℝ)) ∧
          minGalerkinRadiusYL2 r N δ s μ₁ μ₂ p ≤
            ENNReal.ofReal (C₂ * ((N : ℝ) / Real.log (N : ℝ)) ^ (-α)) ∧
          ENNReal.ofReal (K₁ * δ ^ (α / β) * Real.log (1 / δ) ^ (-α)) ≤
            minGalerkinRadiusYL2 r N δ s μ₁ μ₂ p ∧
          minGalerkinRadiusYL2 r N δ s μ₁ μ₂ p ≤ ENNReal.ofReal (K₂ * δ ^ (α / β)) ∧
          ∃ n : ℕ, 1 ≤ n ∧ d₁ * δ ^ (-1 / β) ≤ (n : ℝ) ∧ (n : ℝ) ≤ d₂ * δ ^ (-1 / β) ∧
            (hyperbolicCrossY r n 1).card ≤ N ∧
            algoErrorYL2 r s μ₁ μ₂ p δ (hyperbolicCrossY r n 1)
              (truncationAlgoYL2 r (hyperbolicCrossY r n 1)) ≤
                ENNReal.ofReal (K₂ * δ ^ (α / β)) := by
  simpa only [minGalerkinRadiusYL2_eq_swap, algoErrorYL2_truncationAlgoYL2_eq,
    card_hyperbolicCrossY] using
    minGalerkinRadiusL2_order_of_lt_two_eq_one hr hs1 hs2 hμ₂ hμ₁ hp hc₁ hc₂

/-! ### 5. Joint Non-Vacuity Verification on Concrete Intended Domain -/

/-- Joint intended-domain non-vacuity: at `r = 1, s = 2, p = 2, μ₁ = 4, μ₂ = 4, γ = 3 / 2`,
both `(1, 0)` and `(0, 1)` minimal Galerkin radii in `C(Q)` and `L²(Q)` are strictly positive and
finite (`0 < R < ⊤`) for small `δ` and `N = ⌈δ ^ (-1 / 4)⌉₊`, matching the sharp rates `δ^(1/4)`
and `δ^(1/2)`. -/
theorem exists_order_optimal_galerkin_witness :
    ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧ δ < 1 ∧ 1 ≤ N ∧
      0 < minGalerkinRadiusC 1 N δ 2 4 4 2 ∧ minGalerkinRadiusC 1 N δ 2 4 4 2 < ⊤ ∧
      0 < minGalerkinRadiusYC 1 N δ 2 4 4 2 ∧ minGalerkinRadiusYC 1 N δ 2 4 4 2 < ⊤ ∧
      0 < minGalerkinRadiusL2 1 N δ 2 4 4 2 ∧ minGalerkinRadiusL2 1 N δ 2 4 4 2 < ⊤ ∧
      0 < minGalerkinRadiusYL2 1 N δ 2 4 4 2 ∧ minGalerkinRadiusYL2 1 N δ 2 4 4 2 < ⊤ := by
  obtain ⟨δ₁, ⟨hδ₁_pos, hδ₁_lt⟩, _, _, _, _, K₁C, hK₁C, K₂C, hK₂C, _, _, _, _, hC⟩ :=
    minGalerkinRadiusC_order_of_one_lt (r := 1) le_rfl (s := 2) (μ₁ := 4) (μ₂ := 4)
      (γ := 3 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (p := 2) (by norm_num) (c₁ := 1) (c₂ := 2) zero_lt_one (by norm_num)
  obtain ⟨δ₂, ⟨hδ₂_pos, _⟩, _, _, _, _, K₁L, hK₁L, K₂L, hK₂L, _, _, _, _, hL⟩ :=
    minGalerkinRadiusL2_order_of_two_le_one_lt (r := 1) le_rfl (s := 2) (μ₁ := 4) (μ₂ := 4)
      (γ := 3 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (p := 2) (by norm_num) (c₁ := 1) (c₂ := 2) zero_lt_one (by norm_num)
  let δ := min δ₁ δ₂
  have hδ0 : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt hδ₁_lt
  have hinv2 : invExponent (2 : ℝ≥0∞) = 1 / 2 := by
    rw [invExponent_of_ne_top ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]; norm_num
  have hβ : (4 : ℝ) - invExponent (2 : ℝ≥0∞) + 1 / 2 = 4 := by rw [hinv2]; norm_num
  have hX1 : 1 ≤ δ ^ (-1 / (4 : ℝ)) :=
    (Real.one_lt_rpow_of_pos_of_lt_one_of_neg hδ0 hδ1 (by norm_num)).le
  let N := ⌈δ ^ (-1 / (4 : ℝ))⌉₊
  have hN1 : 1 ≤ N := Nat.one_le_cast.mp (hX1.trans (Nat.le_ceil _))
  have hN_lo : 1 * δ ^ (-1 / (4 : ℝ)) ≤ (N : ℝ) := by simpa only [one_mul] using Nat.le_ceil _
  have hN_hi : (N : ℝ) ≤ 2 * δ ^ (-1 / (4 : ℝ)) :=
    (Nat.ceil_lt_add_one (zero_le_one.trans hX1)).le.trans (by linarith)
  obtain ⟨_, _, hC_lo, hC_hi, _⟩ := hC hδ0 (min_le_left _ _) (by rwa [hβ]) (by rwa [hβ])
  obtain ⟨_, _, hL_lo, hL_hi, _⟩ := hL hδ0 (min_le_right _ _) (by rwa [hβ]) (by rwa [hβ])
  have hC_pos : 0 < minGalerkinRadiusC 1 N δ 2 4 4 2 :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (mul_pos hK₁C (Real.rpow_pos_of_pos hδ0 _))) hC_lo
  have hC_lt : minGalerkinRadiusC 1 N δ 2 4 4 2 < ⊤ :=
    lt_of_le_of_lt hC_hi ENNReal.ofReal_lt_top
  have hL_pos : 0 < minGalerkinRadiusL2 1 N δ 2 4 4 2 :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (mul_pos hK₁L (Real.rpow_pos_of_pos hδ0 _))) hL_lo
  have hL_lt : minGalerkinRadiusL2 1 N δ 2 4 4 2 < ⊤ :=
    lt_of_le_of_lt hL_hi ENNReal.ofReal_lt_top
  refine ⟨δ, N, hδ0, hδ1, hN1, hC_pos, hC_lt, ?_, ?_, hL_pos, hL_lt, ?_, ?_⟩
  · simpa only [minGalerkinRadiusYC_eq_swap] using hC_pos
  · simpa only [minGalerkinRadiusYC_eq_swap] using hC_lt
  · simpa only [minGalerkinRadiusYL2_eq_swap] using hL_pos
  · simpa only [minGalerkinRadiusYL2_eq_swap] using hL_lt

end Papers.arxiv_2309_05425
