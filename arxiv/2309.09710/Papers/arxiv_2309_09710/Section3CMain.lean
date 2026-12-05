module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. V. Semenova, S. G. Solodky, "About
   optimization of methods for mixed derivatives of bivariate functions", arXiv:2309.09710,
   https://arxiv.org/abs/2309.09710v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_09710/README.md.
-/

public import Papers.arxiv_2309_09710.Section3CApprox
public import Papers.arxiv_2309_09710.Section3CPert

/-!
# Section 3 (Part 3): Balanced Error Rates in $C(Q)$ (Theorem 3.3, Remark 3.4) and Galerkin Bridge

Formalizes Theorem 3.3 and Remark 3.4 of Y. V. Semenova and
S. G. Solodky, *About optimization of methods for mixed derivatives of bivariate functions*
(`main.tex`, `arXiv:2309.09710v1`, lines 1116–1184), combining
the approximation bounds of Lemma 3.1 (`Section3CApprox`) and the perturbation bounds of Lemma 3.2
(`Section3CPert`) under balanced discretization parameters $n \asymp (\delta / \ln^\beta(1/\delta))
^{-1/(\mu - 1/p + 1/s)}$. Also establishes the Galerkin upper-bound bridge connecting `hcTruncC`
to `algorithmErrorC` and `minimalGalerkinRadiusC` for Section 4.

## Main declarations

* **Theorem 3.3**:
  - `theorem_th2_eq` (Case I: $r_1 = r_2$, $\gamma = 1$).
  - `theorem_th2_succ_one`, `theorem_th2_succ_reg`, `theorem_th2_succ_crit3`,
    `theorem_th2_succ_crit2` (Case II: $r_1 = r_2 + 1$).
  - `theorem_th2_gt_succ_reg`, `theorem_th2_gt_succ_crit13`,
    `theorem_th2_gt_succ_crit2` (Case III: $r_1 > r_2 + 1$).
* **Remark 3.4**: `remark_rem3_special_case` ($r_1 = 1$, $p = s = 2$).
* **Galerkin upper-bound bridge**: `hcTruncC_algorithmError_le`,
  `minimalGalerkinRadiusC_le_of_hcTruncC`.

## Source correspondence

* `main.tex`, Theorem 3.3 `\label{Th2}` (lines 1116–1175) and
  Remark 3.4 `\label{Rem3}` (lines 1179–1184).

## Formalization notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2309_09710

/-! ### 1. Master Balancing Algebra for Hyperbolic-Cross Discretization -/

private lemma toReal_inv_le_one_of_one_le {p : ENNReal} (hp : 1 ≤ p) :
    (p⁻¹).toReal ≤ 1 := by
  by_cases htop : p = ⊤
  · subst htop; simp
  · simpa using ENNReal.toReal_mono ENNReal.one_ne_top
      ((ENNReal.inv_le_inv.mpr hp).trans_eq inv_one)

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr two_pos)
  rw [Real.log_inv] at h
  linarith

private lemma log_le_sqrt_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 := Real.log_le_sub_one_of_pos hsq
  have h2 : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx.le
  linarith

/-- For any $\beta \in \mathbb{R}$ and $c_1 > 0, \alpha > 0$, for sufficiently small $\delta > 0$
we have $1/\delta \ge 2$, $\delta / (\ln(1/\delta))^\beta \le \min(1/2, (c_1/2)^\alpha)$, and
$|\ln(\delta / (\ln(1/\delta))^\beta)|$ controlled so that any $n$ in the balanced range satisfies
$n \ge 2$ and $\ln n \le C_{\mathrm{log}} \ln(1/\delta)$. -/
private lemma exists_delta_threshold (α β c₁ c₂ : ℝ) (hα : 0 < α) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ δ₀ > 0, δ₀ < 1 ∧ ∃ C_log > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      2 ≤ 1 / δ ∧
      0 < Real.log (1 / δ) ∧
      0 < δ / (Real.log (1 / δ)) ^ β ∧
      (∀ n : ℝ,
        c₁ * (δ / (Real.log (1 / δ)) ^ β) ^ (-(1 / α)) ≤ n →
        n ≤ c₂ * (δ / (Real.log (1 / δ)) ^ β) ^ (-(1 / α)) →
        2 ≤ n ∧ Real.log n ≤ C_log * Real.log (1 / δ)) := by
  set M := max (2 : ℝ) ((2 / c₁) ^ α)
  have hM_ge2 : 2 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by linarith
  -- Choose T ≥ 4 large enough that for x ≥ T, x / (log x)^(-β) ≥ M.
  -- If β ≥ 0, (log x)^β ≥ (log 2)^β, so δ / (log(1/δ))^β = (1 / (x * (log x)^β)).
  -- More uniformly: for x ≥ 4, log x ≥ log 4 = 2 log 2 ≥ 1!
  have hlog4_ge1 : (1 : ℝ) ≤ Real.log 4 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]; push_cast; linarith [half_le_log_two]
  set K := max (0 : ℝ) (-β)
  have hK_nn : 0 ≤ K := le_max_left _ _
  -- When x ≥ 4, log x ≥ 1, so (log x)^(-β) ≤ (log x)^K.
  -- Also log x ≤ 2 * x^(1 / (2 * (K + 1))):
  set m : ℕ := Nat.ceil K + 1
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hm_ge : K ≤ (m : ℝ) := by
    have h1 : K ≤ (Nat.ceil K : ℝ) := Nat.le_ceil K
    dsimp [m]; push_cast; linarith
  -- For u > 0, log u ≤ u: specifically log (x ^ (1 / (2 * m))) ≤ x ^ (1 / (2 * m)),
  -- so log x = 2 * m * log (x ^ (1 / (2 * m))) ≤ 2 * m * x ^ (1 / (2 * m)).
  -- Wait: then (log x)^m ≤ (2 * m)^m * x^(1/2), so x / (log x)^m ≥ x^(1/2) / (2 * m)^m!
  set B := (2 * (m : ℝ)) ^ m
  have hB_pos : 0 < B := by positivity
  set T := max (4 : ℝ) ((M * B) ^ 2)
  have hT_ge4 : 4 ≤ T := le_max_left _ _
  have hT_pos : 0 < T := by linarith
  set δ₀ := 1 / T
  have hδ₀_pos : 0 < δ₀ := one_div_pos.mpr hT_pos
  have hδ₀_lt1 : δ₀ < 1 := by
    rw [ div_lt_one hT_pos ]; linarith
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₂
  set C_log := |Real.log c₂| + (1 + |β|) / α + 1
  have hC_log_pos : 0 < C_log := by
    dsimp [C_log]
    have : 0 ≤ (1 + |β|) / α := div_nonneg (by positivity) hα.le
    linarith [abs_nonneg (Real.log c₂)]
  refine ⟨δ₀, hδ₀_pos, hδ₀_lt1, C_log, hC_log_pos, fun δ hδ_pos hδ_le ↦ ?_⟩
  set x := 1 / δ
  have hx_geT : T ≤ x := by
    dsimp [x, δ₀] at hδ_le ⊢
    exact (one_div_le_one_div_of_le hδ_pos hδ_le).trans_eq' (one_div_one_div T)
  have hx_ge4 : 4 ≤ x := hT_ge4.trans hx_geT
  have hx_ge2 : 2 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_ge1 : 1 ≤ Real.log x := hlog4_ge1.trans (Real.log_le_log (by norm_num) hx_ge4)
  have hlogx_pos : 0 < Real.log x := by linarith
  set q := δ / (Real.log x) ^ β
  have hq_pos : 0 < q := div_pos hδ_pos (Real.rpow_pos_of_pos hlogx_pos β)
  -- Show q ≤ 1 / M, i.e., M ≤ 1 / q = x * (Real.log x) ^ β
  have h1q_eq : 1 / q = x * (Real.log x) ^ β := by
    dsimp [q, x]
    field_simp [hδ_pos.ne', (Real.rpow_pos_of_pos hlogx_pos β).ne']
  have hlogx_pow_le : (Real.log x) ^ (-β) ≤ B * Real.sqrt x := by
    have hle_m : (Real.log x) ^ (-β) ≤ (Real.log x) ^ (m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hlogx_ge1 (le_trans (le_max_right 0 (-β)) hm_ge)
    have h_root_pos : 0 < x ^ (1 / (2 * (m : ℝ))) := Real.rpow_pos_of_pos hx_pos _
    have hlog_root : Real.log (x ^ (1 / (2 * (m : ℝ)))) ≤ x ^ (1 / (2 * (m : ℝ))) :=
      (Real.log_le_sub_one_of_pos h_root_pos).trans (by linarith)
    have hlog_bound : Real.log x ≤ 2 * (m : ℝ) * x ^ (1 / (2 * (m : ℝ))) := by
      rw [Real.log_rpow hx_pos] at hlog_root
      have h2m_pos : 0 < 2 * (m : ℝ) := by positivity
      have := (mul_le_mul_iff_of_pos_left h2m_pos).mpr hlog_root
      calc Real.log x = 2 * (m : ℝ) * (1 / (2 * (m : ℝ)) * Real.log x) := by
              field_simp [h2m_pos.ne']
        _ ≤ 2 * (m : ℝ) * x ^ (1 / (2 * (m : ℝ))) := this
    have hpow_m : (Real.log x) ^ m ≤ (2 * (m : ℝ)) ^ m * (x ^ (1 / (2 * (m : ℝ)))) ^ m :=
      ( pow_le_pow_left₀ hlogx_pos.le hlog_bound m ).trans_eq (mul_pow _ _ _)
    have hroot_m : (x ^ (1 / (2 * (m : ℝ)))) ^ m = Real.sqrt x := by
      rw [← Real.rpow_natCast _ m, ← Real.rpow_mul hx_pos.le]
      have hexp : 1 / (2 * (m : ℝ)) * (m : ℝ) = 1 / 2 := by field_simp [hm_pos.ne']
      rw [hexp, Real.sqrt_eq_rpow]
    rw [Real.rpow_natCast] at hle_m
    exact hle_m.trans (hpow_m.trans_eq (by rw [hroot_m]))
  have hM_le_1q : M ≤ 1 / q := by
    rw [h1q_eq]
    have hsqrt_ge : M * B ≤ Real.sqrt x := by
      have hMB_nn : 0 ≤ M * B := by positivity
      have hsq : (M * B) ^ 2 ≤ x := (le_max_right 4 ((M * B) ^ 2)).trans hx_geT
      exact (Real.le_sqrt hMB_nn hx_pos.le).mpr hsq
    have hx_ge : M * B * Real.sqrt x ≤ x := by
      calc M * B * Real.sqrt x ≤ Real.sqrt x * Real.sqrt x :=
            mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg x)
        _ = x := Real.mul_self_sqrt hx_pos.le
    have hlog_ge : M * (Real.log x) ^ (-β) ≤ x :=
      (mul_le_mul_of_nonneg_left hlogx_pow_le hM_pos.le).trans
        (by simpa [mul_assoc] using hx_ge)
    have hpos_neg : 0 < (Real.log x) ^ (-β) := Real.rpow_pos_of_pos hlogx_pos _
    calc M = M * (Real.log x) ^ (-β) * (Real.log x) ^ β := by
            rw [mul_assoc, ← Real.rpow_add hlogx_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      _ ≤ x * (Real.log x) ^ β := mul_le_mul_of_nonneg_right hlog_ge (by positivity)
  refine ⟨hx_ge2, hlogx_pos, hq_pos, fun n hn_lo hn_hi ↦ ?_⟩
  have hq_inv_ge : M ≤ q ^ (-1 : ℝ) := by
    rwa [Real.rpow_neg_one, ← one_div]
  have hq_pow_ge : 2 / c₁ ≤ q ^ (-(1 / α)) := by
    have h1 : (2 / c₁) ^ α ≤ 1 / q := (le_max_right 2 ((2 / c₁) ^ α)).trans hM_le_1q
    have h2 := Real.rpow_le_rpow (by positivity) h1 (one_div_nonneg.mpr hα.le)
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hα.ne', Real.rpow_one] at h2
    have h3 : (1 / q) ^ (1 / α) = q ^ (-(1 / α)) := by
      rw [one_div, Real.inv_rpow hq_pos.le, Real.rpow_neg hq_pos.le]
    rwa [h3] at h2
  have hn_ge2 : 2 ≤ n := by
    have h1 : 2 ≤ c₁ * q ^ (-(1 / α)) := by
      calc (2 : ℝ) = c₁ * (2 / c₁) := by field_simp [hc₁.ne']
        _ ≤ c₁ * q ^ (-(1 / α)) := mul_le_mul_of_nonneg_left hq_pow_ge hc₁.le
    exact h1.trans hn_lo
  have hn_pos : 0 < n := by linarith
  have hlogn_le : Real.log n ≤ C_log * Real.log x := by
    have hle1 : Real.log n ≤ Real.log (c₂ * q ^ (-(1 / α))) :=
      Real.log_le_log hn_pos hn_hi
    rw [Real.log_mul hc₂_pos.ne' (Real.rpow_pos_of_pos hq_pos _).ne',
      Real.log_rpow hq_pos] at hle1
    have hlogq : Real.log q = -Real.log x - β * Real.log (Real.log x) := by
      dsimp [q]
      rw [Real.log_div hδ_pos.ne' (Real.rpow_pos_of_pos hlogx_pos β).ne',
        Real.log_rpow hlogx_pos]
      have hlogδ : Real.log δ = -Real.log x := by
        dsimp [x]; rw [one_div, Real.log_inv, neg_neg]
      linarith
    have hloglog_nn : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlogx_ge1
    have hloglog_le : Real.log (Real.log x) ≤ Real.log x :=
      (Real.log_le_sub_one_of_pos hlogx_pos).trans (by linarith)
    have hprod_le : -(1 / α) * Real.log q ≤ (1 + |β|) / α * Real.log x := by
      rw [hlogq]
      have h1 : -(1 / α) * (-Real.log x - β * Real.log (Real.log x)) =
          (Real.log x + β * Real.log (Real.log x)) / α := by ring
      rw [h1, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hα.le
      have habs : β * Real.log (Real.log x) ≤ |β| * Real.log x := by
        calc β * Real.log (Real.log x) ≤ |β| * Real.log (Real.log x) :=
              mul_le_mul_of_nonneg_right (le_abs_self β) hloglog_nn
          _ ≤ |β| * Real.log x := mul_le_mul_of_nonneg_left hloglog_le (abs_nonneg β)
      linarith
    have hc2_le : Real.log c₂ ≤ |Real.log c₂| * Real.log x := by
      calc Real.log c₂ ≤ |Real.log c₂| := le_abs_self _
        _ ≤ |Real.log c₂| * Real.log x := le_mul_of_one_le_right (abs_nonneg _) hlogx_ge1
    calc Real.log n ≤ Real.log c₂ + -(1 / α) * Real.log q := hle1
      _ ≤ |Real.log c₂| * Real.log x + (1 + |β|) / α * Real.log x := add_le_add hc2_le hprod_le
      _ ≤ C_log * Real.log x := by
          dsimp [C_log]; nlinarith
  exact ⟨hn_ge2, hlogn_le⟩

/-- Master balancing inequality combining an approximation bound
$C_{\mathrm{app}} n^{-(\mu - 2r_1 + 1/s - 3/2)} (\ln n)^{\eta_1}$ (for $\|f\|_{s,\mu} \le 1$) and a
perturbation bound $C_{\mathrm{pert}} \delta n^{2r_1 - 1/p + 3/2} (\ln n)^{\eta_2}$ when
$n \asymp (\delta / (\ln(1/\delta))^\beta)^{-1/\alpha}$ with $\alpha = \mu - 1/p + 1/s$,
$\eta_1 \ge 0$, $\eta_2 \ge 0$, and $\max(\eta_1, \beta + \eta_2) \le \theta$. -/
private lemma master_balance_bound {r₁ r₂ : ℕ} {s μ γ : ℝ} {p : ENNReal}
    {c₁ c₂ β η₁ η₂ θ : ℝ}
    (hr₁ : 1 ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ)
    (hp : 1 ≤ p) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂)
    (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂) (hθ₁ : η₁ ≤ θ) (hθ₂ : β + η₂ ≤ θ)
    (happ : ∃ C₁ > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      ‖mixedDerivC r₁ r₂ f - hcTruncC r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ≤
        C₁ * mixedSmoothNorm s μ f * n ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2) *
          (Real.log n) ^ η₁)
    (hpert : ∃ C₂ > 0, ∀ (n : ℝ), 2 ≤ n → ∀ (δ : ℝ), 0 ≤ δ →
      ∀ (f : L2Square) (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
      ‖hcTruncC r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
          hcTruncC r₁ r₂ n γ fδ‖ ≤
        C₂ * δ * n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal + 3 / 2) * (Real.log n) ^ η₂) :
    ∃ δ₀ > 0, δ₀ < 1 ∧ ∃ c > 0, ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ →
      ∀ (n : ℝ),
        c₁ * (δ / (Real.log (1 / δ)) ^ β) ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) ≤ n →
        n ≤ c₂ * (δ / (Real.log (1 / δ)) ^ β) ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) →
        ∀ (f : L2Square), InMixedSmoothBall s μ f →
        ∀ (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
          ‖mixedDerivC r₁ r₂ f - hcTruncC r₁ r₂ n γ fδ‖ ≤
            c * (δ / (Real.log (1 / δ)) ^ β) ^
              ((μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2) / (μ - (p⁻¹).toReal + 1 / s)) *
              (Real.log (1 / δ)) ^ θ := by
  have hr₁_cast : (1 : ℝ) ≤ r₁ := by exact_mod_cast hr₁
  have hinv_le : (p⁻¹).toReal ≤ 1 := toReal_inv_le_one_of_one_le hp
  set α := μ - (p⁻¹).toReal + 1 / s
  set A := μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2
  set B := 2 * (r₁ : ℝ) - (p⁻¹).toReal + 3 / 2
  have hA_pos : 0 < A := by dsimp [A]; linarith
  have hB_pos : 0 < B := by dsimp [B]; linarith
  have hAB : A + B = α := by dsimp [A, B, α]; ring
  have hα_pos : 0 < α := by linarith
  obtain ⟨C₁, hC₁, hbd₁⟩ := happ
  obtain ⟨C₂, hC₂, hbd₂⟩ := hpert
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt1, C_log, hC_log, hthresh⟩ :=
    exists_delta_threshold α β c₁ c₂ hα_pos hc₁ hc₂
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₂
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K₁ := C₁ * c₁ ^ (-A) * C_log ^ η₁ * (max 1 ((Real.log 2) ^ (η₁ - θ)))
  set K₂ := C₂ * c₂ ^ B * C_log ^ η₂ * (max 1 ((Real.log 2) ^ (β + η₂ - θ)))
  refine ⟨δ₀, hδ₀_pos, hδ₀_lt1, K₁ + K₂, by positivity,
    fun δ hδ_pos hδ_le n hn_lo hn_hi f hf fδ hfδ ↦ ?_⟩
  obtain ⟨hx_ge2, hlogx_pos, hq_pos, hn_props⟩ := hthresh δ hδ_pos hδ_le
  obtain ⟨hn_ge2, hlogn_le⟩ := hn_props n hn_lo hn_hi
  obtain ⟨hf_mem, hf_norm⟩ := (inMixedSmoothBall_def s μ f).mp hf
  set L := Real.log (1 / δ)
  set q := δ / L ^ β
  have hL_ge : Real.log 2 ≤ L := Real.log_le_log two_pos hx_ge2
  have hlogn_nn : 0 ≤ Real.log n := (Real.log_pos one_lt_two).le.trans
    (Real.log_le_log two_pos hn_ge2)
  -- Upgrade L^e to max 1 ((log 2)^(e - θ)) * L^θ whenever e ≤ θ
  have hL_up : ∀ e : ℝ, e ≤ θ → L ^ e ≤ max 1 ((Real.log 2) ^ (e - θ)) * L ^ θ := by
    intro e he
    have hdiff_np : e - θ ≤ 0 := by linarith
    have h1 : L ^ (e - θ) ≤ (Real.log 2) ^ (e - θ) :=
      Real.rpow_le_rpow_of_nonpos hlog2_pos hL_ge hdiff_np
    have h2 : L ^ (e - θ) ≤ max 1 ((Real.log 2) ^ (e - θ)) := h1.trans (le_max_right _ _)
    calc L ^ e = L ^ (e - θ) * L ^ θ := by
            rw [← Real.rpow_add hlogx_pos, sub_add_cancel]
      _ ≤ max 1 ((Real.log 2) ^ (e - θ)) * L ^ θ :=
            mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hlogx_pos.le θ)
  -- Approximation term bound
  have hterm₁ :
      ‖mixedDerivC r₁ r₂ f - hcTruncC r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ≤
        K₁ * q ^ (A / α) * L ^ θ := by
    have h1 := hbd₁ n hn_ge2 f hf_mem
    have hexpA : -μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2 = -A := by dsimp [A]; ring
    rw [hexpA] at h1
    have hn_rpow : n ^ (-A) ≤ c₁ ^ (-A) * q ^ (A / α) := by
      have hpos_lo : 0 < c₁ * q ^ (-(1 / α)) := by positivity
      have hle := Real.rpow_le_rpow_of_nonpos hpos_lo hn_lo (neg_nonpos.mpr hA_pos.le)
      rw [Real.mul_rpow hc₁.le (by positivity), ← Real.rpow_mul hq_pos.le] at hle
      have he : -(1 / α) * (-A) = A / α := by ring
      rwa [he] at hle
    have hlog_η₁ : (Real.log n) ^ η₁ ≤ C_log ^ η₁ * L ^ η₁ := by
      calc (Real.log n) ^ η₁ ≤ (C_log * L) ^ η₁ := Real.rpow_le_rpow hlogn_nn hlogn_le hη₁
        _ = C_log ^ η₁ * L ^ η₁ := Real.mul_rpow hC_log.le hlogx_pos.le
    calc ‖mixedDerivC r₁ r₂ f - hcTruncC r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖
        ≤ C₁ * mixedSmoothNorm s μ f * n ^ (-A) * (Real.log n) ^ η₁ := h1
      _ ≤ C₁ * 1 * (c₁ ^ (-A) * q ^ (A / α)) * (C_log ^ η₁ * L ^ η₁) := by
            gcongr
      _ = C₁ * c₁ ^ (-A) * C_log ^ η₁ * q ^ (A / α) * L ^ η₁ := by ring
      _ ≤ C₁ * c₁ ^ (-A) * C_log ^ η₁ * q ^ (A / α) *
            (max 1 ((Real.log 2) ^ (η₁ - θ)) * L ^ θ) :=
            mul_le_mul_of_nonneg_left (hL_up η₁ hθ₁) (by positivity)
      _ = K₁ * q ^ (A / α) * L ^ θ := by dsimp [K₁]; ring
  -- Perturbation term bound
  have hterm₂ :
      ‖hcTruncC r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
          hcTruncC r₁ r₂ n γ fδ‖ ≤
        K₂ * q ^ (A / α) * L ^ θ := by
    have h2 := hbd₂ n hn_ge2 δ hδ_pos.le f fδ hfδ
    have hn_rpow : n ^ B ≤ c₂ ^ B * q ^ (-(B / α)) := by
      have hn_pos : 0 < n := by linarith
      have hle := Real.rpow_le_rpow hn_pos.le hn_hi hB_pos.le
      rw [Real.mul_rpow hc₂_pos.le (by positivity), ← Real.rpow_mul hq_pos.le] at hle
      have he : -(1 / α) * B = -(B / α) := by ring
      rwa [he] at hle
    have hlog_η₂ : (Real.log n) ^ η₂ ≤ C_log ^ η₂ * L ^ η₂ := by
      calc (Real.log n) ^ η₂ ≤ (C_log * L) ^ η₂ := Real.rpow_le_rpow hlogn_nn hlogn_le hη₂
        _ = C_log ^ η₂ * L ^ η₂ := Real.mul_rpow hC_log.le hlogx_pos.le
    have hδ_eq : δ = q * L ^ β := by
      dsimp [q]; exact (div_mul_cancel₀ δ (Real.rpow_pos_of_pos hlogx_pos β).ne').symm
    have hq_comb : q * q ^ (-(B / α)) = q ^ (A / α) := by
      conv_lhs => lhs; rw [← Real.rpow_one q]
      rw [← Real.rpow_add hq_pos]
      congr 1
      have : 1 + -(B / α) = (α - B) / α := by field_simp [hα_pos.ne']; ring
      have hαB : α - B = A := by linarith [hAB]
      rw [this, hαB]
    have hL_comb : L ^ β * L ^ η₂ = L ^ (β + η₂) := (Real.rpow_add hlogx_pos β η₂).symm
    calc ‖hcTruncC r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
            hcTruncC r₁ r₂ n γ fδ‖
        ≤ C₂ * δ * n ^ B * (Real.log n) ^ η₂ := h2
      _ ≤ C₂ * δ * (c₂ ^ B * q ^ (-(B / α))) * (C_log ^ η₂ * L ^ η₂) := by
            gcongr
      _ = C₂ * c₂ ^ B * C_log ^ η₂ * (q * q ^ (-(B / α))) * (L ^ β * L ^ η₂) := by
            conv_lhs => lhs; lhs; rhs; rw [hδ_eq]
            ring
      _ = C₂ * c₂ ^ B * C_log ^ η₂ * q ^ (A / α) * L ^ (β + η₂) := by
            rw [hq_comb, hL_comb]
      _ ≤ C₂ * c₂ ^ B * C_log ^ η₂ * q ^ (A / α) *
            (max 1 ((Real.log 2) ^ (β + η₂ - θ)) * L ^ θ) :=
            mul_le_mul_of_nonneg_left (hL_up (β + η₂) hθ₂) (by positivity)
      _ = K₂ * q ^ (A / α) * L ^ θ := by dsimp [K₂]; ring
  -- Triangle inequality
  have htri :
      ‖mixedDerivC r₁ r₂ f - hcTruncC r₁ r₂ n γ fδ‖ ≤
        ‖mixedDerivC r₁ r₂ f - hcTruncC r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ +
          ‖hcTruncC r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
            hcTruncC r₁ r₂ n γ fδ‖ := by
    simpa using norm_sub_le_norm_sub_add_norm_sub
      (mixedDerivC r₁ r₂ f)
      (hcTruncC r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2))
      (hcTruncC r₁ r₂ n γ fδ)
  calc ‖mixedDerivC r₁ r₂ f - hcTruncC r₁ r₂ n γ fδ‖
      ≤ K₁ * q ^ (A / α) * L ^ θ + K₂ * q ^ (A / α) * L ^ θ :=
        htri.trans (add_le_add hterm₁ hterm₂)
    _ = (K₁ + K₂) * q ^ (A / α) * L ^ θ := by ring

private lemma lift_approx_rpow_zero {r₁ r₂ : ℕ} {s μ γ : ℝ}
    (h : ∃ C₁ > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      ‖mixedDerivC r₁ r₂ f - hcTruncC r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ≤
        C₁ * mixedSmoothNorm s μ f * n ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2)) :
    ∃ C₁ > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      ‖mixedDerivC r₁ r₂ f - hcTruncC r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ≤
        C₁ * mixedSmoothNorm s μ f * n ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2) *
          (Real.log n) ^ (0 : ℝ) := by
  obtain ⟨C₁, hC₁, hbd⟩ := h
  exact ⟨C₁, hC₁, fun n hn f hf ↦ by simpa [Real.rpow_zero] using hbd n hn f hf⟩

private lemma lift_approx_rpow_one {r₁ r₂ : ℕ} {s μ γ : ℝ}
    (h : ∃ C₁ > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      ‖mixedDerivC r₁ r₂ f - hcTruncC r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ≤
        C₁ * mixedSmoothNorm s μ f * n ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2) * Real.log n) :
    ∃ C₁ > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      ‖mixedDerivC r₁ r₂ f - hcTruncC r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ≤
        C₁ * mixedSmoothNorm s μ f * n ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2) *
          (Real.log n) ^ (1 : ℝ) := by
  obtain ⟨C₁, hC₁, hbd⟩ := h
  exact ⟨C₁, hC₁, fun n hn f hf ↦ by simpa [Real.rpow_one] using hbd n hn f hf⟩

private lemma lift_pert_rpow_zero {r₁ r₂ : ℕ} {γ : ℝ} {p : ENNReal}
    (h : ∃ C₂ > 0, ∀ (n : ℝ), 2 ≤ n → ∀ (δ : ℝ), 0 ≤ δ →
      ∀ (f : L2Square) (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
      ‖hcTruncC r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
          hcTruncC r₁ r₂ n γ fδ‖ ≤
        C₂ * δ * n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal + 3 / 2)) :
    ∃ C₂ > 0, ∀ (n : ℝ), 2 ≤ n → ∀ (δ : ℝ), 0 ≤ δ →
      ∀ (f : L2Square) (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
      ‖hcTruncC r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
          hcTruncC r₁ r₂ n γ fδ‖ ≤
        C₂ * δ * n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal + 3 / 2) * (Real.log n) ^ (0 : ℝ) := by
  obtain ⟨C₂, hC₂, hbd⟩ := h
  exact ⟨C₂, hC₂, fun n hn δ hδ f fδ hfδ ↦ by simpa [Real.rpow_zero] using hbd n hn δ hδ f fδ hfδ⟩

private lemma lift_pert_rpow_one {r₁ r₂ : ℕ} {γ : ℝ} {p : ENNReal}
    (h : ∃ C₂ > 0, ∀ (n : ℝ), 2 ≤ n → ∀ (δ : ℝ), 0 ≤ δ →
      ∀ (f : L2Square) (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
      ‖hcTruncC r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
          hcTruncC r₁ r₂ n γ fδ‖ ≤
        C₂ * δ * n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal + 3 / 2) * Real.log n) :
    ∃ C₂ > 0, ∀ (n : ℝ), 2 ≤ n → ∀ (δ : ℝ), 0 ≤ δ →
      ∀ (f : L2Square) (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
      ‖hcTruncC r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
          hcTruncC r₁ r₂ n γ fδ‖ ≤
        C₂ * δ * n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal + 3 / 2) * (Real.log n) ^ (1 : ℝ) := by
  obtain ⟨C₂, hC₂, hbd⟩ := h
  exact ⟨C₂, hC₂, fun n hn δ hδ f fδ hfδ ↦ by simpa [Real.rpow_one] using hbd n hn δ hδ f fδ hfδ⟩

/-! ### 2. Theorem 3.3: Balanced $C(Q)$ Error Rates Across All Regimes -/

/-- **Theorem 3.3, Case I**: Balanced $C(Q)$ error bound when $r_1 = r_2 \ge 1$,
$\gamma = 1$, and $n \asymp (\delta / \ln^{1/p - 1/s}(1/\delta))^{-1/(\mu - 1/p + 1/s)}$. -/
theorem theorem_th2_eq {r₁ : ℕ} {s μ c₁ c₂ : ℝ} {p : ENNReal}
    (hs : 1 ≤ s) (hr₁ : 1 ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ)
    (hp : 1 ≤ p) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ δ₀ > 0, δ₀ < 1 ∧ ∃ c > 0, ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ →
      ∀ (n : ℝ),
        c₁ * (δ / (Real.log (1 / δ)) ^ ((p⁻¹).toReal - 1 / s)) ^
          (-(1 / (μ - (p⁻¹).toReal + 1 / s))) ≤ n →
        n ≤ c₂ * (δ / (Real.log (1 / δ)) ^ ((p⁻¹).toReal - 1 / s)) ^
          (-(1 / (μ - (p⁻¹).toReal + 1 / s))) →
        ∀ (f : L2Square), InMixedSmoothBall s μ f →
        ∀ (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
          ‖mixedDerivC r₁ r₁ f - hcTruncC r₁ r₁ n 1 fδ‖ ≤
            c * (δ * (Real.log (1 / δ)) ^ (1 / s - (p⁻¹).toReal)) ^
              ((μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2) / (μ - (p⁻¹).toReal + 1 / s)) *
              (Real.log (1 / δ)) ^ (2 - 1 / s) := by
  have hs_pos : 0 < s := by linarith
  have h1s : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs_pos.le
  have hinv_le : (p⁻¹).toReal ≤ 1 := toReal_inv_le_one_of_one_le hp
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt1, c, hc_pos, hbd⟩ :=
    master_balance_bound (r₁ := r₁) (r₂ := r₁) (γ := 1)
      (β := (p⁻¹).toReal - 1 / s) (η₁ := 2 - 1 / s) (η₂ := 2 - (p⁻¹).toReal) (θ := 2 - 1 / s)
      hr₁ hμ hp hc₁ hc₂ (by linarith) (by linarith) le_rfl (by linarith)
      (lemma_boundErrHCC_eq hs hr₁ hμ)
      (lemma_boundPertHCC_eq_one hr₁ hp)
  refine ⟨δ₀, hδ₀_pos, hδ₀_lt1, c, hc_pos, fun δ hδ_pos hδ_le n hn_lo hn_hi f hf fδ hfδ ↦ ?_⟩
  have hlog_pos : 0 < Real.log (1 / δ) := by
    have hgt1 : 1 < 1 / δ := (one_lt_div hδ_pos).mpr (hδ_le.trans_lt hδ₀_lt1)
    exact Real.log_pos hgt1
  have hdiv_eq : δ / (Real.log (1 / δ)) ^ ((p⁻¹).toReal - 1 / s) =
      δ * (Real.log (1 / δ)) ^ (1 / s - (p⁻¹).toReal) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hlog_pos.le]
    congr 2; ring
  rw [← hdiv_eq]
  exact hbd δ hδ_pos hδ_le n hn_lo hn_hi f hf fδ hfδ

/-- **Theorem 3.3, Case IIa**: Balanced $C(Q)$ error bound when $r_1 = r_2 + 1$,
$\gamma = 1$, and $n \asymp \delta^{-1/(\mu - 1/p + 1/s)}$. -/
theorem theorem_th2_succ_one {r₁ r₂ : ℕ} {s μ c₁ c₂ : ℝ} {p : ENNReal}
    (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂) (hr : r₁ = r₂ + 1) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ)
    (hp : 1 ≤ p) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ δ₀ > 0, δ₀ < 1 ∧ ∃ c > 0, ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ →
      ∀ (n : ℝ),
        c₁ * δ ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) ≤ n →
        n ≤ c₂ * δ ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) →
        ∀ (f : L2Square), InMixedSmoothBall s μ f →
        ∀ (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
          ‖mixedDerivC r₁ r₂ f - hcTruncC r₁ r₂ n 1 fδ‖ ≤
            c * δ ^ ((μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2) / (μ - (p⁻¹).toReal + 1 / s)) *
              Real.log (1 / δ) := by
  have hr₁ : 1 ≤ r₁ := by omega
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt1, c, hc_pos, hbd⟩ :=
    master_balance_bound (r₁ := r₁) (r₂ := r₂) (γ := 1)
      (β := 0) (η₁ := 1) (η₂ := 1) (θ := 1)
      hr₁ hμ hp hc₁ hc₂ zero_le_one zero_le_one le_rfl (by norm_num)
      (lift_approx_rpow_one (lemma_boundErrHCC_succ_one hs hr₂ hr hμ))
      (lift_pert_rpow_one (lemma_boundPertHCC_succ_one hr₂ hr hp))
  refine ⟨δ₀, hδ₀_pos, hδ₀_lt1, c, hc_pos, fun δ hδ_pos hδ_le n hn_lo hn_hi f hf fδ hfδ ↦ ?_⟩
  simpa [Real.rpow_zero, div_one, Real.rpow_one] using
    hbd δ hδ_pos hδ_le n (by simpa [Real.rpow_zero, div_one] using hn_lo)
      (by simpa [Real.rpow_zero, div_one] using hn_hi) f hf fδ hfδ

/-- **Theorem 3.3, Case IIb**: Balanced $C(Q)$ error bound when $r_1 = r_2 + 1$,
$\gamma \in (1, \gamma_{C, 12}) \cup (\gamma_{C, 12}, \gamma_{C, 13})$, and
$n \asymp \delta^{-1/(\mu - 1/p + 1/s)}$. -/
theorem theorem_th2_succ_reg {r₁ r₂ : ℕ} {s μ γ c₁ c₂ : ℝ} {p : ENNReal}
    (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂) (hr : r₁ = r₂ + 1) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ)
    (hp : 1 ≤ p)
    (hγ : (1 < γ ∧ γ < γC₁₂ r₁ s μ) ∨ (γC₁₂ r₁ s μ < γ ∧ γ < γC₁₃ r₁ s μ))
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ δ₀ > 0, δ₀ < 1 ∧ ∃ c > 0, ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ →
      ∀ (n : ℝ),
        c₁ * δ ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) ≤ n →
        n ≤ c₂ * δ ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) →
        ∀ (f : L2Square), InMixedSmoothBall s μ f →
        ∀ (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
          ‖mixedDerivC r₁ r₂ f - hcTruncC r₁ r₂ n γ fδ‖ ≤
            c * δ ^ ((μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2) / (μ - (p⁻¹).toReal + 1 / s)) := by
  have hr₁ : 1 ≤ r₁ := by omega
  have hγ_gt1 : 1 < γ := by
    rcases hγ with h | h
    · exact h.1
    · exact (γC₁₂_lt_γC₁₃ hμ).1.trans h.1
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt1, c, hc_pos, hbd⟩ :=
    master_balance_bound (r₁ := r₁) (r₂ := r₂) (γ := γ)
      (β := 0) (η₁ := 0) (η₂ := 0) (θ := 0)
      hr₁ hμ hp hc₁ hc₂ le_rfl le_rfl le_rfl (by norm_num)
      (lift_approx_rpow_zero (lemma_boundErrHCC_succ_reg hs hr₂ hr hμ hγ))
      (lift_pert_rpow_zero (lemma_boundPertHCC_succ_gt hr₂ hr hp hγ_gt1))
  refine ⟨δ₀, hδ₀_pos, hδ₀_lt1, c, hc_pos, fun δ hδ_pos hδ_le n hn_lo hn_hi f hf fδ hfδ ↦ ?_⟩
  simpa [Real.rpow_zero, div_one] using
    hbd δ hδ_pos hδ_le n (by simpa [Real.rpow_zero, div_one] using hn_lo)
      (by simpa [Real.rpow_zero, div_one] using hn_hi) f hf fδ hfδ

/-- **Theorem 3.3, Case IIc**: Balanced $C(Q)$ error bound when $r_1 = r_2 + 1$,
$\gamma = \gamma_{C, 13}$, and $n \asymp (\delta / \ln(1/\delta))^{-1/(\mu - 1/p + 1/s)}$. -/
theorem theorem_th2_succ_crit3 {r₁ r₂ : ℕ} {s μ c₁ c₂ : ℝ} {p : ENNReal}
    (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂) (hr : r₁ = r₂ + 1) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ)
    (hp : 1 ≤ p) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ δ₀ > 0, δ₀ < 1 ∧ ∃ c > 0, ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ →
      ∀ (n : ℝ),
        c₁ * (δ / Real.log (1 / δ)) ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) ≤ n →
        n ≤ c₂ * (δ / Real.log (1 / δ)) ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) →
        ∀ (f : L2Square), InMixedSmoothBall s μ f →
        ∀ (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
          ‖mixedDerivC r₁ r₂ f - hcTruncC r₁ r₂ n (γC₁₃ r₁ s μ) fδ‖ ≤
            c * (δ / Real.log (1 / δ)) ^
              ((μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2) / (μ - (p⁻¹).toReal + 1 / s)) *
              Real.log (1 / δ) := by
  have hr₁ : 1 ≤ r₁ := by omega
  have hγ_gt1 : 1 < γC₁₃ r₁ s μ := (γC₁₂_lt_γC₁₃ hμ).1.trans (γC₁₂_lt_γC₁₃ hμ).2
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt1, c, hc_pos, hbd⟩ :=
    master_balance_bound (r₁ := r₁) (r₂ := r₂) (γ := γC₁₃ r₁ s μ)
      (β := 1) (η₁ := 1) (η₂ := 0) (θ := 1)
      hr₁ hμ hp hc₁ hc₂ zero_le_one le_rfl le_rfl (by norm_num)
      (lift_approx_rpow_one (lemma_boundErrHCC_succ_crit3 hs hr₂ hr hμ))
      (lift_pert_rpow_zero (lemma_boundPertHCC_succ_gt hr₂ hr hp hγ_gt1))
  refine ⟨δ₀, hδ₀_pos, hδ₀_lt1, c, hc_pos, fun δ hδ_pos hδ_le n hn_lo hn_hi f hf fδ hfδ ↦ ?_⟩
  simpa [Real.rpow_one] using
    hbd δ hδ_pos hδ_le n (by simpa [Real.rpow_one] using hn_lo)
      (by simpa [Real.rpow_one] using hn_hi) f hf fδ hfδ

/-- **Theorem 3.3, Case IId**: Balanced $C(Q)$ error bound when $r_1 = r_2 + 1$,
$\gamma = \gamma_{C, 12}$, and
$n \asymp (\delta / \ln^{1 - 1/s}(1/\delta))^{-1/(\mu - 1/p + 1/s)}$. -/
theorem theorem_th2_succ_crit2 {r₁ r₂ : ℕ} {s μ c₁ c₂ : ℝ} {p : ENNReal}
    (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂) (hr : r₁ = r₂ + 1) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ)
    (hp : 1 ≤ p) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ δ₀ > 0, δ₀ < 1 ∧ ∃ c > 0, ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ →
      ∀ (n : ℝ),
        c₁ * (δ / (Real.log (1 / δ)) ^ (1 - 1 / s)) ^
          (-(1 / (μ - (p⁻¹).toReal + 1 / s))) ≤ n →
        n ≤ c₂ * (δ / (Real.log (1 / δ)) ^ (1 - 1 / s)) ^
          (-(1 / (μ - (p⁻¹).toReal + 1 / s))) →
        ∀ (f : L2Square), InMixedSmoothBall s μ f →
        ∀ (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
          ‖mixedDerivC r₁ r₂ f - hcTruncC r₁ r₂ n (γC₁₂ r₁ s μ) fδ‖ ≤
            c * (δ / (Real.log (1 / δ)) ^ (1 - 1 / s)) ^
              ((μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2) / (μ - (p⁻¹).toReal + 1 / s)) *
              (Real.log (1 / δ)) ^ (1 - 1 / s) := by
  have hr₁ : 1 ≤ r₁ := by omega
  have hs_pos : 0 < s := by linarith
  have h1s : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs_pos.le
  have hγ_gt1 : 1 < γC₁₂ r₁ s μ := (γC₁₂_lt_γC₁₃ hμ).1
  exact master_balance_bound (r₁ := r₁) (r₂ := r₂) (γ := γC₁₂ r₁ s μ)
    (β := 1 - 1 / s) (η₁ := 1 - 1 / s) (η₂ := 0) (θ := 1 - 1 / s)
    hr₁ hμ hp hc₁ hc₂ (by linarith) le_rfl le_rfl (by linarith)
    (lemma_boundErrHCC_succ_crit2 hs hr₂ hr hμ)
    (lift_pert_rpow_zero (lemma_boundPertHCC_succ_gt hr₂ hr hp hγ_gt1))

/-- **Theorem 3.3, Case IIIa**: Balanced $C(Q)$ error bound when $r_2 + 1 < r_1$,
$\gamma \in [1, \gamma_{C, 1}) \cup (\gamma_{C, 1}, \gamma_{C, 2}) \cup
(\gamma_{C, 2}, \gamma_{C, 3})$, and $n \asymp \delta^{-1/(\mu - 1/p + 1/s)}$. -/
theorem theorem_th2_gt_succ_reg {r₁ r₂ : ℕ} {s μ γ c₁ c₂ : ℝ} {p : ENNReal}
    (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂) (hr : r₂ + 1 < r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ)
    (hp : 1 ≤ p)
    (hγ : (1 ≤ γ ∧ γ < γC₁ r₁ r₂ s μ) ∨
      (γC₁ r₁ r₂ s μ < γ ∧ γ < γC₂ r₁ r₂ s μ) ∨
      (γC₂ r₁ r₂ s μ < γ ∧ γ < γC₃ r₁ r₂ s μ))
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ δ₀ > 0, δ₀ < 1 ∧ ∃ c > 0, ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ →
      ∀ (n : ℝ),
        c₁ * δ ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) ≤ n →
        n ≤ c₂ * δ ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) →
        ∀ (f : L2Square), InMixedSmoothBall s μ f →
        ∀ (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
          ‖mixedDerivC r₁ r₂ f - hcTruncC r₁ r₂ n γ fδ‖ ≤
            c * δ ^ ((μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2) / (μ - (p⁻¹).toReal + 1 / s)) := by
  have hr₁ : 1 ≤ r₁ := by omega
  obtain ⟨hc1_gt, h12_lt, _⟩ := γC₁_lt_γC₂_lt_γC₃ hr hμ
  have hγ_ge1 : 1 ≤ γ := by
    rcases hγ with h | h | h
    · exact h.1
    · exact (hc1_gt.trans h.1).le
    · exact ((hc1_gt.trans h12_lt).trans h.1).le
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt1, c, hc_pos, hbd⟩ :=
    master_balance_bound (r₁ := r₁) (r₂ := r₂) (γ := γ)
      (β := 0) (η₁ := 0) (η₂ := 0) (θ := 0)
      hr₁ hμ hp hc₁ hc₂ le_rfl le_rfl le_rfl (by norm_num)
      (lift_approx_rpow_zero (lemma_boundErrHCC_gt_succ_reg hs hr₂ hr hμ hγ))
      (lift_pert_rpow_zero (lemma_boundPertHCC_gt_succ hr₂ hr hp hγ_ge1))
  refine ⟨δ₀, hδ₀_pos, hδ₀_lt1, c, hc_pos, fun δ hδ_pos hδ_le n hn_lo hn_hi f hf fδ hfδ ↦ ?_⟩
  simpa [Real.rpow_zero, div_one] using
    hbd δ hδ_pos hδ_le n (by simpa [Real.rpow_zero, div_one] using hn_lo)
      (by simpa [Real.rpow_zero, div_one] using hn_hi) f hf fδ hfδ

/-- **Theorem 3.3, Case IIIb**: Balanced $C(Q)$ error bound when $r_2 + 1 < r_1$,
$\gamma \in \{\gamma_{C, 1}, \gamma_{C, 3}\}$, and
$n \asymp (\delta / \ln(1/\delta))^{-1/(\mu - 1/p + 1/s)}$. -/
theorem theorem_th2_gt_succ_crit13 {r₁ r₂ : ℕ} {s μ γ c₁ c₂ : ℝ} {p : ENNReal}
    (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂) (hr : r₂ + 1 < r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ)
    (hp : 1 ≤ p) (hγ : γ = γC₁ r₁ r₂ s μ ∨ γ = γC₃ r₁ r₂ s μ)
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ δ₀ > 0, δ₀ < 1 ∧ ∃ c > 0, ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ →
      ∀ (n : ℝ),
        c₁ * (δ / Real.log (1 / δ)) ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) ≤ n →
        n ≤ c₂ * (δ / Real.log (1 / δ)) ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) →
        ∀ (f : L2Square), InMixedSmoothBall s μ f →
        ∀ (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
          ‖mixedDerivC r₁ r₂ f - hcTruncC r₁ r₂ n γ fδ‖ ≤
            c * (δ / Real.log (1 / δ)) ^
              ((μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2) / (μ - (p⁻¹).toReal + 1 / s)) *
              Real.log (1 / δ) := by
  have hr₁ : 1 ≤ r₁ := by omega
  obtain ⟨hc1_gt, h12_lt, h23_lt⟩ := γC₁_lt_γC₂_lt_γC₃ hr hμ
  have hγ_ge1 : 1 ≤ γ := by
    rcases hγ with rfl | rfl
    · exact hc1_gt.le
    · exact ((hc1_gt.trans h12_lt).trans h23_lt).le
  have happ_raw : ∃ C₁ > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      ‖mixedDerivC r₁ r₂ f - hcTruncC r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ≤
        C₁ * mixedSmoothNorm s μ f * n ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2) * Real.log n := by
    rcases hγ with rfl | rfl
    · exact lemma_boundErrHCC_gt_succ_crit1 hs hr₂ hr hμ
    · exact lemma_boundErrHCC_gt_succ_crit3 hs hr₂ hr hμ
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt1, c, hc_pos, hbd⟩ :=
    master_balance_bound (r₁ := r₁) (r₂ := r₂) (γ := γ)
      (β := 1) (η₁ := 1) (η₂ := 0) (θ := 1)
      hr₁ hμ hp hc₁ hc₂ zero_le_one le_rfl le_rfl (by norm_num)
      (lift_approx_rpow_one happ_raw)
      (lift_pert_rpow_zero (lemma_boundPertHCC_gt_succ hr₂ hr hp hγ_ge1))
  refine ⟨δ₀, hδ₀_pos, hδ₀_lt1, c, hc_pos, fun δ hδ_pos hδ_le n hn_lo hn_hi f hf fδ hfδ ↦ ?_⟩
  simpa [Real.rpow_one] using
    hbd δ hδ_pos hδ_le n (by simpa [Real.rpow_one] using hn_lo)
      (by simpa [Real.rpow_one] using hn_hi) f hf fδ hfδ

/-- **Theorem 3.3, Case IIIc**: Balanced $C(Q)$ error bound when $r_2 + 1 < r_1$,
$\gamma = \gamma_{C, 2}$, and
$n \asymp (\delta / \ln^{1 - 1/s}(1/\delta))^{-1/(\mu - 1/p + 1/s)}$. -/
theorem theorem_th2_gt_succ_crit2 {r₁ r₂ : ℕ} {s μ c₁ c₂ : ℝ} {p : ENNReal}
    (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂) (hr : r₂ + 1 < r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ)
    (hp : 1 ≤ p) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ δ₀ > 0, δ₀ < 1 ∧ ∃ c > 0, ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ →
      ∀ (n : ℝ),
        c₁ * (δ / (Real.log (1 / δ)) ^ (1 - 1 / s)) ^
          (-(1 / (μ - (p⁻¹).toReal + 1 / s))) ≤ n →
        n ≤ c₂ * (δ / (Real.log (1 / δ)) ^ (1 - 1 / s)) ^
          (-(1 / (μ - (p⁻¹).toReal + 1 / s))) →
        ∀ (f : L2Square), InMixedSmoothBall s μ f →
        ∀ (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
          ‖mixedDerivC r₁ r₂ f - hcTruncC r₁ r₂ n (γC₂ r₁ r₂ s μ) fδ‖ ≤
            c * (δ / (Real.log (1 / δ)) ^ (1 - 1 / s)) ^
              ((μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2) / (μ - (p⁻¹).toReal + 1 / s)) *
              (Real.log (1 / δ)) ^ (1 - 1 / s) := by
  have hr₁ : 1 ≤ r₁ := by omega
  have hs_pos : 0 < s := by linarith
  have h1s : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs_pos.le
  obtain ⟨hc1_gt, h12_lt, _⟩ := γC₁_lt_γC₂_lt_γC₃ hr hμ
  have hγ_ge1 : 1 ≤ γC₂ r₁ r₂ s μ := (hc1_gt.trans h12_lt).le
  exact master_balance_bound (r₁ := r₁) (r₂ := r₂) (γ := γC₂ r₁ r₂ s μ)
    (β := 1 - 1 / s) (η₁ := 1 - 1 / s) (η₂ := 0) (θ := 1 - 1 / s)
    hr₁ hμ hp hc₁ hc₂ (by linarith) le_rfl le_rfl (by linarith)
    (lemma_boundErrHCC_gt_succ_crit2 hs hr₂ hr hμ)
    (lift_pert_rpow_zero (lemma_boundPertHCC_gt_succ hr₂ hr hp hγ_ge1))

/-! ### 3. Remark 3.4: Specialization to $r = 1$ and $p = s = 2$ -/

/-- **Remark 3.4**: Specialization of Theorem 3.3 (Case I) to $r_1 = r_2 = 1$,
$p = 2$, $s = 2$, and $\mu > 3$ (the $C(Q)$ convergence threshold $2r_1 - 1/s + 3/2 = 3$). Here
$1/p - 1/s = 0$, so the logarithmic factor inside $n \asymp \delta^{-1/\mu}$ vanishes and the
uniform error rate simplifies to $c \delta^{(\mu - 3)/\mu} \ln^{3/2}(1/\delta)$. -/
theorem remark_rem3_special_case {μ c₁ c₂ : ℝ} (hμ : 3 < μ)
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ δ₀ > 0, δ₀ < 1 ∧ ∃ c > 0, ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ →
      ∀ (n : ℝ),
        c₁ * δ ^ (-(1 / μ)) ≤ n →
        n ≤ c₂ * δ ^ (-(1 / μ)) →
        ∀ (f : L2Square), InMixedSmoothBall 2 μ f →
        ∀ (fδ : ℕ × ℕ → ℝ), IsPerturbedData 2 δ f fδ →
          ‖mixedDerivC 1 1 f - hcTruncC 1 1 n 1 fδ‖ ≤
            c * δ ^ ((μ - 3) / μ) * (Real.log (1 / δ)) ^ (3 / 2 : ℝ) := by
  have hμ' : 2 * ((1 : ℕ) : ℝ) - 1 / (2 : ℝ) + 3 / 2 < μ := by push_cast; linarith
  have hp2 : (1 : ENNReal) ≤ (2 : ENNReal) := one_le_two
  have hinv2 : (((2 : ENNReal)⁻¹).toReal) = 1 / 2 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt1, c, hc_pos, hbd⟩ :=
    theorem_th2_eq (r₁ := 1) (s := 2) (μ := μ) (p := 2)
      (by norm_num) le_rfl hμ' hp2 hc₁ hc₂
  refine ⟨δ₀, hδ₀_pos, hδ₀_lt1, c, hc_pos, fun δ hδ_pos hδ_le n hn_lo hn_hi f hf fδ hfδ ↦ ?_⟩
  have hsub1 : (((2 : ENNReal)⁻¹).toReal) - 1 / (2 : ℝ) = 0 := by rw [hinv2]; ring
  have hsub2 : 1 / (2 : ℝ) - (((2 : ENNReal)⁻¹).toReal) = 0 := by rw [hinv2]; ring
  have hden : μ - (((2 : ENNReal)⁻¹).toReal) + 1 / (2 : ℝ) = μ := by rw [hinv2]; ring
  have hnum : μ - 2 * ((1 : ℕ) : ℝ) + 1 / (2 : ℝ) - 3 / 2 = μ - 3 := by push_cast; ring
  have hlog_exp : (2 : ℝ) - 1 / (2 : ℝ) = 3 / 2 := by norm_num
  have hn_lo' :
      c₁ * (δ / (Real.log (1 / δ)) ^ (((2 : ENNReal)⁻¹).toReal - 1 / (2 : ℝ))) ^
        (-(1 / (μ - (((2 : ENNReal)⁻¹).toReal) + 1 / (2 : ℝ)))) ≤ n := by
    rw [hsub1, hden, Real.rpow_zero, div_one]; exact hn_lo
  have hn_hi' :
      n ≤ c₂ * (δ / (Real.log (1 / δ)) ^ (((2 : ENNReal)⁻¹).toReal - 1 / (2 : ℝ))) ^
        (-(1 / (μ - (((2 : ENNReal)⁻¹).toReal) + 1 / (2 : ℝ)))) := by
    rw [hsub1, hden, Real.rpow_zero, div_one]; exact hn_hi
  have h1 := hbd δ hδ_pos hδ_le n hn_lo' hn_hi' f hf fδ hfδ
  rw [hsub2, hden, hnum, hlog_exp, Real.rpow_zero, mul_one] at h1
  exact h1

/-! ### 4. Galerkin Information Upper-Bound Bridge in $C(Q)$ -/

/-- Upper bound for the worst-case $C(Q)$ algorithm error `algorithmErrorC` of the hyperbolic-cross
truncation algorithm `truncAlgC` deduced from a uniform error bound `E` for `hcTruncC`. -/
theorem hcTruncC_algorithmError_le {r₁ r₂ : ℕ} {s μ : ℝ} {p : ENNReal} {δ n γ E : ℝ}
    (h : ∀ f : L2Square, InMixedSmoothBall s μ f →
      ∀ fδ : ℕ × ℕ → ℝ, IsPerturbedData p δ f fδ →
        ‖mixedDerivC r₁ r₂ f - hcTruncC r₁ r₂ n γ fδ‖ ≤ E) :
    algorithmErrorC r₁ r₂ s μ p δ (Real.hyperbolicCross r₁ r₂ n γ)
      (truncAlgC r₁ r₂ (Real.hyperbolicCross r₁ r₂ n γ)) ≤ ENNReal.ofReal E := by
  refine algorithmErrorC_le_of_forall fun f hf fδ hfδ ↦ ?_
  rw [truncAlgC_infoVec, ← hcTruncC_def]
  exact h f hf fδ hfδ

/-- Upper-bound bridge from a uniform `hcTruncC` error estimate `E` and cardinality bound
`card(Γ_{n, γ}) ≤ N` to the minimal Galerkin radius `minimalGalerkinRadiusC`. -/
theorem minimalGalerkinRadiusC_le_of_hcTruncC {r₁ r₂ N : ℕ} {s μ : ℝ} {p : ENNReal} {δ n γ E : ℝ}
    (hcard : (Real.hyperbolicCross r₁ r₂ n γ).card ≤ N)
    (h : ∀ f : L2Square, InMixedSmoothBall s μ f →
      ∀ fδ : ℕ × ℕ → ℝ, IsPerturbedData p δ f fδ →
        ‖mixedDerivC r₁ r₂ f - hcTruncC r₁ r₂ n γ fδ‖ ≤ E) :
    minimalGalerkinRadiusC r₁ r₂ N s μ p δ ≤ ENNReal.ofReal E :=
  (minimalGalerkinRadiusC_le_algorithmErrorC
    (isAdmissibleDomain_hyperbolicCross r₁ r₂ n γ) hcard
    (truncAlgC r₁ r₂ (Real.hyperbolicCross r₁ r₂ n γ))).trans
    (hcTruncC_algorithmError_le h)

end Papers.arxiv_2309_09710
