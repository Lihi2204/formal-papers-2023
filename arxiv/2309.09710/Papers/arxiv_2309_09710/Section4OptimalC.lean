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

public import Papers.arxiv_2309_09710.Section3CMain
public import Papers.arxiv_2309_09710.Section4Lower

import Mathlib.Analysis.PSeries

/-!
# Section 4 (Part 2): Optimal Galerkin Radius in $C(Q)$ (Theorem 4.2) and Smoothness Threshold

Formalizes Theorem 4.2 of Y. V. Semenova and S. G. Solodky,
*About optimization of methods for mixed derivatives of bivariate functions*
(`main.tex`, `arXiv:2309.09710v1`, lines 1308–1457), establishing
matching two-sided bounds in both $N$ and $\delta$ for the minimal radius of Galerkin information
$R^{(r_1, r_2)}_{N, \delta}(L^\mu_{s, 2}, C, \ell_p)$ across all three order regimes ($r_1 = r_2$,
$r_1 = r_2 + 1$, and $r_1 > r_2 + 1$), together with explicit realization via the hyperbolic-cross
truncation algorithm `truncAlgC`.

Also formalizes a concrete counterexample (`th5_2_printed_smoothness_counterexample`) showing that
the printed smoothness condition $\mu > 2r_1 + 1/2 - 3/s$ in Theorem 4.2 (`main.tex` line 1309)
is insufficient for $C(Q)$ convergence of the mixed-derivative series, whereas the true convergence
threshold is $\mu > 2r_1 - 1/s + 3/2$.

## Main declarations

* **Theorem 4.2**:
  - `theorem_th5_2_eq` (Case I: $r_1 = r_2$, $N \asymp (\delta / \ln^\mu(1/\delta))^{-1/\alpha}$).
  - `theorem_th5_2_succ` (Case II: $r_1 = r_2 + 1$, $N \asymp \delta^{-1/\alpha}$).
  - `theorem_th5_2_gt_succ` (Case III: $r_2 + 1 < r_1$, $N \asymp \delta^{-1/\alpha}$).
* **Printed smoothness-threshold counterexample**: `th5_2_printed_smoothness_counterexample`.
* **Joint-hypothesis non-vacuity witness**: `nonvacuity_mixedSmooth_perturbed_admissible`.

## Source correspondence

* `main.tex`, Theorem 4.2 `\label{Th5.2}` (lines 1308–1457).

## Formalization notes

* In `main.tex` (line 1309), the statement of Theorem 4.2 prints
  $\mu > 2r_1 + 1/2 - 3/s$ instead of $\mu > 2r_1 - 1/s + 3/2$. At $r_1 = r_2 = 1$, $s = 2$,
  $\mu = 2$, the printed inequality $1 < 2$ holds while $3 < 2$ fails, and there exists
  $f \in L^2_{2, 2}(Q)$ with $\|f\|_{2, 2} \le 1$ whose mixed-derivative series diverges in
  $C(Q)$ (`th5_2_printed_smoothness_counterexample`).
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2309_09710

/-! ### 1. Auxiliary Threshold and Positivity Lemmas -/

private lemma toReal_inv_le_one_of_one_le {p : ENNReal} (hp : 1 ≤ p) : (p⁻¹).toReal ≤ 1 := by
  rcases eq_or_ne p ⊤ with rfl | htop
  · simp
  · simpa using ENNReal.toReal_mono ENNReal.one_ne_top
      ((ENNReal.inv_le_inv.mpr hp).trans_eq inv_one)

private lemma one_le_log_four : (1 : ℝ) ≤ Real.log 4 := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr two_pos)
  rw [Real.log_inv] at h
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith

private lemma one_div_ge_of_le_one_div {B δ : ℝ} (hδ : 0 < δ) (h : δ ≤ 1 / B) : B ≤ 1 / δ :=
  (one_div_le_one_div_of_le hδ h).trans_eq' (one_div_one_div B)

private lemma rpow_neg_le_of_le_mul_rpow {N c₂ q α A : ℝ}
    (hN : 0 < N) (hc₂ : 0 < c₂) (hq : 0 < q) (hα : α ≠ 0) (hA : 0 ≤ A)
    (h : N ≤ c₂ * q ^ (-(1 / α))) : c₂ ^ (-A) * q ^ (A / α) ≤ N ^ (-A) := by
  have h1 := Real.rpow_le_rpow_of_nonpos hN h (neg_nonpos.mpr hA)
  rw [Real.mul_rpow hc₂.le (by positivity), ← Real.rpow_mul hq.le] at h1
  rwa [show -(1 / α) * (-A) = A / α by field_simp [hα]] at h1

private lemma tildeC_pos_opt (r₂ : ℕ) (s μ : ℝ) : 0 < tildeC r₂ s μ := by
  rw [tildeC_def]; exact Real.rpow_pos_of_pos (by positivity) _

private lemma overC_pos_opt {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (s μ : ℝ) :
    0 < overC r₁ r₂ s μ := by
  have _ := hr₁; have htc := tildeC_pos_opt r₂ s μ
  have hr₂_pos : (0 : ℝ) < r₂ := Nat.cast_pos.mpr hr₂
  have hf1 : (0 : ℝ) < ((2 * r₂).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hf2 : (0 : ℝ) < (r₁.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hf3 : (0 : ℝ) < (r₂.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [overC_def]; positivity

private lemma tildeC_div_rpow_pos {r₂ : ℕ} (hr₂ : 1 ≤ r₂) (s μ : ℝ) :
    0 < tildeC r₂ s μ / (r₂ : ℝ) ^ μ :=
  div_pos (tildeC_pos_opt r₂ s μ) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hr₂) μ)

private lemma exists_small_delta_rpow_ge {α M : ℝ} (hα : 0 < α) (hM : 0 < M) :
    ∃ δ₀ > 0, δ₀ < 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      2 ≤ 1 / δ ∧ 1 ≤ Real.log (1 / δ) ∧ M ≤ (1 / δ) ^ (1 / α) := by
  set B := max (4 : ℝ) (M ^ α)
  have hB_ge4 : 4 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := by linarith
  refine ⟨1 / B, one_div_pos.mpr hB_pos, by rw [div_lt_one hB_pos]; linarith, fun δ hδ hδ_le ↦ ?_⟩
  have hx_geB : B ≤ 1 / δ := one_div_ge_of_le_one_div hδ hδ_le
  have h2 := Real.rpow_le_rpow (by positivity) ((le_max_right 4 (M ^ α)).trans hx_geB)
    (one_div_nonneg.mpr hα.le)
  rw [← Real.rpow_mul hM.le, mul_one_div_cancel hα.ne', Real.rpow_one] at h2
  exact ⟨by linarith,
    one_le_log_four.trans (Real.log_le_log (by norm_num) (hB_ge4.trans hx_geB)), h2⟩

private lemma exists_small_delta_log_rpow_ge {β M : ℝ} (hβ : 0 < β) (hM : 0 < M) :
    ∃ δ₀ > 0, δ₀ < 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → M ≤ (Real.log (1 / δ)) ^ β := by
  set L₀ := max (2 : ℝ) (M ^ (1 / β))
  set B := max (4 : ℝ) (Real.exp L₀)
  have hB_ge4 : 4 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := by linarith
  refine ⟨1 / B, one_div_pos.mpr hB_pos, by rw [div_lt_one hB_pos]; linarith, fun δ hδ hδ_le ↦ ?_⟩
  have hL_ge : L₀ ≤ Real.log (1 / δ) := (Real.le_log_iff_exp_le (one_div_pos.mpr hδ)).mpr
    ((le_max_right 4 (Real.exp L₀)).trans (one_div_ge_of_le_one_div hδ hδ_le))
  have h2 := Real.rpow_le_rpow (by positivity) ((le_max_right 2 (M ^ (1 / β))).trans hL_ge) hβ.le
  rwa [← Real.rpow_mul hM.le, one_div_mul_cancel hβ.ne', Real.rpow_one] at h2

private lemma exists_small_delta_q_rpow_ge {α β M : ℝ} (hα : 0 < α) (hM : 0 < M) :
    ∃ δ₀ > 0, δ₀ < 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      M ≤ (δ / (Real.log (1 / δ)) ^ β) ^ (-(1 / α)) := by
  set m : ℕ := Nat.ceil (max (0 : ℝ) (-β)) + 1
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hm_ge : -β ≤ (m : ℝ) := by
    have h1 := (le_max_right (0 : ℝ) (-β)).trans (Nat.le_ceil (max (0 : ℝ) (-β)))
    dsimp [m]; push_cast; linarith
  set B := (2 * (m : ℝ)) ^ m
  have hB_pos : 0 < B := by positivity
  set T := max (4 : ℝ) ((M ^ α * B) ^ 2)
  have hT_ge4 : 4 ≤ T := le_max_left _ _
  have hT_pos : 0 < T := by linarith
  refine ⟨1 / T, one_div_pos.mpr hT_pos, by rw [div_lt_one hT_pos]; linarith, fun δ hδ hδ_le ↦ ?_⟩
  set x := 1 / δ
  have hx_geT : T ≤ x := one_div_ge_of_le_one_div hδ hδ_le
  have hx_pos : 0 < x := by linarith
  have hlogx_ge1 : 1 ≤ Real.log x :=
    one_le_log_four.trans (Real.log_le_log (by norm_num) (hT_ge4.trans hx_geT))
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlog_pow : (Real.log x) ^ (-β) ≤ B * Real.sqrt x := by
    have hle_m : (Real.log x) ^ (-β) ≤ (Real.log x) ^ m := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hlogx_ge1 hm_ge
    have hr_pos : 0 < x ^ (1 / (2 * (m : ℝ))) := Real.rpow_pos_of_pos hx_pos _
    have hlog_r := (Real.log_le_sub_one_of_pos hr_pos).trans (by linarith :
      x ^ (1 / (2 * (m : ℝ))) - 1 ≤ x ^ (1 / (2 * (m : ℝ))))
    rw [Real.log_rpow hx_pos] at hlog_r
    have h2m_pos : 0 < 2 * (m : ℝ) := by positivity
    have hlog_bd : Real.log x ≤ 2 * (m : ℝ) * x ^ (1 / (2 * (m : ℝ))) := by
      have := (mul_le_mul_iff_of_pos_left h2m_pos).mpr hlog_r
      rwa [← mul_assoc, mul_one_div_cancel h2m_pos.ne', one_mul] at this
    have h1 := (pow_le_pow_left₀ hlogx_pos.le hlog_bd m).trans_eq (mul_pow _ _ _)
    have h2 : (x ^ (1 / (2 * (m : ℝ)))) ^ m = Real.sqrt x := by
      rw [← Real.rpow_natCast _ m, ← Real.rpow_mul hx_pos.le, Real.sqrt_eq_rpow]
      congr 1; field_simp [hm_pos.ne']
    rw [h2] at h1; exact hle_m.trans h1
  set q := δ / (Real.log x) ^ β
  have hq_pos : 0 < q := div_pos hδ (Real.rpow_pos_of_pos hlogx_pos β)
  have h1q : 1 / q = x * (Real.log x) ^ β := by
    dsimp [q, x]; field_simp [hδ.ne', (Real.rpow_pos_of_pos hlogx_pos β).ne']
  have hMa_le : M ^ α ≤ 1 / q := by
    rw [h1q]
    have hsq := (Real.le_sqrt (by positivity) hx_pos.le).mpr
      ((le_max_right 4 ((M ^ α * B) ^ 2)).trans hx_geT)
    have hxx := (mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg x)).trans_eq
      (Real.mul_self_sqrt hx_pos.le)
    have hlg : M ^ α * (Real.log x) ^ (-β) ≤ x :=
      (mul_le_mul_of_nonneg_left hlog_pow (by positivity)).trans (by simpa [mul_assoc] using hxx)
    calc M ^ α = M ^ α * (Real.log x) ^ (-β) * (Real.log x) ^ β := by
            rw [mul_assoc, ← Real.rpow_add hlogx_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      _ ≤ x * (Real.log x) ^ β := mul_le_mul_of_nonneg_right hlg (by positivity)
  have h2 := Real.rpow_le_rpow (by positivity) hMa_le (one_div_nonneg.mpr hα.le)
  rw [← Real.rpow_mul hM.le, mul_one_div_cancel hα.ne', Real.rpow_one, one_div,
    Real.inv_rpow hq_pos.le, ← Real.rpow_neg hq_pos.le] at h2
  exact h2

/-! ### 2. Theorem 4.2: Optimal Galerkin Radius in $C(Q)$ -/

/-- **Theorem 4.2, Case I**: Matching two-sided bounds in both $N$ and $\delta$
for the minimal radius of Galerkin information $R^{(r_1, r_1)}_{N, \delta}(L^\mu_{s, 2}, C, \ell_p)$
when $r_1 = r_2 \ge 1$, $\mu > 2r_1 - 1/s + 3/2$, and
$N \asymp (\delta / \ln^\mu(1/\delta))^{-1/(\mu - 1/p + 1/s)}$, together with realization by
the hyperbolic-cross truncation algorithm $\mathcal{D}^{(r_1, r_1)}_{n, 1}$ at
$n \asymp (\delta / \ln^{1/p - 1/s}(1/\delta))^{-1/(\mu - 1/p + 1/s)}$. -/
theorem theorem_th5_2_eq {r₁ : ℕ} {s μ c₁ c₂ : ℝ} {p : ENNReal}
    (hs : 1 ≤ s) (hr₁ : 1 ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ)
    (hp : 1 ≤ p) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ δ₀ > 0, δ₀ < 1 ∧
      ∃ c_lo_N > 0, ∃ c_hi_N > 0, ∃ c_lo_δ > 0, ∃ c_hi_δ > 0, ∃ c_n_lo > 0, ∃ c_n_hi > 0,
        ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ → ∀ (N : ℕ),
          c₁ * (δ / (Real.log (1 / δ)) ^ μ) ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) ≤ (N : ℝ) →
          (N : ℝ) ≤ c₂ * (δ / (Real.log (1 / δ)) ^ μ) ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) →
          ENNReal.ofReal (c_lo_N * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2)) ≤
            minimalGalerkinRadiusC r₁ r₁ N s μ p δ ∧
          minimalGalerkinRadiusC r₁ r₁ N s μ p δ ≤
            ENNReal.ofReal (c_hi_N * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2) *
              (Real.log (N : ℝ)) ^ (μ - 2 * (r₁ : ℝ) + 1 / 2)) ∧
          ENNReal.ofReal (c_lo_δ * (δ / (Real.log (1 / δ)) ^ μ) ^
              ((μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2) / (μ - (p⁻¹).toReal + 1 / s))) ≤
            minimalGalerkinRadiusC r₁ r₁ N s μ p δ ∧
          minimalGalerkinRadiusC r₁ r₁ N s μ p δ ≤
            ENNReal.ofReal (c_hi_δ *
              (δ * (Real.log (1 / δ)) ^ (1 / s - (p⁻¹).toReal)) ^
                ((μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2) / (μ - (p⁻¹).toReal + 1 / s)) *
              (Real.log (1 / δ)) ^ (2 - 1 / s)) ∧
          ∃ n : ℝ,
            c_n_lo * (δ / (Real.log (1 / δ)) ^ ((p⁻¹).toReal - 1 / s)) ^
              (-(1 / (μ - (p⁻¹).toReal + 1 / s))) ≤ n ∧
            n ≤ c_n_hi * (δ / (Real.log (1 / δ)) ^ ((p⁻¹).toReal - 1 / s)) ^
              (-(1 / (μ - (p⁻¹).toReal + 1 / s))) ∧
            (Real.hyperbolicCross r₁ r₁ n 1).card ≤ N ∧
            algorithmErrorC r₁ r₁ s μ p δ (Real.hyperbolicCross r₁ r₁ n 1)
              (truncAlgC r₁ r₁ (Real.hyperbolicCross r₁ r₁ n 1)) ≤
              ENNReal.ofReal (c_hi_N * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2) *
                (Real.log (N : ℝ)) ^ (μ - 2 * (r₁ : ℝ) + 1 / 2)) ∧
            algorithmErrorC r₁ r₁ s μ p δ (Real.hyperbolicCross r₁ r₁ n 1)
              (truncAlgC r₁ r₁ (Real.hyperbolicCross r₁ r₁ n 1)) ≤
              ENNReal.ofReal (c_hi_δ *
                (δ * (Real.log (1 / δ)) ^ (1 / s - (p⁻¹).toReal)) ^
                  ((μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2) / (μ - (p⁻¹).toReal + 1 / s)) *
                (Real.log (1 / δ)) ^ (2 - 1 / s)) := by
  have hs_pos : 0 < s := by linarith
  have h1s_le : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs_pos.le
  have hinv_le : (p⁻¹).toReal ≤ 1 := toReal_inv_le_one_of_one_le hp
  have hr₁_ge : (1 : ℝ) ≤ r₁ := Nat.one_le_cast.mpr hr₁
  set α := μ - (p⁻¹).toReal + 1 / s
  set A := μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2
  set β := (p⁻¹).toReal - 1 / s
  have hA_pos : 0 < A := by dsimp [A]; linarith
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hμ_pos : 0 < μ := by linarith
  have hlog_exp_pos : 0 < μ - 2 * (r₁ : ℝ) + 1 / 2 := by linarith
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₂
  set C_log := (1 + |β|) / α
  have hC_log_pos : 0 < C_log := div_pos (by positivity) hα_pos
  obtain ⟨C_hc, hC_hc, hcard_bd⟩ := Real.card_hyperbolicCross_le_of_eq_one hr₁ hr₁
  set c_n := min (1 : ℝ) (c₁ / (C_hc * C_log))
  have hc_n_pos : 0 < c_n := lt_min zero_lt_one (by positivity)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_lt1, c_hi_δ, hc_hi_δ, hth2⟩ :=
    theorem_th2_eq hs hr₁ hμ hp hc_n_pos le_rfl
  obtain ⟨δ₂, hδ₂_pos, _, hq_n_ge⟩ :=
    exists_small_delta_q_rpow_ge (α := α) (β := β) (M := 2 / c_n) hα_pos (by positivity)
  obtain ⟨δ₃, hδ₃_pos, _, hx_ge⟩ := exists_small_delta_rpow_ge
    (α := 2 * α) (M := max (2 / c₁) ((r₁ : ℝ) / c₁)) (by positivity) (by positivity)
  set M_L := ((tildeC r₁ s μ / (r₁ : ℝ) ^ μ) ^ (1 / α)) / c₁
  have hM_L_pos : 0 < M_L := by have := tildeC_div_rpow_pos hr₁ s μ; positivity
  obtain ⟨δ₄, hδ₄_pos, _, hL_pow_ge⟩ :=
    exists_small_delta_log_rpow_ge (β := μ / α) (M := M_L) (div_pos hμ_pos hα_pos) hM_L_pos
  set δ₀ := min (min δ₁ δ₂) (min δ₃ δ₄)
  have hδ₀_pos : 0 < δ₀ := lt_min (lt_min hδ₁_pos hδ₂_pos) (lt_min hδ₃_pos hδ₄_pos)
  have hδ₀_lt1 : δ₀ < 1 := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt hδ₁_lt1
  set c_lo_N := overC r₁ r₁ s μ / 2
  have hc_lo_N : 0 < c_lo_N := div_pos (overC_pos_opt hr₁ hr₁ s μ) two_pos
  set c_lo_δ := c_lo_N * c₂ ^ (-A)
  set c_hi_N := c_hi_δ * c₂ ^ A * (2 * α) ^ (μ - 2 * (r₁ : ℝ) + 1 / 2)
  refine ⟨δ₀, hδ₀_pos, hδ₀_lt1, c_lo_N, hc_lo_N, c_hi_N, by positivity,
    c_lo_δ, by positivity, c_hi_δ, hc_hi_δ, c_n, hc_n_pos, c_n, hc_n_pos,
    fun δ hδ_pos hδ_le N hN_lo hN_hi ↦ ?_⟩
  obtain ⟨hx_ge2, hL_ge1, hx_half_ge⟩ :=
    hx_ge δ hδ_pos (hδ_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  set x := 1 / δ; set L := Real.log x
  have hx_pos : 0 < x := by linarith
  have hL_pos : 0 < L := by linarith
  set qN := δ / L ^ μ; set qn := δ / L ^ β
  have hqN_pos : 0 < qN := div_pos hδ_pos (Real.rpow_pos_of_pos hL_pos μ)
  have hqn_pos : 0 < qn := div_pos hδ_pos (Real.rpow_pos_of_pos hL_pos β)
  have hqn_eq : qn = qN * L ^ α := by
    dsimp [qn, qN, β, α]
    rw [div_mul_eq_mul_div, div_eq_div_iff (Real.rpow_pos_of_pos hL_pos _).ne'
      (Real.rpow_pos_of_pos hL_pos _).ne', mul_assoc, ← Real.rpow_add hL_pos]
    congr 2; ring
  have hqn_pow_L : qn ^ (-(1 / α)) * L = qN ^ (-(1 / α)) := by
    rw [hqn_eq, Real.mul_rpow hqN_pos.le (Real.rpow_nonneg hL_pos.le α), ← Real.rpow_mul hL_pos.le]
    have hexp : α * -(1 / α) = -1 := by field_simp [hα_pos.ne']
    rw [hexp, Real.rpow_neg_one, mul_assoc, inv_mul_cancel₀ hL_pos.ne', mul_one]
  have hqN_eq_x : qN ^ (-(1 / α)) = x ^ (1 / α) * L ^ (μ / α) := by
    have hqN_inv : qN⁻¹ = x * L ^ μ := by
      dsimp [qN, x]; field_simp [hδ_pos.ne', (Real.rpow_pos_of_pos hL_pos μ).ne']
    rw [Real.rpow_neg hqN_pos.le, ← Real.inv_rpow hqN_pos.le, hqN_inv,
      Real.mul_rpow hx_pos.le (Real.rpow_nonneg hL_pos.le μ), ← Real.rpow_mul hL_pos.le,
      mul_one_div]
  have hL_rpow_ge1 : 1 ≤ L ^ (μ / α) := Real.one_le_rpow hL_ge1 (div_nonneg hμ_pos.le hα_pos.le)
  have hx_split : x ^ (1 / α) = x ^ (1 / (2 * α)) * x ^ (1 / (2 * α)) := by
    rw [← Real.rpow_add hx_pos]; congr 1; field_simp [hα_pos.ne']; ring
  have hx_half_pos : 0 < x ^ (1 / (2 * α)) := Real.rpow_pos_of_pos hx_pos _
  have hx_half_ge1 : 1 ≤ x ^ (1 / (2 * α)) :=
    Real.one_le_rpow (by linarith : (1 : ℝ) ≤ x) (by positivity)
  have hxhalf_sq_le_N : c₁ * (x ^ (1 / (2 * α)) * x ^ (1 / (2 * α))) ≤ (N : ℝ) := by
    have hq : x ^ (1 / (2 * α)) * x ^ (1 / (2 * α)) ≤ qN ^ (-(1 / α)) := by
      rw [hqN_eq_x, hx_split]; exact le_mul_of_one_le_right (by positivity) hL_rpow_ge1
    exact (mul_le_mul_of_nonneg_left hq hc₁.le).trans hN_lo
  have hxhalf_le_c1_sq : c₁ * x ^ (1 / (2 * α)) ≤ (N : ℝ) :=
    (le_mul_of_one_le_right (by positivity) hx_half_ge1).trans
      ((by ring : (c₁ * x ^ (1 / (2 * α))) * x ^ (1 / (2 * α)) = _).trans_le hxhalf_sq_le_N)
  have hc1_xhalf_ge2 : 2 ≤ c₁ * x ^ (1 / (2 * α)) := by
    have hMx : 2 / c₁ ≤ x ^ (1 / (2 * α)) := (le_max_left (2 / c₁) ((r₁ : ℝ) / c₁)).trans hx_half_ge
    calc (2 : ℝ) = c₁ * (2 / c₁) := by field_simp [hc₁.ne']
      _ ≤ c₁ * x ^ (1 / (2 * α)) := mul_le_mul_of_nonneg_left hMx hc₁.le
  have hx_half_le_N : x ^ (1 / (2 * α)) ≤ (N : ℝ) :=
    (le_mul_of_one_le_left hx_half_pos.le (by linarith)).trans
      ((by ring : (c₁ * x ^ (1 / (2 * α))) * x ^ (1 / (2 * α)) = _).trans_le hxhalf_sq_le_N)
  have hN_ge_r1 : r₁ ≤ N := by
    have hMx : (r₁ : ℝ) / c₁ ≤ x ^ (1 / (2 * α)) :=
      (le_max_right (2 / c₁) ((r₁ : ℝ) / c₁)).trans hx_half_ge
    have h1 : (r₁ : ℝ) ≤ c₁ * x ^ (1 / (2 * α)) := by
      calc (r₁ : ℝ) = c₁ * ((r₁ : ℝ) / c₁) := by field_simp [hc₁.ne']
        _ ≤ c₁ * x ^ (1 / (2 * α)) := mul_le_mul_of_nonneg_left hMx hc₁.le
    exact Nat.cast_le.mp (h1.trans hxhalf_le_c1_sq)
  have hN_thresh : (((r₁ : ℝ) ^ μ * δ / tildeC r₁ s μ) ^
      (-(1 / (μ + 1 / s - (p⁻¹).toReal)))) ≤ (N : ℝ) := by
    have hden : μ + 1 / s - (p⁻¹).toReal = α := by dsimp [α]; ring
    rw [hden]
    have htc_pos := tildeC_pos_opt r₁ s μ
    set K₀ := (tildeC r₁ s μ / (r₁ : ℝ) ^ μ) ^ (1 / α)
    have hL_mu := hL_pow_ge δ hδ_pos (hδ_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hc1_L : K₀ ≤ c₁ * L ^ (μ / α) := by
      dsimp [M_L] at hL_mu
      calc K₀ = c₁ * (K₀ / c₁) := by field_simp [hc₁.ne']
        _ ≤ c₁ * L ^ (μ / α) := mul_le_mul_of_nonneg_left hL_mu hc₁.le
    have hinv : ((r₁ : ℝ) ^ μ * δ / tildeC r₁ s μ)⁻¹ = (tildeC r₁ s μ / (r₁ : ℝ) ^ μ) * x := by
      dsimp [x]; field_simp [hδ_pos.ne', htc_pos.ne']
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), hinv,
      Real.mul_rpow (tildeC_div_rpow_pos hr₁ s μ).le hx_pos.le]
    calc K₀ * x ^ (1 / α) ≤ (c₁ * L ^ (μ / α)) * x ^ (1 / α) :=
          mul_le_mul_of_nonneg_right hc1_L (by positivity)
      _ = c₁ * qN ^ (-(1 / α)) := by rw [hqN_eq_x]; ring
      _ ≤ (N : ℝ) := hN_lo
  have h_lo_N : ENNReal.ofReal (c_lo_N * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2)) ≤
      minimalGalerkinRadiusC r₁ r₁ N s μ p δ :=
    theorem_th5_1 hs hr₁ le_rfl hμ hp hδ_pos hN_ge_r1 hN_thresh
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := hc1_xhalf_ge2.trans hxhalf_le_c1_sq
  have hN_pos : (0 : ℝ) < N := by linarith
  have hexpA : -μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2 = -A := by dsimp [A]; ring
  have hpow_qN := rpow_neg_le_of_le_mul_rpow hN_pos hc₂_pos hqN_pos hα_pos.ne' hA_pos.le hN_hi
  have h_lo_δ : ENNReal.ofReal (c_lo_δ * qN ^ (A / α)) ≤
      minimalGalerkinRadiusC r₁ r₁ N s μ p δ := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans h_lo_N
    rw [hexpA]; exact (by dsimp [c_lo_δ]; ring : c_lo_δ * qN ^ (A / α) =
      c_lo_N * (c₂ ^ (-A) * qN ^ (A / α))).trans_le (mul_le_mul_of_nonneg_left hpow_qN hc_lo_N.le)
  set n := c_n * qn ^ (-(1 / α))
  have hn_ge2 : 2 ≤ n := by
    have h2 := hq_n_ge δ hδ_pos (hδ_le.trans ((min_le_left _ _).trans (min_le_right _ _)))
    calc (2 : ℝ) = c_n * (2 / c_n) := by field_simp [hc_n_pos.ne']
      _ ≤ n := mul_le_mul_of_nonneg_left h2 hc_n_pos.le
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hlog_n_le : Real.log n ≤ C_log * L := by
    have h1 : Real.log n ≤ Real.log (qn ^ (-(1 / α))) := Real.log_le_log (by linarith)
      ((mul_le_mul_of_nonneg_right (min_le_left 1 _) (by positivity)).trans_eq (one_mul _))
    have hqn_inv : qn⁻¹ = x * L ^ β := by
      dsimp [qn, x]; field_simp [hδ_pos.ne', (Real.rpow_pos_of_pos hL_pos β).ne']
    rw [Real.rpow_neg hqn_pos.le, ← Real.inv_rpow hqn_pos.le, hqn_inv,
      Real.log_rpow (by positivity), Real.log_mul hx_pos.ne' (Real.rpow_pos_of_pos hL_pos β).ne',
      Real.log_rpow hL_pos] at h1
    have hβ_le : β * Real.log L ≤ |β| * L :=
      (mul_le_mul_of_nonneg_right (le_abs_self β) (Real.log_nonneg hL_ge1)).trans
        (mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hL_pos).trans (by linarith))
          (abs_nonneg β))
    calc Real.log n ≤ 1 / α * (L + β * Real.log L) := h1
      _ ≤ 1 / α * (L + |β| * L) :=
          mul_le_mul_of_nonneg_left (by linarith) (one_div_nonneg.mpr hα_pos.le)
      _ = C_log * L := by dsimp [C_log]; ring
  have hcard_le : (Real.hyperbolicCross r₁ r₁ n 1).card ≤ N := by
    have hn_bd : n ≤ c₁ / (C_hc * C_log) * qn ^ (-(1 / α)) :=
      mul_le_mul_of_nonneg_right (min_le_right 1 _) (by positivity)
    have h2 : C_hc * n * Real.log n ≤ (N : ℝ) := by
      calc C_hc * n * Real.log n
          ≤ C_hc * (c₁ / (C_hc * C_log) * qn ^ (-(1 / α))) * (C_log * L) := by gcongr
        _ = c₁ * (qn ^ (-(1 / α)) * L) := by field_simp [hC_hc.ne', hC_log_pos.ne']
        _ = c₁ * qN ^ (-(1 / α)) := by rw [hqn_pow_L]
        _ ≤ (N : ℝ) := hN_lo
    exact Nat.cast_le.mp ((hcard_bd n hn_ge2).trans h2)
  have herr_δ :
      ∀ (f : L2Square), InMixedSmoothBall s μ f →
      ∀ (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
        ‖mixedDerivC r₁ r₁ f - hcTruncC r₁ r₁ n 1 fδ‖ ≤
          c_hi_δ * (δ * (Real.log (1 / δ)) ^ (1 / s - (p⁻¹).toReal)) ^
            ((μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2) / (μ - (p⁻¹).toReal + 1 / s)) *
            (Real.log (1 / δ)) ^ (2 - 1 / s) :=
    fun f hf fδ hfδ ↦ hth2 δ hδ_pos
      (hδ_le.trans ((min_le_left _ _).trans (min_le_left _ _))) n le_rfl le_rfl f hf fδ hfδ
  have h_alg_hi_δ := hcTruncC_algorithmError_le herr_δ
  have h_rad_hi_δ := minimalGalerkinRadiusC_le_of_hcTruncC hcard_le herr_δ
  have hδ_le_N :
      c_hi_δ * (δ * L ^ (1 / s - (p⁻¹).toReal)) ^ (A / α) * L ^ (2 - 1 / s) ≤
        c_hi_N * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2) *
          (Real.log (N : ℝ)) ^ (μ - 2 * (r₁ : ℝ) + 1 / 2) := by
    have hqN_split : qN = (δ * L ^ (1 / s - (p⁻¹).toReal)) * L ^ (-α) := by
      dsimp [qN, α]
      rw [div_eq_mul_inv, ← Real.rpow_neg hL_pos.le, mul_assoc, ← Real.rpow_add hL_pos]
      congr 2; ring
    have hqN_pow : qN ^ (A / α) = (δ * L ^ (1 / s - (p⁻¹).toReal)) ^ (A / α) * L ^ (-A) := by
      rw [hqN_split, Real.mul_rpow (by positivity) (Real.rpow_nonneg hL_pos.le _),
        ← Real.rpow_mul hL_pos.le]
      have hexp : -α * (A / α) = -A := by field_simp [hα_pos.ne']
      rw [hexp]
    have hqN_le_N : qN ^ (A / α) ≤ c₂ ^ A * (N : ℝ) ^ (-A) := by
      calc qN ^ (A / α) = c₂ ^ A * (c₂ ^ (-A) * qN ^ (A / α)) := by
            rw [← mul_assoc, ← Real.rpow_add hc₂_pos, add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ c₂ ^ A * (N : ℝ) ^ (-A) := mul_le_mul_of_nonneg_left hpow_qN (by positivity)
    have hterm_A : (δ * L ^ (1 / s - (p⁻¹).toReal)) ^ (A / α) ≤
        c₂ ^ A * (N : ℝ) ^ (-A) * L ^ A := by
      calc (δ * L ^ (1 / s - (p⁻¹).toReal)) ^ (A / α) = qN ^ (A / α) * L ^ A := by
            rw [hqN_pow, mul_assoc, ← Real.rpow_add hL_pos, neg_add_cancel, Real.rpow_zero, mul_one]
        _ ≤ (c₂ ^ A * (N : ℝ) ^ (-A)) * L ^ A :=
            mul_le_mul_of_nonneg_right hqN_le_N (Real.rpow_nonneg hL_pos.le A)
    have hL_comb : L ^ A * L ^ (2 - 1 / s) = L ^ (μ - 2 * (r₁ : ℝ) + 1 / 2) := by
      rw [← Real.rpow_add hL_pos]; congr 1; dsimp [A]; ring
    have hL_le_logN : L ≤ (2 * α) * Real.log (N : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hx_half_le_N
      rw [Real.log_rpow hx_pos] at h1
      have h2α_pos : 0 < 2 * α := by positivity
      calc L = (2 * α) * (1 / (2 * α) * L) := by field_simp [h2α_pos.ne']
        _ ≤ (2 * α) * Real.log (N : ℝ) := mul_le_mul_of_nonneg_left h1 h2α_pos.le
    have hL_rpow_le : L ^ (μ - 2 * (r₁ : ℝ) + 1 / 2) ≤
        (2 * α) ^ (μ - 2 * (r₁ : ℝ) + 1 / 2) *
          (Real.log (N : ℝ)) ^ (μ - 2 * (r₁ : ℝ) + 1 / 2) :=
      (Real.rpow_le_rpow hL_pos.le hL_le_logN hlog_exp_pos.le).trans_eq
        (Real.mul_rpow (by positivity) (Real.log_nonneg (by linarith)))
    rw [hexpA]
    calc c_hi_δ * (δ * L ^ (1 / s - (p⁻¹).toReal)) ^ (A / α) * L ^ (2 - 1 / s)
        ≤ c_hi_δ * (c₂ ^ A * (N : ℝ) ^ (-A) * L ^ A) * L ^ (2 - 1 / s) := by gcongr
      _ = c_hi_δ * c₂ ^ A * (N : ℝ) ^ (-A) * (L ^ A * L ^ (2 - 1 / s)) := by ring
      _ = c_hi_δ * c₂ ^ A * (N : ℝ) ^ (-A) * L ^ (μ - 2 * (r₁ : ℝ) + 1 / 2) := by rw [hL_comb]
      _ ≤ c_hi_δ * c₂ ^ A * (N : ℝ) ^ (-A) *
            ((2 * α) ^ (μ - 2 * (r₁ : ℝ) + 1 / 2) *
              (Real.log (N : ℝ)) ^ (μ - 2 * (r₁ : ℝ) + 1 / 2)) := by gcongr
      _ = c_hi_N * (N : ℝ) ^ (-A) * (Real.log (N : ℝ)) ^ (μ - 2 * (r₁ : ℝ) + 1 / 2) := by
          dsimp [c_hi_N]; ring
  exact ⟨h_lo_N, h_rad_hi_δ.trans (ENNReal.ofReal_le_ofReal hδ_le_N),
    h_lo_δ, h_rad_hi_δ, n, le_rfl, le_rfl, hcard_le,
    h_alg_hi_δ.trans (ENNReal.ofReal_le_ofReal hδ_le_N), h_alg_hi_δ⟩

private lemma th5_2_regular_of_th2 {r₁ r₂ : ℕ} {s μ γ c₁ c₂ : ℝ} {p : ENNReal}
    (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂) (hr : r₂ ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ)
    (hp : 1 ≤ p) (hγ : 1 < γ) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂)
    (hth2 : ∀ a₁ a₂ : ℝ, 0 < a₁ → a₁ ≤ a₂ →
      ∃ δ₁ > 0, δ₁ < 1 ∧ ∃ c > 0, ∀ (δ : ℝ), 0 < δ → δ ≤ δ₁ → ∀ (n : ℝ),
        a₁ * δ ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) ≤ n →
        n ≤ a₂ * δ ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) →
        ∀ (f : L2Square), InMixedSmoothBall s μ f →
        ∀ (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
          ‖mixedDerivC r₁ r₂ f - hcTruncC r₁ r₂ n γ fδ‖ ≤
            c * δ ^ ((μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2) / (μ - (p⁻¹).toReal + 1 / s))) :
    ∃ δ₀ > 0, δ₀ < 1 ∧
      ∃ c_lo_N > 0, ∃ c_hi_N > 0, ∃ c_lo_δ > 0, ∃ c_hi_δ > 0, ∃ c_n_lo > 0, ∃ c_n_hi > 0,
        ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ → ∀ (N : ℕ),
          c₁ * δ ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) ≤ (N : ℝ) →
          (N : ℝ) ≤ c₂ * δ ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) →
          ENNReal.ofReal (c_lo_N * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2)) ≤
            minimalGalerkinRadiusC r₁ r₂ N s μ p δ ∧
          minimalGalerkinRadiusC r₁ r₂ N s μ p δ ≤
            ENNReal.ofReal (c_hi_N * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2)) ∧
          ENNReal.ofReal (c_lo_δ * δ ^ ((μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2) /
              (μ - (p⁻¹).toReal + 1 / s))) ≤
            minimalGalerkinRadiusC r₁ r₂ N s μ p δ ∧
          minimalGalerkinRadiusC r₁ r₂ N s μ p δ ≤
            ENNReal.ofReal (c_hi_δ * δ ^ ((μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2) /
              (μ - (p⁻¹).toReal + 1 / s))) ∧
          ∃ n : ℝ,
            c_n_lo * δ ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) ≤ n ∧
            n ≤ c_n_hi * δ ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) ∧
            (Real.hyperbolicCross r₁ r₂ n γ).card ≤ N ∧
            algorithmErrorC r₁ r₂ s μ p δ (Real.hyperbolicCross r₁ r₂ n γ)
              (truncAlgC r₁ r₂ (Real.hyperbolicCross r₁ r₂ n γ)) ≤
              ENNReal.ofReal (c_hi_N * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2)) ∧
            algorithmErrorC r₁ r₂ s μ p δ (Real.hyperbolicCross r₁ r₂ n γ)
              (truncAlgC r₁ r₂ (Real.hyperbolicCross r₁ r₂ n γ)) ≤
              ENNReal.ofReal (c_hi_δ * δ ^ ((μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2) /
                (μ - (p⁻¹).toReal + 1 / s))) := by
  have hr₁ : 1 ≤ r₁ := hr₂.trans hr
  have hs_pos : 0 < s := by linarith
  have h1s_le : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs_pos.le
  have hinv_le : (p⁻¹).toReal ≤ 1 := toReal_inv_le_one_of_one_le hp
  have hr₁_ge : (1 : ℝ) ≤ r₁ := Nat.one_le_cast.mpr hr₁
  set α := μ - (p⁻¹).toReal + 1 / s
  set A := μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2
  have hA_pos : 0 < A := by dsimp [A]; linarith
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₂
  obtain ⟨C_hc, hC_hc, hcard_bd⟩ := Real.card_hyperbolicCross_le_of_one_lt hr₁ hr₂ hγ
  set c_n := min (1 : ℝ) (c₁ / C_hc)
  have hc_n_pos : 0 < c_n := lt_min zero_lt_one (by positivity)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_lt1, c_hi_δ, hc_hi_δ, hth2_inst⟩ := hth2 c_n c_n hc_n_pos le_rfl
  set K₀ := (tildeC r₂ s μ / (r₂ : ℝ) ^ μ) ^ (1 / α)
  have hK₀_pos : 0 < K₀ := Real.rpow_pos_of_pos (tildeC_div_rpow_pos hr₂ s μ) _
  set K_hi := max c₂ K₀
  have hK_hi_pos : 0 < K_hi := lt_of_lt_of_le hc₂_pos (le_max_left _ _)
  set M_tot := max (max (1 / c_n) (1 / K_hi)) ((r₁ : ℝ) / K₀)
  obtain ⟨δ₂, hδ₂_pos, _, hx_ge⟩ :=
    exists_small_delta_rpow_ge (α := α) (M := M_tot) hα_pos (by positivity)
  set δ₀ := min δ₁ δ₂
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₁_pos hδ₂_pos
  have hδ₀_lt1 : δ₀ < 1 := (min_le_left _ _).trans_lt hδ₁_lt1
  set C_ratio := 2 * K_hi / c₁
  have hC_ratio_pos : 0 < C_ratio := by positivity
  have hc_over : 0 < overC r₁ r₂ s μ / 2 := div_pos (overC_pos_opt hr₁ hr₂ s μ) two_pos
  set c_lo_N := (overC r₁ r₂ s μ / 2) * C_ratio ^ (-A)
  have hc_lo_N : 0 < c_lo_N := mul_pos hc_over (by positivity)
  set c_lo_δ := c_lo_N * c₂ ^ (-A)
  set c_hi_N := c_hi_δ * c₂ ^ A
  refine ⟨δ₀, hδ₀_pos, hδ₀_lt1, c_lo_N, hc_lo_N, c_hi_N, by positivity,
    c_lo_δ, by positivity, c_hi_δ, hc_hi_δ, c_n, hc_n_pos, c_n, hc_n_pos,
    fun δ hδ_pos hδ_le N hN_lo hN_hi ↦ ?_⟩
  obtain ⟨_, _, hx_rpow_ge⟩ := hx_ge δ hδ_pos (hδ_le.trans (min_le_right _ _))
  have hδ_pow_eq : δ ^ (-(1 / α)) = (1 / δ) ^ (1 / α) := by
    rw [one_div δ, Real.inv_rpow hδ_pos.le, Real.rpow_neg hδ_pos.le]
  have hδ_pow_pos : 0 < δ ^ (-(1 / α)) := Real.rpow_pos_of_pos hδ_pos _
  have hM_le_δ : M_tot ≤ δ ^ (-(1 / α)) := hδ_pow_eq ▸ hx_rpow_ge
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN_lo
  have hexpA : -μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2 = -A := by dsimp [A]; ring
  set N' : ℕ := Nat.ceil (K_hi * δ ^ (-(1 / α)))
  have hK₀_le_N' : K₀ * δ ^ (-(1 / α)) ≤ (N' : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_right c₂ K₀) hδ_pow_pos.le).trans (Nat.le_ceil _)
  have hN_le_N' : N ≤ N' := Nat.cast_le.mp (hN_hi.trans
    ((mul_le_mul_of_nonneg_right (le_max_left c₂ K₀) hδ_pow_pos.le).trans (Nat.le_ceil _)))
  have hr₁_le_N' : r₁ ≤ N' := by
    refine Nat.cast_le.mp (le_trans ?_ hK₀_le_N')
    have h1 : (r₁ : ℝ) / K₀ ≤ δ ^ (-(1 / α)) := (le_max_right _ _).trans hM_le_δ
    calc (r₁ : ℝ) = K₀ * ((r₁ : ℝ) / K₀) := by field_simp [hK₀_pos.ne']
      _ ≤ K₀ * δ ^ (-(1 / α)) := mul_le_mul_of_nonneg_left h1 hK₀_pos.le
  have hN'_thresh : (((r₂ : ℝ) ^ μ * δ / tildeC r₂ s μ) ^
      (-(1 / (μ + 1 / s - (p⁻¹).toReal)))) ≤ (N' : ℝ) := by
    have hden : μ + 1 / s - (p⁻¹).toReal = α := by dsimp [α]; ring
    have htc_pos := tildeC_pos_opt r₂ s μ
    have hinv : ((r₂ : ℝ) ^ μ * δ / tildeC r₂ s μ)⁻¹ = (tildeC r₂ s μ / (r₂ : ℝ) ^ μ) * δ⁻¹ := by
      field_simp [hδ_pos.ne', htc_pos.ne']
    rw [hden, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), hinv,
      Real.mul_rpow (tildeC_div_rpow_pos hr₂ s μ).le (inv_nonneg.mpr hδ_pos.le),
      Real.inv_rpow hδ_pos.le, ← Real.rpow_neg hδ_pos.le]
    exact hK₀_le_N'
  have hN'_le_N : (N' : ℝ) ≤ C_ratio * (N : ℝ) := by
    have h1 : 1 / K_hi ≤ δ ^ (-(1 / α)) :=
      ((le_max_right (1 / c_n) (1 / K_hi)).trans (le_max_left _ _)).trans hM_le_δ
    have h1_le_Khi : 1 ≤ K_hi * δ ^ (-(1 / α)) := by
      calc (1 : ℝ) = K_hi * (1 / K_hi) := by field_simp [hK_hi_pos.ne']
        _ ≤ K_hi * δ ^ (-(1 / α)) := mul_le_mul_of_nonneg_left h1 hK_hi_pos.le
    have hceil_lt : (N' : ℝ) ≤ 2 * K_hi * δ ^ (-(1 / α)) := by
      linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ K_hi * δ ^ (-(1 / α)))).le]
    calc (N' : ℝ) ≤ 2 * K_hi * δ ^ (-(1 / α)) := hceil_lt
      _ ≤ 2 * K_hi * ((N : ℝ) / c₁) :=
          mul_le_mul_of_nonneg_left ((le_div_iff₀' hc₁).mpr hN_lo) (by positivity)
      _ = C_ratio * (N : ℝ) := by dsimp [C_ratio]; ring
  have hN'_pos : (0 : ℝ) < N' := Nat.cast_pos.mpr (hr₁.trans hr₁_le_N')
  have h_lo_N : ENNReal.ofReal (c_lo_N * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2)) ≤
      minimalGalerkinRadiusC r₁ r₂ N s μ p δ := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans
      ((theorem_th5_1 hs hr₂ hr hμ hp hδ_pos hr₁_le_N' hN'_thresh).trans
        (minimalGalerkinRadiusC_antitone_N hN_le_N' s μ p δ))
    rw [hexpA]
    have hpow := Real.rpow_le_rpow_of_nonpos hN'_pos hN'_le_N (neg_nonpos.mpr hA_pos.le)
    rw [Real.mul_rpow hC_ratio_pos.le hN_pos.le] at hpow
    calc c_lo_N * (N : ℝ) ^ (-A)
        = (overC r₁ r₂ s μ / 2) * (C_ratio ^ (-A) * (N : ℝ) ^ (-A)) := by dsimp [c_lo_N]; ring
      _ ≤ (overC r₁ r₂ s μ / 2) * (N' : ℝ) ^ (-A) := mul_le_mul_of_nonneg_left hpow hc_over.le
  have hpow_δ_N := rpow_neg_le_of_le_mul_rpow hN_pos hc₂_pos hδ_pos hα_pos.ne' hA_pos.le hN_hi
  have h_lo_δ : ENNReal.ofReal (c_lo_δ * δ ^ (A / α)) ≤
      minimalGalerkinRadiusC r₁ r₂ N s μ p δ := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans h_lo_N
    rw [hexpA]; exact (by dsimp [c_lo_δ]; ring : c_lo_δ * δ ^ (A / α) =
      c_lo_N * (c₂ ^ (-A) * δ ^ (A / α))).trans_le (mul_le_mul_of_nonneg_left hpow_δ_N hc_lo_N.le)
  set n := c_n * δ ^ (-(1 / α))
  have hn_ge1 : 1 ≤ n := by
    have h1 : 1 / c_n ≤ δ ^ (-(1 / α)) :=
      ((le_max_left (1 / c_n) (1 / K_hi)).trans (le_max_left _ _)).trans hM_le_δ
    calc (1 : ℝ) = c_n * (1 / c_n) := by field_simp [hc_n_pos.ne']
      _ ≤ n := mul_le_mul_of_nonneg_left h1 hc_n_pos.le
  have hcard_le : (Real.hyperbolicCross r₁ r₂ n γ).card ≤ N := by
    have hn_bd : n ≤ c₁ / C_hc * δ ^ (-(1 / α)) :=
      mul_le_mul_of_nonneg_right (min_le_right 1 _) hδ_pow_pos.le
    have h2 : C_hc * n ≤ (N : ℝ) := by
      calc C_hc * n ≤ C_hc * (c₁ / C_hc * δ ^ (-(1 / α))) :=
            mul_le_mul_of_nonneg_left hn_bd hC_hc.le
        _ = c₁ * δ ^ (-(1 / α)) := by field_simp [hC_hc.ne']
        _ ≤ (N : ℝ) := hN_lo
    exact Nat.cast_le.mp ((hcard_bd n hn_ge1).trans h2)
  have herr_δ :
      ∀ (f : L2Square), InMixedSmoothBall s μ f →
      ∀ (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
        ‖mixedDerivC r₁ r₂ f - hcTruncC r₁ r₂ n γ fδ‖ ≤
          c_hi_δ * δ ^ ((μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2) / (μ - (p⁻¹).toReal + 1 / s)) :=
    fun f hf fδ hfδ ↦ hth2_inst δ hδ_pos (hδ_le.trans (min_le_left _ _)) n le_rfl le_rfl f hf fδ hfδ
  have h_alg_hi_δ := hcTruncC_algorithmError_le herr_δ
  have h_rad_hi_δ := minimalGalerkinRadiusC_le_of_hcTruncC hcard_le herr_δ
  have hδ_le_N : c_hi_δ * δ ^ (A / α) ≤ c_hi_N * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2) := by
    rw [hexpA]
    calc c_hi_δ * δ ^ (A / α)
        = (c_hi_δ * c₂ ^ A) * (c₂ ^ (-A) * δ ^ (A / α)) := by
          rw [mul_assoc, ← mul_assoc (c₂ ^ A), ← Real.rpow_add hc₂_pos, add_neg_cancel,
            Real.rpow_zero, one_mul]
      _ ≤ c_hi_N * (N : ℝ) ^ (-A) := mul_le_mul_of_nonneg_left hpow_δ_N (by positivity)
  exact ⟨h_lo_N, h_rad_hi_δ.trans (ENNReal.ofReal_le_ofReal hδ_le_N),
    h_lo_δ, h_rad_hi_δ, n, le_rfl, le_rfl, hcard_le,
    h_alg_hi_δ.trans (ENNReal.ofReal_le_ofReal hδ_le_N), h_alg_hi_δ⟩

/-- **Theorem 4.2, Case II**: Order-optimal two-sided bounds in both $N$ and
$\delta$ for the minimal radius of Galerkin information
$R^{(r_1, r_1 - 1)}_{N, \delta}(L^\mu_{s, 2}, C, \ell_p)$ when $r_1 = r_2 + 1$,
$\mu > 2r_1 - 1/s + 3/2$, $N \asymp \delta^{-1/(\mu - 1/p + 1/s)}$, and
$\gamma \in (1, \gamma_{C, 12}) \cup (\gamma_{C, 12}, \gamma_{C, 13})$. -/
theorem theorem_th5_2_succ {r₁ r₂ : ℕ} {s μ γ c₁ c₂ : ℝ} {p : ENNReal}
    (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂) (hr : r₁ = r₂ + 1) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ)
    (hp : 1 ≤ p)
    (hγ : (1 < γ ∧ γ < γC₁₂ r₁ s μ) ∨ (γC₁₂ r₁ s μ < γ ∧ γ < γC₁₃ r₁ s μ))
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ δ₀ > 0, δ₀ < 1 ∧
      ∃ c_lo_N > 0, ∃ c_hi_N > 0, ∃ c_lo_δ > 0, ∃ c_hi_δ > 0, ∃ c_n_lo > 0, ∃ c_n_hi > 0,
        ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ → ∀ (N : ℕ),
          c₁ * δ ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) ≤ (N : ℝ) →
          (N : ℝ) ≤ c₂ * δ ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) →
          ENNReal.ofReal (c_lo_N * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2)) ≤
            minimalGalerkinRadiusC r₁ r₂ N s μ p δ ∧
          minimalGalerkinRadiusC r₁ r₂ N s μ p δ ≤
            ENNReal.ofReal (c_hi_N * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2)) ∧
          ENNReal.ofReal (c_lo_δ * δ ^ ((μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2) /
              (μ - (p⁻¹).toReal + 1 / s))) ≤
            minimalGalerkinRadiusC r₁ r₂ N s μ p δ ∧
          minimalGalerkinRadiusC r₁ r₂ N s μ p δ ≤
            ENNReal.ofReal (c_hi_δ * δ ^ ((μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2) /
              (μ - (p⁻¹).toReal + 1 / s))) ∧
          ∃ n : ℝ,
            c_n_lo * δ ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) ≤ n ∧
            n ≤ c_n_hi * δ ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) ∧
            (Real.hyperbolicCross r₁ r₂ n γ).card ≤ N ∧
            algorithmErrorC r₁ r₂ s μ p δ (Real.hyperbolicCross r₁ r₂ n γ)
              (truncAlgC r₁ r₂ (Real.hyperbolicCross r₁ r₂ n γ)) ≤
              ENNReal.ofReal (c_hi_N * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2)) ∧
            algorithmErrorC r₁ r₂ s μ p δ (Real.hyperbolicCross r₁ r₂ n γ)
              (truncAlgC r₁ r₂ (Real.hyperbolicCross r₁ r₂ n γ)) ≤
              ENNReal.ofReal (c_hi_δ * δ ^ ((μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2) /
                (μ - (p⁻¹).toReal + 1 / s))) := by
  have hγ_gt1 : 1 < γ := hγ.elim (fun h ↦ h.1) (fun h ↦ (γC₁₂_lt_γC₁₃ hμ).1.trans h.1)
  exact th5_2_regular_of_th2 hs hr₂ (by omega) hμ hp hγ_gt1 hc₁ hc₂
    (fun a₁ a₂ ha₁ ha₂ ↦ theorem_th2_succ_reg hs hr₂ hr hμ hp hγ ha₁ ha₂)

/-- **Theorem 4.2, Case III**: Order-optimal two-sided bounds in both $N$ and
$\delta$ for the minimal radius of Galerkin information
$R^{(r_1, r_2)}_{N, \delta}(L^\mu_{s, 2}, C, \ell_p)$ when $r_2 + 1 < r_1$,
$\mu > 2r_1 - 1/s + 3/2$, $N \asymp \delta^{-1/(\mu - 1/p + 1/s)}$, and
$\gamma \in (1, \gamma_{C, 1}) \cup (\gamma_{C, 1}, \gamma_{C, 2}) \cup
(\gamma_{C, 2}, \gamma_{C, 3})$. -/
theorem theorem_th5_2_gt_succ {r₁ r₂ : ℕ} {s μ γ c₁ c₂ : ℝ} {p : ENNReal}
    (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂) (hr : r₂ + 1 < r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ)
    (hp : 1 ≤ p)
    (hγ : (1 < γ ∧ γ < γC₁ r₁ r₂ s μ) ∨
      (γC₁ r₁ r₂ s μ < γ ∧ γ < γC₂ r₁ r₂ s μ) ∨
      (γC₂ r₁ r₂ s μ < γ ∧ γ < γC₃ r₁ r₂ s μ))
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ δ₀ > 0, δ₀ < 1 ∧
      ∃ c_lo_N > 0, ∃ c_hi_N > 0, ∃ c_lo_δ > 0, ∃ c_hi_δ > 0, ∃ c_n_lo > 0, ∃ c_n_hi > 0,
        ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ → ∀ (N : ℕ),
          c₁ * δ ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) ≤ (N : ℝ) →
          (N : ℝ) ≤ c₂ * δ ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) →
          ENNReal.ofReal (c_lo_N * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2)) ≤
            minimalGalerkinRadiusC r₁ r₂ N s μ p δ ∧
          minimalGalerkinRadiusC r₁ r₂ N s μ p δ ≤
            ENNReal.ofReal (c_hi_N * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2)) ∧
          ENNReal.ofReal (c_lo_δ * δ ^ ((μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2) /
              (μ - (p⁻¹).toReal + 1 / s))) ≤
            minimalGalerkinRadiusC r₁ r₂ N s μ p δ ∧
          minimalGalerkinRadiusC r₁ r₂ N s μ p δ ≤
            ENNReal.ofReal (c_hi_δ * δ ^ ((μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2) /
              (μ - (p⁻¹).toReal + 1 / s))) ∧
          ∃ n : ℝ,
            c_n_lo * δ ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) ≤ n ∧
            n ≤ c_n_hi * δ ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) ∧
            (Real.hyperbolicCross r₁ r₂ n γ).card ≤ N ∧
            algorithmErrorC r₁ r₂ s μ p δ (Real.hyperbolicCross r₁ r₂ n γ)
              (truncAlgC r₁ r₂ (Real.hyperbolicCross r₁ r₂ n γ)) ≤
              ENNReal.ofReal (c_hi_N * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2)) ∧
            algorithmErrorC r₁ r₂ s μ p δ (Real.hyperbolicCross r₁ r₂ n γ)
              (truncAlgC r₁ r₂ (Real.hyperbolicCross r₁ r₂ n γ)) ≤
              ENNReal.ofReal (c_hi_δ * δ ^ ((μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2) /
                (μ - (p⁻¹).toReal + 1 / s))) := by
  obtain ⟨hc1_gt, h12_lt, _⟩ := γC₁_lt_γC₂_lt_γC₃ hr hμ
  have hγ_gt1 : 1 < γ := hγ.elim (fun h ↦ h.1)
    (fun h ↦ h.elim (fun h1 ↦ hc1_gt.trans h1.1) (fun h2 ↦ (hc1_gt.trans h12_lt).trans h2.1))
  have hγ_reg : (1 ≤ γ ∧ γ < γC₁ r₁ r₂ s μ) ∨
      (γC₁ r₁ r₂ s μ < γ ∧ γ < γC₂ r₁ r₂ s μ) ∨
      (γC₂ r₁ r₂ s μ < γ ∧ γ < γC₃ r₁ r₂ s μ) :=
    hγ.elim (fun h ↦ Or.inl ⟨h.1.le, h.2⟩) Or.inr
  exact th5_2_regular_of_th2 hs hr₂ (by omega) hμ hp hγ_gt1 hc₁ hc₂
    (fun a₁ a₂ ha₁ ha₂ ↦ theorem_th2_gt_succ_reg hs hr₂ hr hμ hp hγ_reg ha₁ ha₂)

/-! ### 3. Counterexample to the Printed Smoothness Threshold in Theorem 4.2 -/

private def diagCounterSeq (c₀ : ℝ) (ij : ℕ × ℕ) : ℝ :=
  if 1 ≤ ij.1 ∧ ij.1 = ij.2 then c₀ * (ij.1 : ℝ) ^ (-(19 / 4 : ℝ)) else 0

private lemma summable_diagBase :
    Summable (fun k : ℕ ↦ if 1 ≤ k then (k : ℝ) ^ (-(3 / 2 : ℝ)) else 0) :=
  Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
    (fun k ↦ by split_ifs <;> first | exact le_rfl | positivity)
    (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1))

private lemma norm_basisDerivC_one_one_diag_ge {k : ℕ} (hk : 1 ≤ k) :
    (1 / 4 : ℝ) * (k : ℝ) ^ (5 : ℝ) ≤ ‖basisDerivC 1 1 k k‖ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [norm_basisDerivC_eq le_rfl le_rfl k k, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hk, hk⟩ h,
    Polynomial.iterate_derivative_orthonormalLegendre_eval_one hk]
  have hfac : ((k + 1).factorial : ℝ) / ((k - 1).factorial : ℝ) = (k : ℝ) * ((k : ℝ) + 1) := by
    have hnat : (k + 1).factorial = (k + 1) * k * (k - 1).factorial := by
      have hsub : k - 1 + 1 = k := by omega
      calc (k + 1).factorial = (k + 1) * (k - 1 + 1).factorial := by rw [Nat.factorial_succ, hsub]
        _ = (k + 1) * k * (k - 1).factorial := by rw [Nat.factorial_succ, hsub]; ring
    have hcast : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k : ℝ) * ((k - 1).factorial : ℝ) := by
      exact_mod_cast hnat
    have hne : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hcast]; field_simp [hne]
  have hdiv : Real.sqrt ((k : ℝ) + 1 / 2) * ((k + 1).factorial : ℝ) /
      ((2 : ℝ) ^ (1 : ℕ) * ((1 : ℕ).factorial : ℝ) * ((k - 1).factorial : ℝ)) =
      Real.sqrt ((k : ℝ) + 1 / 2) * ((k : ℝ) * ((k : ℝ) + 1)) / 2 := by
    rw [pow_one, Nat.factorial_one, Nat.cast_one, mul_one,
      mul_div_assoc, mul_comm (2 : ℝ) _, ← div_div, hfac]; ring
  have hsqrt : (k : ℝ) ^ (1 / 2 : ℝ) ≤ Real.sqrt ((k : ℝ) + 1 / 2) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt (by linarith)
  have hquad : (k : ℝ) ^ (2 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith
  have hprod : (k : ℝ) ^ (5 / 2 : ℝ) ≤ Real.sqrt ((k : ℝ) + 1 / 2) * ((k : ℝ) * ((k : ℝ) + 1)) := by
    have hexp : (k : ℝ) ^ (5 / 2 : ℝ) = (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (2 : ℝ) := by
      rw [← Real.rpow_add hk_pos]; congr 1; norm_num
    rw [hexp]; exact mul_le_mul hsqrt hquad (by positivity) (by positivity)
  have h1 : (1 / 2 : ℝ) * (k : ℝ) ^ (5 / 2 : ℝ) ≤
      Real.sqrt ((k : ℝ) + 1 / 2) * ((k + 1).factorial : ℝ) /
        ((2 : ℝ) ^ (1 : ℕ) * ((1 : ℕ).factorial : ℝ) * ((k - 1).factorial : ℝ)) := by
    rw [hdiv]; linarith
  have hsq := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ (5 / 2 : ℝ)) 2, ← Real.rpow_mul hk_pos.le,
    sq (Real.sqrt _ * _ / _)] at hsq
  norm_num at hsq; simpa [Real.rpow_natCast] using hsq

/-- **Smoothness-threshold counterexample for Theorem 4.2**:
In `main.tex` (line 1309), Theorem 4.2 prints
$\mu > 2r_1 + 1/2 - 3/s$ instead of $\mu > 2r_1 - 1/s + 3/2$. At $r_1 = r_2 = 1$, $s = 2$,
$\mu = 2$, the printed condition holds ($1 < 2$) while the true $C(Q)$ convergence condition
fails ($\neg (3 < 2)$), and there exists $f \in L^2_{2, 2}(Q)$ with $\|f\|_{2, 2} \le 1$ whose
mixed-derivative series diverges in $C(Q)$. -/
theorem th5_2_printed_smoothness_counterexample :
    2 * (1 : ℝ) + 1 / 2 - 3 / 2 < 2 ∧
    ¬ (2 * (1 : ℝ) - 1 / 2 + 3 / 2 < 2) ∧
    ∃ f : L2Square, InMixedSmoothBall 2 2 f ∧
      ¬ Summable (fun ij : ℕ × ℕ ↦
        fourierLegendreCoeff f ij.1 ij.2 • basisDerivC 1 1 ij.1 ij.2) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  let b : ℕ → ℝ := fun k ↦ if 1 ≤ k then (k : ℝ) ^ (-(3 / 2 : ℝ)) else 0
  have hb_sum : Summable b := summable_diagBase
  set S₀ : ℝ := ∑' k : ℕ, b k
  have hS₀_pos : 0 < S₀ := lt_of_lt_of_le (by simp [b])
    (hb_sum.le_tsum 1 (fun k _ ↦ by dsimp [b]; split_ifs <;> positivity))
  set c₀ : ℝ := 1 / Real.sqrt (S₀ + 1)
  have hc₀_pos : 0 < c₀ := one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  let diag : ℕ → ℕ × ℕ := fun k ↦ (k, k)
  have hdiag_inj : Function.Injective diag := fun _ _ h ↦ (Prod.mk.inj h).1
  have hterm_smooth : ∀ k : ℕ,
      (mixedWeight k k) ^ ((2 : ℝ) * 2) * |diagCounterSeq c₀ (k, k)| ^ (2 : ℝ) = c₀ ^ 2 * b k := by
    intro k; dsimp [diagCounterSeq, b]
    by_cases hk : 1 ≤ k
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hk, rfl⟩ h, ite_eq_left_iff.mpr fun h ↦ absurd hk h,
        mixedWeight_eq_mul hk hk, abs_of_pos (by positivity),
        Real.mul_rpow hc₀_pos.le (by positivity), ← sq (k : ℝ), ← Real.rpow_natCast (k : ℝ) 2,
        ← Real.rpow_mul hk_pos.le, ← Real.rpow_mul hk_pos.le, ← mul_assoc,
        mul_comm _ (c₀ ^ (2 : ℝ)), mul_assoc, ← Real.rpow_add hk_pos,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      congr 2; norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hk,
        ite_eq_right_iff.mpr fun h ↦ absurd h hk]; simp
  have hmem_l2 : Memℓp (diagCounterSeq c₀) 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal),
      show ((2 : ENNReal).toReal) = 2 by norm_num]
    simp_rw [Real.norm_eq_abs]
    have hsupp : ∀ ij : ℕ × ℕ, ij ∉ Set.range diag → |diagCounterSeq c₀ ij| ^ (2 : ℝ) = 0 :=
      fun ij hij ↦ by
        simp [diagCounterSeq, show ij.1 ≠ ij.2 from fun h ↦ hij ⟨ij.1, Prod.ext rfl h⟩]
    rw [← hdiag_inj.summable_iff hsupp]
    refine Summable.of_nonneg_of_le
      (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun k ↦ ?_) (hb_sum.mul_left (c₀ ^ 2))
    dsimp only [Function.comp_def, diag]; rw [← hterm_smooth k]
    exact le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.one_le_rpow (mixedWeight_one_le k k) (by positivity))
  let f : L2Square :=
    Polynomial.bivariateLegendreHilbertBasis.repr.symm ⟨diagCounterSeq c₀, hmem_l2⟩
  have hf_coeff : ∀ k j : ℕ, fourierLegendreCoeff f k j = diagCounterSeq c₀ (k, j) := fun k j ↦ by
    rw [fourierLegendreCoeff_def, LinearIsometryEquiv.apply_symm_apply]
  have hdiag_term : ∀ k : ℕ,
      (mixedWeight (diag k).1 (diag k).2) ^ ((2 : ℝ) * 2) *
        |fourierLegendreCoeff f (diag k).1 (diag k).2| ^ (2 : ℝ) = c₀ ^ 2 * b k := fun k ↦ by
    dsimp [diag]; rw [hf_coeff]; exact hterm_smooth k
  have hsupp_smooth : ∀ ij : ℕ × ℕ, ij ∉ Set.range diag →
      (mixedWeight ij.1 ij.2) ^ ((2 : ℝ) * 2) *
        |fourierLegendreCoeff f ij.1 ij.2| ^ (2 : ℝ) = 0 := fun ij hij ↦ by
    simp [hf_coeff, diagCounterSeq, show ij.1 ≠ ij.2 from fun h ↦ hij ⟨ij.1, Prod.ext rfl h⟩]
  have hf_mem : MemMixedSmoothSpace 2 2 f := by
    rw [memMixedSmoothSpace_def, ← hdiag_inj.summable_iff hsupp_smooth]
    exact (hb_sum.mul_left (c₀ ^ 2)).congr fun k ↦ (hdiag_term k).symm
  have hf_norm : mixedSmoothNorm 2 2 f ≤ 1 := by
    have hsq : (mixedSmoothNorm 2 2 f) ^ (2 : ℝ) ≤ 1 := by
      rw [mixedSmoothNorm_rpow_eq_tsum (by norm_num : (0 : ℝ) < 2),
        ← hdiag_inj.tsum_eq (Function.support_subset_iff'.mpr hsupp_smooth),
        show (fun k : ℕ ↦ (mixedWeight (diag k).1 (diag k).2) ^ ((2 : ℝ) * 2) *
          |fourierLegendreCoeff f (diag k).1 (diag k).2| ^ (2 : ℝ)) = fun k ↦ c₀ ^ 2 * b k from
          funext hdiag_term, tsum_mul_left,
        show c₀ ^ 2 = 1 / (S₀ + 1) by dsimp [c₀]; rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]]
      change (1 / (S₀ + 1)) * S₀ ≤ 1
      rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]; linarith
    calc mixedSmoothNorm 2 2 f
        = ((mixedSmoothNorm 2 2 f) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
          rw [← Real.rpow_mul (mixedSmoothNorm_nonneg 2 2 f)]; norm_num
      _ ≤ (1 : ℝ) ^ (1 / (2 : ℝ)) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (mixedSmoothNorm_nonneg 2 2 f) _) hsq (by norm_num)
      _ = 1 := Real.one_rpow _
  refine ⟨f, (inMixedSmoothBall_def 2 2 f).mpr ⟨hf_mem, hf_norm⟩, fun hsum ↦ ?_⟩
  have htend0 : Filter.Tendsto (fun k : ℕ ↦ ‖fourierLegendreCoeff f k k • basisDerivC 1 1 k k‖)
      Filter.atTop (nhds 0) := by
    have h1 := (hsum.tendsto_cofinite_zero.comp hdiag_inj.tendsto_cofinite).norm
    rw [Nat.cofinite_eq_atTop] at h1; simpa [Function.comp_def, diag] using h1
  have hge : ∀ k : ℕ, 1 ≤ k → c₀ / 4 ≤ ‖fourierLegendreCoeff f k k • basisDerivC 1 1 k k‖ := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    rw [norm_smul, Real.norm_eq_abs, hf_coeff, diagCounterSeq,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨hk, rfl⟩ h, abs_of_pos (by positivity)]
    have hbd := norm_basisDerivC_one_one_diag_ge hk
    have h1 : (c₀ * (k : ℝ) ^ (-(19 / 4 : ℝ))) * ((1 / 4 : ℝ) * (k : ℝ) ^ (5 : ℝ)) ≤
        (c₀ * (k : ℝ) ^ (-(19 / 4 : ℝ))) * ‖basisDerivC 1 1 k k‖ :=
      mul_le_mul_of_nonneg_left hbd (by positivity)
    have hpow : (c₀ / 4) * (k : ℝ) ^ (1 / 4 : ℝ) ≤
        c₀ * (k : ℝ) ^ (-(19 / 4 : ℝ)) * ‖basisDerivC 1 1 k k‖ := by
      have heq : (c₀ / 4) * (k : ℝ) ^ (1 / 4 : ℝ) =
          (c₀ * (k : ℝ) ^ (-(19 / 4 : ℝ))) * ((1 / 4 : ℝ) * (k : ℝ) ^ (5 : ℝ)) := by
        rw [show (1 / 4 : ℝ) = -(19 / 4 : ℝ) + (5 : ℝ) by norm_num, Real.rpow_add hk_pos]; ring
      linarith
    linarith [mul_le_mul_of_nonneg_left (a := c₀ / 4)
      (Real.one_le_rpow hk1 (by norm_num : (0 : ℝ) ≤ 1 / 4))
      (div_nonneg hc₀_pos.le (by norm_num : (0 : ℝ) ≤ 4))]
  have hle0 : c₀ / 4 ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend0 (Filter.eventually_atTop.mpr ⟨1, hge⟩)
  linarith

/-- Unconditional non-degenerate joint witness showing that the standing parameter conditions,
mixed-smoothness ball `InMixedSmoothBall`, strict $\ell_p$-perturbation `IsPerturbedData`
($0 < \delta$), and nonempty admissible domain `IsAdmissibleDomain` are simultaneously satisfied by
nonzero elements $f \in L_2(Q)$ with nonzero mixed partial derivatives in both $L_2(Q)$ and
$C(Q)$. -/
theorem nonvacuity_mixedSmooth_perturbed_admissible :
    ∃ (r₁ r₂ N : ℕ) (s μ δ : ℝ) (p : ENNReal) (f : L2Square) (fδ : ℕ × ℕ → ℝ)
      (Ω : Finset (ℕ × ℕ)),
      1 ≤ s ∧ 1 ≤ r₂ ∧ r₂ < r₁ ∧ 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ ∧
      1 ≤ p ∧ 0 < δ ∧ δ < 1 ∧
      f ≠ 0 ∧ mixedDerivL2 r₁ r₂ f ≠ 0 ∧ mixedDerivC r₁ r₂ f ≠ 0 ∧
      InMixedSmoothBall s μ f ∧
      fδ ≠ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) ∧
      IsPerturbedData p δ f fδ ∧
      Ω.Nonempty ∧ IsAdmissibleDomain r₁ r₂ Ω ∧ Ω.card ≤ N := by
  let S : Finset (ℕ × ℕ) := {(2, 1)}
  let f : L2Square := ofFinsetCoeffs S (fun _ ↦ 1 / 128)
  let fδ : ℕ × ℕ → ℝ := fun ij ↦ fourierLegendreCoeff f ij.1 ij.2 + if ij ∈ S then 1 / 8 else 0
  refine ⟨2, 1, 2, 2, 6, 1 / 4, 2, f, fδ, S, by norm_num, le_rfl, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨(2, 1), Finset.mem_singleton_self _⟩, ?_, by simp [S]⟩
  · intro hf0
    have hcoeff := congrArg (fun g ↦ fourierLegendreCoeff g 2 1) hf0
    simp [f, S] at hcoeff
  · intro hdl2
    have hcoeff := congrArg (fun g ↦ fourierLegendreCoeff g 0 0) hdl2
    rw [mixedDerivL2_ofFinsetCoeffs, Finset.sum_singleton, fourierLegendreCoeff_smul,
      fourierLegendreCoeff_basisDerivL2 (by norm_num) le_rfl 2 1 0 0,
      Polynomial.legendreDerivCoeff_two_two_zero,
      Polynomial.legendreDerivCoeff_one (by norm_num) (by decide),
      fourierLegendreCoeff_zero] at hcoeff
    norm_num at hcoeff
  · intro hdc
    let onePt : UnitSquare := ⟨(1, 1), ⟨by norm_num, by norm_num⟩⟩
    have hev := congrArg (fun g : CSquare ↦ g onePt) hdc
    rw [mixedDerivC_ofFinsetCoeffs, Finset.sum_singleton, ContinuousMap.smul_apply,
      smul_eq_mul, basisDerivC_apply, ContinuousMap.zero_apply] at hev
    have hp2 := Polynomial.iterate_derivative_orthonormalLegendre_eval_one_pos
      (r := 2) (k := 2) le_rfl
    have hp1 := Polynomial.iterate_derivative_orthonormalLegendre_eval_one_pos
      (r := 1) (k := 1) le_rfl
    have hpos : 0 < (1 / 128 : ℝ) *
        ((Polynomial.derivative^[2] (Polynomial.orthonormalLegendre 2)).eval 1 *
          (Polynomial.derivative^[1] (Polynomial.orthonormalLegendre 1)).eval 1) := by
      positivity
    linarith
  · rw [inMixedSmoothBall_def]
    refine ⟨memMixedSmoothSpace_ofFinsetCoeffs (by norm_num) 6 S _, ?_⟩
    have hsq : (mixedSmoothNorm 2 6 f) ^ (2 : ℝ) ≤ 1 := by
      rw [mixedSmoothNorm_ofFinsetCoeffs_rpow (by norm_num) 6 S _, Finset.sum_singleton,
        mixedWeight_eq_mul (by norm_num) le_rfl]
      norm_num
    calc mixedSmoothNorm 2 6 f
        = ((mixedSmoothNorm 2 6 f) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
          rw [← Real.rpow_mul (mixedSmoothNorm_nonneg 2 6 f)]; norm_num
      _ ≤ (1 : ℝ) ^ (1 / (2 : ℝ)) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (mixedSmoothNorm_nonneg 2 6 f) _) hsq (by norm_num)
      _ = 1 := Real.one_rpow _
  · intro hfd
    have h21 := congrFun hfd (2, 1)
    simp [fδ, S] at h21
  · rw [isPerturbedData_def]
    have hdiff : (fun ij : ℕ × ℕ ↦ fourierLegendreCoeff f ij.1 ij.2 - fδ ij) =
        fun ij ↦ if ij ∈ S then -(1 / 8 : ℝ) else 0 := by
      ext ij; dsimp [fδ]; split_ifs <;> ring
    rw [hdiff, ← seqLpNorm_neg,
      show -(fun ij : ℕ × ℕ ↦ if ij ∈ S then -(1 / 8 : ℝ) else 0) =
        fun ij ↦ if ij ∈ S then (1 / 8 : ℝ) else 0 by ext ij; dsimp; split_ifs <;> ring,
      seqLpNorm_finset_indicator (by norm_num) ⟨(2, 1), Finset.mem_singleton_self _⟩ (1 / 8)
        (by norm_num)]
    simp only [Finset.card_singleton, Nat.cast_one, Real.one_rpow, mul_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · rw [isAdmissibleDomain_def]
    intro ij hij
    rw [Finset.mem_singleton] at hij
    rw [hij]
    exact ⟨le_rfl, le_rfl⟩

end Papers.arxiv_2309_09710
