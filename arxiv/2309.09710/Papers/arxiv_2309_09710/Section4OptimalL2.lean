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

public import Papers.arxiv_2309_09710.Section2L2Main
public import Papers.arxiv_2309_09710.Section4Lower

/-!
# Section 4 (Part 3): Optimal Galerkin Radius in $L_2(Q)$ (Theorem 4.4)

Formalizes Theorem 4.4 of Y. V. Semenova and S. G. Solodky,
*About optimization of methods for mixed derivatives of bivariate functions*
(`main.tex`, `arXiv:2309.09710v1`, lines 1571–1668), establishing
sharp two-sided bounds in both $N$ and $\delta$ for the minimal radius of Galerkin information
$R^{(r_1, r_2)}_{N, \delta}(L^\mu_{s, 2}, L_2, \ell_p)$ in both the isotropic ($r_1 = r_2$) and
anisotropic ($r_1 > r_2$) order regimes, together with explicit realization by the
hyperbolic-cross truncation algorithm `truncAlgL2`.

## Main declarations

* **Theorem 4.4**:
  - `theorem_th5_5_eq` (Case I: $r_1 = r_2 \ge 1$,
    $N \asymp (\delta / \ln^\mu(1/\delta))^{-1/(\mu - 1/p + 1/s)}$).
  - `theorem_th5_5_gt` (Case II: $r_1 > r_2 \ge 1$,
    $N \asymp \delta^{-1/(\mu - 1/p + 1/s)}$ and
    $\gamma \in (1, \gamma_{L_2, 1}) \cup (\gamma_{L_2, 1}, \gamma_{L_2, 2}) \cup
    (\gamma_{L_2, 2}, \gamma_{L_2, 3})$).

## Source correspondence

* `main.tex`, Theorem 4.4 `\label{Th5.5}` (lines 1571–1668).

## Formalization notes

None.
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

private lemma doubleOverC_pos_opt {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (s μ : ℝ) :
    0 < doubleOverC r₁ r₂ s μ := by
  have _ := hr₁
  have htc := tildeC_pos_opt r₂ s μ
  have hr₂_pos : (0 : ℝ) < r₂ := Nat.cast_pos.mpr hr₂
  have hf1 : (0 : ℝ) < ((2 * r₂).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hf2 : (0 : ℝ) < ((r₁ - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hf3 : (0 : ℝ) < (r₂.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [doubleOverC_def]; positivity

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

/-! ### 2. Theorem 4.4: Optimal Galerkin Radius in $L_2(Q)$ -/

/-- **Theorem 4.4, Case I**: Matching two-sided bounds in both $N$ and $\delta$
for the minimal radius of Galerkin information
$R^{(r_1, r_1)}_{N, \delta}(L^\mu_{s, 2}, L_2, \ell_p)$ when $r_1 = r_2 \ge 1$,
$\mu > 2r_1 - 1/s + 1/2$, and $N \asymp (\delta / \ln^\mu(1/\delta))^{-1/(\mu - 1/p + 1/s)}$,
together with realization by the hyperbolic-cross truncation algorithm
$\mathcal{D}^{(r_1, r_1)}_{n, 1}$ at
$n \asymp (\delta / \ln^{1/p - 1/s}(1/\delta))^{-1/(\mu - 1/p + 1/s)}$. -/
theorem theorem_th5_5_eq {r₁ : ℕ} {s μ c₁ c₂ : ℝ} {p : ENNReal}
    (hs : 1 ≤ s) (hr₁ : 1 ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ)
    (hp : 1 ≤ p) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ δ₀ > 0, δ₀ < 1 ∧
      ∃ c_lo_N > 0, ∃ c_hi_N > 0, ∃ c_lo_δ > 0, ∃ c_hi_δ > 0, ∃ c_n_lo > 0, ∃ c_n_hi > 0,
        ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ → ∀ (N : ℕ),
          c₁ * (δ / (Real.log (1 / δ)) ^ μ) ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) ≤ (N : ℝ) →
          (N : ℝ) ≤ c₂ * (δ / (Real.log (1 / δ)) ^ μ) ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) →
          ENNReal.ofReal (c_lo_N * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2)) ≤
            minimalGalerkinRadiusL2 r₁ r₁ N s μ p δ ∧
          minimalGalerkinRadiusL2 r₁ r₁ N s μ p δ ≤
            ENNReal.ofReal (c_hi_N * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2) *
              (Real.log (N : ℝ)) ^ (μ - 2 * (r₁ : ℝ) + 1)) ∧
          ENNReal.ofReal (c_lo_δ * (δ / (Real.log (1 / δ)) ^ μ) ^
              ((μ - 2 * (r₁ : ℝ) + 1 / s - 1 / 2) / (μ - (p⁻¹).toReal + 1 / s))) ≤
            minimalGalerkinRadiusL2 r₁ r₁ N s μ p δ ∧
          minimalGalerkinRadiusL2 r₁ r₁ N s μ p δ ≤
            ENNReal.ofReal (c_hi_δ *
              (δ * (Real.log (1 / δ)) ^ (1 / s - (p⁻¹).toReal)) ^
                ((μ - 2 * (r₁ : ℝ) + 1 / s - 1 / 2) / (μ - (p⁻¹).toReal + 1 / s)) *
              (Real.log (1 / δ)) ^ (3 / 2 - 1 / s)) ∧
          ∃ n : ℝ,
            c_n_lo * (δ / (Real.log (1 / δ)) ^ ((p⁻¹).toReal - 1 / s)) ^
              (-(1 / (μ - (p⁻¹).toReal + 1 / s))) ≤ n ∧
            n ≤ c_n_hi * (δ / (Real.log (1 / δ)) ^ ((p⁻¹).toReal - 1 / s)) ^
              (-(1 / (μ - (p⁻¹).toReal + 1 / s))) ∧
            (Real.hyperbolicCross r₁ r₁ n 1).card ≤ N ∧
            algorithmErrorL2 r₁ r₁ s μ p δ (Real.hyperbolicCross r₁ r₁ n 1)
              (truncAlgL2 r₁ r₁ (Real.hyperbolicCross r₁ r₁ n 1)) ≤
              ENNReal.ofReal (c_hi_N * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2) *
                (Real.log (N : ℝ)) ^ (μ - 2 * (r₁ : ℝ) + 1)) ∧
            algorithmErrorL2 r₁ r₁ s μ p δ (Real.hyperbolicCross r₁ r₁ n 1)
              (truncAlgL2 r₁ r₁ (Real.hyperbolicCross r₁ r₁ n 1)) ≤
              ENNReal.ofReal (c_hi_δ *
                (δ * (Real.log (1 / δ)) ^ (1 / s - (p⁻¹).toReal)) ^
                  ((μ - 2 * (r₁ : ℝ) + 1 / s - 1 / 2) / (μ - (p⁻¹).toReal + 1 / s)) *
                (Real.log (1 / δ)) ^ (3 / 2 - 1 / s)) := by
  have hs_pos : 0 < s := by linarith
  have h1s_le : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs_pos.le
  have hinv_le : (p⁻¹).toReal ≤ 1 := toReal_inv_le_one_of_one_le hp
  have hr₁_ge : (1 : ℝ) ≤ r₁ := Nat.one_le_cast.mpr hr₁
  set α := μ - (p⁻¹).toReal + 1 / s
  set A := μ - 2 * (r₁ : ℝ) + 1 / s - 1 / 2
  set β := (p⁻¹).toReal - 1 / s
  have hA_pos : 0 < A := by dsimp [A]; linarith
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hμ_pos : 0 < μ := by linarith
  have hlog_exp_pos : 0 < μ - 2 * (r₁ : ℝ) + 1 := by linarith
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₂
  set C_log := (1 + |β|) / α
  have hC_log_pos : 0 < C_log := div_pos (by positivity) hα_pos
  obtain ⟨C_hc, hC_hc, hcard_bd⟩ := Real.card_hyperbolicCross_le_of_eq_one hr₁ hr₁
  set c_n := min (1 : ℝ) (c₁ / (C_hc * C_log))
  have hc_n_pos : 0 < c_n := lt_min zero_lt_one (by positivity)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_lt1, c_hi_δ, hc_hi_δ, hth1⟩ :=
    theorem_th1_eq hs hr₁ hμ hp hc_n_pos le_rfl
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
  set c_lo_N := doubleOverC r₁ r₁ s μ
  have hc_lo_N : 0 < c_lo_N := doubleOverC_pos_opt hr₁ hr₁ s μ
  set c_lo_δ := c_lo_N * c₂ ^ (-A)
  set c_hi_N := c_hi_δ * c₂ ^ A * (2 * α) ^ (μ - 2 * (r₁ : ℝ) + 1)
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
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := hc1_xhalf_ge2.trans hxhalf_le_c1_sq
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
  have h_lo_N : ENNReal.ofReal (c_lo_N * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2)) ≤
      minimalGalerkinRadiusL2 r₁ r₁ N s μ p δ :=
    theorem_th5_4 hs hr₁ le_rfl hμ hp hδ_pos hN_ge_r1 hN_thresh
  have hN_pos : (0 : ℝ) < N := by linarith
  have hexpA : -μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2 = -A := by dsimp [A]; ring
  have hpow_qN := rpow_neg_le_of_le_mul_rpow hN_pos hc₂_pos hqN_pos hα_pos.ne' hA_pos.le hN_hi
  have h_lo_δ : ENNReal.ofReal (c_lo_δ * qN ^ (A / α)) ≤
      minimalGalerkinRadiusL2 r₁ r₁ N s μ p δ := by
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
        ‖mixedDerivL2 r₁ r₁ f - hcTruncL2 r₁ r₁ n 1 fδ‖ ≤
          c_hi_δ * (δ * (Real.log (1 / δ)) ^ (1 / s - (p⁻¹).toReal)) ^
            ((μ - 2 * (r₁ : ℝ) + 1 / s - 1 / 2) / (μ - (p⁻¹).toReal + 1 / s)) *
            (Real.log (1 / δ)) ^ (3 / 2 - 1 / s) :=
    fun f hf fδ hfδ ↦ hth1 δ hδ_pos
      (hδ_le.trans ((min_le_left _ _).trans (min_le_left _ _))) n le_rfl le_rfl f hf fδ hfδ
  have h_alg_hi_δ := hcTruncL2_algorithmError_le herr_δ
  have h_rad_hi_δ := minimalGalerkinRadiusL2_le_of_hcTruncL2 hcard_le herr_δ
  have hδ_le_N :
      c_hi_δ * (δ * L ^ (1 / s - (p⁻¹).toReal)) ^ (A / α) * L ^ (3 / 2 - 1 / s) ≤
        c_hi_N * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2) *
          (Real.log (N : ℝ)) ^ (μ - 2 * (r₁ : ℝ) + 1) := by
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
    have hL_comb : L ^ A * L ^ (3 / 2 - 1 / s) = L ^ (μ - 2 * (r₁ : ℝ) + 1) := by
      rw [← Real.rpow_add hL_pos]; congr 1; dsimp [A]; ring
    have hL_le_logN : L ≤ (2 * α) * Real.log (N : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hx_half_le_N
      rw [Real.log_rpow hx_pos] at h1
      have h2α_pos : 0 < 2 * α := by positivity
      calc L = (2 * α) * (1 / (2 * α) * L) := by field_simp [h2α_pos.ne']
        _ ≤ (2 * α) * Real.log (N : ℝ) := mul_le_mul_of_nonneg_left h1 h2α_pos.le
    have hL_rpow_le : L ^ (μ - 2 * (r₁ : ℝ) + 1) ≤
        (2 * α) ^ (μ - 2 * (r₁ : ℝ) + 1) *
          (Real.log (N : ℝ)) ^ (μ - 2 * (r₁ : ℝ) + 1) :=
      (Real.rpow_le_rpow hL_pos.le hL_le_logN hlog_exp_pos.le).trans_eq
        (Real.mul_rpow (by positivity) (Real.log_nonneg (by linarith)))
    rw [hexpA]
    calc c_hi_δ * (δ * L ^ (1 / s - (p⁻¹).toReal)) ^ (A / α) * L ^ (3 / 2 - 1 / s)
        ≤ c_hi_δ * (c₂ ^ A * (N : ℝ) ^ (-A) * L ^ A) * L ^ (3 / 2 - 1 / s) := by gcongr
      _ = c_hi_δ * c₂ ^ A * (N : ℝ) ^ (-A) * (L ^ A * L ^ (3 / 2 - 1 / s)) := by ring
      _ = c_hi_δ * c₂ ^ A * (N : ℝ) ^ (-A) * L ^ (μ - 2 * (r₁ : ℝ) + 1) := by rw [hL_comb]
      _ ≤ c_hi_δ * c₂ ^ A * (N : ℝ) ^ (-A) *
            ((2 * α) ^ (μ - 2 * (r₁ : ℝ) + 1) *
              (Real.log (N : ℝ)) ^ (μ - 2 * (r₁ : ℝ) + 1)) := by gcongr
      _ = c_hi_N * (N : ℝ) ^ (-A) * (Real.log (N : ℝ)) ^ (μ - 2 * (r₁ : ℝ) + 1) := by
          dsimp [c_hi_N]; ring
  exact ⟨h_lo_N, h_rad_hi_δ.trans (ENNReal.ofReal_le_ofReal hδ_le_N),
    h_lo_δ, h_rad_hi_δ, n, le_rfl, le_rfl, hcard_le,
    h_alg_hi_δ.trans (ENNReal.ofReal_le_ofReal hδ_le_N), h_alg_hi_δ⟩

/-- **Theorem 4.4, Case II**: Order-optimal two-sided bounds in both $N$ and
$\delta$ for the minimal radius of Galerkin information
$R^{(r_1, r_2)}_{N, \delta}(L^\mu_{s, 2}, L_2, \ell_p)$ when $r_1 > r_2 \ge 1$,
$\mu > 2r_1 - 1/s + 1/2$, $N \asymp \delta^{-1/(\mu - 1/p + 1/s)}$, and
$\gamma \in (1, \gamma_{L_2, 1}) \cup (\gamma_{L_2, 1}, \gamma_{L_2, 2}) \cup
(\gamma_{L_2, 2}, \gamma_{L_2, 3})$, together with explicit realization by the hyperbolic-cross
truncation algorithm $\mathcal{D}^{(r_1, r_2)}_{n, \gamma}$ at
$n \asymp \delta^{-1/(\mu - 1/p + 1/s)}$. -/
theorem theorem_th5_5_gt {r₁ r₂ : ℕ} {s μ γ c₁ c₂ : ℝ} {p : ENNReal}
    (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂) (hr : r₂ < r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ)
    (hp : 1 ≤ p)
    (hγ : (1 < γ ∧ γ < γL2₁ r₁ r₂ s μ) ∨
      (γL2₁ r₁ r₂ s μ < γ ∧ γ < γL2₂ r₁ r₂ s μ) ∨
      (γL2₂ r₁ r₂ s μ < γ ∧ γ < γL2₃ r₁ r₂ s μ))
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ δ₀ > 0, δ₀ < 1 ∧
      ∃ c_lo_N > 0, ∃ c_hi_N > 0, ∃ c_lo_δ > 0, ∃ c_hi_δ > 0, ∃ c_n_lo > 0, ∃ c_n_hi > 0,
        ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ → ∀ (N : ℕ),
          c₁ * δ ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) ≤ (N : ℝ) →
          (N : ℝ) ≤ c₂ * δ ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) →
          ENNReal.ofReal (c_lo_N * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2)) ≤
            minimalGalerkinRadiusL2 r₁ r₂ N s μ p δ ∧
          minimalGalerkinRadiusL2 r₁ r₂ N s μ p δ ≤
            ENNReal.ofReal (c_hi_N * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2)) ∧
          ENNReal.ofReal (c_lo_δ * δ ^ ((μ - 2 * (r₁ : ℝ) + 1 / s - 1 / 2) /
              (μ - (p⁻¹).toReal + 1 / s))) ≤
            minimalGalerkinRadiusL2 r₁ r₂ N s μ p δ ∧
          minimalGalerkinRadiusL2 r₁ r₂ N s μ p δ ≤
            ENNReal.ofReal (c_hi_δ * δ ^ ((μ - 2 * (r₁ : ℝ) + 1 / s - 1 / 2) /
              (μ - (p⁻¹).toReal + 1 / s))) ∧
          ∃ n : ℝ,
            c_n_lo * δ ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) ≤ n ∧
            n ≤ c_n_hi * δ ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) ∧
            (Real.hyperbolicCross r₁ r₂ n γ).card ≤ N ∧
            algorithmErrorL2 r₁ r₂ s μ p δ (Real.hyperbolicCross r₁ r₂ n γ)
              (truncAlgL2 r₁ r₂ (Real.hyperbolicCross r₁ r₂ n γ)) ≤
              ENNReal.ofReal (c_hi_N * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2)) ∧
            algorithmErrorL2 r₁ r₂ s μ p δ (Real.hyperbolicCross r₁ r₂ n γ)
              (truncAlgL2 r₁ r₂ (Real.hyperbolicCross r₁ r₂ n γ)) ≤
              ENNReal.ofReal (c_hi_δ * δ ^ ((μ - 2 * (r₁ : ℝ) + 1 / s - 1 / 2) /
                (μ - (p⁻¹).toReal + 1 / s))) := by
  have hr₁ : 1 ≤ r₁ := hr₂.trans hr.le
  have hs_pos : 0 < s := by linarith
  have h1s_le : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs_pos.le
  have hinv_le : (p⁻¹).toReal ≤ 1 := toReal_inv_le_one_of_one_le hp
  have hr₁_ge : (1 : ℝ) ≤ r₁ := Nat.one_le_cast.mpr hr₁
  obtain ⟨hc1_gt, h12_lt, _⟩ := gammaCritL2_ordered hr hμ
  have hγ_gt1 : 1 < γ := hγ.elim (fun h ↦ h.1)
    (fun h ↦ h.elim (fun h1 ↦ hc1_gt.trans h1.1) (fun h2 ↦ (hc1_gt.trans h12_lt).trans h2.1))
  have hγ_reg : (1 ≤ γ ∧ γ < γL2₁ r₁ r₂ s μ) ∨
      (γL2₁ r₁ r₂ s μ < γ ∧ γ < γL2₂ r₁ r₂ s μ) ∨
      (γL2₂ r₁ r₂ s μ < γ ∧ γ < γL2₃ r₁ r₂ s μ) :=
    hγ.elim (fun h ↦ Or.inl ⟨h.1.le, h.2⟩) Or.inr
  set α := μ - (p⁻¹).toReal + 1 / s
  set A := μ - 2 * (r₁ : ℝ) + 1 / s - 1 / 2
  have hA_pos : 0 < A := by dsimp [A]; linarith
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₂
  obtain ⟨C_hc, hC_hc, hcard_bd⟩ := Real.card_hyperbolicCross_le_of_one_lt hr₁ hr₂ hγ_gt1
  set c_n := min (1 : ℝ) (c₁ / C_hc)
  have hc_n_pos : 0 < c_n := lt_min zero_lt_one (by positivity)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_lt1, c_hi_δ, hc_hi_δ, hth1_inst⟩ :=
    theorem_th1_gt_reg hs hr₂ hr hμ hp hγ_reg hc_n_pos le_rfl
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
  have hc_dbl : 0 < doubleOverC r₁ r₂ s μ := doubleOverC_pos_opt hr₁ hr₂ s μ
  set c_lo_N := doubleOverC r₁ r₂ s μ * C_ratio ^ (-A)
  have hc_lo_N : 0 < c_lo_N := mul_pos hc_dbl (by positivity)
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
  have hexpA : -μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2 = -A := by dsimp [A]; ring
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
  have h_lo_N : ENNReal.ofReal (c_lo_N * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2)) ≤
      minimalGalerkinRadiusL2 r₁ r₂ N s μ p δ := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans
      ((theorem_th5_4 hs hr₂ hr.le hμ hp hδ_pos hr₁_le_N' hN'_thresh).trans
        (minimalGalerkinRadiusL2_antitone_N hN_le_N' s μ p δ))
    rw [hexpA]
    have hpow := Real.rpow_le_rpow_of_nonpos hN'_pos hN'_le_N (neg_nonpos.mpr hA_pos.le)
    rw [Real.mul_rpow hC_ratio_pos.le hN_pos.le] at hpow
    calc c_lo_N * (N : ℝ) ^ (-A)
        = doubleOverC r₁ r₂ s μ * (C_ratio ^ (-A) * (N : ℝ) ^ (-A)) := by dsimp [c_lo_N]; ring
      _ ≤ doubleOverC r₁ r₂ s μ * (N' : ℝ) ^ (-A) := mul_le_mul_of_nonneg_left hpow hc_dbl.le
  have hpow_δ_N := rpow_neg_le_of_le_mul_rpow hN_pos hc₂_pos hδ_pos hα_pos.ne' hA_pos.le hN_hi
  have h_lo_δ : ENNReal.ofReal (c_lo_δ * δ ^ (A / α)) ≤
      minimalGalerkinRadiusL2 r₁ r₂ N s μ p δ := by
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
        ‖mixedDerivL2 r₁ r₂ f - hcTruncL2 r₁ r₂ n γ fδ‖ ≤
          c_hi_δ * δ ^ ((μ - 2 * (r₁ : ℝ) + 1 / s - 1 / 2) / (μ - (p⁻¹).toReal + 1 / s)) :=
    fun f hf fδ hfδ ↦ hth1_inst δ hδ_pos (hδ_le.trans (min_le_left _ _)) n le_rfl le_rfl f hf fδ hfδ
  have h_alg_hi_δ := hcTruncL2_algorithmError_le herr_δ
  have h_rad_hi_δ := minimalGalerkinRadiusL2_le_of_hcTruncL2 hcard_le herr_δ
  have hδ_le_N : c_hi_δ * δ ^ (A / α) ≤ c_hi_N * (N : ℝ) ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2) := by
    rw [hexpA]
    calc c_hi_δ * δ ^ (A / α)
        = (c_hi_δ * c₂ ^ A) * (c₂ ^ (-A) * δ ^ (A / α)) := by
          rw [mul_assoc, ← mul_assoc (c₂ ^ A), ← Real.rpow_add hc₂_pos, add_neg_cancel,
            Real.rpow_zero, one_mul]
      _ ≤ c_hi_N * (N : ℝ) ^ (-A) := mul_le_mul_of_nonneg_left hpow_δ_N (by positivity)
  exact ⟨h_lo_N, h_rad_hi_δ.trans (ENNReal.ofReal_le_ofReal hδ_le_N),
    h_lo_δ, h_rad_hi_δ, n, le_rfl, le_rfl, hcard_le,
    h_alg_hi_δ.trans (ENNReal.ofReal_le_ofReal hδ_le_N), h_alg_hi_δ⟩

end Papers.arxiv_2309_09710
