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
public import Papers.arxiv_2310_04544.HalaszMeanValue

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv

/-!
# Core Zero-Density Engine and Theorem 1 (`\label{th:1}`, `\eqref{eq:2.7}`)

Assembles the mollified Gaussian-smoothed Perron contour shift (`mollifier_gauss_contour_bound`),
zero-detection lower bound (`exists_mollifier_zero_lower_bound`), dyadic subdivision
(`exists_dyadic_mollifier_pigeonhole`), `h`-th Dirichlet polynomial powering
(`exists_dyadic_power_large_sum`), and Halász mean-value separation (`halasz_mean_value_separated`)
to prove:

- `exists_eta_density_bound_of_alphas`: general two-abscissa Halász–Pintz density bound
  `B(η) ≤ max (4 * μ(α₁) / (1 - α₁ - η)) (3 * μ(α₂) / (1 - α₂ - 2η))` whenever `0 ≤ α₁ < 1 - η`
  and `0 ≤ α₂ < 1 - 2η`.
- `theorem_1` (`\label{th:1}`, `\eqref{eq:2.7}`): for every `ℓ ≥ 1` and `η < 2^{-ℓ}`,
  `B(η) ≤ max (4 * u_ℓ(η)) (3 * v_ℓ(η))`.
-/

open scoped Real Topology
open Complex Filter Finset

namespace Papers.arxiv_2310_04544

/-! ### Section 1: Logarithmic-to-Power Dominance and Low-Band Helpers -/

/-- Auxiliary threshold helper: for any `c > 0`, `A ≥ 0`, and `n : ℕ`, there exists `T₀ ≥ 4` such
that for all `T ≥ T₀`, `A * (Real.log T + 2) ^ n ≤ T ^ c`. -/
private lemma exists_threshold_mul_log_pow_le_rpow {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (n : ℕ) :
    ∃ T₀ : ℝ, 4 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → A * (Real.log T + 2) ^ n ≤ T ^ c := by
  by_cases hA0 : A = 0
  · refine ⟨4, le_rfl, fun T _ ↦ ?_⟩
    rw [hA0, zero_mul]
    positivity
  · obtain ⟨C₁, hC₁, hlog⟩ := exists_log_add_two_pow_le_rpow n (half_pos hc)
    set B_eff : ℝ := A * (3 : ℝ) ^ n * C₁
    set T₀ : ℝ := max 4 (Real.exp (B_eff / (c / 2)))
    refine ⟨T₀, le_max_left _ _, fun T hT ↦ ?_⟩
    have hT_ge4 : 4 ≤ T := le_trans (le_max_left _ _) hT
    have hT_pos : 0 < T := by linarith
    have hlog_ge1 : 1 ≤ Real.log (T + 2) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (T + 2) :=
            Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hlog_le_3 : Real.log T + 2 ≤ 3 * Real.log (T + 2) := by
      have hlt : Real.log T ≤ Real.log (T + 2) := Real.log_le_log hT_pos (by linarith)
      linarith
    have hpow_le : (Real.log T + 2) ^ n ≤ (3 : ℝ) ^ n * C₁ * T ^ (c / 2) := by
      have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
      calc (Real.log T + 2) ^ n
          ≤ (3 * Real.log (T + 2)) ^ n := pow_le_pow_left₀ (by linarith) hlog_le_3 n
        _ = (3 : ℝ) ^ n * (Real.log (T + 2)) ^ n := mul_pow _ _ _
        _ ≤ (3 : ℝ) ^ n * (C₁ * T ^ (c / 2)) := by gcongr; exact hlog T (by linarith)
        _ = (3 : ℝ) ^ n * C₁ * T ^ (c / 2) := by ring
    have hBeff_le : B_eff ≤ T ^ (c / 2) := by
      have hexp_le : Real.exp (B_eff / (c / 2)) ≤ T := le_trans (le_max_right _ _) hT
      have hlog_ge : B_eff / (c / 2) ≤ Real.log T := by
        calc B_eff / (c / 2) = Real.log (Real.exp (B_eff / (c / 2))) := (Real.log_exp _).symm
          _ ≤ Real.log T := Real.log_le_log (Real.exp_pos _) hexp_le
      have hmul : B_eff ≤ (c / 2) * Real.log T := by
        rw [div_le_iff₀ (half_pos hc)] at hlog_ge
        linarith
      calc B_eff ≤ (c / 2) * Real.log T := hmul
        _ ≤ Real.exp ((c / 2) * Real.log T) := by
            linarith [Real.add_one_le_exp ((c / 2) * Real.log T)]
        _ = T ^ (c / 2) := by rw [Real.rpow_def_of_pos hT_pos, mul_comm]
    calc A * (Real.log T + 2) ^ n
        ≤ A * ((3 : ℝ) ^ n * C₁ * T ^ (c / 2)) := mul_le_mul_of_nonneg_left hpow_le hA
      _ = B_eff * T ^ (c / 2) := by dsimp only [B_eff]; ring
      _ ≤ T ^ (c / 2) * T ^ (c / 2) := by gcongr
      _ = T ^ (c / 2 + c / 2) := (Real.rpow_add hT_pos _ _).symm
      _ = T ^ c := by congr 1; ring

/-- Cardinality bound for a `1`-separated set of zeros in
`|Im ρ| ≤ T_band ≤ 8 * C_L * (log T + 2)`. -/
private lemma card_separated_le_of_im_le {T T_band C_L : ℝ} {S : Finset ℂ}
    (hCL_ge4 : 4 ≤ C_L) (hlogT_ge1 : 1 ≤ Real.log T)
    (hTb_le : T_band ≤ 8 * C_L * (Real.log T + 2))
    (hS_im : ∀ ρ ∈ S, |ρ.im| ≤ T_band)
    (hS_sep : ∀ ρ₁ ∈ S, ∀ ρ₂ ∈ S, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) :
    (S.card : ℝ) + 1 ≤ 20 * C_L * (Real.log T + 2) := by
  set N_b : ℕ := Nat.ceil (8 * C_L * (Real.log T + 2))
  have hTb_le_Nb : T_band ≤ (N_b : ℝ) := hTb_le.trans (Nat.le_ceil _)
  let buck : ℂ → ℤ := fun ρ ↦ Int.floor ρ.im
  have hmaps : ∀ ρ ∈ S, buck ρ ∈ Finset.Icc (-(N_b : ℤ)) (N_b : ℤ) := by
    intro ρ hρ
    have habs := abs_le.mp ((hS_im ρ hρ).trans hTb_le_Nb)
    rw [Finset.mem_Icc]
    refine ⟨Int.le_floor.mpr (by push_cast; linarith), ?_⟩
    exact Int.floor_le_iff.mpr (by push_cast; linarith)
  have hinj : Set.InjOn buck (S : Set ℂ) := by
    intro ρ₁ hρ₁ ρ₂ hρ₂ heq
    by_contra hne
    have h1 := Int.floor_le ρ₁.im
    have h2 := Int.lt_floor_add_one ρ₁.im
    have h3 := Int.floor_le ρ₂.im
    have h4 := Int.lt_floor_add_one ρ₂.im
    dsimp only [buck] at heq
    rw [heq] at h1 h2
    have hdiff : |ρ₁.im - ρ₂.im| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    linarith [hS_sep ρ₁ hρ₁ ρ₂ hρ₂ hne]
  have hcard_nat : S.card ≤ (Finset.Icc (-(N_b : ℤ)) (N_b : ℤ)).card := by
    calc S.card = (S.image buck).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc (-(N_b : ℤ)) (N_b : ℤ)).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
  have hcard_icc : ((Finset.Icc (-(N_b : ℤ)) (N_b : ℤ)).card : ℝ) = 2 * (N_b : ℝ) + 1 := by
    rw [Int.card_Icc]
    norm_cast
    omega
  have hNb_lt : (N_b : ℝ) ≤ 8 * C_L * (Real.log T + 2) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hcard_r : (S.card : ℝ) ≤ 2 * (N_b : ℝ) + 1 := by
    exact_mod_cast (Nat.cast_le.mpr hcard_nat).trans_eq hcard_icc
  have hlog1 : (1 : ℝ) ≤ Real.log T + 2 := by linarith
  nlinarith only [hcard_r, hNb_lt, hlog1, hCL_ge4]

/-! ### Section 2: High-Band Zero Detection and Halász Reduction Helpers -/

/-- High-band (`8 * L ≤ T_band`) zero-detection step (`\eqref{eq:3.8}`–`\eqref{eq:3.11}`):
verifies the three error bounds (`≤ 1/8`, `≤ 1/8`, `≤ 1/4`) and deduces the `1/2` lower bound on
the mollified Dirichlet sum for a zero `ρ` in `[1 - η, 1) × [-T_band, T_band]`. -/
private lemma mollifier_sum_lower_bound_on_high_band {X : ℕ} (hX_ge1 : 1 ≤ X)
    {η α₁ δ₁ u_val ε' ε_x ε₁ c_small C_cont C_L C_μ1 T T_band L lam : ℝ}
    (hη0 : 0 < η) (hη_half : η < 1 / 2)
    (hα1_0 : 0 ≤ α₁) (hα1_lt1 : α₁ < 1)
    (hδ1_def : δ₁ = (1 - α₁) - η) (hδ1_pos : 0 < δ₁)
    (hu_def : u_val = lindelofMu α₁ / δ₁) (hu_nn : 0 ≤ u_val)
    (hε'_pos : 0 < ε') (hε'_le_δ1 : ε' ≤ δ₁ / 16)
    (hεx_def : ε_x = δ₁ * (ε' / 4)) (hε1_def : ε₁ = δ₁ * (ε' / 4))
    (hcs_le_δ1 : c_small ≤ δ₁ * (ε' / 4))
    (hC_cont : 0 < C_cont) (hCL_ge4 : 4 ≤ C_L) (hC_μ1 : 1 ≤ C_μ1)
    (hT_ge2 : 2 ≤ T) (hlogT_ge1 : 1 ≤ Real.log T)
    (hX_le : (X : ℝ) ≤ 2 * T ^ ε_x)
    (hlam_def : lam = (u_val + ε') * Real.log T)
    (hL_ge2 : 2 ≤ L) (hlam_le_L : lam ≤ L) (hlogT_le_L : Real.log T ≤ L)
    (hL_le_CL : L ≤ C_L * Real.log T) (hsqrtL_le : Real.sqrt L ≤ C_L * Real.log T)
    (hTb_large : 8 * L ≤ T_band) (hTb_hi : T_band ≤ T)
    (hA1_app : (8 * Real.exp 8 * C_L) * (Real.log T + 2) ^ 1 ≤ T ^ (4 * ε'))
    (hA2_app : (128 * Real.exp (9 / 2 : ℝ) * C_L) * (Real.log T + 2) ^ 1 ≤ T ^ (1 / 2 : ℝ))
    (hA3_app : (16 * C_cont * δ₁⁻¹ * (C_L ^ 2 + (1 - α₁)⁻¹) *
      C_μ1 * (2 : ℝ) ^ (lindelofMu α₁ + ε₁)) * (Real.log T + 2) ^ 2 ≤ T ^ c_small)
    (hA5_app : (16 * C_cont * δ₁⁻¹ * (C_L ^ 2 + (1 - α₁)⁻¹)) * (Real.log T + 2) ^ 2 ≤
      T ^ (1 / 2 : ℝ))
    {ρ : ℂ} (hρ_lo : 1 - η ≤ ρ.re) (hρ_lt1 : ρ.re < 1)
    (hcont_ρ : ‖mollifierGaussIntegral X L lam ρ‖ ≤
      C_cont * (X : ℝ) * (ρ.re - α₁)⁻¹ * (L ^ 2 + (1 - α₁)⁻¹) *
        (C_μ1 * (2 * T_band) ^ (lindelofMu α₁ + ε₁) * Real.exp (-lam * (ρ.re - α₁)) +
          Real.exp (lam * (1 - ρ.re)) * Real.exp (-(T_band ^ 2 / (4 * L))))) :
    (1 / 2 : ℝ) ≤
      ‖∑ n ∈ Finset.Ioc X (Nat.floor (Real.exp (lam + 3))),
        mollifierCoeff X n * (n : ℂ) ^ (-ρ) * gaussianPerronWeight L lam n‖ := by
  have hT_pos : 0 < T := by linarith
  have hL_pos : 0 < L := by linarith
  have hCL_pos : 0 < C_L := by linarith
  have hC_μ1_pos : 0 < C_μ1 := by linarith
  have hTb_pos : 0 < T_band := by linarith
  have h1a_pos : 0 < 1 - α₁ := by linarith
  have hμα1_nn : 0 ≤ lindelofMu α₁ := lindelofMu_nonneg α₁
  have hεx_pos : 0 < ε_x := by rw [hεx_def]; positivity
  have hε1_pos : 0 < ε₁ := by rw [hε1_def]; positivity
  have hlam_pos : 0 < lam := by rw [hlam_def]; positivity
  have herr1 : Real.exp 8 * Real.sqrt L * Real.exp (-4 * lam) ≤ 1 / 8 := by
    have hexp_lam : Real.exp (-4 * lam) = T ^ (-4 * (u_val + ε')) := by
      rw [hlam_def, Real.rpow_def_of_pos hT_pos]
      congr 1; ring
    have hT_pow_le : T ^ (-4 * (u_val + ε')) ≤ T ^ (-4 * ε') :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hnum_le : 8 * Real.exp 8 * Real.sqrt L ≤ T ^ (4 * ε') := by
      calc 8 * Real.exp 8 * Real.sqrt L
          ≤ 8 * Real.exp 8 * (C_L * Real.log T) := by gcongr
        _ = (8 * Real.exp 8 * C_L) * Real.log T := by ring
        _ ≤ (8 * Real.exp 8 * C_L) * (Real.log T + 2) ^ 1 := by
            rw [pow_one]; gcongr; linarith
        _ ≤ T ^ (4 * ε') := hA1_app
    calc Real.exp 8 * Real.sqrt L * Real.exp (-4 * lam)
        = (8 * Real.exp 8 * Real.sqrt L) * T ^ (-4 * (u_val + ε')) / 8 := by
            rw [hexp_lam]; ring
      _ ≤ T ^ (4 * ε') * T ^ (-4 * ε') / 8 := by gcongr
      _ = 1 / 8 := by
            rw [← Real.rpow_add hT_pos]
            have hz : 4 * ε' + -4 * ε' = 0 := by ring
            rw [hz, Real.rpow_zero]
  have herr2 : 16 * Real.exp (9 / 2 : ℝ) * Real.sqrt L * Real.exp (-L / 2) ≤ 1 / 8 := by
    have hexp_L : Real.exp (-L / 2) ≤ T ^ (-(1 / 2 : ℝ)) := by
      calc Real.exp (-L / 2) ≤ Real.exp (-(1 / 2 : ℝ) * Real.log T) :=
            Real.exp_le_exp.mpr (by linarith only [hlogT_le_L])
        _ = T ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_def_of_pos hT_pos, mul_comm]
    have hnum_le : 128 * Real.exp (9 / 2 : ℝ) * Real.sqrt L ≤ T ^ (1 / 2 : ℝ) := by
      calc 128 * Real.exp (9 / 2 : ℝ) * Real.sqrt L
          ≤ 128 * Real.exp (9 / 2 : ℝ) * (C_L * Real.log T) := by gcongr
        _ = (128 * Real.exp (9 / 2 : ℝ) * C_L) * Real.log T := by ring
        _ ≤ (128 * Real.exp (9 / 2 : ℝ) * C_L) * (Real.log T + 2) ^ 1 := by
            rw [pow_one]; gcongr; linarith
        _ ≤ T ^ (1 / 2 : ℝ) := hA2_app
    calc 16 * Real.exp (9 / 2 : ℝ) * Real.sqrt L * Real.exp (-L / 2)
        = (128 * Real.exp (9 / 2 : ℝ) * Real.sqrt L) * Real.exp (-L / 2) / 8 := by ring
      _ ≤ T ^ (1 / 2 : ℝ) * T ^ (-(1 / 2 : ℝ)) / 8 := by gcongr
      _ = 1 / 8 := by
            rw [← Real.rpow_add hT_pos]
            have hz : (1 / 2 : ℝ) + -(1 / 2 : ℝ) = 0 := by ring
            rw [hz, Real.rpow_zero]
  have herr3 : ‖mollifierGaussIntegral X L lam ρ‖ ≤ 1 / 4 := by
    have hra_ge : δ₁ ≤ ρ.re - α₁ := by rw [hδ1_def] at *; linarith only [hρ_lo]
    have hra_pos : 0 < ρ.re - α₁ := lt_of_lt_of_le hδ1_pos hra_ge
    have hra_inv : (ρ.re - α₁)⁻¹ ≤ δ₁⁻¹ := inv_anti₀ hδ1_pos hra_ge
    have hL2_le : L ^ 2 + (1 - α₁)⁻¹ ≤ (C_L ^ 2 + (1 - α₁)⁻¹) * (Real.log T + 2) ^ 2 := by
      have hL2 : L ^ 2 ≤ C_L ^ 2 * (Real.log T + 2) ^ 2 := by
        calc L ^ 2 ≤ (C_L * Real.log T) ^ 2 := pow_le_pow_left₀ hL_pos.le hL_le_CL 2
          _ = C_L ^ 2 * (Real.log T) ^ 2 := by ring
          _ ≤ C_L ^ 2 * (Real.log T + 2) ^ 2 := by gcongr; linarith only [hlogT_ge1]
      have hlog_ge1 : 1 ≤ (Real.log T + 2) ^ 2 := one_le_pow₀ (by linarith only [hlogT_ge1])
      nlinarith only [hL2, hlog_ge1, inv_nonneg.mpr h1a_pos.le]
    have hE1_bd : C_cont * (X : ℝ) * (ρ.re - α₁)⁻¹ * (L ^ 2 + (1 - α₁)⁻¹) *
        (C_μ1 * (2 * T_band) ^ (lindelofMu α₁ + ε₁) * Real.exp (-lam * (ρ.re - α₁))) ≤ 1 / 8 := by
      have hexp_E1 : Real.exp (-lam * (ρ.re - α₁)) ≤ T ^ (-lindelofMu α₁ - δ₁ * ε') := by
        have hmul_le : -lam * (ρ.re - α₁) ≤ -lam * δ₁ := by nlinarith only [hlam_pos, hra_ge]
        have hident : -lam * δ₁ = (-lindelofMu α₁ - δ₁ * ε') * Real.log T := by
          rw [hlam_def, hu_def]
          field_simp [hδ1_pos.ne']
          ring
        calc Real.exp (-lam * (ρ.re - α₁)) ≤ Real.exp (-lam * δ₁) :=
              Real.exp_le_exp.mpr hmul_le
          _ = Real.exp ((-lindelofMu α₁ - δ₁ * ε') * Real.log T) := by rw [hident]
          _ = T ^ (-lindelofMu α₁ - δ₁ * ε') := by rw [Real.rpow_def_of_pos hT_pos, mul_comm]
      have hTb_pow_le : (2 * T_band) ^ (lindelofMu α₁ + ε₁) ≤ (2 * T) ^ (lindelofMu α₁ + ε₁) :=
        Real.rpow_le_rpow (by positivity) (by linarith only [hTb_hi])
          (add_nonneg hμα1_nn hε1_pos.le)
      have h2T_pow : (2 * T) ^ (lindelofMu α₁ + ε₁) =
          (2 : ℝ) ^ (lindelofMu α₁ + ε₁) * T ^ (lindelofMu α₁ + ε₁) :=
        Real.mul_rpow zero_le_two hT_pos.le
      have hT_cancel : T ^ ε_x * (T ^ (lindelofMu α₁ + ε₁) * T ^ (-lindelofMu α₁ - δ₁ * ε')) =
          T ^ (-(δ₁ * (ε' / 2))) := by
        rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]
        congr 1; rw [hεx_def, hε1_def]; ring
      have hT_cs_le : T ^ c_small * T ^ (-(δ₁ * (ε' / 2))) ≤ 1 := by
        rw [← Real.rpow_add hT_pos]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hT_ge2])
          (by nlinarith only [hcs_le_δ1, hδ1_pos, hε'_pos])
      calc C_cont * (X : ℝ) * (ρ.re - α₁)⁻¹ * (L ^ 2 + (1 - α₁)⁻¹) *
            (C_μ1 * (2 * T_band) ^ (lindelofMu α₁ + ε₁) * Real.exp (-lam * (ρ.re - α₁)))
          ≤ C_cont * (2 * T ^ ε_x) * δ₁⁻¹ * ((C_L ^ 2 + (1 - α₁)⁻¹) * (Real.log T + 2) ^ 2) *
              (C_μ1 * ((2 : ℝ) ^ (lindelofMu α₁ + ε₁) * T ^ (lindelofMu α₁ + ε₁)) *
                T ^ (-lindelofMu α₁ - δ₁ * ε')) := by
            rw [← h2T_pow]; gcongr
        _ = ((16 * C_cont * δ₁⁻¹ * (C_L ^ 2 + (1 - α₁)⁻¹) *
              C_μ1 * (2 : ℝ) ^ (lindelofMu α₁ + ε₁)) * (Real.log T + 2) ^ 2) *
              (T ^ ε_x * (T ^ (lindelofMu α₁ + ε₁) * T ^ (-lindelofMu α₁ - δ₁ * ε'))) / 8 := by
            ring
        _ ≤ T ^ c_small * T ^ (-(δ₁ * (ε' / 2))) / 8 := by
            rw [hT_cancel]; gcongr
        _ ≤ 1 / 8 := by linarith only [hT_cs_le]
    have hE2_bd : C_cont * (X : ℝ) * (ρ.re - α₁)⁻¹ * (L ^ 2 + (1 - α₁)⁻¹) *
        (Real.exp (lam * (1 - ρ.re)) * Real.exp (-(T_band ^ 2 / (4 * L)))) ≤ 1 / 8 := by
      have hT2_4L : 2 * L ≤ T_band ^ 2 / (4 * L) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith only [hL_ge2, hTb_large]
      have hexp_E2 : Real.exp (lam * (1 - ρ.re)) * Real.exp (-(T_band ^ 2 / (4 * L))) ≤
          T ^ (-1 : ℝ) := by
        rw [← Real.exp_add]
        have hlam_r : lam * (1 - ρ.re) ≤ L := by
          have h1ρ : 1 - ρ.re ≤ 1 := by linarith only [hρ_lo, hη_half]
          calc lam * (1 - ρ.re) ≤ L * 1 :=
                mul_le_mul hlam_le_L h1ρ (by linarith only [hρ_lt1]) hL_pos.le
            _ = L := mul_one L
        calc Real.exp (lam * (1 - ρ.re) + -(T_band ^ 2 / (4 * L)))
            ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith only [hlam_r, hT2_4L])
          _ ≤ Real.exp ((-1 : ℝ) * Real.log T) :=
              Real.exp_le_exp.mpr (by linarith only [hlogT_le_L])
          _ = T ^ (-1 : ℝ) := by rw [Real.rpow_def_of_pos hT_pos, mul_comm]
      have hεx_le_qtr : ε_x ≤ 1 / 4 := by
        rw [hεx_def]
        have hδ1_lt1 : δ₁ ≤ 1 := by rw [hδ1_def]; linarith only [hα1_0, hη0]
        nlinarith only [hδ1_lt1, hε'_pos, hε'_le_δ1]
      have hT_half_le : T ^ (1 / 2 : ℝ) * (T ^ ε_x * T ^ (-1 : ℝ)) ≤ 1 := by
        rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hT_ge2])
          (by linarith only [hεx_le_qtr])
      calc C_cont * (X : ℝ) * (ρ.re - α₁)⁻¹ * (L ^ 2 + (1 - α₁)⁻¹) *
            (Real.exp (lam * (1 - ρ.re)) * Real.exp (-(T_band ^ 2 / (4 * L))))
          ≤ C_cont * (2 * T ^ ε_x) * δ₁⁻¹ * ((C_L ^ 2 + (1 - α₁)⁻¹) * (Real.log T + 2) ^ 2) *
              T ^ (-1 : ℝ) := by gcongr
        _ = ((16 * C_cont * δ₁⁻¹ * (C_L ^ 2 + (1 - α₁)⁻¹)) * (Real.log T + 2) ^ 2) *
              (T ^ ε_x * T ^ (-1 : ℝ)) / 8 := by ring
        _ ≤ T ^ (1 / 2 : ℝ) * (T ^ ε_x * T ^ (-1 : ℝ)) / 8 := by gcongr
        _ ≤ 1 / 8 := by linarith only [hT_half_le]
    refine hcont_ρ.trans ?_
    rw [mul_add]
    linarith only [hE1_bd, hE2_bd]
  exact exists_mollifier_zero_lower_bound hX_ge1 hL_ge2 hlam_pos.le hlam_le_L
    (by linarith) herr1 herr2 herr3

/-- Dyadic pigeonhole and `h`-th power witness on the high band
(`\eqref{eq:3.11}`–`\eqref{eq:3.12}`). -/
private lemma exists_halasz_dyadic_witness_on_high_band {X H_nat : ℕ}
    {L lam u_val v_val B_tgt ε' ε_x C_f T W : ℝ} {S : Finset ℂ}
    (hX_ge2 : 2 ≤ X) (hL_ge2 : 2 ≤ L) (hlam_nn : 0 ≤ lam) (hlam_le_L : lam ≤ L)
    (hε'_pos : 0 < ε') (hεx_pos : 0 < ε_x) (hC_f : 0 < C_f) (hv_nn : 0 ≤ v_val)
    (hBu : 4 * u_val ≤ B_tgt) (hBv : 3 * v_val ≤ B_tgt)
    (hH_bound : (v_val + ε') / ε_x + 2 ≤ (H_nat : ℝ))
    (hT_ge2 : 2 ≤ T) (hlogT_ge1 : 1 ≤ Real.log T)
    (hX_ge_rpow : T ^ ε_x ≤ (X : ℝ))
    (hlam_def : lam = (u_val + ε') * Real.log T)
    (hW_def : W = T ^ (v_val + ε')) (hW_ge2 : 2 ≤ W)
    (hf_bd : ∀ {n : ℕ}, 1 ≤ n → ‖gaussianPerronWeight L lam n‖ ≤ C_f * L * (1 + Real.log L))
    (hS_ne : S.Nonempty)
    (hzero_lb : ∀ ρ ∈ S, (1 / 2 : ℝ) ≤
      ‖∑ n ∈ Finset.Ioc X (Nat.floor (Real.exp (lam + 3))),
        mollifierCoeff X n * (n : ℂ) ^ (-ρ) * gaussianPerronWeight L lam n‖) :
    ∃ (h M : ℕ) (b_star : ℕ → ℂ),
      2 ≤ h ∧ h ≤ H_nat ∧ 1 ≤ M ∧ W ≤ (M : ℝ) ∧
      (M : ℝ) ≤ ((2 : ℝ) ^ H_nat * Real.exp 6) * T ^ (B_tgt / 2 + 2 * ε') ∧
      (S.card : ℝ) / ((h : ℝ) * (4 * (L + 4)) ^ h) ≤
        ∑ ρ ∈ S, ‖∑ m ∈ Finset.Ioc M (2 * M), b_star m * (m : ℂ) ^ (-ρ)‖ ∧
      ∑ m ∈ Finset.Ioc M (2 * M), ‖b_star m‖ ^ 2 ≤
        (C_f * L * (1 + Real.log L)) ^ (2 * h) * (2 * M : ℝ) *
          (1 + Real.log (2 * M : ℝ)) ^ (4 * h ^ 2 - 1) := by
  have hX_ge1 : 1 ≤ X := by omega
  have hT_pos : 0 < T := by linarith
  obtain ⟨U, hU_geX, hU_leY1, hdyad_lb⟩ :=
    exists_dyadic_mollifier_pigeonhole hX_ge1 hL_ge2 hlam_nn hlam_le_L hS_ne hzero_lb
  have hU_ge2 : 2 ≤ U := le_trans hX_ge2 hU_geX
  obtain ⟨h, hh_ge2, hW_le_Uh, hUh_le_max, hh_le_log⟩ :=
    exists_dyadic_power_exponent (U := (U : ℝ)) (W := W) (by exact_mod_cast hU_ge2) hW_ge2
  have hh_ge1 : 1 ≤ h := by omega
  have hh_le_H : h ≤ H_nat := by
    have hlogU_ge : ε_x * Real.log T ≤ Real.log (U : ℝ) := by
      have hTx_le_U : T ^ ε_x ≤ (U : ℝ) := hX_ge_rpow.trans (Nat.cast_le.mpr hU_geX)
      calc ε_x * Real.log T = Real.log (T ^ ε_x) := by
            rw [Real.rpow_def_of_pos hT_pos, Real.log_exp, mul_comm]
        _ ≤ Real.log (U : ℝ) := Real.log_le_log (by positivity) hTx_le_U
    have hdiv_le : Real.log W / Real.log (U : ℝ) ≤ (v_val + ε') / ε_x := by
      have hlogW_eq : Real.log W = (v_val + ε') * Real.log T := by
        rw [hW_def, Real.rpow_def_of_pos hT_pos, Real.log_exp, mul_comm]
      have hlogT_ne : Real.log T ≠ 0 := by linarith only [hlogT_ge1]
      rw [hlogW_eq, ← mul_div_mul_right (v_val + ε') ε_x hlogT_ne]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hlogU_ge
    have hh_real : (h : ℝ) ≤ (H_nat : ℝ) := by
      linarith only [hh_le_log, hdiv_le, hH_bound]
    exact Nat.cast_le.mp hh_real
  obtain ⟨M, b_star, hM_ge_Uh, hM_le_2Uh, hM_lb, hM_l2⟩ :=
    exists_dyadic_power_large_sum hX_ge1 (by omega) hh_ge1 hL_ge2 hC_f
      (fun _n hn ↦ hf_bd hn) hS_ne hdyad_lb
  have hM_ge1 : 1 ≤ M := le_trans (Nat.one_le_pow h U (by omega)) hM_ge_Uh
  have hM_ge_W : W ≤ (M : ℝ) := hW_le_Uh.trans (by exact_mod_cast hM_ge_Uh)
  have hM_le_exp : (M : ℝ) ≤ ((2 : ℝ) ^ H_nat * Real.exp 6) * T ^ (B_tgt / 2 + 2 * ε') := by
    have hU_le_Y1 : (U : ℝ) ≤ Real.exp 3 * T ^ (u_val + ε') := by
      calc (U : ℝ) ≤ (Nat.floor (Real.exp (lam + 3)) : ℝ) := Nat.cast_le.mpr hU_leY1
        _ ≤ Real.exp (lam + 3) := Nat.floor_le (Real.exp_nonneg _)
        _ = Real.exp 3 * Real.exp ((u_val + ε') * Real.log T) := by
            rw [hlam_def, add_comm, Real.exp_add]
        _ = Real.exp 3 * T ^ (u_val + ε') := by
            rw [Real.rpow_def_of_pos hT_pos]; congr 1; congr 1; ring
    have hU2_le : (U : ℝ) ^ 2 ≤ Real.exp 6 * T ^ (B_tgt / 2 + 2 * ε') := by
      have h2u_le : 2 * (u_val + ε') ≤ B_tgt / 2 + 2 * ε' := by linarith only [hBu]
      calc (U : ℝ) ^ 2 ≤ (Real.exp 3 * T ^ (u_val + ε')) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg U) hU_le_Y1 2
        _ = Real.exp 6 * (T ^ (u_val + ε')) ^ 2 := by
            rw [mul_pow, ← Real.exp_nat_mul]; norm_num
        _ = Real.exp 6 * T ^ (2 * (u_val + ε')) := by
            rw [← Real.rpow_natCast (T ^ (u_val + ε')) 2, ← Real.rpow_mul hT_pos.le]
            congr 1; congr 1; push_cast; ring
        _ ≤ Real.exp 6 * T ^ (B_tgt / 2 + 2 * ε') :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith only [hT_ge2]) h2u_le)
              (Real.exp_nonneg 6)
    have hW32_le : W ^ (3 / 2 : ℝ) ≤ Real.exp 6 * T ^ (B_tgt / 2 + 2 * ε') := by
      have h32v_le : (v_val + ε') * (3 / 2 : ℝ) ≤ B_tgt / 2 + 2 * ε' := by
        linarith only [hBv, hε'_pos]
      have hexp6_ge1 : (1 : ℝ) ≤ Real.exp 6 := by linarith only [Real.add_one_le_exp (6 : ℝ)]
      calc W ^ (3 / 2 : ℝ) = T ^ ((v_val + ε') * (3 / 2 : ℝ)) := by
            rw [hW_def, ← Real.rpow_mul hT_pos.le]
        _ ≤ T ^ (B_tgt / 2 + 2 * ε') :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hT_ge2]) h32v_le
        _ ≤ Real.exp 6 * T ^ (B_tgt / 2 + 2 * ε') :=
            le_mul_of_one_le_left (by positivity) hexp6_ge1
    calc (M : ℝ) ≤ ((2 * U : ℕ) : ℝ) ^ h := by exact_mod_cast hM_le_2Uh
      _ = (2 : ℝ) ^ h * (U : ℝ) ^ h := by push_cast; rw [mul_pow]
      _ ≤ (2 : ℝ) ^ H_nat * max ((U : ℝ) ^ 2) (W ^ (3 / 2 : ℝ)) := by gcongr; norm_num
      _ ≤ (2 : ℝ) ^ H_nat * (Real.exp 6 * T ^ (B_tgt / 2 + 2 * ε')) := by
          gcongr; exact max_le hU2_le hW32_le
      _ = ((2 : ℝ) ^ H_nat * Real.exp 6) * T ^ (B_tgt / 2 + 2 * ε') := by ring
  exact ⟨h, M, b_star, hh_ge2, hh_le_H, hM_ge1, hM_ge_W, hM_le_exp, hM_lb, hM_l2⟩

/-- Bounds `Q_fac * B_norm` and shows the off-diagonal Halász coefficient is `≤ 1 / 2` on the
high band (`\eqref{eq:3.15}`–`\eqref{eq:3.16}`). -/
private lemma halasz_QB_and_off_diag_le {h M H_nat D_pow : ℕ}
    {η α₂ δ₂ v_val B_tgt ε' ε₂ c_small C_f C_L C_μ2 C_off M_log_c A₆ T L W : ℝ}
    {b_star : ℕ → ℂ}
    (hη0 : 0 < η) (hα2_hi : α₂ < 1 - 2 * η)
    (hδ2_def : δ₂ = (1 - α₂) - 2 * η) (hv_def : v_val = lindelofMu α₂ / δ₂)
    (hBtgt_nn : 0 ≤ B_tgt) (hε'_pos : 0 < ε') (hε2_def : ε₂ = δ₂ * (ε' / 2))
    (hcs_le_δ2 : c_small ≤ δ₂ * (ε' / 4))
    (hC_f : 0 < C_f) (hCL_ge4 : 4 ≤ C_L) (hC_μ2 : 1 ≤ C_μ2) (hC_off : 0 < C_off)
    (hh_ge2 : 2 ≤ h) (hh_le_H : h ≤ H_nat) (hH_ge2 : 2 ≤ H_nat)
    (hD_def : D_pow = 7 * H_nat ^ 2 + 4)
    (hMc_def : M_log_c = (H_nat : ℝ) + (B_tgt / 2 + 2 * ε') + 8)
    (hA6_def : A₆ = 4 * C_off * (1 - α₂)⁻¹ * (1 - 2 * η - α₂)⁻¹ *
      C_μ2 * (2 : ℝ) ^ (lindelofMu α₂ + ε₂) *
      ((H_nat : ℝ) ^ 2 * (4 * (C_L + 4)) ^ (2 * H_nat)) *
      (max 1 C_f * C_L ^ 2) ^ (2 * H_nat) * M_log_c ^ (4 * H_nat ^ 2))
    (hA6_nn : 0 ≤ A₆)
    (hT4 : 4 ≤ T) (hlogT_ge1 : 1 ≤ Real.log T)
    (hL_ge2 : 2 ≤ L) (hL_le_CL : L ≤ C_L * Real.log T)
    (hW_def : W = T ^ (v_val + ε')) (hW_ge2 : 2 ≤ W)
    (hM_ge1 : 1 ≤ M) (hM_ge_W : W ≤ (M : ℝ))
    (hM_le_exp : (M : ℝ) ≤ ((2 : ℝ) ^ H_nat * Real.exp 6) * T ^ (B_tgt / 2 + 2 * ε'))
    (hM_l2 : ∑ m ∈ Finset.Ioc M (2 * M), ‖b_star m‖ ^ 2 ≤
      (C_f * L * (1 + Real.log L)) ^ (2 * h) * (2 * M : ℝ) *
        (1 + Real.log (2 * M : ℝ)) ^ (4 * h ^ 2 - 1))
    (hA6_app : A₆ * (Real.log T + 2) ^ D_pow ≤ T ^ c_small) :
    (((h : ℝ) * (4 * (L + 4)) ^ h) ^ 2 *
      ((∑ m ∈ Finset.Ioc M (2 * M), ‖b_star m‖ ^ 2) / (M : ℝ)) ≤
        2 * ((H_nat : ℝ) ^ 2 * (4 * (C_L + 4)) ^ (2 * H_nat)) *
          (max 1 C_f * C_L ^ 2) ^ (2 * H_nat) * M_log_c ^ (4 * H_nat ^ 2 - 1) *
          (Real.log T + 2) ^ (4 * H_nat ^ 2 + 6 * H_nat - 1)) ∧
    (((h : ℝ) * (4 * (L + 4)) ^ h) ^ 2 *
      ((∑ m ∈ Finset.Ioc M (2 * M), ‖b_star m‖ ^ 2) / (M : ℝ)) *
      C_off * (1 - α₂)⁻¹ * (1 - 2 * η - α₂)⁻¹ *
      (M : ℝ) ^ (2 * η - (1 - α₂)) * C_μ2 * (2 * T) ^ (lindelofMu α₂ + ε₂) *
      (1 + Real.log (2 * T)) ≤ 1 / 2) := by
  have hT_ge2 : 2 ≤ T := by linarith
  have hT_pos : 0 < T := by linarith
  have hL_pos : 0 < L := by linarith
  have hCL_pos : 0 < C_L := by linarith
  have hC_μ2_pos : 0 < C_μ2 := by linarith
  have hδ2_pos : 0 < δ₂ := by rw [hδ2_def]; linarith
  have h1a2_pos : 0 < 1 - α₂ := by linarith
  have h12η_pos : 0 < 1 - 2 * η - α₂ := by linarith
  have hμα2_nn : 0 ≤ lindelofMu α₂ := lindelofMu_nonneg α₂
  have hε2_pos : 0 < ε₂ := by rw [hε2_def]; positivity
  have hh_pos : 0 < h := by omega
  have hH_pos : 0 < H_nat := by omega
  have hH2_ge4 : 4 ≤ H_nat ^ 2 := by nlinarith only [hH_ge2]
  have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hlog2M_nn : 0 ≤ Real.log (2 * M : ℝ) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM_ge1
    linarith)
  have hlog2T_nn : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  have hMc_ge8 : 8 ≤ M_log_c := by
    rw [hMc_def]
    linarith [show (0 : ℝ) ≤ (H_nat : ℝ) + (B_tgt / 2 + 2 * ε') by positivity]
  have hMc_pos : 0 < M_log_c := by linarith
  have hM_off_rpow : (M : ℝ) ^ (2 * η - (1 - α₂)) ≤ T ^ (-lindelofMu α₂ - δ₂ * ε') := by
    have hexp_eq : 2 * η - (1 - α₂) = -δ₂ := by rw [hδ2_def]; ring
    rw [hexp_eq]
    calc (M : ℝ) ^ (-δ₂) ≤ W ^ (-δ₂) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hM_ge_W (by linarith)
      _ = T ^ ((v_val + ε') * (-δ₂)) := by rw [hW_def, ← Real.rpow_mul hT_pos.le]
      _ = T ^ (-lindelofMu α₂ - δ₂ * ε') := by
          congr 1; rw [hv_def]; field_simp [hδ2_pos.ne']; ring
  have h2T_pow2 : (2 * T) ^ (lindelofMu α₂ + ε₂) =
      (2 : ℝ) ^ (lindelofMu α₂ + ε₂) * T ^ (lindelofMu α₂ + ε₂) :=
    Real.mul_rpow zero_le_two hT_pos.le
  have hT_off_cancel : T ^ (-lindelofMu α₂ - δ₂ * ε') * T ^ (lindelofMu α₂ + ε₂) =
      T ^ (-(δ₂ * (ε' / 2))) := by
    rw [← Real.rpow_add hT_pos]; congr 1; rw [hε2_def]; ring
  have hlogM_le : 1 + Real.log (2 * M : ℝ) ≤ M_log_c * (Real.log T + 2) := by
    have h2M_le : (2 * M : ℝ) ≤ T ^ ((H_nat : ℝ) + (B_tgt / 2 + 2 * ε') + 7) := by
      have hconst_le : 2 * ((2 : ℝ) ^ H_nat * Real.exp 6) ≤ T ^ ((H_nat : ℝ) + 7) := by
        have he_le_T : Real.exp 1 ≤ T := by linarith only [Real.exp_one_lt_d9, hT4]
        have hexp6_eq : Real.exp 6 = (Real.exp 1) ^ 6 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        calc 2 * ((2 : ℝ) ^ H_nat * Real.exp 6)
            = (2 : ℝ) ^ (H_nat + 1) * (Real.exp 1) ^ 6 := by rw [pow_succ', hexp6_eq]; ring
          _ ≤ T ^ (H_nat + 1) * T ^ 6 :=
              mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith only [hT_ge2]) _)
                (pow_le_pow_left₀ (Real.exp_nonneg 1) he_le_T 6) (by positivity) (by positivity)
          _ = T ^ (H_nat + 7) := (pow_add T (H_nat + 1) 6).symm
          _ = T ^ ((H_nat + 7 : ℕ) : ℝ) := (Real.rpow_natCast T _).symm
          _ = T ^ ((H_nat : ℝ) + 7) := by push_cast; rfl
      calc (2 * M : ℝ) = 2 * (M : ℝ) := rfl
        _ ≤ 2 * (((2 : ℝ) ^ H_nat * Real.exp 6) * T ^ (B_tgt / 2 + 2 * ε')) := by gcongr
        _ = (2 * ((2 : ℝ) ^ H_nat * Real.exp 6)) * T ^ (B_tgt / 2 + 2 * ε') := by ring
        _ ≤ T ^ ((H_nat : ℝ) + 7) * T ^ (B_tgt / 2 + 2 * ε') := by gcongr
        _ = T ^ ((H_nat : ℝ) + 7 + (B_tgt / 2 + 2 * ε')) := (Real.rpow_add hT_pos _ _).symm
        _ = T ^ ((H_nat : ℝ) + (B_tgt / 2 + 2 * ε') + 7) := by congr 1; ring
    have hlog_le : Real.log (2 * M : ℝ) ≤
        ((H_nat : ℝ) + (B_tgt / 2 + 2 * ε') + 7) * Real.log T := by
      calc Real.log (2 * M : ℝ)
          ≤ Real.log (T ^ ((H_nat : ℝ) + (B_tgt / 2 + 2 * ε') + 7)) :=
            Real.log_le_log (by positivity) h2M_le
        _ = ((H_nat : ℝ) + (B_tgt / 2 + 2 * ε') + 7) * Real.log T := Real.log_rpow hT_pos _
    rw [hMc_def]
    nlinarith only [hlog_le, hlogT_ge1,
      show (0 : ℝ) ≤ (H_nat : ℝ) + (B_tgt / 2 + 2 * ε') + 7 by positivity]
  set Q_fac : ℝ := ((h : ℝ) * (4 * (L + 4)) ^ h) ^ 2
  have hQ_le : Q_fac ≤ (H_nat : ℝ) ^ 2 * (4 * (C_L + 4)) ^ (2 * H_nat) *
      (Real.log T + 2) ^ (2 * H_nat) := by
    have h4L_le : 4 * (L + 4) ≤ 4 * (C_L + 4) * (Real.log T + 2) := by
      nlinarith only [hL_le_CL, hCL_ge4, hlogT_ge1]
    have hpow_le : (4 * (L + 4)) ^ h ≤
        (4 * (C_L + 4)) ^ H_nat * (Real.log T + 2) ^ H_nat := by
      calc (4 * (L + 4)) ^ h
          ≤ (4 * (C_L + 4) * (Real.log T + 2)) ^ h := pow_le_pow_left₀ (by linarith) h4L_le h
        _ = (4 * (C_L + 4)) ^ h * (Real.log T + 2) ^ h := mul_pow _ _ _
        _ ≤ (4 * (C_L + 4)) ^ H_nat * (Real.log T + 2) ^ H_nat := by gcongr <;> linarith
    calc Q_fac = (h : ℝ) ^ 2 * ((4 * (L + 4)) ^ h) ^ 2 := by dsimp only [Q_fac]; ring
      _ ≤ (H_nat : ℝ) ^ 2 * ((4 * (C_L + 4)) ^ H_nat * (Real.log T + 2) ^ H_nat) ^ 2 := by gcongr
      _ = (H_nat : ℝ) ^ 2 * (4 * (C_L + 4)) ^ (2 * H_nat) * (Real.log T + 2) ^ (2 * H_nat) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm H_nat 2]; ring
  set B_norm : ℝ := (∑ m ∈ Finset.Ioc M (2 * M), ‖b_star m‖ ^ 2) / (M : ℝ)
  have hB_norm_le : B_norm ≤
      2 * (max 1 C_f * C_L ^ 2) ^ (2 * H_nat) * M_log_c ^ (4 * H_nat ^ 2 - 1) *
        (Real.log T + 2) ^ (4 * H_nat ^ 2 + 4 * H_nat - 1) := by
    have h1_logL_pos : 0 < 1 + Real.log L := by linarith
    have h1_log2M_pos : 0 < 1 + Real.log (2 * M : ℝ) := by linarith
    have hF_le : C_f * L * (1 + Real.log L) ≤
        (max 1 C_f * C_L ^ 2) * (Real.log T + 2) ^ 2 := by
      have hlogL_le : 1 + Real.log L ≤ C_L * (Real.log T + 2) := by
        have : Real.log L ≤ L :=
          (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
        nlinarith only [this, hL_le_CL, hCL_ge4, hlogT_ge1]
      have hCf_le : C_f ≤ max 1 C_f := le_max_right 1 C_f
      calc C_f * L * (1 + Real.log L)
          ≤ max 1 C_f * (C_L * (Real.log T + 2)) * (C_L * (Real.log T + 2)) := by
            gcongr; linarith
        _ = (max 1 C_f * C_L ^ 2) * (Real.log T + 2) ^ 2 := by ring
    have hF_pow_le : (C_f * L * (1 + Real.log L)) ^ (2 * h) ≤
        (max 1 C_f * C_L ^ 2) ^ (2 * H_nat) * (Real.log T + 2) ^ (4 * H_nat) := by
      have hbase1 : 1 ≤ max 1 C_f * C_L ^ 2 := by
        nlinarith only [le_max_left (1 : ℝ) C_f, hCL_ge4]
      calc (C_f * L * (1 + Real.log L)) ^ (2 * h)
          ≤ ((max 1 C_f * C_L ^ 2) * (Real.log T + 2) ^ 2) ^ (2 * h) :=
            pow_le_pow_left₀ (by positivity) hF_le _
        _ = (max 1 C_f * C_L ^ 2) ^ (2 * h) * ((Real.log T + 2) ^ 2) ^ (2 * h) := mul_pow _ _ _
        _ ≤ (max 1 C_f * C_L ^ 2) ^ (2 * H_nat) * ((Real.log T + 2) ^ 2) ^ (2 * H_nat) := by
            refine mul_le_mul (pow_le_pow_right₀ hbase1 (by omega))
              (pow_le_pow_right₀ (one_le_pow₀ (by linarith)) (by omega))
              (by positivity) (by positivity)
        _ = (max 1 C_f * C_L ^ 2) ^ (2 * H_nat) * (Real.log T + 2) ^ (4 * H_nat) := by
            rw [← pow_mul]; congr 2; ring
    have hM_log_pow : (1 + Real.log (2 * M : ℝ)) ^ (4 * h ^ 2 - 1) ≤
        M_log_c ^ (4 * H_nat ^ 2 - 1) * (Real.log T + 2) ^ (4 * H_nat ^ 2 - 1) := by
      have hexp_le : 4 * h ^ 2 - 1 ≤ 4 * H_nat ^ 2 - 1 := by
        have : h ^ 2 ≤ H_nat ^ 2 := Nat.pow_le_pow_left hh_le_H 2
        omega
      calc (1 + Real.log (2 * M : ℝ)) ^ (4 * h ^ 2 - 1)
          ≤ (M_log_c * (Real.log T + 2)) ^ (4 * h ^ 2 - 1) :=
            pow_le_pow_left₀ (by positivity) hlogM_le _
        _ = M_log_c ^ (4 * h ^ 2 - 1) * (Real.log T + 2) ^ (4 * h ^ 2 - 1) := mul_pow _ _ _
        _ ≤ M_log_c ^ (4 * H_nat ^ 2 - 1) * (Real.log T + 2) ^ (4 * H_nat ^ 2 - 1) := by
            gcongr <;> linarith
    have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_ge1
    dsimp only [B_norm]
    rw [div_le_iff₀ hM_rpos]
    calc ∑ m ∈ Finset.Ioc M (2 * M), ‖b_star m‖ ^ 2
        ≤ (C_f * L * (1 + Real.log L)) ^ (2 * h) * (2 * M : ℝ) *
            (1 + Real.log (2 * M : ℝ)) ^ (4 * h ^ 2 - 1) := hM_l2
      _ ≤ ((max 1 C_f * C_L ^ 2) ^ (2 * H_nat) * (Real.log T + 2) ^ (4 * H_nat)) *
            (2 * M : ℝ) *
            (M_log_c ^ (4 * H_nat ^ 2 - 1) * (Real.log T + 2) ^ (4 * H_nat ^ 2 - 1)) := by gcongr
      _ = 2 * (max 1 C_f * C_L ^ 2) ^ (2 * H_nat) * M_log_c ^ (4 * H_nat ^ 2 - 1) *
            ((Real.log T + 2) ^ (4 * H_nat) * (Real.log T + 2) ^ (4 * H_nat ^ 2 - 1)) *
            (M : ℝ) := by ring
      _ = 2 * (max 1 C_f * C_L ^ 2) ^ (2 * H_nat) * M_log_c ^ (4 * H_nat ^ 2 - 1) *
            (Real.log T + 2) ^ (4 * H_nat ^ 2 + 4 * H_nat - 1) * (M : ℝ) := by
          rw [← pow_add]; congr 3; omega
  have hQB_le : Q_fac * B_norm ≤
      2 * ((H_nat : ℝ) ^ 2 * (4 * (C_L + 4)) ^ (2 * H_nat)) *
        (max 1 C_f * C_L ^ 2) ^ (2 * H_nat) * M_log_c ^ (4 * H_nat ^ 2 - 1) *
        (Real.log T + 2) ^ (4 * H_nat ^ 2 + 6 * H_nat - 1) := by
    calc Q_fac * B_norm
        ≤ ((H_nat : ℝ) ^ 2 * (4 * (C_L + 4)) ^ (2 * H_nat) * (Real.log T + 2) ^ (2 * H_nat)) *
            (2 * (max 1 C_f * C_L ^ 2) ^ (2 * H_nat) * M_log_c ^ (4 * H_nat ^ 2 - 1) *
              (Real.log T + 2) ^ (4 * H_nat ^ 2 + 4 * H_nat - 1)) :=
          mul_le_mul hQ_le hB_norm_le (by positivity) (by positivity)
      _ = 2 * ((H_nat : ℝ) ^ 2 * (4 * (C_L + 4)) ^ (2 * H_nat)) *
            (max 1 C_f * C_L ^ 2) ^ (2 * H_nat) * M_log_c ^ (4 * H_nat ^ 2 - 1) *
            ((Real.log T + 2) ^ (2 * H_nat) *
              (Real.log T + 2) ^ (4 * H_nat ^ 2 + 4 * H_nat - 1)) := by ring
      _ = 2 * ((H_nat : ℝ) ^ 2 * (4 * (C_L + 4)) ^ (2 * H_nat)) *
            (max 1 C_f * C_L ^ 2) ^ (2 * H_nat) * M_log_c ^ (4 * H_nat ^ 2 - 1) *
            (Real.log T + 2) ^ (4 * H_nat ^ 2 + 6 * H_nat - 1) := by
          rw [← pow_add]; congr 2; omega
  have hlog2T_single : 1 + Real.log (2 * T) ≤ M_log_c * (Real.log T + 2) := by
    have h2T_le : 2 * T ≤ T ^ 2 := by nlinarith only [hT4]
    have hlog_le : Real.log (2 * T) ≤ 2 * Real.log T := by
      calc Real.log (2 * T) ≤ Real.log (T ^ 2) := Real.log_le_log (by positivity) h2T_le
        _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
    rw [hMc_def]
    nlinarith only [hlog_le, hlogT_ge1,
      show (0 : ℝ) ≤ (H_nat : ℝ) + (B_tgt / 2 + 2 * ε') + 6 by positivity]
  have hCoff_le_half : Q_fac * B_norm * C_off * (1 - α₂)⁻¹ * (1 - 2 * η - α₂)⁻¹ *
      (M : ℝ) ^ (2 * η - (1 - α₂)) * C_μ2 * (2 * T) ^ (lindelofMu α₂ + ε₂) *
      (1 + Real.log (2 * T)) ≤ 1 / 2 := by
    have h1_log2T_pos : 0 < 1 + Real.log (2 * T) := by linarith
    have hlog_pow_le : (Real.log T + 2) ^ (4 * H_nat ^ 2 + 6 * H_nat - 1) *
        (Real.log T + 2) ≤ (Real.log T + 2) ^ D_pow := by
      rw [← pow_succ]
      refine pow_le_pow_right₀ (by linarith) ?_
      have : 6 * H_nat ≤ 3 * H_nat ^ 2 := by nlinarith only [hH_ge2]
      rw [hD_def]; omega
    have hT_cs_le2 : T ^ c_small * T ^ (-(δ₂ * (ε' / 2))) ≤ 1 := by
      rw [← Real.rpow_add hT_pos]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
        (by nlinarith only [hcs_le_δ2, hδ2_pos, hε'_pos])
    have hMc_pow : M_log_c ^ (4 * H_nat ^ 2 - 1) * M_log_c = M_log_c ^ (4 * H_nat ^ 2) := by
      rw [← pow_succ]; congr 1; omega
    calc Q_fac * B_norm * C_off * (1 - α₂)⁻¹ * (1 - 2 * η - α₂)⁻¹ *
          (M : ℝ) ^ (2 * η - (1 - α₂)) * C_μ2 * (2 * T) ^ (lindelofMu α₂ + ε₂) *
          (1 + Real.log (2 * T))
        ≤ (2 * ((H_nat : ℝ) ^ 2 * (4 * (C_L + 4)) ^ (2 * H_nat)) *
            (max 1 C_f * C_L ^ 2) ^ (2 * H_nat) * M_log_c ^ (4 * H_nat ^ 2 - 1) *
            (Real.log T + 2) ^ (4 * H_nat ^ 2 + 6 * H_nat - 1)) *
            C_off * (1 - α₂)⁻¹ * (1 - 2 * η - α₂)⁻¹ *
            T ^ (-lindelofMu α₂ - δ₂ * ε') *
            C_μ2 * ((2 : ℝ) ^ (lindelofMu α₂ + ε₂) * T ^ (lindelofMu α₂ + ε₂)) *
            (M_log_c * (Real.log T + 2)) := by
          rw [← h2T_pow2]; gcongr
      _ = (A₆ * ((Real.log T + 2) ^ (4 * H_nat ^ 2 + 6 * H_nat - 1) * (Real.log T + 2))) *
            (T ^ (-lindelofMu α₂ - δ₂ * ε') * T ^ (lindelofMu α₂ + ε₂)) / 2 := by
          rw [hA6_def, ← hMc_pow]; ring
      _ ≤ (A₆ * (Real.log T + 2) ^ D_pow) * T ^ (-(δ₂ * (ε' / 2))) / 2 := by
          rw [hT_off_cancel]; gcongr
      _ ≤ T ^ c_small * T ^ (-(δ₂ * (ε' / 2))) / 2 := by gcongr
      _ ≤ 1 / 2 := by linarith
  exact ⟨hQB_le, hCoff_le_half⟩

/-- Final Halász cardinality absorption on the high band (`\eqref{eq:3.15}`–`\eqref{eq:3.16}`). -/
private lemma halasz_card_bound_on_high_band {h M H_nat D_pow : ℕ}
    {η α₂ δ₂ v_val B_tgt ε ε' ε₂ c_small C_f C_L C_μ2 C_off C_sep M_log_c A₆ A₇ T L W : ℝ}
    {b_star : ℕ → ℂ} {S : Finset ℂ}
    (hη0 : 0 < η) (hα2_hi : α₂ < 1 - 2 * η)
    (hδ2_def : δ₂ = (1 - α₂) - 2 * η) (hv_def : v_val = lindelofMu α₂ / δ₂)
    (hBtgt_nn : 0 ≤ B_tgt) (hε'_pos : 0 < ε') (hε'_le_ε : ε' ≤ ε / 16)
    (hε2_def : ε₂ = δ₂ * (ε' / 2))
    (hcs_le_δ2 : c_small ≤ δ₂ * (ε' / 4)) (hcs_le_ηε : c_small ≤ η * (ε / 4))
    (hC_f : 0 < C_f) (hCL_ge4 : 4 ≤ C_L) (hC_μ2 : 1 ≤ C_μ2)
    (hC_off : 0 < C_off) (hC_sep : 0 < C_sep)
    (hh_ge2 : 2 ≤ h) (hh_le_H : h ≤ H_nat) (hH_ge2 : 2 ≤ H_nat)
    (hD_def : D_pow = 7 * H_nat ^ 2 + 4)
    (hMc_def : M_log_c = (H_nat : ℝ) + (B_tgt / 2 + 2 * ε') + 8)
    (hA6_def : A₆ = 4 * C_off * (1 - α₂)⁻¹ * (1 - 2 * η - α₂)⁻¹ *
      C_μ2 * (2 : ℝ) ^ (lindelofMu α₂ + ε₂) *
      ((H_nat : ℝ) ^ 2 * (4 * (C_L + 4)) ^ (2 * H_nat)) *
      (max 1 C_f * C_L ^ 2) ^ (2 * H_nat) * M_log_c ^ (4 * H_nat ^ 2))
    (hA6_nn : 0 ≤ A₆)
    (hA7_def : A₇ = 16 * C_sep * (H_nat : ℝ) ^ 2 * (4 * (C_L + 4)) ^ (2 * H_nat) *
      (max 1 C_f * C_L ^ 2) ^ (2 * H_nat) * M_log_c ^ (4 * H_nat ^ 2 - 1) *
      (1 + C_off * (1 - α₂)⁻¹ * (1 - 2 * η - α₂)⁻¹ * 2) *
      (2 * (2 : ℝ) ^ H_nat * Real.exp 6) ^ (2 * η))
    (hA7_nn : 0 ≤ A₇)
    (hT4 : 4 ≤ T) (hlogT_ge1 : 1 ≤ Real.log T)
    (hL_ge2 : 2 ≤ L) (hL_le_CL : L ≤ C_L * Real.log T)
    (hW_def : W = T ^ (v_val + ε')) (hW_ge2 : 2 ≤ W)
    (hM_ge1 : 1 ≤ M) (hM_ge_W : W ≤ (M : ℝ))
    (hM_le_exp : (M : ℝ) ≤ ((2 : ℝ) ^ H_nat * Real.exp 6) * T ^ (B_tgt / 2 + 2 * ε'))
    (hS_ne : S.Nonempty)
    (hzeta_le_S : (zetaZeroCountBox (1 - η) T : ℝ) ≤
      C_sep * (Real.log T + 1) ^ 2 * ((S.card : ℝ) + 1))
    (hM_l2 : ∑ m ∈ Finset.Ioc M (2 * M), ‖b_star m‖ ^ 2 ≤
      (C_f * L * (1 + Real.log L)) ^ (2 * h) * (2 * M : ℝ) *
        (1 + Real.log (2 * M : ℝ)) ^ (4 * h ^ 2 - 1))
    (hhal_app : ((S.card : ℝ) / ((h : ℝ) * (4 * (L + 4)) ^ h)) ^ 2 ≤
      ((∑ n ∈ Finset.Ioc M (2 * M), ‖b_star n‖ ^ 2) / (M : ℝ)) *
        ((S.card : ℝ) * (2 * M : ℝ) ^ (2 * η) +
          C_off * (1 - α₂)⁻¹ * (1 - 2 * η - α₂)⁻¹ *
            ((S.card : ℝ) * (2 * (1 + Real.log (2 * T + 1))) * (2 * M : ℝ) ^ (2 * η) +
              (S.card : ℝ) ^ 2 * (M : ℝ) ^ (2 * η - (1 - α₂)) *
                C_μ2 * (2 * T) ^ (lindelofMu α₂ + ε₂) * (1 + Real.log (2 * T)))))
    (hA6_app : A₆ * (Real.log T + 2) ^ D_pow ≤ T ^ c_small)
    (hA7_app : A₇ * (Real.log T + 2) ^ D_pow ≤ T ^ c_small) :
    (zetaZeroCountBox (1 - η) T : ℝ) ≤ T ^ (η * (B_tgt + ε)) := by
  have hT_pos : 0 < T := by linarith
  have hL_pos : 0 < L := by linarith
  have hCL_pos : 0 < C_L := by linarith
  have h1a2_pos : 0 < 1 - α₂ := by linarith
  have h12η_pos : 0 < 1 - 2 * η - α₂ := by linarith
  have hh_pos : 0 < h := by omega
  have hH_pos : 0 < H_nat := by omega
  have hMc_pos : 0 < M_log_c := by
    rw [hMc_def]
    linarith [show (0 : ℝ) ≤ (H_nat : ℝ) + (B_tgt / 2 + 2 * ε') by positivity]
  have h1_log2T1_pos : 0 < 1 + Real.log (2 * T + 1) := by
    have : 0 ≤ Real.log (2 * T + 1) := Real.log_nonneg (by linarith)
    linarith
  obtain ⟨hQB_le, hCoff_le_half⟩ := halasz_QB_and_off_diag_le hη0 hα2_hi hδ2_def hv_def hBtgt_nn
    hε'_pos hε2_def hcs_le_δ2 hC_f hCL_ge4 hC_μ2 hC_off hh_ge2 hh_le_H hH_ge2 hD_def hMc_def
    hA6_def hA6_nn hT4 hlogT_ge1 hL_ge2 hL_le_CL hW_def hW_ge2 hM_ge1 hM_ge_W hM_le_exp
    hM_l2 hA6_app
  set Q_fac : ℝ := ((h : ℝ) * (4 * (L + 4)) ^ h) ^ 2
  set B_norm : ℝ := (∑ m ∈ Finset.Ioc M (2 * M), ‖b_star m‖ ^ 2) / (M : ℝ)
  have hQ_pos : 0 < Q_fac := by positivity
  have hcard_rpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have hV_sq_eq : ((S.card : ℝ) / ((h : ℝ) * (4 * (L + 4)) ^ h)) ^ 2 * Q_fac =
      (S.card : ℝ) ^ 2 := by
    dsimp only [Q_fac]; field_simp [hQ_pos.ne']
  set C_off_coeff : ℝ := Q_fac * B_norm * C_off * (1 - α₂)⁻¹ * (1 - 2 * η - α₂)⁻¹ *
    (M : ℝ) ^ (2 * η - (1 - α₂)) * C_μ2 * (2 * T) ^ (lindelofMu α₂ + ε₂) *
    (1 + Real.log (2 * T))
  have hcard_sq_le : (S.card : ℝ) ^ 2 ≤
      (Q_fac * B_norm *
        (1 + C_off * (1 - α₂)⁻¹ * (1 - 2 * η - α₂)⁻¹ * (2 * (1 + Real.log (2 * T + 1)))) *
        (2 * M : ℝ) ^ (2 * η)) * (S.card : ℝ) +
      C_off_coeff * (S.card : ℝ) ^ 2 := by
    have hmul_Q := mul_le_mul_of_nonneg_right hhal_app hQ_pos.le
    rw [hV_sq_eq] at hmul_Q
    refine hmul_Q.trans_eq ?_
    dsimp only [B_norm, C_off_coeff]; ring
  have hcard_le_bound : (S.card : ℝ) ≤
      2 * (Q_fac * B_norm) *
        (1 + C_off * (1 - α₂)⁻¹ * (1 - 2 * η - α₂)⁻¹ * (2 * (1 + Real.log (2 * T + 1)))) *
        (2 * M : ℝ) ^ (2 * η) := by
    have hhalf_sq : (1 / 2 : ℝ) * (S.card : ℝ) ^ 2 ≤
        (Q_fac * B_norm *
          (1 + C_off * (1 - α₂)⁻¹ * (1 - 2 * η - α₂)⁻¹ * (2 * (1 + Real.log (2 * T + 1)))) *
          (2 * M : ℝ) ^ (2 * η)) * (S.card : ℝ) := by
      nlinarith only [hcard_sq_le, hCoff_le_half, sq_nonneg (S.card : ℝ)]
    have hlin_card : (S.card : ℝ) * ((1 / 2 : ℝ) * (S.card : ℝ)) ≤
        (S.card : ℝ) * (Q_fac * B_norm *
          (1 + C_off * (1 - α₂)⁻¹ * (1 - 2 * η - α₂)⁻¹ * (2 * (1 + Real.log (2 * T + 1)))) *
          (2 * M : ℝ) ^ (2 * η)) := by linarith
    have hcancel := le_of_mul_le_mul_left hlin_card hcard_rpos
    linarith
  have hcard_plus1 : (S.card : ℝ) + 1 ≤ 2 * (S.card : ℝ) := by
    have : (1 : ℝ) ≤ (S.card : ℝ) := Nat.one_le_cast.mpr hS_ne.card_pos
    linarith
  have h2M_2η : (2 * M : ℝ) ^ (2 * η) ≤
      (2 * (2 : ℝ) ^ H_nat * Real.exp 6) ^ (2 * η) * T ^ (2 * η * (B_tgt / 2 + 2 * ε')) := by
    calc (2 * M : ℝ) ^ (2 * η)
        ≤ (2 * (((2 : ℝ) ^ H_nat * Real.exp 6) * T ^ (B_tgt / 2 + 2 * ε'))) ^ (2 * η) := by gcongr
      _ = ((2 * (2 : ℝ) ^ H_nat * Real.exp 6) * T ^ (B_tgt / 2 + 2 * ε')) ^ (2 * η) := by
          congr 1; ring
      _ = (2 * (2 : ℝ) ^ H_nat * Real.exp 6) ^ (2 * η) *
            (T ^ (B_tgt / 2 + 2 * ε')) ^ (2 * η) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (2 * (2 : ℝ) ^ H_nat * Real.exp 6) ^ (2 * η) *
            T ^ (2 * η * (B_tgt / 2 + 2 * ε')) := by
          rw [← Real.rpow_mul hT_pos.le]; congr 2; ring
  have hlog_2T1 : 1 + Real.log (2 * T + 1) ≤ 2 * (Real.log T + 2) := by
    have : 2 * T + 1 ≤ T ^ 2 := by nlinarith only [hT4]
    have hlog_le : Real.log (2 * T + 1) ≤ 2 * Real.log T := by
      calc Real.log (2 * T + 1) ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith) this
        _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
    linarith
  have h1_off_le :
      1 + C_off * (1 - α₂)⁻¹ * (1 - 2 * η - α₂)⁻¹ * (2 * (1 + Real.log (2 * T + 1))) ≤
      2 * (1 + C_off * (1 - α₂)⁻¹ * (1 - 2 * η - α₂)⁻¹ * 2) * (Real.log T + 2) := by
    have hlog_ge1 : (1 : ℝ) ≤ Real.log T + 2 := by linarith
    have hnn : 0 ≤ C_off * (1 - α₂)⁻¹ * (1 - 2 * η - α₂)⁻¹ := by positivity
    nlinarith only [hlog_2T1, hlog_ge1, hnn]
  have hlog_tot_le : (Real.log T + 1) ^ 2 *
      ((Real.log T + 2) ^ (4 * H_nat ^ 2 + 6 * H_nat - 1) * (Real.log T + 2)) ≤
      (Real.log T + 2) ^ D_pow := by
    have hsq_le : (Real.log T + 1) ^ 2 ≤ (Real.log T + 2) ^ 2 := by gcongr; linarith
    have h6H : 6 * H_nat ≤ 3 * H_nat ^ 2 := by nlinarith only [hH_ge2]
    calc (Real.log T + 1) ^ 2 *
          ((Real.log T + 2) ^ (4 * H_nat ^ 2 + 6 * H_nat - 1) * (Real.log T + 2))
        ≤ (Real.log T + 2) ^ 2 *
            ((Real.log T + 2) ^ (4 * H_nat ^ 2 + 6 * H_nat - 1) * (Real.log T + 2)) := by gcongr
      _ = (Real.log T + 2) ^ (4 * H_nat ^ 2 + 6 * H_nat - 1 + 3) := by ring
      _ ≤ (Real.log T + 2) ^ D_pow := by
          refine pow_le_pow_right₀ (by linarith) ?_
          rw [hD_def]; omega
  have hTc_le : T ^ (c_small + 2 * η * (B_tgt / 2 + 2 * ε')) ≤ T ^ (η * (B_tgt + ε)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    have hmul_le : 2 * η * (B_tgt / 2 + 2 * ε') ≤ η * B_tgt + η * (ε / 4) := by
      nlinarith only [hη0, hε'_le_ε]
    have hηε_nn : 0 ≤ η * (ε / 4) := by nlinarith only [hη0, hε'_pos, hε'_le_ε]
    have hrhs : η * (B_tgt + ε) = η * B_tgt + 4 * (η * (ε / 4)) := by ring
    linarith only [hcs_le_ηε, hmul_le, hηε_nn, hrhs]
  calc (zetaZeroCountBox (1 - η) T : ℝ)
      ≤ C_sep * (Real.log T + 1) ^ 2 * ((S.card : ℝ) + 1) := hzeta_le_S
    _ ≤ C_sep * (Real.log T + 1) ^ 2 * (2 * (S.card : ℝ)) := by gcongr
    _ ≤ C_sep * (Real.log T + 1) ^ 2 *
          (2 * (2 * (Q_fac * B_norm) *
            (1 + C_off * (1 - α₂)⁻¹ * (1 - 2 * η - α₂)⁻¹ * (2 * (1 + Real.log (2 * T + 1)))) *
            (2 * M : ℝ) ^ (2 * η))) := by gcongr
    _ ≤ C_sep * (Real.log T + 1) ^ 2 *
          (2 * (2 * (2 * ((H_nat : ℝ) ^ 2 * (4 * (C_L + 4)) ^ (2 * H_nat)) *
            (max 1 C_f * C_L ^ 2) ^ (2 * H_nat) * M_log_c ^ (4 * H_nat ^ 2 - 1) *
            (Real.log T + 2) ^ (4 * H_nat ^ 2 + 6 * H_nat - 1)) *
            (2 * (1 + C_off * (1 - α₂)⁻¹ * (1 - 2 * η - α₂)⁻¹ * 2) * (Real.log T + 2)) *
            ((2 * (2 : ℝ) ^ H_nat * Real.exp 6) ^ (2 * η) *
              T ^ (2 * η * (B_tgt / 2 + 2 * ε'))))) := by gcongr
    _ = (A₇ * ((Real.log T + 1) ^ 2 *
          ((Real.log T + 2) ^ (4 * H_nat ^ 2 + 6 * H_nat - 1) * (Real.log T + 2)))) *
          T ^ (2 * η * (B_tgt / 2 + 2 * ε')) := by
          rw [hA7_def]; ring
    _ ≤ (A₇ * (Real.log T + 2) ^ D_pow) * T ^ (2 * η * (B_tgt / 2 + 2 * ε')) := by gcongr
    _ ≤ T ^ c_small * T ^ (2 * η * (B_tgt / 2 + 2 * ε')) := by gcongr
    _ = T ^ (c_small + 2 * η * (B_tgt / 2 + 2 * ε')) := (Real.rpow_add hT_pos _ _).symm
    _ ≤ T ^ (η * (B_tgt + ε)) := hTc_le

/-! ### Section 3: General Two-Abscissa Halász–Pintz Zero-Density Bound -/

/-- General two-abscissa Halász–Pintz density estimate (Section 3 of Pintz): if `0 < η < 1/2`,
`0 ≤ α₁ < 1 - η`, and `0 ≤ α₂ < 1 - 2η`, then
`densityExponentEta η ≤ max (4 * μ(α₁) / (1 - α₁ - η)) (3 * μ(α₂) / (1 - α₂ - 2η))`. -/
public theorem exists_eta_density_bound_of_alphas {η α₁ α₂ : ℝ}
    (hη0 : 0 < η) (hη_half : η < 1 / 2)
    (hα1_0 : 0 ≤ α₁) (hα1_hi : α₁ < 1 - η)
    (hα2_0 : 0 ≤ α₂) (hα2_hi : α₂ < 1 - 2 * η) :
    densityExponentEta η ≤
      max (4 * (lindelofMu α₁ / ((1 - α₁) - η)))
        (3 * (lindelofMu α₂ / ((1 - α₂) - 2 * η))) := by
  obtain ⟨δ₁, hδ1_def⟩ : ∃ δ₁ : ℝ, δ₁ = (1 - α₁) - η := ⟨_, rfl⟩
  obtain ⟨δ₂, hδ2_def⟩ : ∃ δ₂ : ℝ, δ₂ = (1 - α₂) - 2 * η := ⟨_, rfl⟩
  have hδ1_pos : 0 < δ₁ := by rw [hδ1_def]; linarith
  have hδ2_pos : 0 < δ₂ := by rw [hδ2_def]; linarith
  have hα1_lt1 : α₁ < 1 := by linarith
  have hα2_lt1 : α₂ < 1 := by linarith
  obtain ⟨u_val, hu_def⟩ : ∃ u_val : ℝ, u_val = lindelofMu α₁ / δ₁ := ⟨_, rfl⟩
  obtain ⟨v_val, hv_def⟩ : ∃ v_val : ℝ, v_val = lindelofMu α₂ / δ₂ := ⟨_, rfl⟩
  have hu_nn : 0 ≤ u_val := by rw [hu_def]; exact div_nonneg (lindelofMu_nonneg α₁) hδ1_pos.le
  have hv_nn : 0 ≤ v_val := by rw [hv_def]; exact div_nonneg (lindelofMu_nonneg α₂) hδ2_pos.le
  obtain ⟨B_tgt, hB_def⟩ : ∃ B_tgt : ℝ, B_tgt = max (4 * u_val) (3 * v_val) := ⟨_, rfl⟩
  have hBu : 4 * u_val ≤ B_tgt := by rw [hB_def]; exact le_max_left _ _
  have hBv : 3 * v_val ≤ B_tgt := by rw [hB_def]; exact le_max_right _ _
  have hBtgt_nn : 0 ≤ B_tgt := le_trans (by positivity) hBu
  rw [← hδ1_def, ← hδ2_def, ← hu_def, ← hv_def, ← hB_def]
  refine densityExponentEta_le_of_isEtaDensityExponentBound hBtgt_nn ?_
  intro ε hε
  obtain ⟨ε', hε'_pos, hε'_le_ε, hε'_le_δ1, hε'_le_δ2⟩ :
      ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε / 16 ∧ ε' ≤ δ₁ / 16 ∧ ε' ≤ δ₂ / 16 :=
    ⟨min (ε / 16) (min (δ₁ / 16) (δ₂ / 16)), by positivity, min_le_left _ _,
      le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
  obtain ⟨ε_x, hεx_def⟩ : ∃ ε_x : ℝ, ε_x = δ₁ * (ε' / 4) := ⟨_, rfl⟩
  obtain ⟨ε₁, hε1_def⟩ : ∃ ε₁ : ℝ, ε₁ = δ₁ * (ε' / 4) := ⟨_, rfl⟩
  obtain ⟨ε₂, hε2_def⟩ : ∃ ε₂ : ℝ, ε₂ = δ₂ * (ε' / 2) := ⟨_, rfl⟩
  have hεx_pos : 0 < ε_x := by rw [hεx_def]; positivity
  have hε1_pos : 0 < ε₁ := by rw [hε1_def]; positivity
  have hε2_pos : 0 < ε₂ := by rw [hε2_def]; positivity
  obtain ⟨C_μ1_raw, _hC_μ1_raw, hζ_μ1_raw⟩ := isZetaGrowthExponent_lindelofMu hα1_0 ε₁ hε1_pos
  obtain ⟨C_μ1, hC_μ1, hζ_μ1⟩ : ∃ C_μ1 : ℝ, 1 ≤ C_μ1 ∧
      ∀ s : ℂ, α₁ ≤ s.re → 1 ≤ |s.im| →
        ‖riemannZeta s‖ ≤ C_μ1 * |s.im| ^ (lindelofMu α₁ + ε₁) :=
    ⟨max 1 C_μ1_raw, le_max_left 1 C_μ1_raw, fun s hs him ↦
      (hζ_μ1_raw s hs him).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 C_μ1_raw) (by positivity))⟩
  have hC_μ1_pos : 0 < C_μ1 := lt_of_lt_of_le zero_lt_one hC_μ1
  obtain ⟨C_μ2_raw, _hC_μ2_raw, hζ_μ2_raw⟩ := isZetaGrowthExponent_lindelofMu hα2_0 ε₂ hε2_pos
  obtain ⟨C_μ2, hC_μ2, hζ_μ2⟩ : ∃ C_μ2 : ℝ, 1 ≤ C_μ2 ∧
      ∀ s : ℂ, α₂ ≤ s.re → 1 ≤ |s.im| →
        ‖riemannZeta s‖ ≤ C_μ2 * |s.im| ^ (lindelofMu α₂ + ε₂) :=
    ⟨max 1 C_μ2_raw, le_max_left 1 C_μ2_raw, fun s hs him ↦
      (hζ_μ2_raw s hs him).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 C_μ2_raw) (by positivity))⟩
  obtain ⟨C_sep, hC_sep, hsep⟩ := exists_dyadic_separated_zeros
  obtain ⟨C_cont, hC_cont, hcont⟩ := mollifier_gauss_contour_bound
  obtain ⟨C_f, hC_f, hf_bd⟩ : ∃ C_f : ℝ, 0 < C_f ∧
      ∀ {L lam : ℝ}, 2 ≤ L → lam ≤ L → ∀ {n : ℕ}, 1 ≤ n →
        ‖gaussianPerronWeight L lam n‖ ≤ C_f * L * (1 + Real.log L) := by
    refine ⟨36, by norm_num, fun {L' lam'} hL' hlam' {n} hn ↦ ?_⟩
    refine (norm_gaussianPerronWeight_le hL' hlam' hn).trans ?_
    have hL2_le : L' + 2 ≤ Real.exp 1 * L' := by
      have : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      nlinarith
    have hlog_le : Real.log (L' + 2) ≤ 1 + Real.log L' := by
      calc Real.log (L' + 2) ≤ Real.log (Real.exp 1 * L') := Real.log_le_log (by linarith) hL2_le
        _ = Real.log (Real.exp 1) + Real.log L' := Real.log_mul (Real.exp_ne_zero 1) (by linarith)
        _ = 1 + Real.log L' := by rw [Real.log_exp]
    gcongr
  obtain ⟨C_off, hC_off, hhalasz⟩ := halasz_mean_value_separated
  obtain ⟨H_nat, hH_ge2, hH_bound⟩ :
      ∃ H_nat : ℕ, 2 ≤ H_nat ∧ (v_val + ε') / ε_x + 2 ≤ (H_nat : ℝ) :=
    ⟨max 2 (Nat.ceil ((v_val + ε') / ε_x + 2)), le_max_left _ _,
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)⟩
  obtain ⟨C_L, hCL_def⟩ : ∃ C_L : ℝ, C_L = u_val + ε' + 4 := ⟨_, rfl⟩
  have hCL_ge4 : 4 ≤ C_L := by rw [hCL_def]; linarith
  have hCL_pos : 0 < C_L := by linarith
  obtain ⟨c_small, hcs_pos, hcs_le_δ1, hcs_le_δ2, hcs_le_ηε⟩ :
      ∃ c_small : ℝ, 0 < c_small ∧ c_small ≤ δ₁ * (ε' / 4) ∧
        c_small ≤ δ₂ * (ε' / 4) ∧ c_small ≤ η * (ε / 4) :=
    ⟨min (min (δ₁ * (ε' / 4)) (δ₂ * (ε' / 4))) (η * (ε / 4)), by positivity,
      le_trans (min_le_left _ _) (min_le_left _ _),
      le_trans (min_le_left _ _) (min_le_right _ _),
      min_le_right _ _⟩
  obtain ⟨T₁, hT1_4, hT1⟩ := exists_threshold_mul_log_pow_le_rpow (c := 4 * ε')
    (A := 8 * Real.exp 8 * C_L) (by positivity) (by positivity) 1
  obtain ⟨T₂, _hT2_4, hT2⟩ := exists_threshold_mul_log_pow_le_rpow (c := 1 / 2)
    (A := 128 * Real.exp (9 / 2 : ℝ) * C_L) (by norm_num) (by positivity) 1
  have h1a1_pos : 0 < 1 - α₁ := by linarith
  have hμα1_nn : 0 ≤ lindelofMu α₁ := lindelofMu_nonneg α₁
  obtain ⟨T₃, _hT3_4, hT3⟩ := exists_threshold_mul_log_pow_le_rpow (c := c_small)
    (A := 16 * C_cont * δ₁⁻¹ * (C_L ^ 2 + (1 - α₁)⁻¹) * C_μ1 * (2 : ℝ) ^ (lindelofMu α₁ + ε₁))
    hcs_pos (by positivity) 2
  obtain ⟨T₅, _hT5_4, hT5⟩ := exists_threshold_mul_log_pow_le_rpow (c := 1 / 2)
    (A := 16 * C_cont * δ₁⁻¹ * (C_L ^ 2 + (1 - α₁)⁻¹))
    (by norm_num) (by positivity) 2
  obtain ⟨D_pow, hD_def⟩ : ∃ D_pow : ℕ, D_pow = 7 * H_nat ^ 2 + 4 := ⟨_, rfl⟩
  obtain ⟨M_log_c, hMc_def⟩ :
      ∃ M_log_c : ℝ, M_log_c = (H_nat : ℝ) + (B_tgt / 2 + 2 * ε') + 8 := ⟨_, rfl⟩
  have hMc_pos : 0 < M_log_c := by
    rw [hMc_def]; linarith [show (0 : ℝ) ≤ (H_nat : ℝ) + (B_tgt / 2 + 2 * ε') by positivity]
  obtain ⟨A₆, hA6_def⟩ : ∃ A₆ : ℝ, A₆ = 4 * C_off * (1 - α₂)⁻¹ * (1 - 2 * η - α₂)⁻¹ *
      C_μ2 * (2 : ℝ) ^ (lindelofMu α₂ + ε₂) *
      ((H_nat : ℝ) ^ 2 * (4 * (C_L + 4)) ^ (2 * H_nat)) *
      (max 1 C_f * C_L ^ 2) ^ (2 * H_nat) * M_log_c ^ (4 * H_nat ^ 2) := ⟨_, rfl⟩
  have hA6_nn : 0 ≤ A₆ := by
    rw [hA6_def]
    have : 0 < 1 - α₂ := by linarith
    have : 0 < 1 - 2 * η - α₂ := by linarith
    have : 0 < C_μ2 := by linarith
    positivity
  obtain ⟨T₆, _hT6_4, hT6⟩ := exists_threshold_mul_log_pow_le_rpow (c := c_small) (A := A₆)
    hcs_pos hA6_nn D_pow
  obtain ⟨A₇, hA7_def⟩ : ∃ A₇ : ℝ, A₇ = 16 * C_sep * (H_nat : ℝ) ^ 2 *
      (4 * (C_L + 4)) ^ (2 * H_nat) *
      (max 1 C_f * C_L ^ 2) ^ (2 * H_nat) * M_log_c ^ (4 * H_nat ^ 2 - 1) *
      (1 + C_off * (1 - α₂)⁻¹ * (1 - 2 * η - α₂)⁻¹ * 2) *
      (2 * (2 : ℝ) ^ H_nat * Real.exp 6) ^ (2 * η) := ⟨_, rfl⟩
  have hA7_nn : 0 ≤ A₇ := by
    rw [hA7_def]
    have : 0 < 1 - α₂ := by linarith
    have : 0 < 1 - 2 * η - α₂ := by linarith
    positivity
  obtain ⟨T₇, _hT7_4, hT7⟩ := exists_threshold_mul_log_pow_le_rpow (c := c_small) (A := A₇)
    hcs_pos hA7_nn D_pow
  obtain ⟨T₀, hT1_le, hT2_le, hT3_le, hT5_le, hT6_le, hT7_le, hexp1_le, hexp2_le⟩ :
      ∃ T₀ : ℝ, T₁ ≤ T₀ ∧ T₂ ≤ T₀ ∧ T₃ ≤ T₀ ∧ T₅ ≤ T₀ ∧ T₆ ≤ T₀ ∧ T₇ ≤ T₀ ∧
        Real.exp (2 / ε_x) ≤ T₀ ∧ Real.exp (2 / (v_val + ε')) ≤ T₀ :=
    ⟨max (max (max T₁ T₂) (max T₃ T₅))
        (max (max T₆ T₇) (max (Real.exp (2 / ε_x)) (Real.exp (2 / (v_val + ε'))))),
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)),
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hT0_4 : 4 ≤ T₀ := hT1_4.trans hT1_le
  have hCsep_CL_le_A7 : 20 * C_sep * C_L ≤ A₇ := by
    rw [hA7_def]
    have h1a2_pos : 0 < 1 - α₂ := by linarith
    have h12η_pos : 0 < 1 - 2 * η - α₂ := by linarith
    have hH_r2 : (2 : ℝ) ≤ (H_nat : ℝ) := by exact_mod_cast hH_ge2
    have hH_sq4 : (4 : ℝ) ≤ (H_nat : ℝ) ^ 2 := by nlinarith only [hH_r2]
    have h4C1 : (1 : ℝ) ≤ (4 * (C_L + 4)) ^ (2 * H_nat) :=
      one_le_pow₀ (by linarith only [hCL_ge4])
    have hCL_le_Cf : C_L ≤ (max 1 C_f * C_L ^ 2) ^ (2 * H_nat) := by
      have hbase1 : 1 ≤ max 1 C_f * C_L ^ 2 := by
        nlinarith only [hCL_ge4, le_max_left (1 : ℝ) C_f]
      calc C_L ≤ C_L ^ 2 := by nlinarith only [hCL_ge4]
        _ ≤ max 1 C_f * C_L ^ 2 := le_mul_of_one_le_left (by positivity) (le_max_left 1 C_f)
        _ = (max 1 C_f * C_L ^ 2) ^ 1 := (pow_one _).symm
        _ ≤ (max 1 C_f * C_L ^ 2) ^ (2 * H_nat) := pow_le_pow_right₀ hbase1 (by omega)
    have hM1 : (1 : ℝ) ≤ M_log_c ^ (4 * H_nat ^ 2 - 1) :=
      one_le_pow₀ (by rw [hMc_def]; linarith only [
        show (0 : ℝ) ≤ (H_nat : ℝ) + (B_tgt / 2 + 2 * ε') by positivity])
    have h2H1 : (1 : ℝ) ≤ (2 * (2 : ℝ) ^ H_nat * Real.exp 6) ^ (2 * η) :=
      Real.one_le_rpow (by nlinarith only [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := H_nat),
        Real.add_one_le_exp (6 : ℝ)]) (by positivity)
    have h1_off : (1 : ℝ) ≤ 1 + C_off * (1 - α₂)⁻¹ * (1 - 2 * η - α₂)⁻¹ * 2 := by
      have : 0 ≤ C_off * (1 - α₂)⁻¹ * (1 - 2 * η - α₂)⁻¹ * 2 := by positivity
      linarith
    have hpre_ge : 20 * C_sep * C_L ≤
        16 * C_sep * (H_nat : ℝ) ^ 2 * (max 1 C_f * C_L ^ 2) ^ (2 * H_nat) := by
      calc 20 * C_sep * C_L ≤ (64 * C_sep) * C_L := by nlinarith only [hC_sep, hCL_ge4]
        _ ≤ (16 * C_sep * (H_nat : ℝ) ^ 2) * (max 1 C_f * C_L ^ 2) ^ (2 * H_nat) :=
            mul_le_mul (by nlinarith only [hC_sep, hH_sq4]) hCL_le_Cf
              (by positivity) (by positivity)
        _ = 16 * C_sep * (H_nat : ℝ) ^ 2 * (max 1 C_f * C_L ^ 2) ^ (2 * H_nat) := by ring
    calc 20 * C_sep * C_L
        ≤ 16 * C_sep * (H_nat : ℝ) ^ 2 * (max 1 C_f * C_L ^ 2) ^ (2 * H_nat) := hpre_ge
      _ = (16 * C_sep * (H_nat : ℝ) ^ 2 * 1 *
            (max 1 C_f * C_L ^ 2) ^ (2 * H_nat) * 1 * 1) * 1 := by ring
      _ ≤ (16 * C_sep * (H_nat : ℝ) ^ 2 * (4 * (C_L + 4)) ^ (2 * H_nat) *
            (max 1 C_f * C_L ^ 2) ^ (2 * H_nat) * M_log_c ^ (4 * H_nat ^ 2 - 1) *
            (1 + C_off * (1 - α₂)⁻¹ * (1 - 2 * η - α₂)⁻¹ * 2)) *
            (2 * (2 : ℝ) ^ H_nat * Real.exp 6) ^ (2 * η) := by gcongr
  have hlarge_T : ∀ T : ℝ, T₀ ≤ T →
      (zetaZeroCountBox (1 - η) T : ℝ) ≤ T ^ (η * (B_tgt + ε)) := by
    intro T hT
    have hT4 : 4 ≤ T := hT0_4.trans hT
    have hT_ge2 : 2 ≤ T := by linarith
    have hT_pos : 0 < T := by linarith
    have hlogT_ge1 : 1 ≤ Real.log T := by
      have h2e : Real.exp 1 ≤ T := le_trans (by linarith [Real.exp_one_lt_d9]) hT4
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) h2e
    obtain ⟨X, hX_ge_rpow, hX_lt_add1⟩ :
        ∃ X : ℕ, T ^ ε_x ≤ (X : ℝ) ∧ (X : ℝ) ≤ T ^ ε_x + 1 :=
      ⟨Nat.ceil (T ^ ε_x), Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
    have hX_ge2 : 2 ≤ X := by
      have hexp_ge : Real.exp (2 / ε_x) ≤ T := hexp1_le.trans hT
      have hlog_ge : 2 / ε_x ≤ Real.log T := by
        calc 2 / ε_x = Real.log (Real.exp (2 / ε_x)) := (Real.log_exp _).symm
          _ ≤ Real.log T := Real.log_le_log (Real.exp_pos _) hexp_ge
      have hmul : 2 ≤ ε_x * Real.log T := by
        rw [div_le_iff₀ hεx_pos] at hlog_ge; linarith only [hlog_ge]
      have hTx_ge2 : 2 ≤ T ^ ε_x := by
        calc (2 : ℝ) ≤ ε_x * Real.log T := hmul
          _ ≤ Real.exp (ε_x * Real.log T) := by linarith [Real.add_one_le_exp (ε_x * Real.log T)]
          _ = T ^ ε_x := by rw [Real.rpow_def_of_pos hT_pos, mul_comm]
      have hceil : 2 ≤ (X : ℝ) := hTx_ge2.trans hX_ge_rpow
      exact Nat.cast_le.mp (by norm_cast at hceil ⊢)
    have hX_ge1 : 1 ≤ X := by omega
    have hX_le : (X : ℝ) ≤ 2 * T ^ ε_x := by
      have h2 : (1 : ℝ) ≤ T ^ ε_x := Real.one_le_rpow (by linarith) hεx_pos.le
      linarith
    obtain ⟨lam, hlam_def⟩ : ∃ lam : ℝ, lam = (u_val + ε') * Real.log T := ⟨_, rfl⟩
    have hlam_pos : 0 < lam := by rw [hlam_def]; positivity
    obtain ⟨L, hL_ge2, hlam_le_L, hlogT_le_L, hL_le_CL⟩ :
        ∃ L : ℝ, 2 ≤ L ∧ lam ≤ L ∧ Real.log T ≤ L ∧ L ≤ C_L * Real.log T := by
      refine ⟨max (lam + 2) (Real.log T), le_trans (by linarith) (le_max_left _ _),
        le_trans (by linarith) (le_max_left _ _), le_max_right _ _, ?_⟩
      have h1 : lam + 2 ≤ C_L * Real.log T := by
        calc lam + 2 ≤ (u_val + ε') * Real.log T + 2 * Real.log T := by
              rw [hlam_def]; linarith only [hlogT_ge1]
          _ = (u_val + ε' + 2) * Real.log T := by ring
          _ ≤ C_L * Real.log T :=
              mul_le_mul_of_nonneg_right (by rw [hCL_def]; linarith only [hu_nn, hε'_pos])
                (by linarith only [hlogT_ge1])
      have h2 : Real.log T ≤ C_L * Real.log T :=
        le_mul_of_one_le_left (by linarith only [hlogT_ge1]) (by linarith only [hCL_ge4])
      exact max_le h1 h2
    have hsqrtL_le : Real.sqrt L ≤ C_L * Real.log T := by
      have h1 : Real.sqrt L ≤ L := by
        rw [Real.sqrt_le_left (by linarith only [hL_ge2])]
        nlinarith only [hL_ge2]
      exact h1.trans hL_le_CL
    obtain ⟨W, hW_def⟩ : ∃ W : ℝ, W = T ^ (v_val + ε') := ⟨_, rfl⟩
    have hW_ge2 : 2 ≤ W := by
      have hexp_ge : Real.exp (2 / (v_val + ε')) ≤ T := hexp2_le.trans hT
      have hlog_ge : 2 / (v_val + ε') ≤ Real.log T := by
        calc 2 / (v_val + ε') = Real.log (Real.exp (2 / (v_val + ε'))) := (Real.log_exp _).symm
          _ ≤ Real.log T := Real.log_le_log (Real.exp_pos _) hexp_ge
      have hmul : 2 ≤ (v_val + ε') * Real.log T := by
        rw [div_le_iff₀ (by positivity)] at hlog_ge; linarith only [hlog_ge]
      calc (2 : ℝ) ≤ (v_val + ε') * Real.log T := hmul
        _ ≤ Real.exp ((v_val + ε') * Real.log T) := by
            linarith [Real.add_one_le_exp ((v_val + ε') * Real.log T)]
        _ = W := by rw [hW_def, Real.rpow_def_of_pos hT_pos, mul_comm]
    obtain ⟨T_band, S, _hTb_lo, hTb_hi, hS_box, hS_sep, hzeta_le_S⟩ :=
      hsep (by linarith : (0 : ℝ) ≤ 1 - η) (by linarith : 1 - η ≤ 1) hT4
    have hTc_small_le : T ^ c_small ≤ T ^ (η * (B_tgt + ε)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have : η * (ε / 4) ≤ η * (B_tgt + ε) :=
        mul_le_mul_of_nonneg_left (by linarith only [hBtgt_nn, hε]) hη0.le
      linarith only [hcs_le_ηε, this]
    by_cases hS_empty : S = ∅
    · rw [hS_empty, Finset.card_empty, Nat.cast_zero, zero_add, mul_one] at hzeta_le_S
      have hCsep_le_A7 : C_sep ≤ A₇ := by nlinarith only [hCsep_CL_le_A7, hC_sep, hCL_ge4]
      have hlog_le_D : (Real.log T + 1) ^ 2 ≤ (Real.log T + 2) ^ D_pow := by
        calc (Real.log T + 1) ^ 2 ≤ (Real.log T + 2) ^ 2 := by gcongr; linarith
          _ ≤ (Real.log T + 2) ^ D_pow :=
              pow_le_pow_right₀ (by linarith) (by rw [hD_def]; omega)
      calc (zetaZeroCountBox (1 - η) T : ℝ)
          ≤ C_sep * (Real.log T + 1) ^ 2 := hzeta_le_S
        _ ≤ A₇ * (Real.log T + 2) ^ D_pow :=
            mul_le_mul hCsep_le_A7 hlog_le_D (by positivity) hA7_nn
        _ ≤ T ^ c_small := hT7 T (hT7_le.trans hT)
        _ ≤ T ^ (η * (B_tgt + ε)) := hTc_small_le
    · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
      by_cases hTb_large : 8 * L ≤ T_band
      · have hTb8 : 8 ≤ T_band := by linarith only [hL_ge2, hTb_large]
        have hzero_lb : ∀ ρ ∈ S, (1 / 2 : ℝ) ≤
            ‖∑ n ∈ Finset.Ioc X (Nat.floor (Real.exp (lam + 3))),
              mollifierCoeff X n * (n : ℂ) ^ (-ρ) * gaussianPerronWeight L lam n‖ := by
          intro ρ hρ
          obtain ⟨hρ_zero, hρ_lo, hρ_lt1, hρ_im_lo, hρ_im_hi⟩ := hS_box ρ hρ
          have hαρ : α₁ < ρ.re := by rw [hδ1_def] at hδ1_pos; linarith only [hδ1_pos, hρ_lo]
          have hcont_ρ := hcont hX_ge1 hα1_0 hα1_lt1 hTb8 hL_ge2 hlam_pos.le hlam_le_L
            (lindelofMu_nonneg α₁) hε1_pos hC_μ1
            (fun τ hτ1 hτ2 ↦ by
              have him_eq : ((α₁ : ℂ) + (τ : ℂ) * I).im = τ := by simp
              have h1 := hζ_μ1 ((α₁ : ℂ) + (τ : ℂ) * I) (by simp) (by rwa [him_eq])
              rw [him_eq] at h1
              have hpow : |τ| ^ (lindelofMu α₁ + ε₁) ≤ (2 * T_band) ^ (lindelofMu α₁ + ε₁) :=
                Real.rpow_le_rpow (abs_nonneg _) hτ2
                  (add_nonneg (lindelofMu_nonneg α₁) hε1_pos.le)
              exact h1.trans (mul_le_mul_of_nonneg_left hpow hC_μ1_pos.le))
            hρ_zero hαρ hρ_lt1 hρ_im_lo hρ_im_hi
          exact mollifier_sum_lower_bound_on_high_band hX_ge1 hη0 hη_half hα1_0 hα1_lt1
            hδ1_def hδ1_pos hu_def hu_nn hε'_pos hε'_le_δ1 hεx_def hε1_def hcs_le_δ1
            hC_cont hCL_ge4 hC_μ1 hT_ge2 hlogT_ge1 hX_le hlam_def hL_ge2 hlam_le_L hlogT_le_L
            hL_le_CL hsqrtL_le hTb_large hTb_hi
            (hT1 T (hT1_le.trans hT)) (hT2 T (hT2_le.trans hT))
            (hT3 T (hT3_le.trans hT)) (hT5 T (hT5_le.trans hT))
            hρ_lo hρ_lt1 hcont_ρ
        obtain ⟨h, M, b_star, hh_ge2, hh_le_H, hM_ge1, hM_ge_W, hM_le_exp, hM_lb, hM_l2⟩ :=
          exists_halasz_dyadic_witness_on_high_band hX_ge2 hL_ge2 hlam_pos.le hlam_le_L
            hε'_pos hεx_pos hC_f hv_nn hBu hBv hH_bound hT_ge2 hlogT_ge1 hX_ge_rpow
            hlam_def hW_def hW_ge2 (fun hn ↦ hf_bd hL_ge2 hlam_le_L hn) hS_ne hzero_lb
        have hV_pos : 0 < (S.card : ℝ) / ((h : ℝ) * (4 * (L + 4)) ^ h) := by
          have hS_pos : 0 < S.card := hS_ne.card_pos
          have hh_pos : 0 < h := by omega
          have hL_pos : 0 < L := by linarith
          positivity
        have hhal_app := hhalasz (M := M) hM_ge1 (α := α₂) (η := η) (T := T)
          (μ_α := lindelofMu α₂) (ε₂ := ε₂) (C_μ := C_μ2)
          (V_tot := (S.card : ℝ) / ((h : ℝ) * (4 * (L + 4)) ^ h))
          hα2_0 hα2_hi hη0.le hη_half.le hT_ge2 (lindelofMu_nonneg α₂)
          ((lindelofMu_anti le_rfl hα2_0).trans lindelofMu_zero_le_half)
          hε2_pos (by
            rw [hε2_def]
            have hδ2_le1 : δ₂ ≤ 1 := by rw [hδ2_def]; linarith only [hα2_0, hη0]
            nlinarith only [hδ2_le1, hε'_pos, hε'_le_δ2])
          hC_μ2 hV_pos.le
          (fun τ hτ1 ↦ by
            have him_eq : ((α₂ : ℂ) + (τ : ℂ) * I).im = τ := by simp
            have h1 := hζ_μ2 ((α₂ : ℂ) + (τ : ℂ) * I) (by simp) (by rwa [him_eq])
            rwa [him_eq] at h1)
          (fun ρ hρ ↦ by
            obtain ⟨_, hρ_lo, hρ_lt1, _, hρ_im⟩ := hS_box ρ hρ
            exact ⟨hρ_lo, hρ_lt1.le, le_trans hρ_im hTb_hi⟩)
          hS_sep hM_lb
        exact halasz_card_bound_on_high_band hη0 hα2_hi hδ2_def hv_def hBtgt_nn hε'_pos hε'_le_ε
          hε2_def hcs_le_δ2 hcs_le_ηε hC_f hCL_ge4 hC_μ2 hC_off hC_sep hh_ge2 hh_le_H hH_ge2
          hD_def hMc_def hA6_def hA6_nn hA7_def hA7_nn hT4 hlogT_ge1 hL_ge2 hL_le_CL hW_def hW_ge2
          hM_ge1 hM_ge_W hM_le_exp hS_ne hzeta_le_S hM_l2 hhal_app
          (hT6 T (hT6_le.trans hT)) (hT7 T (hT7_le.trans hT))
      · push Not at hTb_large
        have hTb_le : T_band ≤ 8 * C_L * (Real.log T + 2) := by
          nlinarith only [hTb_large, hL_le_CL, hCL_ge4, hlogT_ge1]
        have hcard_le_Nb := card_separated_le_of_im_le hCL_ge4 hlogT_ge1 hTb_le
          (fun ρ hρ ↦ (hS_box ρ hρ).2.2.2.2) hS_sep
        have hlog3_le_D : (Real.log T + 1) ^ 2 * (Real.log T + 2) ≤
            (Real.log T + 2) ^ D_pow := by
          calc (Real.log T + 1) ^ 2 * (Real.log T + 2)
              ≤ (Real.log T + 2) ^ 2 * (Real.log T + 2) := by gcongr; linarith
            _ = (Real.log T + 2) ^ 3 := by ring
            _ ≤ (Real.log T + 2) ^ D_pow :=
                pow_le_pow_right₀ (by linarith) (by rw [hD_def]; omega)
        calc (zetaZeroCountBox (1 - η) T : ℝ)
            ≤ C_sep * (Real.log T + 1) ^ 2 * ((S.card : ℝ) + 1) := hzeta_le_S
          _ ≤ C_sep * (Real.log T + 1) ^ 2 * (20 * C_L * (Real.log T + 2)) :=
              mul_le_mul_of_nonneg_left hcard_le_Nb (by positivity)
          _ = (20 * C_sep * C_L) * ((Real.log T + 1) ^ 2 * (Real.log T + 2)) := by ring
          _ ≤ A₇ * (Real.log T + 2) ^ D_pow :=
              mul_le_mul hCsep_CL_le_A7 hlog3_le_D (by positivity) hA7_nn
          _ ≤ T ^ c_small := hT7 T (hT7_le.trans hT)
          _ ≤ T ^ (η * (B_tgt + ε)) := hTc_small_le
  set C_tot : ℝ := max 1 (T₀ ^ (η * (B_tgt + ε)))
  refine ⟨C_tot, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun T hT2 ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hrpow_mono : T ^ (η * (B_tgt + ε)) ≤ T ^ (B_tgt * η + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith only [hη_half, hε])
  by_cases hT_ge : T₀ ≤ T
  · calc (zetaZeroCountBox (1 - η) T : ℝ)
        ≤ T ^ (η * (B_tgt + ε)) := hlarge_T T hT_ge
      _ ≤ 1 * T ^ (B_tgt * η + ε) := by linarith
      _ ≤ C_tot * T ^ (B_tgt * η + ε) := by gcongr; exact le_max_left _ _
  · push Not at hT_ge
    have h1_le : (1 : ℝ) ≤ T ^ (B_tgt * η + ε) :=
      Real.one_le_rpow (by linarith) (by positivity)
    calc (zetaZeroCountBox (1 - η) T : ℝ)
        ≤ (zetaZeroCountBox (1 - η) T₀ : ℝ) :=
          Nat.cast_le.mpr (zetaZeroCountBox_mono_right hT_ge.le)
      _ ≤ T₀ ^ (η * (B_tgt + ε)) := hlarge_T T₀ le_rfl
      _ ≤ C_tot * 1 := by rw [mul_one]; exact le_max_right _ _
      _ ≤ C_tot * T ^ (B_tgt * η + ε) := by gcongr

/-! ### Section 4: Theorem 1 (`\label{th:1}`, `\eqref{eq:2.7}`) -/

/-- **Theorem 1** (`\label{th:1}`, `\eqref{eq:2.7}`): for every `ℓ ≥ 1` and `η < 2 ^ (-ℓ)`
(the valid range `η < min(1/3, 2^{-ℓ})`, see Erratum 1 in `Errata.lean`),
`B(η) ≤ max (4 * u_ℓ(η)) (3 * v_ℓ(η))`. -/
public theorem theorem_1 {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {η : ℝ}
    (hη_lt : η < (2 : ℝ) ^ (-(ℓ : ℤ))) :
    densityExponentEta η ≤ max (4 * uSeq ℓ η) (3 * vSeq ℓ η) := by
  by_cases hη0 : η ≤ 0
  · rw [densityExponentEta_eq_zero_of_nonpos hη0]
    have hu_nn : 0 ≤ 4 * uSeq ℓ η := mul_nonneg (by norm_num) (uSeq_nonneg hη_lt)
    exact hu_nn.trans (le_max_left _ _)
  · push Not at hη0
    have h2l_le : (2 : ℝ) ^ (-(ℓ : ℤ)) ≤ 1 / 2 := by
      rw [zpow_neg, zpow_natCast]
      have h2l : (2 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ ℓ := pow_le_pow_right₀ (by norm_num) hℓ
      exact (inv_anti₀ zero_lt_two h2l).trans (by norm_num)
    have hη_half : η < 1 / 2 := lt_of_lt_of_le hη_lt h2l_le
    have hα1_0 : 0 ≤ alphaSeq ℓ := alphaSeq_nonneg ℓ
    have hα1_hi : alphaSeq ℓ < 1 - η := by
      rw [alphaSeq_def]
      linarith
    have hα2_0 : 0 ≤ alphaSeq (ℓ - 1) := alphaSeq_nonneg (ℓ - 1)
    have hpow : (2 : ℝ) ^ (-((ℓ - 1 : ℕ) : ℤ)) = 2 * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      have h2 : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hℓ, pow_succ']
      rw [h2]
      field_simp
    have hα2_hi : alphaSeq (ℓ - 1) < 1 - 2 * η := by
      rw [alphaSeq_def, hpow]
      linarith
    have hbound := exists_eta_density_bound_of_alphas hη0 hη_half hα1_0 hα1_hi hα2_0 hα2_hi
    have hu_eq : lindelofMu (alphaSeq ℓ) / ((1 - alphaSeq ℓ) - η) = uSeq ℓ η := by
      rw [uSeq_def, alphaSeq_def]
      ring_nf
    have hv_eq : lindelofMu (alphaSeq (ℓ - 1)) / ((1 - alphaSeq (ℓ - 1)) - 2 * η) = vSeq ℓ η := by
      rw [vSeq_def, uSeq_def]
      nth_rw 2 [alphaSeq_def]
      rw [hpow]
      ring_nf
    rwa [hu_eq, hv_eq] at hbound

end Papers.arxiv_2310_04544
