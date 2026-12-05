module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Takao Komatsu, "On a
   conjecture of Ram\'{\i}rez Alfons\'{\i}n and Ska{\l}ba III", arXiv:2311.03997v1,
   https://arxiv.org/abs/2311.03997v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2311_03997.MajorArcs

import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
import PaperLib.NumberTheory.Analytic.PolyaVinogradov

/-!
# Asymptotic Formula for the Weighted Chebyshev Sum $\psi_{\ell,c,d}$

This module combines the circle-method major- and minor-arc bounds with the Siegel--Walfisz
theorem to establish Proposition 2.1 of Ding and Komatsu (`arXiv:2311.03997v1`):
$\psi_{\ell,c,d} \sim g_0(c, d) / 2$ as $c \to \infty$ over coprime pairs $1 < c < d$.

## Main declarations

- `ellPsi_sub_half_ellFrobenius_large_c`: circle-method regime $c \ge (\log g_0(c, d))^{43}$ with
  parameter $Q = (\log g_0(c, d))^{14}$, giving $|\psi_{\ell,c,d} - g_0(c, d) / 2| \le
  C_\ell g_0(c, d) / \log g_0(c, d)$.
- `ellPsi_sub_half_ellFrobenius_small_c`: Siegel--Walfisz arithmetic-progression regime
  $c \le (\log g_0(c, d))^{43}$, giving $|\psi_{\ell,c,d} - g_0(c, d) / 2| \le
  C_\ell \bigl(g_0(c, d) / c + g_0(c, d) (\log g_0(c, d))^{43}
  e^{-\kappa_2 \sqrt{\log g_0(c, d)}}\bigr)$.
- `ellPsi_sub_half_ellFrobenius_eventually`: unified $\varepsilon$-threshold asymptotic bound
  $|\psi_{\ell,c,d} - g_0(c, d) / 2| \le \varepsilon (g_0(c, d) / 2)$ for all sufficiently
  large coprime $c < d$.
- `coprimePairFilter`, `instNeBotCoprimePairFilter`, `ellPsi_isEquivalent`: filter-based
  asymptotic equivalence `Asymptotics.IsEquivalent` formalizing Proposition 2.1.

## Source correspondence

- `main.tex`:
  `ellPsi_sub_half_ellFrobenius_large_c`.
- `main.tex`:
  `ellPsi_sub_half_ellFrobenius_small_c`.
- `main.tex`:
  `ellPsi_sub_half_ellFrobenius_eventually`, `coprimePairFilter`, `ellPsi_isEquivalent`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_03997

/-! ### Elementary logarithmic decay helpers -/

private lemma pow_log_mul_exp_neg_sqrt_le {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    ∃ K > 0, ∀ x : ℝ, 1 ≤ x → (Real.log x) ^ n * Real.exp (-κ * Real.sqrt (Real.log x)) ≤ K := by
  refine ⟨((2 * n).factorial : ℝ) / κ ^ (2 * n), by positivity, fun x hx ↦ ?_⟩
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  set s : ℝ := Real.sqrt (Real.log x)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = Real.log x := Real.sq_sqrt hlog_nn
  have hpow : (Real.log x) ^ n = s ^ (2 * n) := by
    rw [← hs_sq, pow_mul]
  have hfac := Real.pow_div_factorial_le_exp (κ * s) (mul_nonneg hκ.le hs_nn) (2 * n)
  have hfac_pos : (0 : ℝ) < (2 * n).factorial := by positivity
  have hκ_pos : (0 : ℝ) < κ ^ (2 * n) := by positivity
  have hexp_pos : 0 < Real.exp (-κ * s) := Real.exp_pos _
  have hmul : (κ * s) ^ (2 * n) ≤ ((2 * n).factorial : ℝ) * Real.exp (κ * s) :=
    (div_le_iff₀' hfac_pos).mp hfac
  rw [mul_pow] at hmul
  have h1 : κ ^ (2 * n) * (s ^ (2 * n) * Real.exp (-κ * s)) ≤ ((2 * n).factorial : ℝ) := by
    calc
      κ ^ (2 * n) * (s ^ (2 * n) * Real.exp (-κ * s))
          = (κ ^ (2 * n) * s ^ (2 * n)) * Real.exp (-κ * s) := by ring
      _ ≤ (((2 * n).factorial : ℝ) * Real.exp (κ * s)) * Real.exp (-κ * s) :=
          mul_le_mul_of_nonneg_right hmul hexp_pos.le
      _ = ((2 * n).factorial : ℝ) * (Real.exp (κ * s) * Real.exp (-κ * s)) := by ring
      _ = ((2 * n).factorial : ℝ) := by rw [← Real.exp_add]; simp
  rw [hpow]
  exact (le_div_iff₀' hκ_pos).mpr h1

private lemma pow_log_le_rpow_one_fifth {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ (7 : ℕ) ≤ (5 : ℝ) ^ (7 : ℕ) * ((7 : ℕ).factorial : ℝ) * x ^ (1 / 5 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  set u : ℝ := (1 / 5 : ℝ) * Real.log x
  have hu_nn : 0 ≤ u := by dsimp [u]; positivity
  have hfac := Real.pow_div_factorial_le_exp u hu_nn 7
  have hfac_pos : (0 : ℝ) < (7 : ℕ).factorial := by positivity
  have hexp_eq : Real.exp u = x ^ (1 / 5 : ℝ) := by
    rw [Real.rpow_def_of_pos hx_pos]
    dsimp [u]
    ring_nf
  have hu7 : u ^ (7 : ℕ) ≤ ((7 : ℕ).factorial : ℝ) * x ^ (1 / 5 : ℝ) := by
    rw [← hexp_eq]
    exact (div_le_iff₀' hfac_pos).mp hfac
  have hlog_eq : Real.log x = 5 * u := by dsimp [u]; ring
  calc
    (Real.log x) ^ (7 : ℕ) = (5 : ℝ) ^ (7 : ℕ) * u ^ (7 : ℕ) := by rw [hlog_eq, mul_pow]
    _ ≤ (5 : ℝ) ^ (7 : ℕ) * (((7 : ℕ).factorial : ℝ) * x ^ (1 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_left hu7 (by positivity)
    _ = (5 : ℝ) ^ (7 : ℕ) * ((7 : ℕ).factorial : ℝ) * x ^ (1 / 5 : ℝ) := by ring

private lemma one_le_log_of_five_le {x : ℝ} (hx : 5 ≤ x) : 1 ≤ Real.log x := by
  have h54 : (1 : ℝ) / 5 ≤ Real.log (5 / 4) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (4 : ℝ) / 5)
    rw [show (4 : ℝ) / 5 = ((5 : ℝ) / 4)⁻¹ by norm_num, Real.log_inv] at h
    linarith
  have hpow : (1 : ℝ) ≤ Real.log ((5 / 4 : ℝ) ^ (5 : ℕ)) := by
    rw [Real.log_pow]
    norm_num
    linarith
  have hle : ((5 / 4 : ℝ) ^ (5 : ℕ)) ≤ x := by norm_num at *; linarith
  exact hpow.trans (Real.log_le_log (by positivity) hle)

private lemma two_lt_log_of_hundred_le {x : ℝ} (hx : 100 ≤ x) : 2 < Real.log x := by
  have h54 : (1 : ℝ) / 5 ≤ Real.log (5 / 4) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (4 : ℝ) / 5)
    rw [show (4 : ℝ) / 5 = ((5 : ℝ) / 4)⁻¹ by norm_num, Real.log_inv] at h
    linarith
  have hpow : (2 : ℝ) ≤ Real.log ((5 / 4 : ℝ) ^ (10 : ℕ)) := by
    rw [Real.log_pow]
    norm_num
    linarith
  have hlt : ((5 / 4 : ℝ) ^ (10 : ℕ)) < x := by norm_num at *; linarith
  exact lt_of_le_of_lt hpow (Real.log_lt_log (by positivity) hlt)

/-! ### Large-`c` circle-method regime (`c ≥ (log g)^{43}`) -/

/-- Circle-method asymptotic regime for $c \ge (\log g_0(c, d))^{43}$: taking
$Q = (\log g_0(c, d))^{14}$ yields $|\psi_{\ell,c,d} - g_0(c, d)/2| \le
C_\ell g_0(c, d) / \log g_0(c, d)$. -/
theorem ellPsi_sub_half_ellFrobenius_large_c (ℓ : ℕ) :
    ∃ C > 0, ∀ {c d : ℕ}, 27 ≤ c → c < d → Nat.Coprime c d →
      (Real.log (ellFrobenius 0 c d : ℝ)) ^ 43 ≤ (c : ℝ) →
        |ellPsi ℓ c d - (ellFrobenius 0 c d : ℝ) / 2| ≤
          C * (ellFrobenius 0 c d : ℝ) / Real.log (ellFrobenius 0 c d : ℝ) := by
  obtain ⟨κ₁, C_maj, hκ₁, hC_maj, hmaj⟩ := integral_shiftedMajorArcUnion_asymptotic ℓ
  obtain ⟨C_min, hC_min, hmin⟩ := norm_integral_shiftedMinorArcs_le ℓ
  obtain ⟨K_exp, hK_exp, hexp_bd⟩ := pow_log_mul_exp_neg_sqrt_le hκ₁ 29
  let K₇ : ℝ := (5 : ℝ) ^ (7 : ℕ) * ((7 : ℕ).factorial : ℝ)
  have hK₇_pos : 0 < K₇ := by dsimp [K₇]; positivity
  let C_tot : ℝ := C_maj * (1 + K_exp + 27 / 25) + C_min * (1 + K₇)
  refine ⟨C_tot, by positivity, fun {c d} hc hcd hcop hc_lb ↦ ?_⟩
  set g : ℕ := ellFrobenius 0 c d
  have hg701 : 701 ≤ g := by
    have h1 : 27 * d ≤ c * d := Nat.mul_le_mul_right d hc
    dsimp [g]
    rw [ellFrobenius_zero_def]
    omega
  have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr (by omega)
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast (by omega : 1 ≤ g)
  have hlog_gt2 : 2 < Real.log (g : ℝ) :=
    two_lt_log_of_hundred_le (by exact_mod_cast (by omega : 100 ≤ g))
  have hlog_pos : 0 < Real.log (g : ℝ) := by linarith
  set Q : ℝ := (Real.log (g : ℝ)) ^ (14 : ℕ)
  have hQ_ge1 : 1 ≤ Q := one_le_pow₀ (by linarith)
  have hQ_pos : 0 < Q := by linarith
  have hQ3_eq : Q ^ (3 : ℕ) = (Real.log (g : ℝ)) ^ (42 : ℕ) := by
    dsimp [Q]
    ring
  have hQc : Q < (c : ℝ) ^ (1 / 3 : ℝ) := by
    have hpow42_pos : 0 < (Real.log (g : ℝ)) ^ (42 : ℕ) := by positivity
    have hQ3_lt_c : Q ^ (3 : ℕ) < (c : ℝ) := by
      calc
        Q ^ (3 : ℕ) = 1 * (Real.log (g : ℝ)) ^ (42 : ℕ) := by rw [hQ3_eq, one_mul]
        _ < 2 * (Real.log (g : ℝ)) ^ (42 : ℕ) := by linarith
        _ < Real.log (g : ℝ) * (Real.log (g : ℝ)) ^ (42 : ℕ) :=
            mul_lt_mul_of_pos_right hlog_gt2 hpow42_pos
        _ = (Real.log (g : ℝ)) ^ (43 : ℕ) := by ring
        _ ≤ (c : ℝ) := hc_lb
    have hrpow := Real.rpow_lt_rpow (by positivity) hQ3_lt_c (by norm_num : (0 : ℝ) < 1 / 3)
    have hleft : (Q ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = Q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hQ_pos.le]
      norm_num
    rwa [hleft] at hrpow
  have hdecomp := integral_fSum_mul_hSum_neg_eq_major_add_minor (ℓ := ℓ) (by omega) hcd hcop
    hQ_ge1 hQc
  have hmaj_inst := hmaj hc hcd hcop hQ_ge1 hQc
  have hmin_inst := hmin (by omega) hcd hcop hQ_ge1 hQc
  have habs_eq : |ellPsi ℓ c d - (g : ℝ) / 2| =
      ‖((ellPsi ℓ c d : ℝ) : ℂ) - ((g : ℂ) / 2)‖ := by
    have hC : ((ellPsi ℓ c d - (g : ℝ) / 2 : ℝ) : ℂ) =
        ((ellPsi ℓ c d : ℝ) : ℂ) - ((g : ℂ) / 2) := by
      push_cast
      ring
    rw [← hC, Complex.norm_real, Real.norm_eq_abs]
  have htri : ‖((ellPsi ℓ c d : ℝ) : ℂ) - ((g : ℂ) / 2)‖ ≤
      ‖(∫ α in shiftedMajorArcUnion g Q, fSum ℓ c d α * hSum c d (-α)) - ((g : ℂ) / 2)‖ +
        ‖∫ α in shiftedMinorArcs g Q, fSum ℓ c d α * hSum c d (-α)‖ := by
    rw [hdecomp]
    set I_maj : ℂ := ∫ α in shiftedMajorArcUnion g Q, fSum ℓ c d α * hSum c d (-α)
    set I_min : ℂ := ∫ α in shiftedMinorArcs g Q, fSum ℓ c d α * hSum c d (-α)
    rw [show I_maj + I_min - (g : ℂ) / 2 = (I_maj - (g : ℂ) / 2) + I_min by ring]
    exact norm_add_le _ _
  have ht1 : ((g : ℝ) / Q) * (Real.log (g : ℝ)) ^ 2 ≤ (g : ℝ) / Real.log (g : ℝ) := by
    have hlog_pow : Real.log (g : ℝ) ≤ (Real.log (g : ℝ)) ^ (12 : ℕ) := by
      calc
        Real.log (g : ℝ) = (Real.log (g : ℝ)) ^ (1 : ℕ) := (pow_one _).symm
        _ ≤ (Real.log (g : ℝ)) ^ (12 : ℕ) := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hrew : ((g : ℝ) / Q) * (Real.log (g : ℝ)) ^ 2 =
        (g : ℝ) / (Real.log (g : ℝ)) ^ (12 : ℕ) := by
      dsimp [Q]
      field_simp [hlog_pos.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_left hg_pos.le hlog_pos hlog_pow
  have ht2 : (g : ℝ) * Q ^ 2 * Real.exp (-κ₁ * Real.sqrt (Real.log (g : ℝ))) ≤
      K_exp * ((g : ℝ) / Real.log (g : ℝ)) := by
    have h29 := hexp_bd (g : ℝ) hg1
    have hrew : (g : ℝ) * Q ^ 2 * Real.exp (-κ₁ * Real.sqrt (Real.log (g : ℝ))) =
        ((g : ℝ) / Real.log (g : ℝ)) *
          ((Real.log (g : ℝ)) ^ 29 * Real.exp (-κ₁ * Real.sqrt (Real.log (g : ℝ)))) := by
      dsimp [Q]
      field_simp [hlog_pos.ne']
    rw [hrew]
    calc
      ((g : ℝ) / Real.log (g : ℝ)) *
          ((Real.log (g : ℝ)) ^ 29 * Real.exp (-κ₁ * Real.sqrt (Real.log (g : ℝ))))
          ≤ ((g : ℝ) / Real.log (g : ℝ)) * K_exp :=
            mul_le_mul_of_nonneg_left h29 (by positivity)
      _ = K_exp * ((g : ℝ) / Real.log (g : ℝ)) := by ring
  have ht3 : (d : ℝ) * Q ^ 3 ≤ (27 / 25 : ℝ) * ((g : ℝ) / Real.log (g : ℝ)) := by
    have hcd_nat : 25 * (c * d) ≤ 27 * g := by
      have hc27 : 27 ≤ c := hc
      have hd28 : 28 ≤ d := by omega
      have hge1 : 27 * d ≤ c * d := Nat.mul_le_mul_right d hc27
      have hge2 : c * 28 ≤ c * d := Nat.mul_le_mul_left c hd28
      dsimp [g]
      rw [ellFrobenius_zero_def]
      omega
    have hcdR : (c : ℝ) * (d : ℝ) ≤ (27 / 25 : ℝ) * (g : ℝ) := by
      have : (25 : ℝ) * ((c : ℝ) * (d : ℝ)) ≤ 27 * (g : ℝ) := by exact_mod_cast hcd_nat
      linarith
    have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr (by omega)
    have hd_le : (d : ℝ) ≤ (27 / 25 : ℝ) * (g : ℝ) / (c : ℝ) := by
      rw [le_div_iff₀ hc_pos]
      linarith
    have hc_inv : (c : ℝ)⁻¹ ≤ ((Real.log (g : ℝ)) ^ (43 : ℕ))⁻¹ :=
      inv_anti₀ (by positivity) hc_lb
    calc
      (d : ℝ) * Q ^ 3 ≤ ((27 / 25 : ℝ) * (g : ℝ) / (c : ℝ)) * (Real.log (g : ℝ)) ^ (42 : ℕ) := by
        rw [hQ3_eq]
        exact mul_le_mul_of_nonneg_right hd_le (by positivity)
      _ = (27 / 25 : ℝ) * (g : ℝ) * (c : ℝ)⁻¹ * (Real.log (g : ℝ)) ^ (42 : ℕ) := by ring
      _ ≤ (27 / 25 : ℝ) * (g : ℝ) * ((Real.log (g : ℝ)) ^ (43 : ℕ))⁻¹ *
            (Real.log (g : ℝ)) ^ (42 : ℕ) := by
          gcongr
      _ = (27 / 25 : ℝ) * ((g : ℝ) / Real.log (g : ℝ)) := by
          field_simp [hlog_pos.ne']
  have ht4 : (g : ℝ) * (Real.log (g : ℝ)) ^ 6 * Q ^ (-(1 / 2 : ℝ)) ≤
      (g : ℝ) / Real.log (g : ℝ) := by
    have hQ_rpow : Q ^ (-(1 / 2 : ℝ)) = (Real.log (g : ℝ)) ^ (-7 : ℝ) := by
      dsimp [Q]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]
      norm_num
    have hlog_prod : (Real.log (g : ℝ)) ^ (6 : ℕ) * (Real.log (g : ℝ)) ^ (-7 : ℝ) =
        (Real.log (g : ℝ))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hlog_pos]
      norm_num
      exact Real.rpow_neg_one (Real.log (g : ℝ))
    rw [hQ_rpow, mul_assoc, hlog_prod, div_eq_mul_inv]
  have ht5 : (g : ℝ) ^ (4 / 5 : ℝ) * (Real.log (g : ℝ)) ^ 6 ≤
      K₇ * ((g : ℝ) / Real.log (g : ℝ)) := by
    have h7 := pow_log_le_rpow_one_fifth hg1
    have hg_split : (g : ℝ) ^ (4 / 5 : ℝ) * (g : ℝ) ^ (1 / 5 : ℝ) = (g : ℝ) := by
      rw [← Real.rpow_add hg_pos]
      norm_num
    calc
      (g : ℝ) ^ (4 / 5 : ℝ) * (Real.log (g : ℝ)) ^ 6
          = ((g : ℝ) ^ (4 / 5 : ℝ) / Real.log (g : ℝ)) * (Real.log (g : ℝ)) ^ (7 : ℕ) := by
            field_simp [hlog_pos.ne']
      _ ≤ ((g : ℝ) ^ (4 / 5 : ℝ) / Real.log (g : ℝ)) * (K₇ * (g : ℝ) ^ (1 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = K₇ * (((g : ℝ) ^ (4 / 5 : ℝ) * (g : ℝ) ^ (1 / 5 : ℝ)) / Real.log (g : ℝ)) := by ring
      _ = K₇ * ((g : ℝ) / Real.log (g : ℝ)) := by rw [hg_split]
  have hmaj_sum :
      ((g : ℝ) / Q) * (Real.log (g : ℝ)) ^ 2 +
        (g : ℝ) * Q ^ 2 * Real.exp (-κ₁ * Real.sqrt (Real.log (g : ℝ))) + (d : ℝ) * Q ^ 3 ≤
      (1 + K_exp + 27 / 25) * ((g : ℝ) / Real.log (g : ℝ)) := by
    linarith
  have hmin_sum :
      (g : ℝ) * (Real.log (g : ℝ)) ^ 6 * Q ^ (-(1 / 2 : ℝ)) +
        (g : ℝ) ^ (4 / 5 : ℝ) * (Real.log (g : ℝ)) ^ 6 ≤
      (1 + K₇) * ((g : ℝ) / Real.log (g : ℝ)) := by
    linarith
  calc
    |ellPsi ℓ c d - (g : ℝ) / 2|
        = ‖((ellPsi ℓ c d : ℝ) : ℂ) - ((g : ℂ) / 2)‖ := habs_eq
    _ ≤ ‖(∫ α in shiftedMajorArcUnion g Q, fSum ℓ c d α * hSum c d (-α)) - ((g : ℂ) / 2)‖ +
          ‖∫ α in shiftedMinorArcs g Q, fSum ℓ c d α * hSum c d (-α)‖ := htri
    _ ≤ C_maj * (((g : ℝ) / Q) * (Real.log (g : ℝ)) ^ 2 +
            (g : ℝ) * Q ^ 2 * Real.exp (-κ₁ * Real.sqrt (Real.log (g : ℝ))) + (d : ℝ) * Q ^ 3) +
          C_min * ((g : ℝ) * (Real.log (g : ℝ)) ^ 6 * Q ^ (-(1 / 2 : ℝ)) +
            (g : ℝ) ^ (4 / 5 : ℝ) * (Real.log (g : ℝ)) ^ 6) :=
        add_le_add hmaj_inst hmin_inst
    _ ≤ C_maj * ((1 + K_exp + 27 / 25) * ((g : ℝ) / Real.log (g : ℝ))) +
          C_min * ((1 + K₇) * ((g : ℝ) / Real.log (g : ℝ))) :=
        add_le_add (mul_le_mul_of_nonneg_left hmaj_sum hC_maj.le)
          (mul_le_mul_of_nonneg_left hmin_sum hC_min.le)
    _ = C_tot * (g : ℝ) / Real.log (g : ℝ) := by
        dsimp [C_tot]
        ring

/-! ### Small-`c` Siegel--Walfisz regime (`c ≤ (log g)^{43}`) -/

private lemma sum_coprime_totient_eq {c : ℕ} (hc : 3 ≤ c) :
    2 * (∑ y ∈ (Finset.range c).filter (fun y ↦ Nat.Coprime y c), (y : ℝ)) =
      (c.totient : ℝ) * (c : ℝ) := by
  let Y : Finset ℕ := (Finset.range c).filter (fun y ↦ Nat.Coprime y c)
  have hcard : Y.card = c.totient := by
    rw [Nat.totient]
    dsimp [Y]
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_range]
    exact and_congr_right fun _ ↦ Nat.coprime_comm
  have hy_pos : ∀ y ∈ Y, 1 ≤ y ∧ y < c := by
    intro y hy
    simp only [Y, Finset.mem_filter, Finset.mem_range] at hy
    refine ⟨?_, hy.1⟩
    by_contra! h0
    have hy0 : y = 0 := by omega
    subst hy0
    rw [Nat.coprime_zero_left] at hy
    omega
  have hsymm : ∑ y ∈ Y, (c - y) = ∑ y ∈ Y, y := by
    refine Finset.sum_nbij (fun y ↦ c - y) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro y hy
      obtain ⟨hy1, hyc⟩ := hy_pos y hy
      have hcop : Nat.Coprime y c := (Finset.mem_filter.mp hy).2
      simp only [Y, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, (Nat.coprime_self_sub_left hyc.le).mpr hcop⟩
    · intro y₁ hy₁ y₂ hy₂ h
      obtain ⟨_, hy₁c⟩ := hy_pos y₁ (Finset.mem_coe.mp hy₁)
      obtain ⟨_, hy₂c⟩ := hy_pos y₂ (Finset.mem_coe.mp hy₂)
      dsimp only at h
      omega
    · intro z hz
      obtain ⟨hz1, hzc⟩ := hy_pos z (Finset.mem_coe.mp hz)
      have hcop : Nat.Coprime z c := (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
      rw [Set.mem_image]
      refine ⟨c - z, Finset.mem_coe.mpr ?_, by omega⟩
      simp only [Y, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, (Nat.coprime_self_sub_left hzc.le).mpr hcop⟩
  have hnat : 2 * ∑ y ∈ Y, y = c.totient * c := by
    calc
      2 * ∑ y ∈ Y, y = (∑ y ∈ Y, y) + (∑ y ∈ Y, (c - y)) := by rw [two_mul, hsymm]
      _ = ∑ y ∈ Y, (y + (c - y)) := (Finset.sum_add_distrib).symm
      _ = ∑ _y ∈ Y, c := Finset.sum_congr rfl fun y hy ↦ by
          have := (hy_pos y hy).2
          omega
      _ = Y.card * c := by simp
      _ = c.totient * c := by rw [hcard]
  have hcast : ((2 * ∑ y ∈ Y, y : ℕ) : ℝ) = ((c.totient * c : ℕ) : ℝ) := by exact_mod_cast hnat
  simpa [Y, Nat.cast_sum] using hcast

private lemma sum_vonMangoldt_not_coprime_Ioc_le {c N : ℕ} (hc : 3 ≤ c) (hN : 2 ≤ N) :
    ∑ n ∈ (Finset.Ioc 0 N).filter (fun n ↦ ¬ Nat.Coprime n c),
      ArithmeticFunction.vonMangoldt n ≤ 2 * Real.log (c : ℝ) * Real.log (N : ℝ) := by
  let S := Finset.filter (fun n ↦ ¬ n.Coprime c ∧ IsPrimePow n) (Finset.Ioc 0 N)
  have hS_eq :
      (∑ n ∈ Finset.Ioc 0 N with ¬ n.Coprime c, ArithmeticFunction.vonMangoldt n) =
        ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := by
    symm
    refine Finset.sum_subset (fun n hn ↦ ?_) (fun n hn hnot ↦ ?_)
    · simp only [S, Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, hn.2.1⟩
    · simp only [S, Finset.mem_filter] at hn hnot
      have hnotpp : ¬ IsPrimePow n := fun hpp ↦ hnot ⟨hn.1, hn.2, hpp⟩
      exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnotpp
  let B : ℕ → Finset ℕ := fun p ↦ (Finset.Icc 1 (Nat.log p N)).image (p ^ ·)
  have hS_sub : S ⊆ c.primeFactors.biUnion B := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨⟨_, hn_le⟩, hncop, hpp⟩ := hn
    obtain ⟨p, k, hp, hk_pos, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hpc : p ∣ c := by
      by_contra hndvd
      exact hncop ((hp.coprime_iff_not_dvd.mpr hndvd).pow_left k)
    refine Finset.mem_biUnion.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpc, by omega⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, ?_⟩, rfl⟩
    exact Nat.le_log_of_pow_le hp.one_lt hn_le
  have hdisj : (c.primeFactors : Set ℕ).PairwiseDisjoint B := by
    intro p₁ hp₁ p₂ hp₂ hpne
    refine Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ hpne ?_
    obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hm₁
    obtain ⟨k₂, hk₂, heq⟩ := Finset.mem_image.mp hm₂
    have hk₁_ne : k₁ ≠ 0 := by have := (Finset.mem_Icc.mp hk₁).1; omega
    have hk₂_ne : k₂ ≠ 0 := by have := (Finset.mem_Icc.mp hk₂).1; omega
    have hmin₁ : (p₁ ^ k₁).minFac = p₁ := by
      rw [Nat.pow_minFac hk₁_ne, (Nat.prime_of_mem_primeFactors hp₁).minFac_eq]
    have hmin₂ : (p₂ ^ k₂).minFac = p₂ := by
      rw [Nat.pow_minFac hk₂_ne, (Nat.prime_of_mem_primeFactors hp₂).minFac_eq]
    calc
      p₁ = (p₁ ^ k₁).minFac := hmin₁.symm
      _ = (p₂ ^ k₂).minFac := by rw [heq]
      _ = p₂ := hmin₂
  have hcard_le : (c.primeFactors.card : ℝ) ≤ 2 * Real.log (c : ℝ) := by
    have h2pow : 2 ^ c.primeFactors.card ≤ c :=
      calc
        2 ^ c.primeFactors.card = ∏ _p ∈ c.primeFactors, 2 := by simp
        _ ≤ ∏ p ∈ c.primeFactors, p :=
          Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
        _ ≤ c := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd c)
    have hlog_le : (c.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (c : ℝ) := by
      have hcast : ((2 : ℝ) ^ c.primeFactors.card) ≤ (c : ℝ) := by exact_mod_cast h2pow
      simpa [Real.log_pow] using Real.log_le_log (by positivity) hcast
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
      rw [Real.log_inv] at h
      linarith
    have hcard_nonneg : (0 : ℝ) ≤ c.primeFactors.card := Nat.cast_nonneg _
    nlinarith
  have hN_ne : N ≠ 0 := by omega
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  calc
    (∑ n ∈ Finset.Ioc 0 N with ¬ n.Coprime c, ArithmeticFunction.vonMangoldt n)
        = ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := hS_eq
    _ ≤ ∑ n ∈ c.primeFactors.biUnion B, ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub
          fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    _ = ∑ p ∈ c.primeFactors, ∑ n ∈ B p, ArithmeticFunction.vonMangoldt n :=
        Finset.sum_biUnion hdisj
    _ ≤ ∑ _p ∈ c.primeFactors, Real.log (N : ℝ) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
        rw [Finset.sum_image (Nat.pow_right_injective hprime.two_le).injOn]
        have hinner :
            ∑ k ∈ Finset.Icc 1 (Nat.log p N), ArithmeticFunction.vonMangoldt (p ^ k) =
              (Nat.log p N : ℝ) * Real.log p := by
          calc
            ∑ k ∈ Finset.Icc 1 (Nat.log p N), ArithmeticFunction.vonMangoldt (p ^ k)
                = ∑ _k ∈ Finset.Icc 1 (Nat.log p N), Real.log p := by
                  refine Finset.sum_congr rfl fun k hk ↦ ?_
                  have hk_ne : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
                  rw [ArithmeticFunction.vonMangoldt_apply_pow hk_ne,
                    ArithmeticFunction.vonMangoldt_apply_prime hprime]
            _ = (Nat.log p N : ℝ) * Real.log p := by simp
        rw [hinner, ← Real.log_pow]
        have hpow_le : ((p : ℝ) ^ Nat.log p N) ≤ (N : ℝ) := by
          calc
            ((p : ℝ) ^ Nat.log p N) = ((p ^ Nat.log p N : ℕ) : ℝ) := by norm_cast
            _ ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self p hN_ne
        have hp_pos : (0 : ℝ) < (p : ℝ) ^ Nat.log p N :=
          pow_pos (Nat.cast_pos.mpr hprime.pos) _
        exact Real.log_le_log hp_pos hpow_le
    _ = (c.primeFactors.card : ℝ) * Real.log (N : ℝ) := by simp
    _ ≤ 2 * Real.log (c : ℝ) * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_right hcard_le hlogN_nn

private lemma ellPsi_eq_sum_coprime_add_defect (ℓ : ℕ) {c d : ℕ} (hc : 3 ≤ c) (hcd : c < d)
    (hcop : Nat.Coprime c d) :
    ∃ defect : ℝ, 0 ≤ defect ∧
      defect ≤ 2 * Real.log (c : ℝ) * Real.log ((ℓ * c * d + ellFrobenius 0 c d : ℕ) : ℝ) ∧
      ellPsi ℓ c d =
        (∑ y ∈ (Finset.range c).filter (fun y ↦ Nat.Coprime y c),
          ∑ m ∈ (Finset.Icc (d * y) (ellFrobenius 0 c d)).filter (fun m ↦ m % c = (d * y) % c),
            ArithmeticFunction.vonMangoldt (ℓ * c * d + m)) + defect := by
  set M : ℕ := ℓ * c * d
  set g : ℕ := ellFrobenius 0 c d
  have hg5 : 5 ≤ g := five_le_ellFrobenius_zero hc hcd
  have hg_lt_cd : g < c * d := by
    have hcd_ge : c + d ≤ c * d := Nat.add_le_mul (by omega) (by omega)
    dsimp [g]
    rw [ellFrobenius_zero_def]
    omega
  let A : ℕ → Finset ℕ := fun y ↦ (Finset.Ioc 0 g).filter (fun m ↦ d * y ≤ m ∧ m % c = (d * y) % c)
  have hdisj : (Finset.range c : Set ℕ).PairwiseDisjoint A := by
    intro y₁ hy₁ y₂ hy₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at hy₁ hy₂
    refine Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ hne ?_
    have hmod₁ : m % c = (d * y₁) % c := (Finset.mem_filter.mp hm₁).2.2
    have hmod₂ : m % c = (d * y₂) % c := (Finset.mem_filter.mp hm₂).2.2
    have hmodeq : d * y₁ ≡ d * y₂ [MOD c] := hmod₁.symm.trans hmod₂
    have hy_mod : y₁ ≡ y₂ [MOD c] := Nat.ModEq.cancel_left_of_coprime hcop hmodeq
    rw [Nat.ModEq, Nat.mod_eq_of_lt hy₁, Nat.mod_eq_of_lt hy₂] at hy_mod
    exact hy_mod
  have hset_eq :
      (Finset.Ioc 0 g).filter (fun m ↦ ∃ x₀ ≤ d, ∃ y₀ ≤ c, m = c * x₀ + d * y₀) =
        (Finset.range c).biUnion A := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_range, A]
    constructor
    · rintro ⟨⟨hm_pos, hm_le⟩, x₀, hx₀, y₀, hy₀, rfl⟩
      obtain ⟨_, hy₀_lt⟩ := lt_of_add_mul_le_ellFrobenius_zero (by omega) (by omega) hm_le
      refine ⟨y₀, hy₀_lt, ⟨hm_pos, hm_le⟩, Nat.le_add_left _ _, ?_⟩
      rw [Nat.mul_add_mod_self_left]
    · rintro ⟨y₀, hy₀_lt, ⟨hm_pos, hm_le⟩, hdy_le, hmod⟩
      refine ⟨⟨hm_pos, hm_le⟩, ?_⟩
      have hdvd : c ∣ m - d * y₀ := by
        have h1 := Nat.div_add_mod m c
        have h2 := Nat.div_add_mod (d * y₀) c
        refine ⟨m / c - (d * y₀) / c, ?_⟩
        have hq_le : (d * y₀) / c ≤ m / c := Nat.div_le_div_right hdy_le
        have hmul : c * (m / c - (d * y₀) / c) + c * ((d * y₀) / c) = c * (m / c) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hq_le]
        omega
      obtain ⟨x₀, hx₀_eq⟩ := hdvd
      have hm_eq : m = c * x₀ + d * y₀ := by omega
      obtain ⟨hx₀_lt, _⟩ := lt_of_add_mul_le_ellFrobenius_zero (by omega) (by omega)
        (hm_eq ▸ hm_le)
      exact ⟨x₀, hx₀_lt.le, y₀, hy₀_lt.le, hm_eq⟩
  have hpsi_part :
      ellPsi ℓ c d = ∑ y ∈ Finset.range c, ∑ m ∈ A y, ArithmeticFunction.vonMangoldt (M + m) := by
    rw [ellPsi_eq_sum_zero_shift (by omega) hcd]
    change ∑ m ∈ (Finset.Ioc 0 g).filter (fun m ↦ ∃ x₀ ≤ d, ∃ y₀ ≤ c, m = c * x₀ + d * y₀),
        ArithmeticFunction.vonMangoldt (M + m) = _
    rw [hset_eq, Finset.sum_biUnion hdisj]
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.range c)
    (p := fun y ↦ Nat.Coprime y c)
    (f := fun y ↦ ∑ m ∈ A y, ArithmeticFunction.vonMangoldt (M + m))
  let Y_cop := (Finset.range c).filter (fun y ↦ Nat.Coprime y c)
  let Y_ncop := (Finset.range c).filter (fun y ↦ ¬ Nat.Coprime y c)
  have hcop_eq :
      ∑ y ∈ Y_cop, ∑ m ∈ A y, ArithmeticFunction.vonMangoldt (M + m) =
        ∑ y ∈ Y_cop,
          ∑ m ∈ (Finset.Icc (d * y) g).filter (fun m ↦ m % c = (d * y) % c),
            ArithmeticFunction.vonMangoldt (M + m) := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy_cop : Nat.Coprime y c := (Finset.mem_filter.mp hy).2
    have hy1 : 1 ≤ y := by
      by_contra! h0
      have : y = 0 := by omega
      subst this
      rw [Nat.coprime_zero_left] at hy_cop
      omega
    have hdy1 : 1 ≤ d * y := Nat.mul_pos (by omega) hy1
    congr 1
    ext m
    simp only [A, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
    omega
  let defect : ℝ := ∑ y ∈ Y_ncop, ∑ m ∈ A y, ArithmeticFunction.vonMangoldt (M + m)
  refine ⟨defect, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    ArithmeticFunction.vonMangoldt_nonneg, ?_, ?_⟩
  · have hshift_disj : (Y_ncop : Set ℕ).PairwiseDisjoint
        (fun y ↦ (A y).image (fun m ↦ M + m)) := by
      intro y₁ hy₁ y₂ hy₂ hne
      refine Finset.disjoint_left.mpr fun n hn₁ hn₂ ↦ ?_
      obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp hn₁
      obtain ⟨m₂, hm₂, heq⟩ := Finset.mem_image.mp hn₂
      have hm_eq : m₁ = m₂ := by omega
      subst hm_eq
      exact Finset.disjoint_left.mp
        (hdisj (Finset.mem_coe.mpr (Finset.filter_subset _ _ (Finset.mem_coe.mp hy₁)))
          (Finset.mem_coe.mpr (Finset.filter_subset _ _ (Finset.mem_coe.mp hy₂))) hne) hm₁ hm₂
    have hshift_sub : Y_ncop.biUnion (fun y ↦ (A y).image (fun m ↦ M + m)) ⊆
        (Finset.Ioc 0 (M + g)).filter (fun n ↦ ¬ Nat.Coprime n c) := by
      intro n hn
      obtain ⟨y, hy, hn_img⟩ := Finset.mem_biUnion.mp hn
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn_img
      have hy_ncop : ¬ Nat.Coprime y c := (Finset.mem_filter.mp hy).2
      have hm_ioc : 0 < m ∧ m ≤ g := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1
      have hmod : m % c = (d * y) % c := (Finset.mem_filter.mp hm).2.2
      rw [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨by omega, by omega⟩, fun hcop_n ↦ hy_ncop ?_⟩
      have hM_mod : (M + m) % c = m % c := by
        have hM_eq : M + m = c * (ℓ * d) + m := by dsimp [M]; ring
        rw [hM_eq, Nat.mul_add_mod_self_left]
      have hdvd_gcd : Nat.gcd y c ∣ Nat.gcd (M + m) c := by
        refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right y c)
        have hg_dvd_c : Nat.gcd y c ∣ c := Nat.gcd_dvd_right y c
        have hg_dvd_dy : Nat.gcd y c ∣ d * y := dvd_mul_of_dvd_right (Nat.gcd_dvd_left y c) d
        have hmod_g : (M + m) % Nat.gcd y c = (d * y) % Nat.gcd y c := by
          rw [← Nat.mod_mod_of_dvd (M + m) hg_dvd_c, hM_mod, hmod,
            Nat.mod_mod_of_dvd (d * y) hg_dvd_c]
        rw [Nat.dvd_iff_mod_eq_zero, hmod_g, ← Nat.dvd_iff_mod_eq_zero]
        exact hg_dvd_dy
      rw [hcop_n.gcd_eq_one] at hdvd_gcd
      exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one hdvd_gcd)
    have hdef_eq : defect =
        ∑ n ∈ Y_ncop.biUnion (fun y ↦ (A y).image (fun m ↦ M + m)),
          ArithmeticFunction.vonMangoldt n := by
      dsimp [defect]
      rw [Finset.sum_biUnion hshift_disj]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_image (fun m₁ _ m₂ _ h ↦ by omega)]
    rw [hdef_eq]
    calc
      ∑ n ∈ Y_ncop.biUnion (fun y ↦ (A y).image (fun m ↦ M + m)),
          ArithmeticFunction.vonMangoldt n
          ≤ ∑ n ∈ (Finset.Ioc 0 (M + g)).filter (fun n ↦ ¬ Nat.Coprime n c),
              ArithmeticFunction.vonMangoldt n :=
            Finset.sum_le_sum_of_subset_of_nonneg hshift_sub
              fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ 2 * Real.log (c : ℝ) * Real.log ((M + g : ℕ) : ℝ) :=
            sum_vonMangoldt_not_coprime_Ioc_le hc (by omega)
  · rw [hpsi_part, ← hsplit, hcop_eq]

private lemma sum_Icc_sub_psiMod_le {M g c d y : ℕ} (hM_dvd : c ∣ M) (hdy_pos : 1 ≤ d * y)
    (hy_le_g : d * y ≤ g) :
    |(∑ m ∈ (Finset.Icc (d * y) g).filter (fun m ↦ m % c = (d * y) % c),
        ArithmeticFunction.vonMangoldt (M + m)) -
      (Chebyshev.psiMod c ((d * y : ℕ) : ZMod c) ((M + g : ℕ) : ℝ) -
        Chebyshev.psiMod c ((d * y : ℕ) : ZMod c) ((M + d * y : ℕ) : ℝ))| ≤
      Real.log ((M + g : ℕ) : ℝ) := by
  let a : ZMod c := ((d * y : ℕ) : ZMod c)
  have hM_mod0 : M % c = 0 := Nat.mod_eq_zero_of_dvd hM_dvd
  have hshift :
      ∑ m ∈ (Finset.Icc (d * y) g).filter (fun m ↦ m % c = (d * y) % c),
        ArithmeticFunction.vonMangoldt (M + m) =
      ∑ n ∈ (Finset.Icc (M + d * y) (M + g)).filter (fun n : ℕ ↦ (n : ZMod c) = a),
        ArithmeticFunction.vonMangoldt n := by
    refine Finset.sum_nbij (fun m ↦ M + m) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      dsimp [a]
      rw [ZMod.natCast_eq_natCast_iff']
      rw [Nat.add_mod, hM_mod0, zero_add, Nat.mod_mod]
      exact hm.2
    · intro m₁ _ m₂ _ h
      exact Nat.add_left_cancel h
    · intro n hn
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Set.mem_image]
      refine ⟨n - M, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,
        by omega⟩, ?_⟩), by omega⟩
      have hmod := hn.2
      dsimp [a] at hmod
      rw [ZMod.natCast_eq_natCast_iff'] at hmod
      have h1 : (M + (n - M)) % c = (d * y) % c := by rwa [Nat.add_sub_of_le (by omega : M ≤ n)]
      rwa [Nat.add_mod, hM_mod0, zero_add, Nat.mod_mod] at h1
  have hpsi_diff :
      Chebyshev.psiMod c a ((M + g : ℕ) : ℝ) - Chebyshev.psiMod c a ((M + d * y : ℕ) : ℝ) =
        ∑ n ∈ (Finset.Ioc (M + d * y) (M + g)).filter (fun n : ℕ ↦ (n : ZMod c) = a),
          ArithmeticFunction.vonMangoldt n := by
    rw [Chebyshev.psiMod_def, Chebyshev.psiMod_def, Nat.floor_natCast, Nat.floor_natCast]
    have hunion : (Finset.Ioc 0 (M + g)).filter (fun n : ℕ ↦ (n : ZMod c) = a) =
        (Finset.Ioc 0 (M + d * y)).filter (fun n : ℕ ↦ (n : ZMod c) = a) ∪
          (Finset.Ioc (M + d * y) (M + g)).filter (fun n : ℕ ↦ (n : ZMod c) = a) := by
      ext n
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h0, hle⟩, hmod⟩
        rcases le_or_gt n (M + d * y) with h | h
        · exact Or.inl ⟨⟨h0, h⟩, hmod⟩
        · exact Or.inr ⟨⟨h, hle⟩, hmod⟩
      · rintro (⟨⟨h0, hle⟩, hmod⟩ | ⟨⟨hgt, hle⟩, hmod⟩)
        · exact ⟨⟨h0, by omega⟩, hmod⟩
        · exact ⟨⟨by omega, hle⟩, hmod⟩
    have hdisj : Disjoint
        ((Finset.Ioc 0 (M + d * y)).filter (fun n : ℕ ↦ (n : ZMod c) = a))
        ((Finset.Ioc (M + d * y) (M + g)).filter (fun n : ℕ ↦ (n : ZMod c) = a)) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      have h1 := (Finset.mem_filter.mp hn1).1
      have h2 := (Finset.mem_filter.mp hn2).1
      rw [Finset.mem_Ioc] at h1 h2
      omega
    rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  have hins : (Finset.Icc (M + d * y) (M + g)).filter (fun n : ℕ ↦ (n : ZMod c) = a) =
      insert (M + d * y)
        ((Finset.Ioc (M + d * y) (M + g)).filter (fun n : ℕ ↦ (n : ZMod c) = a)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hmod⟩
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hlt, h2⟩, hmod⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, hmod⟩)
      · refine ⟨⟨le_rfl, by omega⟩, ?_⟩
        dsimp [a]
        rw [ZMod.natCast_eq_natCast_iff', Nat.add_mod, hM_mod0, zero_add, Nat.mod_mod]
      · exact ⟨⟨h1.le, h2⟩, hmod⟩
  have hnot_mem : M + d * y ∉
      (Finset.Ioc (M + d * y) (M + g)).filter (fun n : ℕ ↦ (n : ZMod c) = a) := by
    simp
  rw [hshift, hpsi_diff, hins, Finset.sum_insert hnot_mem, add_sub_cancel_right,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  calc
    ArithmeticFunction.vonMangoldt (M + d * y)
        ≤ Real.log ((M + d * y : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_le_log
    _ ≤ Real.log ((M + g : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega))
          (by exact_mod_cast (by omega : M + d * y ≤ M + g))

private lemma sw_regular_term_bound {C_sw c_sw κ₂ L : ℝ}
    (hC_sw : 0 < C_sw) (hc_sw : 0 < c_sw) (hκ₂_le_csw : κ₂ ≤ c_sw / 2) (hκ₂_le_half : κ₂ ≤ 1 / 2)
    (hL3 : 3 ≤ L)
    (hSW : ∀ x : ℝ, 3 ≤ x → ∀ q : ℕ, [NeZero q] → (q : ℝ) ≤ (Real.log x) ^ (44 : ℝ) →
      ∀ a : ZMod q, IsUnit a →
        |Chebyshev.psiMod q a x - x / (q.totient : ℝ)| ≤
          C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)))
    {ℓ c d y : ℕ} (hc : 3 ≤ c) (hcd : c < d) (hcop : Nat.Coprime c d)
    (hy_lt : y < c) (hy_cop : Nat.Coprime y c) (hy_ne : y ≠ c - 1)
    (hMg_le : ((ℓ * c * d + ellFrobenius 0 c d : ℕ) : ℝ) ≤ L * (ellFrobenius 0 c d : ℝ))
    (hc_le_logd44 : (c : ℝ) ≤ (Real.log (d : ℝ)) ^ (44 : ℕ))
    (hlog_d_ge1 : 1 ≤ Real.log (d : ℝ)) :
    |(∑ m ∈ (Finset.Icc (d * y) (ellFrobenius 0 c d)).filter (fun m ↦ m % c = (d * y) % c),
        ArithmeticFunction.vonMangoldt (ℓ * c * d + m)) -
      ((ellFrobenius 0 c d : ℝ) - ((d * y : ℕ) : ℝ)) / (c.totient : ℝ)| ≤
      (2 * C_sw * L + 2 + Real.log L) * (ellFrobenius 0 c d : ℝ) *
        Real.exp (-κ₂ * Real.sqrt (Real.log (ellFrobenius 0 c d : ℝ))) := by
  set M : ℕ := ℓ * c * d
  set g : ℕ := ellFrobenius 0 c d
  set E : ℝ := Real.exp (-κ₂ * Real.sqrt (Real.log (g : ℝ)))
  have hg5 : 5 ≤ g := five_le_ellFrobenius_zero hc hcd
  have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_lt_g : d < g := ellFrobenius_zero_ge_d hc hcd
  have hlog_g_ge1 : 1 ≤ Real.log (g : ℝ) := one_le_log_of_five_le (by exact_mod_cast hg5)
  have hL_pos : 0 < L := by linarith
  have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hE_pos : 0 < E := Real.exp_pos _
  have h1_le_gE : (1 : ℝ) ≤ (g : ℝ) * E := by
    have hsq_le : Real.sqrt (Real.log (g : ℝ)) ≤ Real.log (g : ℝ) := by
      have : Real.sqrt (Real.log (g : ℝ)) ≤ Real.sqrt ((Real.log (g : ℝ)) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_sq (by linarith)] at this
    have hexp_le : Real.exp (κ₂ * Real.sqrt (Real.log (g : ℝ))) ≤ (g : ℝ) :=
      (Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg (Real.log (g : ℝ))])).trans_eq
        (Real.exp_log hg_pos)
    calc
      (1 : ℝ) = Real.exp (κ₂ * Real.sqrt (Real.log (g : ℝ))) * E := by
        dsimp [E]; rw [← Real.exp_add]; simp
      _ ≤ (g : ℝ) * E := mul_le_mul_of_nonneg_right hexp_le hE_pos.le
  have hy1 : 1 ≤ y := by
    by_contra! h0
    have : y = 0 := by omega
    subst this
    rw [Nat.coprime_zero_left] at hy_cop
    omega
  have hy_le_c2 : y ≤ c - 2 := by omega
  have hdy_le_g : d * y ≤ g := by
    have h1 : d * y ≤ d * (c - 2) := Nat.mul_le_mul_left d hy_le_c2
    have hmul : d * (c - 2) + 2 * d = c * d := by
      rw [mul_comm d (c - 2), ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    dsimp [g]
    rw [ellFrobenius_zero_def]
    omega
  have hd_le_dy : d ≤ d * y := by
    simpa only [mul_one] using Nat.mul_le_mul_left d hy1
  have hMdy_ge3 : (3 : ℝ) ≤ ((M + d * y : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ M + d * y)
  have hMg_ge3 : (3 : ℝ) ≤ ((M + g : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ M + g)
  have hMdy_le : ((M + d * y : ℕ) : ℝ) ≤ L * (g : ℝ) :=
    (by exact_mod_cast (by omega : M + d * y ≤ M + g) :
      ((M + d * y : ℕ) : ℝ) ≤ ((M + g : ℕ) : ℝ)).trans hMg_le
  have hc_le_x1 : (c : ℝ) ≤ (Real.log ((M + g : ℕ) : ℝ)) ^ (44 : ℝ) := by
    have hlog_le : Real.log (d : ℝ) ≤ Real.log ((M + g : ℕ) : ℝ) :=
      Real.log_le_log hd_pos (by exact_mod_cast (by omega : d ≤ M + g))
    have hpow := hc_le_logd44.trans (pow_le_pow_left₀ (by linarith) hlog_le 44)
    rwa [← Real.rpow_natCast] at hpow
  have hc_le_x2 : (c : ℝ) ≤ (Real.log ((M + d * y : ℕ) : ℝ)) ^ (44 : ℝ) := by
    have hlog_le : Real.log (d : ℝ) ≤ Real.log ((M + d * y : ℕ) : ℝ) :=
      Real.log_le_log hd_pos (by exact_mod_cast (by omega : d ≤ M + d * y))
    have hpow := hc_le_logd44.trans (pow_le_pow_left₀ (by linarith) hlog_le 44)
    rwa [← Real.rpow_natCast] at hpow
  have : NeZero c := ⟨by omega⟩
  have ha_unit : IsUnit (((d * y : ℕ) : ZMod c)) := by
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.mul_left hcop.symm hy_cop
  have hlog_g_le_2log_d : Real.log (g : ℝ) ≤ 2 * Real.log (d : ℝ) := by
    have hg_le_d2 : (g : ℝ) ≤ (d : ℝ) ^ (2 : ℕ) := by
      have hcd_le : c * d ≤ d * d := Nat.mul_le_mul_right d hcd.le
      have hnat : g ≤ d * d := by dsimp [g]; rw [ellFrobenius_zero_def]; omega
      simpa [sq] using (by exact_mod_cast hnat : (g : ℝ) ≤ ((d * d : ℕ) : ℝ))
    have h1 := Real.log_le_log hg_pos hg_le_d2
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hexp_cmp : ∀ x : ℝ, (d : ℝ) ≤ x → Real.exp (-c_sw * Real.sqrt (Real.log x)) ≤ E := by
    intro x hdx
    have hlog4 : (1 / 4 : ℝ) * Real.log (g : ℝ) ≤ Real.log x := by
      linarith [Real.log_le_log hd_pos hdx]
    have hsqrt_cmp : (1 / 2 : ℝ) * Real.sqrt (Real.log (g : ℝ)) ≤ Real.sqrt (Real.log x) := by
      calc
        (1 / 2 : ℝ) * Real.sqrt (Real.log (g : ℝ))
            = Real.sqrt (1 / 4) * Real.sqrt (Real.log (g : ℝ)) := by
              rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ = Real.sqrt ((1 / 4 : ℝ) * Real.log (g : ℝ)) := (Real.sqrt_mul (by norm_num) _).symm
        _ ≤ Real.sqrt (Real.log x) := Real.sqrt_le_sqrt hlog4
    have hprod : κ₂ * Real.sqrt (Real.log (g : ℝ)) ≤ c_sw * Real.sqrt (Real.log x) := by
      calc
        κ₂ * Real.sqrt (Real.log (g : ℝ))
            ≤ (c_sw / 2) * Real.sqrt (Real.log (g : ℝ)) :=
              mul_le_mul_of_nonneg_right hκ₂_le_csw (Real.sqrt_nonneg _)
        _ = c_sw * ((1 / 2 : ℝ) * Real.sqrt (Real.log (g : ℝ))) := by ring
        _ ≤ c_sw * Real.sqrt (Real.log x) := mul_le_mul_of_nonneg_left hsqrt_cmp hc_sw.le
    dsimp [E]
    exact Real.exp_le_exp.mpr (by linarith)
  have hsw1 := hSW ((M + g : ℕ) : ℝ) hMg_ge3 c hc_le_x1 (((d * y : ℕ) : ZMod c)) ha_unit
  have hsw2 := hSW ((M + d * y : ℕ) : ℝ) hMdy_ge3 c hc_le_x2 (((d * y : ℕ) : ZMod c)) ha_unit
  have hsw1' : |Chebyshev.psiMod c ((d * y : ℕ) : ZMod c) ((M + g : ℕ) : ℝ) -
      ((M + g : ℕ) : ℝ) / c.totient| ≤ C_sw * L * (g : ℝ) * E := by
    have hexp1 := hexp_cmp ((M + g : ℕ) : ℝ) (by exact_mod_cast (by omega : d ≤ M + g))
    calc
      |Chebyshev.psiMod c ((d * y : ℕ) : ZMod c) ((M + g : ℕ) : ℝ) -
          ((M + g : ℕ) : ℝ) / c.totient|
          ≤ C_sw * ((M + g : ℕ) : ℝ) *
              Real.exp (-c_sw * Real.sqrt (Real.log ((M + g : ℕ) : ℝ))) := hsw1
      _ ≤ C_sw * (L * (g : ℝ)) * E :=
          mul_le_mul (mul_le_mul_of_nonneg_left hMg_le hC_sw.le) hexp1
            (Real.exp_pos _).le (by positivity)
      _ = C_sw * L * (g : ℝ) * E := by ring
  have hsw2' : |Chebyshev.psiMod c ((d * y : ℕ) : ZMod c) ((M + d * y : ℕ) : ℝ) -
      ((M + d * y : ℕ) : ℝ) / c.totient| ≤ C_sw * L * (g : ℝ) * E := by
    have hexp2 := hexp_cmp ((M + d * y : ℕ) : ℝ) (by exact_mod_cast (by omega : d ≤ M + d * y))
    calc
      |Chebyshev.psiMod c ((d * y : ℕ) : ZMod c) ((M + d * y : ℕ) : ℝ) -
          ((M + d * y : ℕ) : ℝ) / c.totient|
          ≤ C_sw * ((M + d * y : ℕ) : ℝ) *
              Real.exp (-c_sw * Real.sqrt (Real.log ((M + d * y : ℕ) : ℝ))) := hsw2
      _ ≤ C_sw * (L * (g : ℝ)) * E :=
          mul_le_mul (mul_le_mul_of_nonneg_left hMdy_le hC_sw.le) hexp2
            (Real.exp_pos _).le (by positivity)
      _ = C_sw * L * (g : ℝ) * E := by ring
  have hM_dvd : c ∣ M := ⟨ℓ * d, by dsimp [M]; ring⟩
  have hdisc := sum_Icc_sub_psiMod_le (M := M) hM_dvd (by omega) hdy_le_g
  have hlog_Mg : Real.log ((M + g : ℕ) : ℝ) ≤ (2 + Real.log L) * (g : ℝ) * E := by
    have h1 : Real.log ((M + g : ℕ) : ℝ) ≤ Real.log (L * (g : ℝ)) :=
      Real.log_le_log (by positivity) hMg_le
    rw [Real.log_mul hL_pos.ne' hg_pos.ne'] at h1
    set u : ℝ := Real.log (g : ℝ)
    have hu_half_le_exp : u ≤ 2 * Real.exp (u / 2) := by
      linarith [Real.add_one_le_exp (u / 2)]
    have hsq_le : Real.sqrt u ≤ u := by
      have : Real.sqrt u ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_sq (by linarith)] at this
    have hexp_half_le_E : Real.exp (-(u / 2)) ≤ E := by
      dsimp [E]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg u])
    have hexp_sq : Real.exp (u / 2) * Real.exp (u / 2) = (g : ℝ) := by
      rw [← Real.exp_add, add_halves u]
      exact Real.exp_log hg_pos
    have hlog_g_le_2gE : u ≤ 2 * (g : ℝ) * E := by
      calc
        u ≤ 2 * Real.exp (u / 2) := hu_half_le_exp
        _ = 2 * (Real.exp (u / 2) * Real.exp (u / 2)) * Real.exp (-(u / 2)) := by
            rw [mul_assoc, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ = 2 * (g : ℝ) * Real.exp (-(u / 2)) := by rw [hexp_sq]
        _ ≤ 2 * (g : ℝ) * E := mul_le_mul_of_nonneg_left hexp_half_le_E (by positivity)
    have hlogL_le : Real.log L ≤ Real.log L * (g : ℝ) * E := by
      calc
        Real.log L = Real.log L * 1 := (mul_one _).symm
        _ ≤ Real.log L * ((g : ℝ) * E) := mul_le_mul_of_nonneg_left h1_le_gE hlogL_nn
        _ = Real.log L * (g : ℝ) * E := by ring
    calc
      Real.log ((M + g : ℕ) : ℝ) ≤ Real.log L + u := h1
      _ ≤ Real.log L * (g : ℝ) * E + 2 * (g : ℝ) * E := add_le_add hlogL_le hlog_g_le_2gE
      _ = (2 + Real.log L) * (g : ℝ) * E := by ring
  set S_val : ℝ := ∑ m ∈ (Finset.Icc (d * y) g).filter (fun m ↦ m % c = (d * y) % c),
    ArithmeticFunction.vonMangoldt (M + m)
  set P_g : ℝ := Chebyshev.psiMod c ((d * y : ℕ) : ZMod c) ((M + g : ℕ) : ℝ)
  set P_dy : ℝ := Chebyshev.psiMod c ((d * y : ℕ) : ZMod c) ((M + d * y : ℕ) : ℝ)
  set M_val : ℝ := ((g : ℝ) - ((d * y : ℕ) : ℝ)) / (c.totient : ℝ)
  have hMy_eq :
      ((M + g : ℕ) : ℝ) / (c.totient : ℝ) - ((M + d * y : ℕ) : ℝ) / (c.totient : ℝ) = M_val := by
    dsimp [M_val]
    push_cast
    ring
  have hdiff_split :
      S_val - M_val =
        (S_val - (P_g - P_dy)) +
          ((P_g - ((M + g : ℕ) : ℝ) / (c.totient : ℝ)) +
            -(P_dy - ((M + d * y : ℕ) : ℝ) / (c.totient : ℝ))) := by
    rw [← hMy_eq]
    ring
  have htri :
      |S_val - M_val| ≤
        |S_val - (P_g - P_dy)| +
          |P_g - ((M + g : ℕ) : ℝ) / (c.totient : ℝ)| +
          |P_dy - ((M + d * y : ℕ) : ℝ) / (c.totient : ℝ)| := by
    rw [hdiff_split]
    have ha := abs_add_le (S_val - (P_g - P_dy))
      ((P_g - ((M + g : ℕ) : ℝ) / (c.totient : ℝ)) +
        -(P_dy - ((M + d * y : ℕ) : ℝ) / (c.totient : ℝ)))
    have hb := abs_add_le (P_g - ((M + g : ℕ) : ℝ) / (c.totient : ℝ))
      (-(P_dy - ((M + d * y : ℕ) : ℝ) / (c.totient : ℝ)))
    rw [abs_neg] at hb
    linarith
  calc
    |S_val - M_val|
        ≤ |S_val - (P_g - P_dy)| +
            |P_g - ((M + g : ℕ) : ℝ) / (c.totient : ℝ)| +
            |P_dy - ((M + d * y : ℕ) : ℝ) / (c.totient : ℝ)| := htri
    _ ≤ Real.log ((M + g : ℕ) : ℝ) + C_sw * L * (g : ℝ) * E + C_sw * L * (g : ℝ) * E := by
        linarith
    _ ≤ (2 + Real.log L) * (g : ℝ) * E + C_sw * L * (g : ℝ) * E + C_sw * L * (g : ℝ) * E := by
        linarith
    _ = (2 * C_sw * L + 2 + Real.log L) * (g : ℝ) * E := by ring

/-- Siegel--Walfisz arithmetic-progression regime for $c \le (\log g_0(c, d))^{43}$:
$|\psi_{\ell,c,d} - g_0(c, d)/2| \le C_\ell \bigl(g_0(c, d)/c + g_0(c, d) (\log g_0(c, d))^{43}
e^{-\kappa_2 \sqrt{\log g_0(c, d)}}\bigr)$. -/
theorem ellPsi_sub_half_ellFrobenius_small_c (ℓ : ℕ) :
    ∃ (κ₂ C : ℝ), 0 < κ₂ ∧ 0 < C ∧ ∀ {c d : ℕ}, 3 ≤ c → c < d → Nat.Coprime c d →
      (c : ℝ) ≤ (Real.log (ellFrobenius 0 c d : ℝ)) ^ 43 →
        |ellPsi ℓ c d - (ellFrobenius 0 c d : ℝ) / 2| ≤
          C * ((ellFrobenius 0 c d : ℝ) / (c : ℝ) +
            (ellFrobenius 0 c d : ℝ) * (Real.log (ellFrobenius 0 c d : ℝ)) ^ 43 *
              Real.exp (-κ₂ * Real.sqrt (Real.log (ellFrobenius 0 c d : ℝ)))) := by
  obtain ⟨C_sw, c_sw, hC_sw, hc_sw, hSW⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_siegel_walfisz_exp_error 44 (by norm_num)
  let κ₂ : ℝ := min (c_sw / 2) (1 / 2)
  have hκ₂_pos : 0 < κ₂ := lt_min (half_pos hc_sw) (by norm_num)
  have hκ₂_le_csw : κ₂ ≤ c_sw / 2 := min_le_left _ _
  have hκ₂_le_half : κ₂ ≤ 1 / 2 := min_le_right _ _
  let L : ℝ := 3 * ((ℓ : ℝ) + 1)
  have hL3 : 3 ≤ L := by dsimp [L]; nlinarith
  have hL_pos : 0 < L := by linarith
  have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  let C_triv : ℝ := (Real.log 4 + 4) * L + 1 / 2
  have hC_triv_pos : 0 < C_triv := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    dsimp [C_triv]
    positivity
  let C_small_d : ℝ := C_triv * Real.exp (κ₂ * (2 : ℝ) ^ (22 : ℕ))
  let C_large_d : ℝ := (2 * C_sw * L + 2 + Real.log L) + 1 + 2 * (1 + Real.log L) + 3
  refine ⟨κ₂, max C_small_d C_large_d, hκ₂_pos, by positivity,
    fun {c d} hc hcd hcop hc_ub ↦ ?_⟩
  set M : ℕ := ℓ * c * d
  set g : ℕ := ellFrobenius 0 c d
  have hg5 : 5 ≤ g := five_le_ellFrobenius_zero hc hcd
  have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr (by omega)
  have hlog_g_ge1 : 1 ≤ Real.log (g : ℝ) := one_le_log_of_five_le (by exact_mod_cast hg5)
  have hlog_g_pos : 0 < Real.log (g : ℝ) := by linarith
  have hcd_le_3g : c * d ≤ 3 * g := mul_le_three_mul_ellFrobenius_zero hc hcd
  have hMg_le : ((M + g : ℕ) : ℝ) ≤ L * (g : ℝ) := by
    have hnat : M + g ≤ 3 * (ℓ + 1) * g := by
      calc
        M + g = ℓ * (c * d) + g := by dsimp [M]; ring
        _ ≤ ℓ * (3 * g) + g := by gcongr
        _ ≤ 3 * (ℓ + 1) * g := by nlinarith
    dsimp [L]
    exact_mod_cast hnat
  have hg_le_d2 : (g : ℝ) ≤ (d : ℝ) ^ 2 := by
    have hnat : g ≤ d * d := by
      have hcd_le : c * d ≤ d * d := Nat.mul_le_mul_right d hcd.le
      dsimp [g]
      rw [ellFrobenius_zero_def]
      omega
    have hcast : (g : ℝ) ≤ ((d * d : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [sq] using hcast
  have hlog_g_le_2log_d : Real.log (g : ℝ) ≤ 2 * Real.log (d : ℝ) := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have h1 := Real.log_le_log hg_pos hg_le_d2
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  set E : ℝ := Real.exp (-κ₂ * Real.sqrt (Real.log (g : ℝ)))
  have hE_pos : 0 < E := Real.exp_pos _
  rcases lt_or_ge (Real.log (d : ℝ)) ((2 : ℝ) ^ (43 : ℕ)) with hlog_d_small | hlog_d_big
  · have hlog_g_le : Real.log (g : ℝ) ≤ (2 : ℝ) ^ (44 : ℕ) := by
      have : (2 : ℝ) * (2 : ℝ) ^ (43 : ℕ) = (2 : ℝ) ^ (44 : ℕ) := by norm_num
      linarith
    have hsqrt_le : Real.sqrt (Real.log (g : ℝ)) ≤ (2 : ℝ) ^ (22 : ℕ) := by
      have hsq22 : ((2 : ℝ) ^ (22 : ℕ)) ^ 2 = (2 : ℝ) ^ (44 : ℕ) := by norm_num
      rw [show (2 : ℝ) ^ (22 : ℕ) = Real.sqrt (((2 : ℝ) ^ (22 : ℕ)) ^ 2) by
        rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp (κ₂ * (2 : ℝ) ^ (22 : ℕ)) * E := by
      dsimp [E]
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    have hpsi_le : ellPsi ℓ c d ≤ (Real.log 4 + 4) * L * (g : ℝ) := by
      rw [ellPsi_def]
      have hsub : (Finset.Ioc (ℓ * c * d) (ellFrobenius ℓ c d)).filter
          (fun n ↦ ∃ x₀ ≤ d, ∃ y₀ ≤ c, n = ℓ * c * d + c * x₀ + d * y₀) ⊆
          Finset.Ioc 0 (M + g) := by
        intro n hn
        have hn_ioc := (Finset.mem_filter.mp hn).1
        rw [Finset.mem_Ioc] at hn_ioc ⊢
        have hg_add := ellFrobenius_eq_add (ℓ := ℓ) (c := c) (d := d) (by omega) (by omega)
        exact ⟨by omega, by dsimp [M, g]; omega⟩
      calc
        ∑ n ∈ (Finset.Ioc (ℓ * c * d) (ellFrobenius ℓ c d)).filter
            (fun n ↦ ∃ x₀ ≤ d, ∃ y₀ ≤ c, n = ℓ * c * d + c * x₀ + d * y₀),
            ArithmeticFunction.vonMangoldt n
            ≤ ∑ n ∈ Finset.Ioc 0 (M + g), ArithmeticFunction.vonMangoldt n :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub
                fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
        _ = Chebyshev.psi ((M + g : ℕ) : ℝ) := by rw [Chebyshev.psi, Nat.floor_natCast]
        _ ≤ (Real.log 4 + 4) * ((M + g : ℕ) : ℝ) :=
              Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)
        _ ≤ (Real.log 4 + 4) * (L * (g : ℝ)) :=
              mul_le_mul_of_nonneg_left hMg_le
                (by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4); linarith)
        _ = (Real.log 4 + 4) * L * (g : ℝ) := by ring
    have habs_le : |ellPsi ℓ c d - (g : ℝ) / 2| ≤ C_triv * (g : ℝ) := by
      have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · dsimp [C_triv]
        nlinarith [ellPsi_nonneg ℓ c d]
      · dsimp [C_triv]
        linarith
    have hlog_pow_ge1 : (1 : ℝ) ≤ (Real.log (g : ℝ)) ^ 43 := one_le_pow₀ hlog_g_ge1
    have h1_le_term : (g : ℝ) ≤ (g : ℝ) * (Real.log (g : ℝ)) ^ 43 *
        (Real.exp (κ₂ * (2 : ℝ) ^ (22 : ℕ)) * E) := by
      calc
        (g : ℝ) = (g : ℝ) * 1 * 1 := by ring
        _ ≤ (g : ℝ) * (Real.log (g : ℝ)) ^ 43 *
              (Real.exp (κ₂ * (2 : ℝ) ^ (22 : ℕ)) * E) := by
            gcongr
    have hdiv_nn : 0 ≤ (g : ℝ) / (c : ℝ) := by positivity
    have hC_small_pos : 0 < C_small_d := by dsimp [C_small_d]; positivity
    calc
      |ellPsi ℓ c d - (g : ℝ) / 2| ≤ C_triv * (g : ℝ) := habs_le
      _ ≤ C_triv * ((g : ℝ) * (Real.log (g : ℝ)) ^ 43 *
            (Real.exp (κ₂ * (2 : ℝ) ^ (22 : ℕ)) * E)) :=
          mul_le_mul_of_nonneg_left h1_le_term hC_triv_pos.le
      _ = C_small_d * ((g : ℝ) * (Real.log (g : ℝ)) ^ 43 * E) := by
          dsimp [C_small_d]
          ring
      _ ≤ C_small_d * ((g : ℝ) / (c : ℝ) + (g : ℝ) * (Real.log (g : ℝ)) ^ 43 * E) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hdiv_nn) hC_small_pos.le
      _ ≤ max C_small_d C_large_d *
            ((g : ℝ) / (c : ℝ) + (g : ℝ) * (Real.log (g : ℝ)) ^ 43 * E) := by
          gcongr
          exact le_max_left _ _
  · obtain ⟨defect, hdef_nn, hdef_ub, hpsi_eq⟩ := ellPsi_eq_sum_coprime_add_defect ℓ hc hcd hcop
    let Y_cop := (Finset.range c).filter (fun y ↦ Nat.Coprime y c)
    have h1_le_gE : (1 : ℝ) ≤ (g : ℝ) * E := by
      have hsq_le : Real.sqrt (Real.log (g : ℝ)) ≤ Real.log (g : ℝ) := by
        have : Real.sqrt (Real.log (g : ℝ)) ≤ Real.sqrt ((Real.log (g : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
        rwa [Real.sqrt_sq (by linarith)] at this
      have hexp_le : Real.exp (κ₂ * Real.sqrt (Real.log (g : ℝ))) ≤ (g : ℝ) :=
        (Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg (Real.log (g : ℝ))])).trans_eq
          (Real.exp_log hg_pos)
      calc
        (1 : ℝ) = Real.exp (κ₂ * Real.sqrt (Real.log (g : ℝ))) * E := by
          dsimp [E]; rw [← Real.exp_add]; simp
        _ ≤ (g : ℝ) * E := mul_le_mul_of_nonneg_right hexp_le hE_pos.le
    have hlog_d_ge1 : 1 ≤ Real.log (d : ℝ) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (43 : ℕ) := by norm_num
      linarith
    have hc_le_logd44 : (c : ℝ) ≤ (Real.log (d : ℝ)) ^ 44 := by
      have hpow43_nn : 0 ≤ (Real.log (d : ℝ)) ^ 43 := by positivity
      calc
        (c : ℝ) ≤ (Real.log (g : ℝ)) ^ 43 := hc_ub
        _ ≤ (2 * Real.log (d : ℝ)) ^ 43 :=
            pow_le_pow_left₀ hlog_g_pos.le hlog_g_le_2log_d 43
        _ = (2 : ℝ) ^ (43 : ℕ) * (Real.log (d : ℝ)) ^ 43 := by ring
        _ ≤ Real.log (d : ℝ) * (Real.log (d : ℝ)) ^ 43 :=
            mul_le_mul_of_nonneg_right hlog_d_big hpow43_nn
        _ = (Real.log (d : ℝ)) ^ 44 := by ring
    have htot_pos : (0 : ℝ) < c.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    have htot1 : (1 : ℝ) ≤ c.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    let S_y : ℕ → ℝ := fun y ↦
      ∑ m ∈ (Finset.Icc (d * y) g).filter (fun m ↦ m % c = (d * y) % c),
        ArithmeticFunction.vonMangoldt (M + m)
    let M_y : ℕ → ℝ := fun y ↦ ((g : ℝ) - ((d * y : ℕ) : ℝ)) / (c.totient : ℝ)
    have hsw_regular : ∀ y ∈ Y_cop, y ≠ c - 1 →
        |S_y y - M_y y| ≤ (2 * C_sw * L + 2 + Real.log L) * (g : ℝ) * E := by
      intro y hy hy_ne
      have hy_lt : y < c := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
      have hy_cop : Nat.Coprime y c := (Finset.mem_filter.mp hy).2
      exact sw_regular_term_bound hC_sw hc_sw hκ₂_le_csw hκ₂_le_half hL3 hSW hc hcd hcop
        hy_lt hy_cop hy_ne hMg_le hc_le_logd44 hlog_d_ge1
    have hc1_mem : c - 1 ∈ Y_cop := by
      simp only [Y_cop, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, (Nat.coprime_self_sub_left (by omega : 1 ≤ c)).mpr (Nat.coprime_one_left c)⟩
    let Y_reg : Finset ℕ := Y_cop.erase (c - 1)
    have hmul_c1 : d * (c - 1) + d = c * d := by
      calc
        d * (c - 1) + d = d * (c - 1 + 1) := by ring
        _ = d * c := by rw [Nat.sub_add_cancel (by omega)]
        _ = c * d := mul_comm _ _
    have hdc1_ge : d ≤ d * (c - 1) := Nat.le_mul_of_pos_right d (by omega)
    have hSy_c1 : S_y (c - 1) = 0 := by
      have hgt : g < d * (c - 1) := by
        dsimp [g]
        rw [ellFrobenius_zero_def]
        omega
      dsimp [S_y]
      rw [Finset.Icc_eq_empty_of_lt hgt]
      simp
    have hMy_c1 : |S_y (c - 1) - M_y (c - 1)| ≤ (g : ℝ) * (Real.log (g : ℝ)) ^ 43 * E := by
      rw [hSy_c1, zero_sub, abs_neg]
      have hnat_eq : d * (c - 1) = g + c := by
        dsimp [g]
        rw [ellFrobenius_zero_def]
        omega
      have habs_My : |M_y (c - 1)| = (c : ℝ) / (c.totient : ℝ) := by
        dsimp [M_y]
        rw [hnat_eq]
        push_cast
        have hrew : ((g : ℝ) - ((g : ℝ) + (c : ℝ))) / (c.totient : ℝ) =
            -((c : ℝ) / (c.totient : ℝ)) := by ring
        rw [hrew, abs_neg, abs_of_nonneg (by positivity)]
      rw [habs_My]
      calc
        (c : ℝ) / (c.totient : ℝ) ≤ (c : ℝ) := div_le_self (by positivity) htot1
        _ ≤ (Real.log (g : ℝ)) ^ 43 := hc_ub
        _ = (Real.log (g : ℝ)) ^ 43 * 1 := (mul_one _).symm
        _ ≤ (Real.log (g : ℝ)) ^ 43 * ((g : ℝ) * E) :=
            mul_le_mul_of_nonneg_left h1_le_gE (by positivity)
        _ = (g : ℝ) * (Real.log (g : ℝ)) ^ 43 * E := by ring
    have hreg_sum :
        |∑ y ∈ Y_reg, S_y y - ∑ y ∈ Y_reg, M_y y| ≤
          (2 * C_sw * L + 2 + Real.log L) * ((g : ℝ) * (Real.log (g : ℝ)) ^ 43 * E) := by
      rw [← Finset.sum_sub_distrib]
      have hcard_le : (Y_reg.card : ℝ) ≤ (Real.log (g : ℝ)) ^ 43 := by
        have h1 : Y_reg.card ≤ c := by
          calc
            Y_reg.card ≤ Y_cop.card := Finset.card_erase_le
            _ ≤ (Finset.range c).card := Finset.card_filter_le _ _
            _ = c := Finset.card_range c
        exact (Nat.cast_le.mpr h1).trans hc_ub
      calc
        |∑ y ∈ Y_reg, (S_y y - M_y y)|
            ≤ ∑ y ∈ Y_reg, |S_y y - M_y y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _y ∈ Y_reg, (2 * C_sw * L + 2 + Real.log L) * (g : ℝ) * E := by
            refine Finset.sum_le_sum fun y hy ↦ ?_
            exact hsw_regular y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy)
        _ = (Y_reg.card : ℝ) * ((2 * C_sw * L + 2 + Real.log L) * (g : ℝ) * E) := by simp
        _ ≤ (Real.log (g : ℝ)) ^ 43 * ((2 * C_sw * L + 2 + Real.log L) * (g : ℝ) * E) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = (2 * C_sw * L + 2 + Real.log L) * ((g : ℝ) * (Real.log (g : ℝ)) ^ 43 * E) := by ring
    have hcop_diff :
        |∑ y ∈ Y_cop, S_y y - ∑ y ∈ Y_cop, M_y y| ≤
          ((2 * C_sw * L + 2 + Real.log L) + 1) * ((g : ℝ) * (Real.log (g : ℝ)) ^ 43 * E) := by
      have hs1 := Finset.add_sum_erase Y_cop S_y hc1_mem
      have hs2 := Finset.add_sum_erase Y_cop M_y hc1_mem
      change S_y (c - 1) + ∑ y ∈ Y_reg, S_y y = ∑ y ∈ Y_cop, S_y y at hs1
      change M_y (c - 1) + ∑ y ∈ Y_reg, M_y y = ∑ y ∈ Y_cop, M_y y at hs2
      rw [← hs1, ← hs2]
      have hrew :
          (S_y (c - 1) + ∑ y ∈ Y_reg, S_y y) - (M_y (c - 1) + ∑ y ∈ Y_reg, M_y y) =
            (S_y (c - 1) - M_y (c - 1)) + (∑ y ∈ Y_reg, S_y y - ∑ y ∈ Y_reg, M_y y) := by ring
      rw [hrew]
      have htri := abs_add_le (S_y (c - 1) - M_y (c - 1))
        (∑ y ∈ Y_reg, S_y y - ∑ y ∈ Y_reg, M_y y)
      linarith
    have hMy_main : |∑ y ∈ Y_cop, M_y y - (g : ℝ) / 2| ≤ 3 * ((g : ℝ) / (c : ℝ)) := by
      have hcard_tot : (Y_cop.card : ℝ) = (c.totient : ℝ) := by
        have hnat : Y_cop.card = c.totient := by
          rw [Nat.totient]
          dsimp [Y_cop]
          congr 1
          ext y
          simp only [Finset.mem_filter, Finset.mem_range]
          exact and_congr_right fun _ ↦ Nat.coprime_comm
        exact_mod_cast hnat
      have hsum_y : ∑ y ∈ Y_cop, (y : ℝ) = (c.totient : ℝ) * (c : ℝ) / 2 := by
        have h := sum_coprime_totient_eq hc
        change 2 * ∑ y ∈ Y_cop, (y : ℝ) = (c.totient : ℝ) * (c : ℝ) at h
        linarith
      have hsum_My : ∑ y ∈ Y_cop, M_y y = (g : ℝ) - (d : ℝ) * (c : ℝ) / 2 := by
        have hexp :
            ∑ y ∈ Y_cop, M_y y =
              ((Y_cop.card : ℝ) * (g : ℝ) - (d : ℝ) * ∑ y ∈ Y_cop, (y : ℝ)) / (c.totient : ℝ) := by
          dsimp [M_y]
          simp_rw [Nat.cast_mul, sub_div, Finset.sum_sub_distrib, div_eq_mul_inv,
            ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        rw [hexp, hcard_tot, hsum_y]
        field_simp [htot_pos.ne']
      have hg_cast : (g : ℝ) = (c : ℝ) * (d : ℝ) - (c : ℝ) - (d : ℝ) := by
        have hz := ellFrobenius_cast_int (ℓ := 0) (c := c) (d := d) (by omega) (by omega)
        have hcast : ((g : ℤ) : ℝ) = (((0 + 1 : ℤ) * c * d - c - d : ℤ) : ℝ) := by
          dsimp [g]
          exact_mod_cast hz
        push_cast at hcast
        linarith
      have hdiff_eq : ∑ y ∈ Y_cop, M_y y - (g : ℝ) / 2 = -(((c : ℝ) + (d : ℝ)) / 2) := by
        rw [hsum_My]
        linarith
      rw [hdiff_eq, abs_neg, abs_of_nonneg (by positivity)]
      have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr (by omega)
      have hcdR : (c : ℝ) * (d : ℝ) ≤ 3 * (g : ℝ) := by exact_mod_cast hcd_le_3g
      have hd_le : (d : ℝ) ≤ 3 * ((g : ℝ) / (c : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hc_pos]
        linarith
      have hc_lt_d : (c : ℝ) < (d : ℝ) := by exact_mod_cast hcd
      linarith
    have hdef_bound : defect ≤ 2 * (1 + Real.log L) * ((g : ℝ) * (Real.log (g : ℝ)) ^ 43 * E) := by
      have hc_lt_g : c < g := (by omega : c < d).trans (ellFrobenius_zero_ge_d hc hcd)
      have hlog_c_le : Real.log (c : ℝ) ≤ Real.log (g : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hc_lt_g.le)
      have hlog_Mg_le : Real.log ((M + g : ℕ) : ℝ) ≤ (1 + Real.log L) * Real.log (g : ℝ) := by
        have h1 : Real.log ((M + g : ℕ) : ℝ) ≤ Real.log L + Real.log (g : ℝ) := by
          have := Real.log_le_log (by positivity) hMg_le
          rwa [Real.log_mul hL_pos.ne' hg_pos.ne'] at this
        have h2 : Real.log L ≤ Real.log L * Real.log (g : ℝ) := by
          calc
            Real.log L = Real.log L * 1 := (mul_one _).symm
            _ ≤ Real.log L * Real.log (g : ℝ) := mul_le_mul_of_nonneg_left hlog_g_ge1 hlogL_nn
        linarith
      have hlog2_le43 : (Real.log (g : ℝ)) ^ (2 : ℕ) ≤ (Real.log (g : ℝ)) ^ (43 : ℕ) :=
        pow_le_pow_right₀ hlog_g_ge1 (by norm_num)
      calc
        defect ≤ 2 * Real.log (c : ℝ) * Real.log ((M + g : ℕ) : ℝ) := hdef_ub
        _ ≤ 2 * Real.log (g : ℝ) * ((1 + Real.log L) * Real.log (g : ℝ)) := by
            have hc_nn : 0 ≤ Real.log (c : ℝ) :=
              Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ c))
            have hMg_nn : 0 ≤ Real.log ((M + g : ℕ) : ℝ) :=
              Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M + g))
            nlinarith
        _ = 2 * (1 + Real.log L) * (Real.log (g : ℝ)) ^ (2 : ℕ) := by ring
        _ ≤ 2 * (1 + Real.log L) * (Real.log (g : ℝ)) ^ (43 : ℕ) :=
            mul_le_mul_of_nonneg_left hlog2_le43 (by positivity)
        _ = 2 * (1 + Real.log L) * ((Real.log (g : ℝ)) ^ (43 : ℕ) * 1) := by ring
        _ ≤ 2 * (1 + Real.log L) * ((Real.log (g : ℝ)) ^ (43 : ℕ) * ((g : ℝ) * E)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h1_le_gE (by positivity)) (by positivity)
        _ = 2 * (1 + Real.log L) * ((g : ℝ) * (Real.log (g : ℝ)) ^ 43 * E) := by ring
    have hpsi_split :
        ellPsi ℓ c d - (g : ℝ) / 2 =
          (∑ y ∈ Y_cop, S_y y - ∑ y ∈ Y_cop, M_y y) +
            (∑ y ∈ Y_cop, M_y y - (g : ℝ) / 2) + defect := by
      have heq : ellPsi ℓ c d = (∑ y ∈ Y_cop, S_y y) + defect := hpsi_eq
      linarith
    have htri_all :
        |ellPsi ℓ c d - (g : ℝ) / 2| ≤
          |∑ y ∈ Y_cop, S_y y - ∑ y ∈ Y_cop, M_y y| +
            |∑ y ∈ Y_cop, M_y y - (g : ℝ) / 2| + defect := by
      rw [hpsi_split]
      have ha := abs_add_le
        ((∑ y ∈ Y_cop, S_y y - ∑ y ∈ Y_cop, M_y y) + (∑ y ∈ Y_cop, M_y y - (g : ℝ) / 2)) defect
      have hb := abs_add_le
        (∑ y ∈ Y_cop, S_y y - ∑ y ∈ Y_cop, M_y y) (∑ y ∈ Y_cop, M_y y - (g : ℝ) / 2)
      rw [abs_of_nonneg hdef_nn] at ha
      linarith
    have hterm_nn : 0 ≤ (g : ℝ) * (Real.log (g : ℝ)) ^ 43 * E := by positivity
    have hdiv_nn : 0 ≤ (g : ℝ) / (c : ℝ) := by positivity
    calc
      |ellPsi ℓ c d - (g : ℝ) / 2|
          ≤ |∑ y ∈ Y_cop, S_y y - ∑ y ∈ Y_cop, M_y y| +
              |∑ y ∈ Y_cop, M_y y - (g : ℝ) / 2| + defect := htri_all
      _ ≤ ((2 * C_sw * L + 2 + Real.log L) + 1) * ((g : ℝ) * (Real.log (g : ℝ)) ^ 43 * E) +
            3 * ((g : ℝ) / (c : ℝ)) +
            2 * (1 + Real.log L) * ((g : ℝ) * (Real.log (g : ℝ)) ^ 43 * E) := by
          linarith
      _ ≤ C_large_d * ((g : ℝ) / (c : ℝ) + (g : ℝ) * (Real.log (g : ℝ)) ^ 43 * E) := by
          set X : ℝ := (g : ℝ) * (Real.log (g : ℝ)) ^ 43 * E
          set Y : ℝ := (g : ℝ) / (c : ℝ)
          have hA : (2 * C_sw * L + 2 + Real.log L) + 1 + 2 * (1 + Real.log L) ≤ C_large_d := by
            dsimp [C_large_d]; linarith
          have hB : (3 : ℝ) ≤ C_large_d := by
            dsimp [C_large_d]
            have : 0 ≤ C_sw * L := by positivity
            linarith
          calc
            ((2 * C_sw * L + 2 + Real.log L) + 1) * X + 3 * Y + 2 * (1 + Real.log L) * X
                = ((2 * C_sw * L + 2 + Real.log L) + 1 + 2 * (1 + Real.log L)) * X + 3 * Y := by
                  ring
            _ ≤ C_large_d * X + C_large_d * Y :=
                  add_le_add (mul_le_mul_of_nonneg_right hA hterm_nn)
                    (mul_le_mul_of_nonneg_right hB hdiv_nn)
            _ = C_large_d * (Y + X) := by ring
      _ ≤ max C_small_d C_large_d *
            ((g : ℝ) / (c : ℝ) + (g : ℝ) * (Real.log (g : ℝ)) ^ 43 * E) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ### Proposition 2.1: Asymptotic formula for $\psi_{\ell,c,d}$ -/

/-- Unified $\varepsilon$-threshold asymptotic bound for the weighted Chebyshev sum
$\psi_{\ell,c,d}$: for every `ℓ : ℕ` and `ε > 0`, there exists `N ≥ 3` such that for all coprime
`N ≤ c < d`, `|\psi_{\ell,c,d} - g_0(c, d) / 2| \le \varepsilon (g_0(c, d) / 2)`. -/
theorem ellPsi_sub_half_ellFrobenius_eventually (ℓ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ {c d : ℕ}, N ≤ c → c < d → Nat.Coprime c d →
      |ellPsi ℓ c d - (ellFrobenius 0 c d : ℝ) / 2| ≤ ε * ((ellFrobenius 0 c d : ℝ) / 2) := by
  obtain ⟨C₁, hC₁, hlarge⟩ := ellPsi_sub_half_ellFrobenius_large_c ℓ
  obtain ⟨κ₂, C₂, hκ₂, hC₂, hsmall⟩ := ellPsi_sub_half_ellFrobenius_small_c ℓ
  obtain ⟨K, hK, hlogK⟩ := pow_log_mul_exp_neg_sqrt_le (half_pos hκ₂) 43
  let B₁ : ℝ := Real.exp (2 * C₁ / ε)
  let B₂ : ℝ := 4 * C₂ / ε
  let A : ℝ := (4 * C₂ * K) / (ε * (κ₂ / 2))
  let B₃ : ℝ := Real.exp (A ^ 2)
  let N : ℕ := max 27 (Nat.ceil (max B₁ (max B₂ B₃)))
  refine ⟨N, by omega, fun {c d} hcN hcd hcop ↦ ?_⟩
  set g : ℕ := ellFrobenius 0 c d
  have hc27 : 27 ≤ c := (le_max_left _ _).trans hcN
  have hc3 : 3 ≤ c := by omega
  have hg_ge_c : c ≤ g := (hcd.trans (ellFrobenius_zero_ge_d hc3 hcd)).le
  have hg27 : 27 ≤ g := hc27.trans hg_ge_c
  have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr (by omega)
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast (by omega : 1 ≤ g)
  have hlog_g_ge1 : 1 ≤ Real.log (g : ℝ) :=
    one_le_log_of_five_le (by exact_mod_cast (by omega : 5 ≤ g))
  have hlog_g_pos : 0 < Real.log (g : ℝ) := by linarith
  have hceil_le : max B₁ (max B₂ B₃) ≤ (c : ℝ) := by
    have h1 : Nat.ceil (max B₁ (max B₂ B₃)) ≤ c := (le_max_right _ _).trans hcN
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hB₁_le : B₁ ≤ (g : ℝ) :=
    ((le_max_left _ _).trans hceil_le).trans (by exact_mod_cast hg_ge_c)
  have hB₂_le : B₂ ≤ (c : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hceil_le
  have hB₃_le : B₃ ≤ (g : ℝ) :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans hceil_le).trans
      (by exact_mod_cast hg_ge_c)
  rcases le_or_gt ((Real.log (g : ℝ)) ^ 43) (c : ℝ) with hc_lb | hc_ub
  · have h1 := hlarge hc27 hcd hcop hc_lb
    have hlog_ge : 2 * C₁ / ε ≤ Real.log (g : ℝ) := by
      simpa [B₁, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hB₁_le
    have hC₁_le : C₁ ≤ (ε / 2) * Real.log (g : ℝ) := by
      have := (div_le_iff₀ hε).mp hlog_ge
      linarith
    calc
      |ellPsi ℓ c d - (g : ℝ) / 2|
          ≤ C₁ * (g : ℝ) / Real.log (g : ℝ) := h1
      _ ≤ ((ε / 2) * Real.log (g : ℝ)) * (g : ℝ) / Real.log (g : ℝ) := by
          gcongr
      _ = ε * ((g : ℝ) / 2) := by
          field_simp [hlog_g_pos.ne']
  · have h1 := hsmall hc3 hcd hcop hc_ub.le
    have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr (by omega)
    have hC₂_div : C₂ * ((g : ℝ) / (c : ℝ)) ≤ (ε / 4) * (g : ℝ) := by
      have h4C₂ : 4 * C₂ ≤ (c : ℝ) * ε := (div_le_iff₀ hε).mp hB₂_le
      have hdiv_le : C₂ / (c : ℝ) ≤ ε / 4 := by
        rw [div_le_div_iff₀ hc_pos (by norm_num)]
        linarith
      calc
        C₂ * ((g : ℝ) / (c : ℝ)) = (C₂ / (c : ℝ)) * (g : ℝ) := by ring
        _ ≤ (ε / 4) * (g : ℝ) := mul_le_mul_of_nonneg_right hdiv_le hg_pos.le
    have hA_nn : 0 ≤ A := by dsimp [A]; positivity
    have hA2_le : A ^ 2 ≤ Real.log (g : ℝ) := by
      simpa [B₃, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hB₃_le
    have hA_le_sqrt : A ≤ Real.sqrt (Real.log (g : ℝ)) := by
      rw [← Real.sqrt_sq hA_nn]
      exact Real.sqrt_le_sqrt hA2_le
    have hexp_ge : 4 * C₂ * K / ε ≤ Real.exp ((κ₂ / 2) * Real.sqrt (Real.log (g : ℝ))) := by
      have hmul : 4 * C₂ * K / ε ≤ (κ₂ / 2) * Real.sqrt (Real.log (g : ℝ)) := by
        have hκ_half_pos : 0 < κ₂ / 2 := half_pos hκ₂
        have h2 := (div_le_iff₀ (mul_pos hε hκ_half_pos)).mp hA_le_sqrt
        rw [div_le_iff₀ hε]
        linarith
      linarith [Real.add_one_le_exp ((κ₂ / 2) * Real.sqrt (Real.log (g : ℝ)))]
    have hexp_inv :
        Real.exp (-(κ₂ / 2) * Real.sqrt (Real.log (g : ℝ))) ≤ ε / (4 * C₂ * K) := by
      have hrew : -(κ₂ / 2) * Real.sqrt (Real.log (g : ℝ)) =
          -((κ₂ / 2) * Real.sqrt (Real.log (g : ℝ))) := by ring
      rw [hrew, Real.exp_neg]
      have hpos : 0 < 4 * C₂ * K / ε := by positivity
      simpa [inv_div] using inv_anti₀ hpos hexp_ge
    have hpow_exp :
        (Real.log (g : ℝ)) ^ 43 * Real.exp (-κ₂ * Real.sqrt (Real.log (g : ℝ))) ≤
          K * Real.exp (-(κ₂ / 2) * Real.sqrt (Real.log (g : ℝ))) := by
      have hexp_split :
          Real.exp (-κ₂ * Real.sqrt (Real.log (g : ℝ))) =
            Real.exp (-(κ₂ / 2) * Real.sqrt (Real.log (g : ℝ))) *
              Real.exp (-(κ₂ / 2) * Real.sqrt (Real.log (g : ℝ))) := by
        rw [← Real.exp_add]
        ring_nf
      calc
        (Real.log (g : ℝ)) ^ 43 * Real.exp (-κ₂ * Real.sqrt (Real.log (g : ℝ)))
            = ((Real.log (g : ℝ)) ^ 43 * Real.exp (-(κ₂ / 2) * Real.sqrt (Real.log (g : ℝ)))) *
                Real.exp (-(κ₂ / 2) * Real.sqrt (Real.log (g : ℝ))) := by
              rw [hexp_split]
              ring
        _ ≤ K * Real.exp (-(κ₂ / 2) * Real.sqrt (Real.log (g : ℝ))) :=
            mul_le_mul_of_nonneg_right (hlogK (g : ℝ) hg1) (Real.exp_pos _).le
    have hC₂_exp :
        C₂ * ((g : ℝ) * (Real.log (g : ℝ)) ^ 43 *
          Real.exp (-κ₂ * Real.sqrt (Real.log (g : ℝ)))) ≤ (ε / 4) * (g : ℝ) := by
      calc
        C₂ * ((g : ℝ) * (Real.log (g : ℝ)) ^ 43 *
            Real.exp (-κ₂ * Real.sqrt (Real.log (g : ℝ))))
            = C₂ * (g : ℝ) * ((Real.log (g : ℝ)) ^ 43 *
                Real.exp (-κ₂ * Real.sqrt (Real.log (g : ℝ)))) := by ring
        _ ≤ C₂ * (g : ℝ) * (K * Real.exp (-(κ₂ / 2) * Real.sqrt (Real.log (g : ℝ)))) :=
            mul_le_mul_of_nonneg_left hpow_exp (by positivity)
        _ ≤ C₂ * (g : ℝ) * (K * (ε / (4 * C₂ * K))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_inv hK.le) (by positivity)
        _ = (ε / 4) * (g : ℝ) := by
            field_simp [hC₂.ne', hK.ne']
    calc
      |ellPsi ℓ c d - (g : ℝ) / 2|
          ≤ C₂ * ((g : ℝ) / (c : ℝ) +
              (g : ℝ) * (Real.log (g : ℝ)) ^ 43 *
                Real.exp (-κ₂ * Real.sqrt (Real.log (g : ℝ)))) := h1
      _ = C₂ * ((g : ℝ) / (c : ℝ)) +
            C₂ * ((g : ℝ) * (Real.log (g : ℝ)) ^ 43 *
              Real.exp (-κ₂ * Real.sqrt (Real.log (g : ℝ)))) := by ring
      _ ≤ (ε / 4) * (g : ℝ) + (ε / 4) * (g : ℝ) := add_le_add hC₂_div hC₂_exp
      _ = ε * ((g : ℝ) / 2) := by ring

/-- Filter on coprime pairs `(c, d) ∈ ℕ × ℕ` with `1 < c < d` as `c → ∞`. -/
def coprimePairFilter : Filter (ℕ × ℕ) :=
  Filter.atTop.comap Prod.fst ⊓
    Filter.principal {p : ℕ × ℕ | 1 < p.1 ∧ p.1 < p.2 ∧ Nat.Coprime p.1 p.2}

/-- Unfolding identity for `coprimePairFilter`. -/
theorem coprimePairFilter_def :
    coprimePairFilter =
      Filter.atTop.comap Prod.fst ⊓
        Filter.principal {p : ℕ × ℕ | 1 < p.1 ∧ p.1 < p.2 ∧ Nat.Coprime p.1 p.2} :=
  rfl

/-- Characterization of eventually-true predicates along `coprimePairFilter`:
`P (c, d)` holds eventually as `c → ∞` over coprime `1 < c < d` iff there exists `N` such that
`P (c, d)` holds for all coprime `c < d` with `max N 2 ≤ c`. -/
theorem eventually_coprimePairFilter {P : ℕ × ℕ → Prop} :
    (∀ᶠ p in coprimePairFilter, P p) ↔
      ∃ N : ℕ, ∀ c d : ℕ, N ≤ c → 1 < c → c < d → Nat.Coprime c d → P (c, d) := by
  let B : Set (ℕ × ℕ) := {p : ℕ × ℕ | 1 < p.1 ∧ p.1 < p.2 ∧ Nat.Coprime p.1 p.2}
  change {p : ℕ × ℕ | P p} ∈ Filter.atTop.comap Prod.fst ⊓ Filter.principal B ↔ _
  rw [Filter.mem_inf_principal]
  constructor
  · intro hmem
    obtain ⟨S, hS, hsub⟩ := Filter.mem_comap.mp hmem
    obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hS
    refine ⟨N, fun c d hcN hc1 hcd hcop ↦ ?_⟩
    exact hsub (hN c hcN) ⟨hc1, hcd, hcop⟩
  · rintro ⟨N, hN⟩
    refine Filter.mem_comap.mpr ⟨Set.Ici N, Filter.Ici_mem_atTop N, ?_⟩
    rintro ⟨c, d⟩ hcN ⟨hc1, hcd, hcop⟩
    exact hN c d hcN hc1 hcd hcop

/-- `coprimePairFilter` is non-trivial (`NeBot`), witnessed by consecutive pairs `(c, c + 1)`. -/
instance instNeBotCoprimePairFilter : Filter.NeBot coprimePairFilter := by
  rw [Filter.neBot_iff]
  intro hbot
  have hfalse : ∀ᶠ p in coprimePairFilter, False := by
    rw [hbot]
    trivial
  obtain ⟨N, hN⟩ := eventually_coprimePairFilter.mp hfalse
  exact hN (max N 2) (max N 2 + 1) (le_max_left _ _) (by omega) (by omega)
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _))

/-- Asymptotic equivalence for the weighted Chebyshev sum: for every `ℓ : ℕ`,
`\psi_{\ell,c,d} \sim g_0(c, d) / 2` as `c \to \infty` over coprime integers `1 < c < d`. -/
theorem ellPsi_isEquivalent (ℓ : ℕ) :
    Asymptotics.IsEquivalent coprimePairFilter
      (fun p : ℕ × ℕ ↦ ellPsi ℓ p.1 p.2)
      (fun p : ℕ × ℕ ↦ (ellFrobenius 0 p.1 p.2 : ℝ) / 2) := by
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨N, hN3, hbound⟩ := ellPsi_sub_half_ellFrobenius_eventually ℓ hε
  rw [eventually_coprimePairFilter]
  refine ⟨N, fun c d hcN _ hcd hcop ↦ ?_⟩
  have hg_pos : (0 : ℝ) < ellFrobenius 0 c d :=
    Nat.cast_pos.mpr (by have := five_le_ellFrobenius_zero (hN3.trans hcN) hcd; omega)
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_pos (half_pos hg_pos)]
  exact hbound hcN hcd hcop

/-- Ratio form of the weighted Chebyshev asymptotic: `\psi_{\ell,c,d} / (g_0(c, d) / 2) \to 1`
along `coprimePairFilter`. -/
theorem tendsto_ellPsi_div_half_ellFrobenius (ℓ : ℕ) :
    Filter.Tendsto
      (fun p : ℕ × ℕ ↦ ellPsi ℓ p.1 p.2 / ((ellFrobenius 0 p.1 p.2 : ℝ) / 2))
      coprimePairFilter (nhds 1) := by
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp (ellPsi_isEquivalent ℓ)
  rw [eventually_coprimePairFilter]
  refine ⟨3, fun c d hc3 _ hcd _ ↦ ?_⟩
  have hg_pos : (0 : ℝ) < ellFrobenius 0 c d :=
    Nat.cast_pos.mpr (by have := five_le_ellFrobenius_zero hc3 hcd; omega)
  exact (half_pos hg_pos).ne'

end Papers.arxiv_2311_03997

