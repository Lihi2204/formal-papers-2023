module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Batic, Marek Nowakowski, Aya
   Mohammad Abdelhaq, "New vistas on the Laplace-Runge-Lenz vector", arXiv:2305.04229,
   https://arxiv.org/abs/2305.04229, DOI: https://doi.org/10.1016/j.revip.2023.100084. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2305_04229.CosmologicaldSRoots
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# de Sitter Potential: Small-`λ` Asymptotic Expansions and Numerical Witnesses

Formalization of the small-`λ` asymptotic expansions (`λ → 0+`), asymptotic errata refutations,
and numerical figure witnesses in Section 4.4.2 (`Marek_main5.tex`
lines 1468–1518, 1531–1532, 1553) of Batic, Nowakowski, and Abdelhaq,
*"New vistas on the Laplace–Runge–Lenz vector"* (`arXiv:2305.04229`), using standard Lean axioms.

Source correspondence (`Marek_main5.tex`): `\label{figureNM}`, `\label{figureN}`.

Source discrepancies formalized and repaired in this module:
- Line 1480: Kepler eccentricity for `k = ℓ = 1, ℰ = -0.182` is `√0.636 < 0.8 ≠ 1.168`.
- Lines 1513, 1517, 1531, 1532: higher-order `λ^(1/3)` and `λ^(2/3)` asymptotic coefficients of
  `r₀`, `r_M / r₀`, `√((r_M + |r₀|) / (r_M - r₁))`, and `ξ̂` at `ℰ = V_eff(r_M)`.
-/

public section

namespace Papers.arxiv_2305_04229

open Asymptotics Filter Set Topology
open scoped Real Topology

/-! ### Section 1: Small-`λ` Asymptotic Expansions and Errata (`L1488-1538`) -/

private theorem rMin_ds_bounds_of_small {ℓ k lam : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lam)
    (hbound : lam < 27 * k ^ 4 / (512 * ℓ ^ 6)) (hsmall : lam < k ^ 4 / (32 * ℓ ^ 6)) :
    ℓ ^ 2 / k < rMin_ds ℓ k lam ∧ rMin_ds ℓ k lam < 2 * ℓ ^ 2 / k := by
  obtain ⟨hrm_pos, hrmM⟩ := rMin_ds_pos_and_lt_rMax hℓ hk hlam hbound
  have hcritm := (crit_ds_eq_zero_rMin_rMax hℓ hk hlam hbound).1
  refine ⟨by rw [div_lt_iff₀ hk]
             linarith [show 0 < 2 * lam * rMin_ds ℓ k lam ^ 4 by positivity], ?_⟩
  by_contra hge; push Not at hge
  have hlt : 32 * lam * ℓ ^ 6 < k ^ 4 := by
    linarith [(lt_div_iff₀ (by positivity : 0 < 32 * ℓ ^ 6)).mp hsmall]
  have h2_pos : 0 < -2 * lam * (2 * ℓ ^ 2 / k) ^ 4 + k * (2 * ℓ ^ 2 / k) - ℓ ^ 2 := by
    rw [show -2 * lam * (2 * ℓ ^ 2 / k) ^ 4 + k * (2 * ℓ ^ 2 / k) - ℓ ^ 2 =
      ℓ ^ 2 * (k ^ 4 - 32 * lam * ℓ ^ 6) / k ^ 4 by field_simp [hk.ne']; ring]
    exact div_pos (mul_pos (sq_pos_of_ne_zero hℓ.ne') (by linarith)) (pow_pos hk 4)
  have hf := crit_ds_factorization hℓ hk hlam hbound (2 * ℓ ^ 2 / k)
  have hA := A_ds_pos (k := k) hℓ hlam
  have hq : 0 < (2 * ℓ ^ 2 / k + A_ds ℓ k lam / 4) ^ 2 +
      (A_ds ℓ k lam ^ 4 + 8 * k * A_ds ℓ k lam / lam) / (16 * A_ds ℓ k lam ^ 2) := by positivity
  have hprod : 0 ≤ 2 * lam * (2 * ℓ ^ 2 / k - rMin_ds ℓ k lam) *
      (2 * ℓ ^ 2 / k - rMax_ds ℓ k lam) := by
    rw [mul_assoc]; exact mul_nonneg (by positivity)
      (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
  nlinarith [mul_nonneg hprod hq.le]

/-- `r_m(λ) = ℓ² / k + O(λ)` `(1488)` as `λ → 0+`. -/
theorem rMin_ds_asymptotic {ℓ k : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) :
    (fun lam ↦ rMin_ds ℓ k lam - ℓ ^ 2 / k) =O[𝓝[>] 0] id := by
  let δ : ℝ := min (27 * k ^ 4 / (512 * ℓ ^ 6)) (k ^ 4 / (32 * ℓ ^ 6))
  rw [Asymptotics.isBigO_iff]
  refine ⟨32 * ℓ ^ 8 / k ^ 5, Filter.Eventually.mono
    (Ioo_mem_nhdsGT (lt_min (by positivity) (by positivity) : 0 < δ)) fun lam hlam ↦ ?_⟩
  have hlam1 := hlam.1
  have hbound : lam < 27 * k ^ 4 / (512 * ℓ ^ 6) := hlam.2.trans_le (min_le_left _ _)
  obtain ⟨_, hrm_lt⟩ := rMin_ds_bounds_of_small hℓ hk hlam1 hbound
    (hlam.2.trans_le (min_le_right _ _))
  have hrm_pos := (rMin_ds_pos_and_lt_rMax hℓ hk hlam1 hbound).1
  have hdiff : rMin_ds ℓ k lam - ℓ ^ 2 / k = 2 * lam * rMin_ds ℓ k lam ^ 4 / k := by
    have := (crit_ds_eq_zero_rMin_rMax hℓ hk hlam1 hbound).1; field_simp [hk.ne']; linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos hlam1, hdiff,
    abs_of_pos (by positivity)]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hrm_pos.le hrm_lt.le 4) (by linarith)) hk.le).trans_eq
    (by field_simp [hk.ne']; ring)

/-- `V_eff_ds(r_m(λ)) = -k² / (2 ℓ²) + O(λ)` `(1489)` as `λ → 0+`. -/
theorem V_eff_ds_rMin_asymptotic {ℓ k : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) :
    (fun lam ↦ V_eff_ds ℓ k lam (rMin_ds ℓ k lam) + k ^ 2 / (2 * ℓ ^ 2)) =O[𝓝[>] 0] id := by
  let δ : ℝ := min (27 * k ^ 4 / (512 * ℓ ^ 6)) (k ^ 4 / (32 * ℓ ^ 6))
  rw [Asymptotics.isBigO_iff]
  refine ⟨8 * ℓ ^ 4 / k ^ 2, Filter.Eventually.mono
    (Ioo_mem_nhdsGT (lt_min (by positivity) (by positivity) : 0 < δ)) fun lam hlam ↦ ?_⟩
  have hlam1 := hlam.1
  have hbound : lam < 27 * k ^ 4 / (512 * ℓ ^ 6) := hlam.2.trans_le (min_le_left _ _)
  have hsmall : lam < k ^ 4 / (32 * ℓ ^ 6) := hlam.2.trans_le (min_le_right _ _)
  obtain ⟨_, hrm_lt⟩ := rMin_ds_bounds_of_small hℓ hk hlam1 hbound hsmall
  have hrm_pos := (rMin_ds_pos_and_lt_rMax hℓ hk hlam1 hbound).1
  have hcritm := (crit_ds_eq_zero_rMin_rMax hℓ hk hlam1 hbound).1
  have hident : V_eff_ds ℓ k lam (rMin_ds ℓ k lam) + k ^ 2 / (2 * ℓ ^ 2) =
      2 * lam ^ 2 * rMin_ds ℓ k lam ^ 6 / ℓ ^ 2 - lam * rMin_ds ℓ k lam ^ 2 := by
    rw [V_eff_ds_apply]
    have h1 : k * rMin_ds ℓ k lam - ℓ ^ 2 = 2 * lam * rMin_ds ℓ k lam ^ 4 := by linarith
    have h2 : ℓ ^ 2 / (2 * rMin_ds ℓ k lam ^ 2) - k / rMin_ds ℓ k lam + k ^ 2 / (2 * ℓ ^ 2) =
        (k * rMin_ds ℓ k lam - ℓ ^ 2) ^ 2 / (2 * ℓ ^ 2 * rMin_ds ℓ k lam ^ 2) := by
      field_simp [hℓ.ne', hrm_pos.ne']; ring
    rw [show ℓ ^ 2 / (2 * rMin_ds ℓ k lam ^ 2) - k / rMin_ds ℓ k lam - lam * rMin_ds ℓ k lam ^ 2 +
        k ^ 2 / (2 * ℓ ^ 2) = (ℓ ^ 2 / (2 * rMin_ds ℓ k lam ^ 2) - k / rMin_ds ℓ k lam +
          k ^ 2 / (2 * ℓ ^ 2)) - lam * rMin_ds ℓ k lam ^ 2 by ring, h2, h1]
    field_simp [hℓ.ne', hrm_pos.ne']
  have hrm2 : rMin_ds ℓ k lam ^ 2 ≤ 4 * ℓ ^ 4 / k ^ 2 :=
    (pow_le_pow_left₀ hrm_pos.le hrm_lt.le 2).trans_eq (by ring)
  have hrm4 : lam * rMin_ds ℓ k lam ^ 4 ≤ ℓ ^ 2 / 2 := by
    have hlt := (lt_div_iff₀ (by positivity : 0 < 32 * ℓ ^ 6)).mp hsmall
    have h4 : rMin_ds ℓ k lam ^ 4 ≤ 16 * ℓ ^ 8 / k ^ 4 :=
      (pow_le_pow_left₀ hrm_pos.le hrm_lt.le 4).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left h4 hlam1.le).trans (by
      rw [mul_div_assoc', div_le_iff₀ (pow_pos hk 4)]; nlinarith [sq_nonneg ℓ])
  have ht1 : 2 * lam ^ 2 * rMin_ds ℓ k lam ^ 6 / ℓ ^ 2 ≤ lam * rMin_ds ℓ k lam ^ 2 := by
    rw [div_le_iff₀ (sq_pos_of_ne_zero hℓ.ne'), show 2 * lam ^ 2 * rMin_ds ℓ k lam ^ 6 =
        2 * (lam * rMin_ds ℓ k lam ^ 2) * (lam * rMin_ds ℓ k lam ^ 4) by ring]
    nlinarith [show 0 ≤ lam * rMin_ds ℓ k lam ^ 2 by positivity]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos hlam1, hident]
  have hnn : 0 ≤ 2 * lam ^ 2 * rMin_ds ℓ k lam ^ 6 / ℓ ^ 2 := by positivity
  have habs : |2 * lam ^ 2 * rMin_ds ℓ k lam ^ 6 / ℓ ^ 2 - lam * rMin_ds ℓ k lam ^ 2| ≤
      lam * rMin_ds ℓ k lam ^ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have := mul_le_mul_of_nonneg_left hrm2 hlam1.le
  have : 0 < lam * (ℓ ^ 4 / k ^ 2) := by positivity
  linarith [show lam * (4 * ℓ ^ 4 / k ^ 2) = 4 * (lam * (ℓ ^ 4 / k ^ 2)) by ring,
    show 8 * ℓ ^ 4 / k ^ 2 * lam = 8 * (lam * (ℓ ^ 4 / k ^ 2)) by ring]

/-- Pure polynomial bracket for `x⁴ - x + ε = 0` and `y = x √x` when `0 < ε ≤ 1/20`. -/
private theorem poly_xy_bracket {ε x y : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 20) (hx : 3 / 4 < x)
    (hroot : x ^ 4 - x + ε = 0) (hy : y = x * √x) :
    |x - (1 - (1 / 3) * ε - (2 / 9) * ε ^ 2 - (20 / 81) * ε ^ 3 - (1 / 3) * ε ^ 4)| ≤ ε ^ 5 ∧
    |y - (1 - (1 / 2) * ε - (7 / 24) * ε ^ 2 - (5 / 16) * ε ^ 3 - (4301 / 10368) * ε ^ 4)| ≤
      3 * ε ^ 5 := by
  have hle2 : ∀ n : ℕ, ε ^ (n + 2) ≤ 1 / 400 := fun n ↦ by
    calc ε ^ (n + 2) = ε ^ n * ε ^ 2 := by rw [pow_add]
      _ ≤ 1 * (1 / 20 : ℝ) ^ 2 := mul_le_mul (pow_le_one₀ hε0.le (by linarith))
          (pow_le_pow_left₀ hε0.le hε 2) (by positivity) (by norm_num)
      _ = 1 / 400 := by norm_num
  have he5 : ε ^ 5 ≤ 1 / 3200000 := (pow_le_pow_left₀ hε0.le hε 5).trans_eq (by norm_num)
  have hmono : ∀ a b : ℝ, (3 / 4 : ℝ) < a → a < b → a ^ 4 - a + ε < b ^ 4 - b + ε :=
    fun a b ha hab ↦ by
      have ha3 : (3 / 4 : ℝ) ^ 3 < a ^ 3 := pow_lt_pow_left₀ ha (by norm_num) (by norm_num)
      have hb3 : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ hab (by linarith) (by norm_num)
      have hba : a ^ 3 < b ^ 2 * a := by
        nlinarith [pow_lt_pow_left₀ hab (by linarith) (by norm_num : 2 ≠ 0)]
      have hba2 : a ^ 3 < b * a ^ 2 := by nlinarith [sq_pos_of_pos (by linarith : 0 < a)]
      have h1 : b ^ 4 - b - (a ^ 4 - a) =
          (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3 - 1) := by ring
      linarith [mul_pos (sub_pos.mpr hab)
        (show 0 < b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3 - 1 by linarith)]
  obtain ⟨p0, hp0⟩ : ∃ p0 : ℝ,
      p0 = 1 - (1 / 3) * ε - (2 / 9) * ε ^ 2 - (20 / 81) * ε ^ 3 - (1 / 3) * ε ^ 4 := ⟨_, rfl⟩
  have hp0_gt : (95 / 100 : ℝ) < p0 := by rw [hp0]; linarith [hle2 0, hle2 1, hle2 2]
  have hp0_lt : p0 < 1 := by rw [hp0]; linarith [pow_pos hε0 2, pow_pos hε0 3, pow_pos hε0 4]
  have hP_bd : ε ^ 5 < p0 ^ 4 - p0 + ε ∧ p0 ^ 4 - p0 + ε < 2 * ε ^ 5 := by
    let P : ℝ := (364 / 243) + (868 / 2187) * ε + (932 / 6561) * ε ^ 2 -
        (1058 / 6561) * ε ^ 3 - (373604 / 531441) * ε ^ 4 - (425686 / 1594323) * ε ^ 5 -
        (416168 / 4782969) * ε ^ 6 + (2256604 / 43046721) * ε ^ 7 +
        (227372 / 1594323) * ε ^ 8 + (1448 / 19683) * ε ^ 9 + (80 / 2187) * ε ^ 10 +
        (1 / 81) * ε ^ 11
    have h1 : p0 ^ 4 - p0 + ε = ε ^ 5 * P := by dsimp [P]; rw [hp0]; ring
    have hc1 : (1 : ℝ) < P := by
      dsimp [P]; linarith [hle2 1, hle2 2, hle2 3, hle2 4, pow_pos hε0 2, pow_pos hε0 7,
        pow_pos hε0 8, pow_pos hε0 9, pow_pos hε0 10, pow_pos hε0 11]
    have hc2 : P < 2 := by
      dsimp [P]; linarith [hle2 0, hle2 5, hle2 6, hle2 7, hle2 8, hle2 9,
        pow_pos hε0 3, pow_pos hε0 4, pow_pos hε0 5, pow_pos hε0 6]
    rw [h1]
    exact ⟨by simpa using mul_lt_mul_of_pos_left hc1 (pow_pos hε0 5),
      by simpa [mul_comm] using mul_lt_mul_of_pos_left hc2 (pow_pos hε0 5)⟩
  have hx_lt : x < p0 := by
    by_contra h; push Not at h
    rcases eq_or_lt_of_le h with rfl | hlt
    · linarith [pow_pos hε0 5]
    · linarith [hmono p0 x (by linarith) hlt, pow_pos hε0 5]
  have hlo_neg : (p0 - ε ^ 5) ^ 4 - (p0 - ε ^ 5) + ε < 0 := by
    have h4 : (p0 - ε ^ 5) ^ 4 - (p0 - ε ^ 5) + ε = (p0 ^ 4 - p0 + ε) - ε ^ 5 * (4 * p0 ^ 3 - 1) +
        ε ^ 5 * (6 * p0 ^ 2 * ε ^ 5 - 4 * p0 * ε ^ 10 + ε ^ 15) := by ring
    have h3 : (24 / 10 : ℝ) < 4 * p0 ^ 3 - 1 := by
      linarith [pow_lt_pow_left₀ hp0_gt (by norm_num) (by norm_num : 3 ≠ 0)]
    have h15 : ε ^ 15 ≤ ε ^ 5 := by
      have h10 : ε ^ 10 ≤ 1 := (pow_le_pow_left₀ hε0.le hε 10).trans (by norm_num)
      simpa [show ε ^ 15 = ε ^ 10 * ε ^ 5 by ring] using
        mul_le_mul_of_nonneg_right h10 (pow_nonneg hε0.le 5)
    have hp02 : p0 ^ 2 ≤ 1 := (pow_le_pow_left₀ (by linarith) hp0_lt.le 2).trans (by norm_num)
    have ht : 6 * p0 ^ 2 * ε ^ 5 - 4 * p0 * ε ^ 10 + ε ^ 15 < 1 / 10 := by
      linarith [mul_le_mul hp02 he5 (pow_nonneg hε0.le 5) (by norm_num),
        show 0 ≤ 4 * p0 * ε ^ 10 by positivity]
    rw [h4]
    linarith [mul_lt_mul_of_pos_left h3 (pow_pos hε0 5), mul_lt_mul_of_pos_left ht (pow_pos hε0 5)]
  have hx_gt : p0 - ε ^ 5 < x := by
    by_contra h; push Not at h
    rcases eq_or_lt_of_le h with heq | hlt
    · rw [← heq] at hlo_neg; linarith
    · linarith [hmono x (p0 - ε ^ 5) hx hlt]
  have hx_br : |x - p0| ≤ ε ^ 5 := abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨q0, hq0⟩ : ∃ q0 : ℝ, q0 =
      1 - (1 / 2) * ε - (7 / 24) * ε ^ 2 - (5 / 16) * ε ^ 3 - (4301 / 10368) * ε ^ 4 := ⟨_, rfl⟩
  have hq0_gt : (95 / 100 : ℝ) < q0 := by rw [hq0]; linarith [hle2 0, hle2 1, hle2 2]
  have hy_pos : 0 < y := by rw [hy]; exact mul_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
  have hy2 : y ^ 2 = x ^ 3 := by rw [hy, mul_pow, Real.sq_sqrt (by linarith)]; ring
  have hy_gt : (1 / 2 : ℝ) < y := lt_of_pow_lt_pow_left₀ 2 hy_pos.le (by
    rw [hy2]; linarith [pow_lt_pow_left₀ hx (by norm_num) (by norm_num : 3 ≠ 0)])
  have hp3_q2 : |p0 ^ 3 - q0 ^ 2| ≤ ε ^ 5 := by
    have h1 : p0 ^ 3 - q0 ^ 2 = ε ^ 5 * ((923 / 3456) + (62567 / 1119744) * ε -
        (74833 / 6718464) * ε ^ 2 - (30116987 / 322486272) * ε ^ 3 -
        (125369 / 531441) * ε ^ 4 - (886 / 6561) * ε ^ 5 - (20 / 243) * ε ^ 6 -
        (1 / 27) * ε ^ 7) := by rw [hp0, hq0]; ring
    have hc : |((923 / 3456 : ℝ) + (62567 / 1119744) * ε - (74833 / 6718464) * ε ^ 2 -
        (30116987 / 322486272) * ε ^ 3 - (125369 / 531441) * ε ^ 4 - (886 / 6561) * ε ^ 5 -
        (20 / 243) * ε ^ 6 - (1 / 27) * ε ^ 7)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hle2 0, hle2 1, hle2 2, hle2 3, hle2 4, hle2 5,
        pow_pos hε0 2, pow_pos hε0 3, pow_pos hε0 4, pow_pos hε0 5, pow_pos hε0 6, pow_pos hε0 7]
    rw [h1, abs_mul, abs_of_pos (pow_pos hε0 5)]
    simpa using mul_le_mul_of_nonneg_left hc (pow_nonneg hε0.le 5)
  have hx3_p3 : |x ^ 3 - p0 ^ 3| ≤ 3 * ε ^ 5 := by
    have hsum_pos : 0 < x ^ 2 + x * p0 + p0 ^ 2 := by positivity
    have hx1 : x ≤ 1 := hx_lt.le.trans hp0_lt.le
    have hsum_le : x ^ 2 + x * p0 + p0 ^ 2 ≤ 3 := by
      linarith [(pow_le_pow_left₀ (by linarith) hx1 2).trans (by norm_num : (1 : ℝ) ^ 2 ≤ 1),
        (pow_le_pow_left₀ (by linarith) hp0_lt.le 2).trans (by norm_num : (1 : ℝ) ^ 2 ≤ 1),
        (mul_le_mul hx1 hp0_lt.le (by linarith) (by norm_num)).trans
          (by norm_num : (1 : ℝ) * 1 ≤ 1)]
    rw [show x ^ 3 - p0 ^ 3 = (x - p0) * (x ^ 2 + x * p0 + p0 ^ 2) by ring, abs_mul,
      abs_of_pos hsum_pos]
    exact (mul_le_mul hx_br hsum_le hsum_pos.le (pow_nonneg hε0.le 5)).trans_eq (by ring)
  have hy2_q2 : |y ^ 2 - q0 ^ 2| ≤ 4 * ε ^ 5 := by
    rw [hy2, show x ^ 3 - q0 ^ 2 = (x ^ 3 - p0 ^ 3) + (p0 ^ 3 - q0 ^ 2) by ring]
    linarith [abs_add_le (x ^ 3 - p0 ^ 3) (p0 ^ 3 - q0 ^ 2)]
  have hy_br : |y - q0| ≤ 3 * ε ^ 5 := by
    have hfac : |y - q0| * (y + q0) = |y ^ 2 - q0 ^ 2| := by
      rw [← abs_of_pos (by linarith : 0 < y + q0), ← abs_mul,
        show (y - q0) * (y + q0) = y ^ 2 - q0 ^ 2 by ring]
    linarith [mul_le_mul_of_nonneg_left (show (14 / 10 : ℝ) ≤ y + q0 by linarith)
      (abs_nonneg (y - q0))]
  rw [hp0] at hx_br; rw [hq0] at hy_br; exact ⟨hx_br, hy_br⟩

/-- Dimensionless bracket wrapper for `rMax_ds` at small `ε = (2 λ / k)^(1/3) (ℓ² / k) ≤ 1/20`. -/
private theorem xyMax_ds_bracket {ℓ k lam : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lam)
    (heps : (2 * lam / k) ^ ((1 : ℝ) / 3) * (ℓ ^ 2 / k) ≤ 1 / 20) :
    let t := (2 * lam / k) ^ ((1 : ℝ) / 3)
    let ε := t * (ℓ ^ 2 / k)
    let x := t * rMax_ds ℓ k lam
    let y := x * √x
    lam < 27 * k ^ 4 / (512 * ℓ ^ 6) ∧ (3 / 4 : ℝ) < x ∧ x ^ 4 - x + ε = 0 ∧
    |x - (1 - (1 / 3) * ε - (2 / 9) * ε ^ 2 - (20 / 81) * ε ^ 3 - (1 / 3) * ε ^ 4)| ≤ ε ^ 5 ∧
    |y - (1 - (1 / 2) * ε - (7 / 24) * ε ^ 2 - (5 / 16) * ε ^ 3 - (4301 / 10368) * ε ^ 4)| ≤
      3 * ε ^ 5 := by
  intro t ε x y
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have ht3 : t ^ 3 = 2 * lam / k := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have heps_pos : 0 < ε := by positivity
  have heps3 : ε ^ 3 = 2 * lam * ℓ ^ 6 / k ^ 4 := by
    dsimp [ε]; rw [mul_pow, ht3]; field_simp [hk.ne']
  have hbound : lam < 27 * k ^ 4 / (512 * ℓ ^ 6) := by
    have h3 : ε ^ 3 ≤ (1 / 20 : ℝ) ^ 3 := pow_le_pow_left₀ heps_pos.le heps 3
    rw [heps3] at h3; rw [lt_div_iff₀ (by positivity : 0 < 512 * ℓ ^ 6)]
    nlinarith [(div_le_iff₀ (pow_pos hk 4)).mp h3, pow_pos hk 4]
  have hcritM := (crit_ds_eq_zero_rMin_rMax hℓ hk hlam hbound).2.1
  have hroot : x ^ 4 - x + ε = 0 := by
    have hmul : k / t * (x ^ 4 - x + ε) =
        2 * lam * rMax_ds ℓ k lam ^ 4 - k * rMax_ds ℓ k lam + ℓ ^ 2 := by
      dsimp only [x, ε]
      rw [show k / t * ((t * rMax_ds ℓ k lam) ^ 4 - t * rMax_ds ℓ k lam + t * (ℓ ^ 2 / k)) =
          k * t ^ 3 * rMax_ds ℓ k lam ^ 4 - k * rMax_ds ℓ k lam + ℓ ^ 2 by
          field_simp [ht_pos.ne', hk.ne'], ht3]
      field_simp [hk.ne']
    exact (mul_eq_zero.mp (by rw [hmul]; linarith)).resolve_left (by positivity)
  have hx_gt : (3 / 4 : ℝ) < x := by
    have hval : 2 * lam * (3 / 4 / t) ^ 4 - k * (3 / 4 / t) + ℓ ^ 2 < 0 := by
      rw [show 2 * lam * (3 / 4 / t) ^ 4 - k * (3 / 4 / t) + ℓ ^ 2 =
          (k / t) * ((3 / 4) ^ 4 - 3 / 4 + ε) by
          dsimp only [ε]; field_simp [ht_pos.ne', hk.ne']
          rw [show t ^ 4 = t * t ^ 3 by ring, ht3]; field_simp [hk.ne']]
      exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
    have hgt : 3 / 4 / t < rMax_ds ℓ k lam := by
      by_contra hle; push Not at hle
      have hf := crit_ds_factorization hℓ hk hlam hbound (3 / 4 / t)
      have hrm_le : rMin_ds ℓ k lam < 3 / 4 / t :=
        (rMin_ds_pos_and_lt_rMax hℓ hk hlam hbound).2.trans_le hle
      have hA := A_ds_pos (k := k) hℓ hlam
      have hq : 0 < (3 / 4 / t + A_ds ℓ k lam / 4) ^ 2 +
          (A_ds ℓ k lam ^ 4 + 8 * k * A_ds ℓ k lam / lam) / (16 * A_ds ℓ k lam ^ 2) := by positivity
      have hprod : 0 ≤ 2 * lam * (3 / 4 / t - rMin_ds ℓ k lam) *
          (3 / 4 / t - rMax_ds ℓ k lam) :=
        mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hrm_le.le)) (sub_nonneg.mpr hle)
      nlinarith [mul_nonneg hprod hq.le]
    have := mul_lt_mul_of_pos_left hgt ht_pos; rwa [mul_div_cancel₀ _ ht_pos.ne'] at this
  obtain ⟨hxb, hyb⟩ := poly_xy_bracket heps_pos heps hx_gt hroot rfl
  exact ⟨hbound, hx_gt, hroot, hxb, hyb⟩

private theorem eps_small_eventually {ℓ k : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ lam in 𝓝[>] (0 : ℝ), (2 * lam / k) ^ ((1 : ℝ) / 3) * (ℓ ^ 2 / k) ≤ c := by
  let δ : ℝ := c ^ 3 * k ^ 4 / (2 * ℓ ^ 6)
  refine Filter.Eventually.mono (Ioo_mem_nhdsGT (by dsimp [δ]; positivity : 0 < δ))
    fun lam hlam ↦ ?_
  have hlam1 : 0 < lam := hlam.1
  have h1 : 2 * lam / k ≤ (c * k / ℓ ^ 2) ^ 3 := by
    have hlt := (lt_div_iff₀ (by positivity : 0 < 2 * ℓ ^ 6)).mp hlam.2
    rw [div_le_iff₀ hk, show (c * k / ℓ ^ 2) ^ 3 * k = c ^ 3 * k ^ 4 / ℓ ^ 6 by
      field_simp [hℓ.ne'], le_div_iff₀ (pow_pos hℓ 6)]; linarith
  have h2 : (2 * lam / k) ^ ((1 : ℝ) / 3) ≤ c * k / ℓ ^ 2 :=
    (Real.rpow_le_rpow (by positivity) h1 (by norm_num)).trans_eq (by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num)
  exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by field_simp [hℓ.ne', hk.ne'])

private theorem eps_rpow_identities {ℓ k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam) :
    let t := (2 * lam / k) ^ ((1 : ℝ) / 3)
    let ε := t * (ℓ ^ 2 / k)
    (1 / t = (k / (2 * lam)) ^ ((1 : ℝ) / 3)) ∧
    (ε / t = ℓ ^ 2 / k) ∧
    (ε ^ 2 / t = (2 : ℝ) ^ ((1 : ℝ) / 3) * ℓ ^ 4 / k ^ ((7 : ℝ) / 3) * lam ^ ((1 : ℝ) / 3)) ∧
    (ε ^ 3 / t = (2 : ℝ) ^ ((2 : ℝ) / 3) * ℓ ^ 6 / k ^ ((11 : ℝ) / 3) * lam ^ ((2 : ℝ) / 3)) ∧
    (ε = (2 : ℝ) ^ ((1 : ℝ) / 3) * ℓ ^ 2 / k ^ ((4 : ℝ) / 3) * lam ^ ((1 : ℝ) / 3)) ∧
    (ε ^ 2 = (2 : ℝ) ^ ((2 : ℝ) / 3) * ℓ ^ 4 / k ^ ((8 : ℝ) / 3) * lam ^ ((2 : ℝ) / 3)) := by
  intro t ε
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have ht_eq : t = (2 : ℝ) ^ ((1 : ℝ) / 3) * lam ^ ((1 : ℝ) / 3) / k ^ ((1 : ℝ) / 3) := by
    dsimp [t]; rw [Real.div_rpow (by positivity) hk.le, Real.mul_rpow (by norm_num) hlam.le]
  have ht2 : t ^ 2 = (2 : ℝ) ^ ((2 : ℝ) / 3) * lam ^ ((2 : ℝ) / 3) / k ^ ((2 : ℝ) / 3) := by
    rw [ht_eq, div_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul hlam.le,
      ← Real.rpow_natCast (k ^ _), ← Real.rpow_mul hk.le]; norm_num
  have hkn1 : k ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hk _).ne'
  have hkn2 : k ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hk _).ne'
  have hk4 : k ^ ((1 : ℝ) / 3) * k = k ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_add_one hk.ne']; norm_num
  have hk7 : k ^ ((1 : ℝ) / 3) * k ^ 2 = k ^ ((7 : ℝ) / 3) := by
    rw [show k ^ 2 = k ^ (2 : ℝ) from (Real.rpow_natCast k 2).symm, ← Real.rpow_add hk]; norm_num
  have hk8 : k ^ ((2 : ℝ) / 3) * k ^ 2 = k ^ ((8 : ℝ) / 3) := by
    rw [show k ^ 2 = k ^ (2 : ℝ) from (Real.rpow_natCast k 2).symm, ← Real.rpow_add hk]; norm_num
  have hk11 : k ^ ((2 : ℝ) / 3) * k ^ 3 = k ^ ((11 : ℝ) / 3) := by
    rw [show k ^ 3 = k ^ (3 : ℝ) from (Real.rpow_natCast k 3).symm, ← Real.rpow_add hk]; norm_num
  refine ⟨by dsimp [t]; rw [one_div, ← Real.inv_rpow (by positivity), inv_div],
    by dsimp [ε]; field_simp [ht_pos.ne'], ?_, ?_, ?_, ?_⟩
  · rw [show ε ^ 2 / t = t * (ℓ ^ 4 / k ^ 2) by dsimp [ε]; field_simp [ht_pos.ne', hk.ne'],
      ht_eq, ← hk7]; field_simp [hkn1, hk.ne']
  · rw [show ε ^ 3 / t = t ^ 2 * (ℓ ^ 6 / k ^ 3) by dsimp [ε]; field_simp [ht_pos.ne', hk.ne'],
      ht2, ← hk11]; field_simp [hkn2, hk.ne']
  · dsimp [ε]; rw [ht_eq, ← hk4]; field_simp [hkn1, hk.ne']
  · dsimp [ε]; rw [mul_pow, ht2, ← hk8]; field_simp [hkn2, hk.ne']

/-- Helper: a nonzero linear combination `a λ^(1/3) + b λ^(2/3)` is never `O(λ)` as `λ → 0+`. -/
private theorem not_isBigO_rpow_comb {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    ¬ ((fun lam : ℝ ↦ a * lam ^ ((1 : ℝ) / 3) + b * lam ^ ((2 : ℝ) / 3)) =O[𝓝[>] 0] id) := by
  intro hO
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC
  obtain ⟨δ, hδ, hmem⟩ := hC
  have hpt : ∀ s > 0, s ^ 3 < δ → |a * s + b * s ^ 2| ≤ C * s ^ 3 := fun s hs hlt ↦ by
    have h1 := hmem (by rw [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hs 3)]; exact hlt)
      (pow_pos hs 3)
    have hr1 : (s ^ 3) ^ ((1 : ℝ) / 3) = s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
    have hr2 : (s ^ 3) ^ ((2 : ℝ) / 3) = s ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le,
        show ((3 : ℕ) : ℝ) * ((2 : ℝ) / 3) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos (pow_pos hs 3), hr1, hr2] at h1
  have hcub : ∀ {s : ℝ}, 0 < s → s ≤ (δ / 2) ^ ((1 : ℝ) / 3) → s ^ 3 < δ := fun hs hle ↦
    (pow_le_pow_left₀ hs.le hle 3).trans_lt (by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num; linarith)
  by_cases ha : a ≠ 0
  · let M : ℝ := |b| + |C| + 1
    let s : ℝ := min ((δ / 2) ^ ((1 : ℝ) / 3)) (min (1 / 2) (|a| / (2 * M)))
    have hs : 0 < s := lt_min (Real.rpow_pos_of_pos (by positivity) _)
      (lt_min (by norm_num) (div_pos (abs_pos.mpr ha) (by positivity)))
    have hle := hpt s hs (hcub hs (min_le_left _ _))
    have hs1 : s ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hsM : s ≤ |a| / (2 * M) := (min_le_right _ _).trans (min_le_right _ _)
    have hMs : M * s ≤ |a| / 2 := by
      linarith [(le_div_iff₀ (by positivity : 0 < 2 * M)).mp hsM]
    have htri : |a| * s - |b| * s ^ 2 ≤ |a * s + b * s ^ 2| := by
      have := abs_sub_abs_le_abs_sub (a * s) (-(b * s ^ 2))
      rwa [sub_neg_eq_add, abs_neg, abs_mul, abs_mul, abs_of_pos hs,
        abs_of_pos (pow_pos hs 2)] at this
    have hCs : C * s ^ 3 ≤ |C| * s ^ 2 :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hs.le 3)).trans
        (mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg C))
    nlinarith [abs_pos.mpr ha]
  · push Not at ha
    have hb : b ≠ 0 := h.resolve_left (not_not.mpr ha)
    let M : ℝ := |C| + 1
    let s : ℝ := min ((δ / 2) ^ ((1 : ℝ) / 3)) (|b| / (2 * M))
    have hs : 0 < s := lt_min (Real.rpow_pos_of_pos (by positivity) _)
      (div_pos (abs_pos.mpr hb) (by positivity))
    have hle := hpt s hs (hcub hs (min_le_left _ _))
    rw [ha, zero_mul, zero_add, abs_mul, abs_of_pos (pow_pos hs 2)] at hle
    have hsM : s ≤ |b| / (2 * M) := min_le_right _ _
    have hMs : M * s ≤ |b| / 2 := by
      linarith [(le_div_iff₀ (by positivity : 0 < 2 * M)).mp hsM]
    have hCs : C * s ^ 3 ≤ |C| * s ^ 3 :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hs.le 3)
    nlinarith [abs_pos.mpr hb, pow_pos hs 2]

private theorem not_isBigO_of_rpow_erratum {f gTrue gPaper : ℝ → ℝ} {a b : ℝ}
    (hab : a ≠ 0 ∨ b ≠ 0) (hTrue : (fun lam ↦ f lam - gTrue lam) =O[𝓝[>] 0] id)
    (hdiff : ∀ lam > 0, gPaper lam - gTrue lam =
      a * lam ^ ((1 : ℝ) / 3) + b * lam ^ ((2 : ℝ) / 3)) :
    ¬ ((fun lam ↦ f lam - gPaper lam) =O[𝓝[>] 0] id) := by
  intro hPaper
  have hsub : (fun lam ↦ gPaper lam - gTrue lam) =O[𝓝[>] 0] id :=
    (hTrue.sub hPaper).congr' (.of_forall fun _ ↦ by ring) (.of_forall fun _ ↦ rfl)
  exact not_isBigO_rpow_comb hab (hsub.congr'
    (Filter.Eventually.mono self_mem_nhdsWithin fun lam hlam ↦ hdiff lam hlam)
    (.of_forall fun _ ↦ rfl))

private theorem eps_pow_le_400 {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 20) (n : ℕ) :
    ε ^ (n + 2) ≤ 1 / 400 := by
  rw [pow_add]
  exact (mul_le_mul (pow_le_one₀ hε0.le (by linarith)) (pow_le_pow_left₀ hε0.le hε 2)
    (by positivity) (by norm_num)).trans_eq (by norm_num)

private theorem eps_pow_le_mono {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 20) {k m : ℕ} (hkm : k ≤ m) :
    ε ^ m ≤ ε ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  simpa [pow_add] using mul_le_mul_of_nonneg_left (pow_le_one₀ hε0.le (by linarith) : ε ^ d ≤ 1)
    (pow_nonneg hε0.le k)

private theorem ds_dimless_veff_xy {ε x y : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    (hx_br : |x - (1 - (1 / 3) * ε - (2 / 9) * ε ^ 2 - (20 / 81) * ε ^ 3 - (1 / 3) * ε ^ 4)| ≤
      ε ^ 5)
    (hy_br : |y - (1 - (1 / 2) * ε - (7 / 24) * ε ^ 2 - (5 / 16) * ε ^ 3 -
      (4301 / 10368) * ε ^ 4)| ≤ 3 * ε ^ 5) :
    |1 / (2 * x) + x ^ 2 - (3 / 2 - (1 / 2) * ε)| ≤ 2 * ε ^ 2 ∧
    |x / y - (1 + (1 / 6) * ε + (11 / 72) * ε ^ 2 + (247 / 1296) * ε ^ 3)| ≤ 4 * ε ^ 4 := by
  obtain ⟨p0, hp0⟩ : ∃ p0 : ℝ,
      p0 = 1 - (1 / 3) * ε - (2 / 9) * ε ^ 2 - (20 / 81) * ε ^ 3 - (1 / 3) * ε ^ 4 := ⟨_, rfl⟩
  obtain ⟨q0, hq0⟩ : ∃ q0 : ℝ, q0 =
      1 - (1 / 2) * ε - (7 / 24) * ε ^ 2 - (5 / 16) * ε ^ 3 - (4301 / 10368) * ε ^ 4 := ⟨_, rfl⟩
  rw [← hp0] at hx_br; rw [← hq0] at hy_br
  have hp0_lo : (95 / 100 : ℝ) < p0 := by
    rw [hp0]; linarith [eps_pow_le_400 hε0 hε 0, eps_pow_le_400 hε0 hε 1, eps_pow_le_400 hε0 hε 2]
  have hq0_lo : (95 / 100 : ℝ) < q0 := by
    rw [hq0]; linarith [eps_pow_le_400 hε0 hε 0, eps_pow_le_400 hε0 hε 1, eps_pow_le_400 hε0 hε 2]
  have hx_lo : (9 / 10 : ℝ) < x := by linarith [(abs_le.mp hx_br).1, eps_pow_le_400 hε0 hε 3]
  have hy_lo : (9 / 10 : ℝ) < y := by linarith [(abs_le.mp hy_br).1, eps_pow_le_400 hε0 hε 3]
  have h_veff : |1 / (2 * x) + x ^ 2 - (3 / 2 - (1 / 2) * ε)| ≤ 2 * ε ^ 2 := by
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = x - (1 - (1 / 3) * ε) := ⟨_, rfl⟩
    have h32 : ε ^ 3 ≤ (1 / 20) * ε ^ 2 := by
      have : ε ^ 3 = ε * ε ^ 2 := by ring
      nlinarith [pow_nonneg hε0.le 2]
    have h42 : ε ^ 4 ≤ (1 / 20) * ε ^ 2 := (eps_pow_le_mono hε0 hε (by omega)).trans h32
    have h52 : ε ^ 5 ≤ (1 / 20) * ε ^ 2 := (eps_pow_le_mono hε0 hε (by omega)).trans h32
    have hr_bd : |r| ≤ (1 / 2) * ε ^ 2 := by
      have : r = (x - p0) - (2 / 9) * ε ^ 2 - (20 / 81) * ε ^ 3 - (1 / 3) * ε ^ 4 := by
        rw [hr, hp0]; ring
      rw [this, abs_le]
      exact ⟨by linarith [(abs_le.mp hx_br).1, h32, h42, h52, pow_pos hε0 2],
        by linarith [(abs_le.mp hx_br).2, h52, pow_pos hε0 2, pow_pos hε0 3, pow_pos hε0 4]⟩
    have hnum : 2 * x ^ 3 - 3 * x + 1 + ε * x =
        (1 / 3) * ε ^ 2 - (2 / 27) * ε ^ 3 +
          r * (3 - 3 * ε + (2 / 3) * ε ^ 2 + 6 * r - 2 * ε * r + 2 * r ^ 2) := by
      rw [show x = 1 - (1 / 3) * ε + r by linarith]; ring
    have hr1 : |r| ≤ 1 / 20 := hr_bd.trans (by linarith [eps_pow_le_400 hε0 hε 0])
    have hr2 : r ^ 2 ≤ 1 / 400 := by rw [← sq_abs]; nlinarith [abs_nonneg r]
    have hfac : |3 - 3 * ε + (2 / 3) * ε ^ 2 + 6 * r - 2 * ε * r + 2 * r ^ 2| ≤ 4 := by
      have h2 : |ε * r| ≤ 1 / 400 := by rw [abs_mul, abs_of_pos hε0]; nlinarith [abs_nonneg r]
      rw [abs_le]; constructor <;> linarith [(abs_le.mp hr1).1, (abs_le.mp hr1).2,
        (abs_le.mp h2).1, (abs_le.mp h2).2, eps_pow_le_400 hε0 hε 0, pow_pos hε0 2, sq_nonneg r]
    have hnum_bd : |2 * x ^ 3 - 3 * x + 1 + ε * x| ≤ 3 * ε ^ 2 := by
      rw [hnum]
      have hA : |(1 / 3) * ε ^ 2 - (2 / 27) * ε ^ 3| ≤ ε ^ 2 := by
        rw [abs_le]; constructor <;> linarith [h32, pow_pos hε0 2, pow_pos hε0 3]
      have hB : |r * (3 - 3 * ε + (2 / 3) * ε ^ 2 + 6 * r - 2 * ε * r + 2 * r ^ 2)| ≤
          2 * ε ^ 2 := by
        rw [abs_mul]
        exact (mul_le_mul hr_bd hfac (abs_nonneg _) (by positivity)).trans_eq (by ring)
      linarith [abs_add_le ((1 / 3) * ε ^ 2 - (2 / 27) * ε ^ 3)
        (r * (3 - 3 * ε + (2 / 3) * ε ^ 2 + 6 * r - 2 * ε * r + 2 * r ^ 2))]
    have hid : 1 / (2 * x) + x ^ 2 - (3 / 2 - (1 / 2) * ε) =
        (2 * x ^ 3 - 3 * x + 1 + ε * x) / (2 * x) := by field_simp [(by linarith : x ≠ 0)]; ring
    rw [hid, abs_div, abs_of_pos (by linarith : 0 < 2 * x), div_le_iff₀ (by linarith : 0 < 2 * x)]
    calc |2 * x ^ 3 - 3 * x + 1 + ε * x| ≤ 3 * ε ^ 2 := hnum_bd
      _ ≤ 2 * ε ^ 2 * (2 * x) := by
          have : (3 : ℝ) ≤ 4 * x := by linarith
          calc 3 * ε ^ 2 ≤ (4 * x) * ε ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg ε)
            _ = 2 * ε ^ 2 * (2 * x) := by ring
  have h_xy : |x / y - (1 + (1 / 6) * ε + (11 / 72) * ε ^ 2 + (247 / 1296) * ε ^ 3)| ≤
      4 * ε ^ 4 := by
    obtain ⟨R1, hR1⟩ : ∃ R1 : ℝ,
        R1 = 1 + (1 / 6) * ε + (11 / 72) * ε ^ 2 + (247 / 1296) * ε ^ 3 := ⟨_, rfl⟩
    have hR1_bd : 0 < R1 ∧ R1 ≤ 2 := ⟨by rw [hR1]; positivity,
      by rw [hR1]; linarith [eps_pow_le_400 hε0 hε 0, eps_pow_le_400 hε0 hε 1]⟩
    have hPQ : |p0 - q0 * R1| ≤ ε ^ 4 := by
      have hid : p0 - q0 * R1 = ε ^ 4 * (35 / 128 + (10729 / 62208) * ε +
          (91771 / 746496) * ε ^ 2 + (1062347 / 13436928) * ε ^ 3) := by rw [hp0, hq0, hR1]; ring
      rw [hid, abs_mul, abs_of_pos (pow_pos hε0 4), abs_of_pos (by positivity)]
      have h1 : 35 / 128 + (10729 / 62208) * ε + (91771 / 746496) * ε ^ 2 +
          (1062347 / 13436928) * ε ^ 3 ≤ 1 := by
        linarith [eps_pow_le_400 hε0 hε 0, eps_pow_le_400 hε0 hε 1]
      simpa using mul_le_mul_of_nonneg_left h1 (pow_nonneg hε0.le 4)
    have hnum : |x - y * R1| ≤ (3 / 2) * ε ^ 4 := by
      have : x - y * R1 = (p0 - q0 * R1) + (x - p0) + (-(y - q0)) * R1 := by ring
      rw [this]
      have h5 : ε ^ 5 ≤ (1 / 20) * ε ^ 4 := by
        have : ε ^ 5 = ε * ε ^ 4 := by ring
        nlinarith [pow_nonneg hε0.le 4]
      have h3 : |(-(y - q0)) * R1| ≤ 6 * ε ^ 5 := by
        rw [abs_mul, abs_neg, abs_of_pos hR1_bd.1]
        exact (mul_le_mul hy_br hR1_bd.2 hR1_bd.1.le (by positivity)).trans_eq (by ring)
      linarith [abs_add_le (p0 - q0 * R1 + (x - p0)) (-(y - q0) * R1),
        abs_add_le (p0 - q0 * R1) (x - p0), hx_br, h5, hPQ, h3, pow_pos hε0 4]
    rw [← hR1, show x / y - R1 = (x - y * R1) / y by field_simp [(by linarith : y ≠ 0)],
      abs_div, abs_of_pos (by linarith : 0 < y), div_le_iff₀ (by linarith : 0 < y)]
    calc |x - y * R1| ≤ (3 / 2) * ε ^ 4 := hnum
      _ ≤ 4 * ε ^ 4 * y := by
          have : (3 / 2 : ℝ) ≤ 4 * y := by linarith
          calc (3 / 2) * ε ^ 4 ≤ (4 * y) * ε ^ 4 :=
              mul_le_mul_of_nonneg_right this (pow_nonneg hε0.le 4)
            _ = 4 * ε ^ 4 * y := by ring
  exact ⟨h_veff, h_xy⟩

private theorem ds_dimless_rat_sqrt {ε y : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    (hy_br : |y - (1 - (1 / 2) * ε - (7 / 24) * ε ^ 2 - (5 / 16) * ε ^ 3 -
      (4301 / 10368) * ε ^ 4)| ≤ 3 * ε ^ 5) :
    |-y / (1 + y) - (-(1 / 2) + (1 / 8) * ε + (5 / 48) * ε ^ 2)| ≤ 2 * ε ^ 3 ∧
    |√((2 * y + 1) / (2 * y - 1)) - √3 * (1 + (1 / 3) * ε + (17 / 36) * ε ^ 2)| ≤ 9 * ε ^ 3 := by
  obtain ⟨q0, hq0⟩ : ∃ q0 : ℝ, q0 =
      1 - (1 / 2) * ε - (7 / 24) * ε ^ 2 - (5 / 16) * ε ^ 3 - (4301 / 10368) * ε ^ 4 := ⟨_, rfl⟩
  rw [← hq0] at hy_br
  have hq0_lo : (95 / 100 : ℝ) < q0 := by
    rw [hq0]; linarith [eps_pow_le_400 hε0 hε 0, eps_pow_le_400 hε0 hε 1, eps_pow_le_400 hε0 hε 2]
  have hy_lo : (9 / 10 : ℝ) < y := by linarith [(abs_le.mp hy_br).1, eps_pow_le_400 hε0 hε 3]
  have h53 : ε ^ 5 ≤ (1 / 400) * ε ^ 3 := by
    have h2 : ε ^ 2 ≤ 1 / 400 := eps_pow_le_400 hε0 hε 0
    have : ε ^ 5 = ε ^ 2 * ε ^ 3 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hε0.le 3)
  have h_rat : |-y / (1 + y) - (-(1 / 2) + (1 / 8) * ε + (5 / 48) * ε ^ 2)| ≤ 2 * ε ^ 3 := by
    obtain ⟨R2, hR2⟩ : ∃ R2 : ℝ, R2 = -(1 / 2) + (1 / 8) * ε + (5 / 48) * ε ^ 2 := ⟨_, rfl⟩
    have h1R2 : |1 + R2| ≤ 1 := by
      rw [hR2, abs_le]; constructor <;> linarith [eps_pow_le_400 hε0 hε 0, pow_pos hε0 2]
    have hQ : |-q0 - (1 + q0) * R2| ≤ ε ^ 3 := by
      have hid : -q0 - (1 + q0) * R2 = ε ^ 3 * (47 / 192 + (5741 / 20736) * ε +
          (7001 / 82944) * ε ^ 2 + (21505 / 497664) * ε ^ 3) := by rw [hq0, hR2]; ring
      rw [hid, abs_mul, abs_of_pos (pow_pos hε0 3), abs_of_pos (by positivity)]
      simpa using mul_le_mul_of_nonneg_left
        (show 47 / 192 + (5741 / 20736) * ε + (7001 / 82944) * ε ^ 2 +
          (21505 / 497664) * ε ^ 3 ≤ 1 by
          linarith [eps_pow_le_400 hε0 hε 0, eps_pow_le_400 hε0 hε 1]) (pow_nonneg hε0.le 3)
    have hnum : |-y - (1 + y) * R2| ≤ 2 * ε ^ 3 := by
      have : -y - (1 + y) * R2 = (-q0 - (1 + q0) * R2) + (-(y - q0)) * (1 + R2) := by ring
      rw [this]
      have h2 : |(-(y - q0)) * (1 + R2)| ≤ 3 * ε ^ 5 := by
        rw [abs_mul, abs_neg]
        simpa using mul_le_mul hy_br h1R2 (abs_nonneg _) (by positivity)
      linarith [abs_add_le (-q0 - (1 + q0) * R2) (-(y - q0) * (1 + R2)), pow_pos hε0 3]
    rw [← hR2, show -y / (1 + y) - R2 = (-y - (1 + y) * R2) / (1 + y) by
      field_simp [(by linarith : 1 + y ≠ 0)], abs_div, abs_of_pos (by linarith : 0 < 1 + y),
      div_le_iff₀ (by linarith : 0 < 1 + y)]
    calc |-y - (1 + y) * R2| ≤ 2 * ε ^ 3 := hnum
      _ ≤ 2 * ε ^ 3 * (1 + y) := by
          have : (1 : ℝ) ≤ 1 + y := by linarith
          simpa using mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * ε ^ 3)
  have h_sqrt : |√((2 * y + 1) / (2 * y - 1)) - √3 * (1 + (1 / 3) * ε + (17 / 36) * ε ^ 2)| ≤
      9 * ε ^ 3 := by
    obtain ⟨R3, hR3⟩ : ∃ R3 : ℝ, R3 = 1 + (1 / 3) * ε + (17 / 36) * ε ^ 2 := ⟨_, rfl⟩
    have hR3_bd : 1 ≤ R3 ∧ R3 ≤ 2 := ⟨by rw [hR3]; linarith [pow_pos hε0 2],
      by rw [hR3]; linarith [eps_pow_le_400 hε0 hε 0]⟩
    have hQ : |(2 * q0 + 1) - (2 * q0 - 1) * (3 * R3 ^ 2)| ≤ 6 * ε ^ 3 := by
      have hid : (2 * q0 + 1) - (2 * q0 - 1) * (3 * R3 ^ 2) = ε ^ 3 * (167 / 36 +
          (13043 / 2592) * ε + (12593 / 2592) * ε ^ 2 + (112217 / 31104) * ε ^ 3 +
          (28033 / 23328) * ε ^ 4 + (1242989 / 2239488) * ε ^ 5) := by rw [hq0, hR3]; ring
      rw [hid, abs_mul, abs_of_pos (pow_pos hε0 3), abs_of_pos (by positivity)]
      have h1 : 167 / 36 + (13043 / 2592) * ε + (12593 / 2592) * ε ^ 2 +
          (112217 / 31104) * ε ^ 3 + (28033 / 23328) * ε ^ 4 +
          (1242989 / 2239488) * ε ^ 5 ≤ 6 := by
        linarith [eps_pow_le_400 hε0 hε 0, eps_pow_le_400 hε0 hε 1,
          eps_pow_le_400 hε0 hε 2, eps_pow_le_400 hε0 hε 3]
      exact (mul_le_mul_of_nonneg_left h1 (pow_nonneg hε0.le 3)).trans_eq (by ring)
    have hnum : |(2 * y + 1) - (2 * y - 1) * (3 * R3 ^ 2)| ≤ 7 * ε ^ 3 := by
      have : (2 * y + 1) - (2 * y - 1) * (3 * R3 ^ 2) =
          ((2 * q0 + 1) - (2 * q0 - 1) * (3 * R3 ^ 2)) + 2 * (y - q0) * (1 - 3 * R3 ^ 2) := by
        ring
      rw [this]
      have h1 : |1 - 3 * R3 ^ 2| ≤ 12 := by
        rw [abs_le]; constructor <;> nlinarith [hR3_bd.1, hR3_bd.2]
      have h2 : |2 * (y - q0) * (1 - 3 * R3 ^ 2)| ≤ 72 * ε ^ 5 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hy_br (by norm_num)) h1 (abs_nonneg _)
          (by positivity)).trans_eq (by ring)
      linarith [abs_add_le ((2 * q0 + 1) - (2 * q0 - 1) * (3 * R3 ^ 2))
        (2 * (y - q0) * (1 - 3 * R3 ^ 2)), hQ, h2, h53, pow_pos hε0 3]
    have hsq_diff : |(2 * y + 1) / (2 * y - 1) - (√3 * R3) ^ 2| ≤ 9 * ε ^ 3 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num),
        show (2 * y + 1) / (2 * y - 1) - 3 * R3 ^ 2 =
          ((2 * y + 1) - (2 * y - 1) * (3 * R3 ^ 2)) / (2 * y - 1) by
          field_simp [(by linarith : 2 * y - 1 ≠ 0)],
        abs_div, abs_of_pos (by linarith : 0 < 2 * y - 1),
        div_le_iff₀ (by linarith : 0 < 2 * y - 1)]
      calc |(2 * y + 1) - (2 * y - 1) * (3 * R3 ^ 2)| ≤ 7 * ε ^ 3 := hnum
        _ ≤ 9 * ε ^ 3 * (2 * y - 1) := by
            have : (7 : ℝ) ≤ 9 * (2 * y - 1) := by linarith
            calc 7 * ε ^ 3 ≤ (9 * (2 * y - 1)) * ε ^ 3 :=
                mul_le_mul_of_nonneg_right this (pow_nonneg hε0.le 3)
              _ = 9 * ε ^ 3 * (2 * y - 1) := by ring
    have hsum_ge : 1 ≤ √((2 * y + 1) / (2 * y - 1)) + √3 * R3 := by
      have : 1 < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg ((2 * y + 1) / (2 * y - 1)), hR3_bd.1]
    have hfac : |√((2 * y + 1) / (2 * y - 1)) - √3 * R3| *
        (√((2 * y + 1) / (2 * y - 1)) + √3 * R3) =
        |(2 * y + 1) / (2 * y - 1) - (√3 * R3) ^ 2| := by
      rw [← abs_of_pos (by linarith : 0 < √((2 * y + 1) / (2 * y - 1)) + √3 * R3), ← abs_mul,
        show (√((2 * y + 1) / (2 * y - 1)) - √3 * R3) *
          (√((2 * y + 1) / (2 * y - 1)) + √3 * R3) =
          √((2 * y + 1) / (2 * y - 1)) ^ 2 - (√3 * R3) ^ 2 by ring,
        Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]
    rw [← hR3]
    calc |√((2 * y + 1) / (2 * y - 1)) - √3 * R3|
        ≤ |√((2 * y + 1) / (2 * y - 1)) - √3 * R3| *
            (√((2 * y + 1) / (2 * y - 1)) + √3 * R3) := by
            simpa using mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
      _ = |(2 * y + 1) / (2 * y - 1) - (√3 * R3) ^ 2| := hfac
      _ ≤ 9 * ε ^ 3 := hsq_diff
  exact ⟨h_rat, h_sqrt⟩

private theorem ds_dimless_xi {ε y : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    (hy_br : |y - (1 - (1 / 2) * ε - (7 / 24) * ε ^ 2 - (5 / 16) * ε ^ 3 -
      (4301 / 10368) * ε ^ 4)| ≤ 3 * ε ^ 5) :
    |-(1 + y) * (2 * y - 1) / ((1 - y) * (2 * y + 1)) -
      (-(4 / 3) / ε + 2 + (49 / 108) * ε + (907 / 1944) * ε ^ 2)| ≤ 42 * ε ^ 3 := by
  obtain ⟨q0, hq0⟩ : ∃ q0 : ℝ, q0 =
      1 - (1 / 2) * ε - (7 / 24) * ε ^ 2 - (5 / 16) * ε ^ 3 - (4301 / 10368) * ε ^ 4 := ⟨_, rfl⟩
  rw [← hq0] at hy_br
  have hq0_lo : (95 / 100 : ℝ) < q0 := by
    rw [hq0]; linarith [eps_pow_le_400 hε0 hε 0, eps_pow_le_400 hε0 hε 1, eps_pow_le_400 hε0 hε 2]
  have hy_lo : (9 / 10 : ℝ) < y := by linarith [(abs_le.mp hy_br).1, eps_pow_le_400 hε0 hε 3]
  have hq0_hi : q0 < 1 := by rw [hq0]; linarith [pow_pos hε0 2, pow_pos hε0 3, pow_pos hε0 4]
  have h1my : (49 / 100 : ℝ) * ε ≤ 1 - y := by
    have h5 : 3 * ε ^ 5 ≤ (1 / 100) * ε := by
      have : ε ^ 4 ≤ (1 / 20 : ℝ) ^ 4 := pow_le_pow_left₀ hε0.le hε 4
      have : ε ^ 5 = ε * ε ^ 4 := by ring
      nlinarith
    have hq_le : q0 ≤ 1 - (1 / 2) * ε := by
      rw [hq0]; linarith [pow_pos hε0 2, pow_pos hε0 3, pow_pos hε0 4]
    linarith [(abs_le.mp hy_br).2]
  obtain ⟨R4, hR4⟩ : ∃ R4 : ℝ,
      R4 = -(4 / 3) + 2 * ε + (49 / 108) * ε ^ 2 + (907 / 1944) * ε ^ 3 := ⟨_, rfl⟩
  have hR4_bd : |R4| ≤ 2 := by
    rw [hR4, abs_le]; constructor <;> linarith [eps_pow_le_400 hε0 hε 0, eps_pow_le_400 hε0 hε 1,
      pow_pos hε0 2, pow_pos hε0 3]
  have hQ : |-ε * (1 + q0) * (2 * q0 - 1) - (1 - q0) * (2 * q0 + 1) * R4| ≤ 2 * ε ^ 5 := by
    let P : ℝ := -(48139 / 31104) - (30077 / 373248) * ε + (2150413 / 6718464) * ε ^ 2 +
      (37288765 / 40310784) * ε ^ 3 + (433600265 / 483729408) * ε ^ 4 +
      (2310793969 / 5804752896) * ε ^ 5 + (16778231107 / 104485552128) * ε ^ 6
    have hid : -ε * (1 + q0) * (2 * q0 - 1) - (1 - q0) * (2 * q0 + 1) * R4 = ε ^ 5 * P := by
      dsimp [P]; rw [hq0, hR4]; ring
    have hP : |P| ≤ 2 := by
      dsimp [P]; rw [abs_le]; constructor <;>
        linarith [eps_pow_le_400 hε0 hε 0, eps_pow_le_400 hε0 hε 1, eps_pow_le_400 hε0 hε 2,
          eps_pow_le_400 hε0 hε 3, eps_pow_le_400 hε0 hε 4,
          pow_pos hε0 2, pow_pos hε0 3, pow_pos hε0 4, pow_pos hε0 5, pow_pos hε0 6]
    rw [hid, abs_mul, abs_of_pos (pow_pos hε0 5)]
    exact (mul_le_mul_of_nonneg_left hP (pow_nonneg hε0.le 5)).trans_eq (by ring)
  have hnum : |-ε * (1 + y) * (2 * y - 1) - (1 - y) * (2 * y + 1) * R4| ≤ 21 * ε ^ 5 := by
    have hid : -ε * (1 + y) * (2 * y - 1) - (1 - y) * (2 * y + 1) * R4 =
        (-ε * (1 + q0) * (2 * q0 - 1) - (1 - q0) * (2 * q0 + 1) * R4) +
          (-ε * (y - q0) * (2 * (y + q0) + 1) + (y - q0) * (2 * (y + q0) - 1) * R4) := by ring
    have hy_hi : y < 1 := by linarith
    have ht1 : |-ε * (y - q0) * (2 * (y + q0) + 1)| ≤ ε ^ 5 := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos hε0,
        abs_of_pos (by linarith : 0 < 2 * (y + q0) + 1)]
      have h5 : ε * |y - q0| * (2 * (y + q0) + 1) ≤ (1 / 20) * (3 * ε ^ 5) * 5 := by
        exact mul_le_mul (mul_le_mul hε hy_br (abs_nonneg _) (by norm_num)) (by linarith)
          (by linarith) (by positivity)
      linarith [pow_pos hε0 5]
    have ht2 : |(y - q0) * (2 * (y + q0) - 1) * R4| ≤ 18 * ε ^ 5 := by
      rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 2 * (y + q0) - 1)]
      have h3 : |y - q0| * (2 * (y + q0) - 1) * |R4| ≤ (3 * ε ^ 5) * 3 * 2 :=
        mul_le_mul (mul_le_mul hy_br (by linarith) (by linarith) (by positivity)) hR4_bd
          (abs_nonneg _) (by positivity)
      linarith
    rw [hid]; linarith [abs_add_le (-ε * (1 + q0) * (2 * q0 - 1) - (1 - q0) * (2 * q0 + 1) * R4)
        (-ε * (y - q0) * (2 * (y + q0) + 1) + (y - q0) * (2 * (y + q0) - 1) * R4),
      abs_add_le (-ε * (y - q0) * (2 * (y + q0) + 1)) ((y - q0) * (2 * (y + q0) - 1) * R4)]
  have hden_pos : 0 < ε * (1 - y) * (2 * y + 1) :=
    mul_pos (mul_pos hε0 (by linarith)) (by linarith)
  have hden_ge : (1 / 2 : ℝ) * ε ^ 2 ≤ ε * (1 - y) * (2 * y + 1) := by
    have h1 : (49 / 100 : ℝ) * ε ^ 2 ≤ ε * (1 - y) := by
      calc (49 / 100 : ℝ) * ε ^ 2 = ε * ((49 / 100) * ε) := by ring
        _ ≤ ε * (1 - y) := mul_le_mul_of_nonneg_left h1my hε0.le
    calc (1 / 2 : ℝ) * ε ^ 2 ≤ ((49 / 100) * ε ^ 2) * (2 * y + 1) := by
          have : (1 / 2 : ℝ) ≤ (49 / 100) * (2 * y + 1) := by linarith
          calc (1 / 2 : ℝ) * ε ^ 2 ≤ ((49 / 100) * (2 * y + 1)) * ε ^ 2 :=
              mul_le_mul_of_nonneg_right this (sq_nonneg ε)
            _ = ((49 / 100) * ε ^ 2) * (2 * y + 1) := by ring
      _ ≤ (ε * (1 - y)) * (2 * y + 1) := mul_le_mul_of_nonneg_right h1 (by linarith)
  have hrew : -(1 + y) * (2 * y - 1) / ((1 - y) * (2 * y + 1)) -
      (-(4 / 3) / ε + 2 + (49 / 108) * ε + (907 / 1944) * ε ^ 2) =
      (-ε * (1 + y) * (2 * y - 1) - (1 - y) * (2 * y + 1) * R4) /
        (ε * (1 - y) * (2 * y + 1)) := by
    rw [hR4]; field_simp [hε0.ne', (by linarith : 1 - y ≠ 0), (by linarith : 2 * y + 1 ≠ 0)]
  rw [hrew, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  calc |-ε * (1 + y) * (2 * y - 1) - (1 - y) * (2 * y + 1) * R4| ≤ 21 * ε ^ 5 := hnum
    _ = 42 * ε ^ 3 * ((1 / 2) * ε ^ 2) := by ring
    _ ≤ 42 * ε ^ 3 * (ε * (1 - y) * (2 * y + 1)) :=
        mul_le_mul_of_nonneg_left hden_ge (by positivity)

/-- Combined dimensionless algebraic bounds for `x = t r_M` and `y = x √x` when `0 < ε ≤ 1/20`. -/
private theorem ds_crit_dimless_bounds {ε x y : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    (hx_br : |x - (1 - (1 / 3) * ε - (2 / 9) * ε ^ 2 - (20 / 81) * ε ^ 3 - (1 / 3) * ε ^ 4)| ≤
      ε ^ 5)
    (hy_br : |y - (1 - (1 / 2) * ε - (7 / 24) * ε ^ 2 - (5 / 16) * ε ^ 3 -
      (4301 / 10368) * ε ^ 4)| ≤ 3 * ε ^ 5) :
    |1 / (2 * x) + x ^ 2 - (3 / 2 - (1 / 2) * ε)| ≤ 2 * ε ^ 2 ∧
    |x / y - (1 + (1 / 6) * ε + (11 / 72) * ε ^ 2 + (247 / 1296) * ε ^ 3)| ≤ 4 * ε ^ 4 ∧
    |-y / (1 + y) - (-(1 / 2) + (1 / 8) * ε + (5 / 48) * ε ^ 2)| ≤ 2 * ε ^ 3 ∧
    |√((2 * y + 1) / (2 * y - 1)) - √3 * (1 + (1 / 3) * ε + (17 / 36) * ε ^ 2)| ≤ 9 * ε ^ 3 ∧
    |-(1 + y) * (2 * y - 1) / ((1 - y) * (2 * y + 1)) -
      (-(4 / 3) / ε + 2 + (49 / 108) * ε + (907 / 1944) * ε ^ 2)| ≤ 42 * ε ^ 3 :=
  let ⟨h1, h2⟩ := ds_dimless_veff_xy hε0 hε hx_br hy_br
  let ⟨h3, h4⟩ := ds_dimless_rat_sqrt hε0 hε hy_br
  ⟨h1, h2, h3, h4, ds_dimless_xi hε0 hε hy_br⟩

/-- Four-term asymptotic expansion `(1497)` `M_exp` of `r_M(λ)` as `λ → 0+`. -/
theorem rMax_ds_asymptotic {ℓ k : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) :
    (fun lam ↦ rMax_ds ℓ k lam - ((k / (2 * lam)) ^ ((1 : ℝ) / 3) - ℓ ^ 2 / (3 * k) -
      (2 : ℝ) ^ ((4 : ℝ) / 3) * ℓ ^ 4 / (9 * k ^ ((7 : ℝ) / 3)) * lam ^ ((1 : ℝ) / 3) -
      (20 / 81) * ((2 : ℝ) ^ ((2 : ℝ) / 3) * ℓ ^ 6 / k ^ ((11 : ℝ) / 3)) *
        lam ^ ((2 : ℝ) / 3))) =O[𝓝[>] 0] id := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * ℓ ^ 8 / k ^ 5, Filter.Eventually.mono (Filter.Eventually.and
    (self_mem_nhdsWithin : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < lam)
    (eps_small_eventually hℓ hk (by norm_num : (0 : ℝ) < 1 / 20))) fun lam ⟨hlam, heps⟩ ↦ ?_⟩
  let t := (2 * lam / k) ^ ((1 : ℝ) / 3); let ε := t * (ℓ ^ 2 / k)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have hε0 : 0 < ε := by positivity
  obtain ⟨_, _, _, hx_br, _⟩ := xyMax_ds_bracket hℓ hk hlam heps
  obtain ⟨h1, h2, h3, h4, _, _⟩ := eps_rpow_identities (ℓ := ℓ) hk hlam
  have h24 : (2 : ℝ) ^ ((4 : ℝ) / 3) = 2 * (2 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [show (4 : ℝ) / 3 = 1 + 1 / 3 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
  have hrew : rMax_ds ℓ k lam - ((k / (2 * lam)) ^ ((1 : ℝ) / 3) - ℓ ^ 2 / (3 * k) -
      (2 : ℝ) ^ ((4 : ℝ) / 3) * ℓ ^ 4 / (9 * k ^ ((7 : ℝ) / 3)) * lam ^ ((1 : ℝ) / 3) -
      (20 / 81) * ((2 : ℝ) ^ ((2 : ℝ) / 3) * ℓ ^ 6 / k ^ ((11 : ℝ) / 3)) * lam ^ ((2 : ℝ) / 3)) =
      (t * rMax_ds ℓ k lam - (1 - (1 / 3) * ε - (2 / 9) * ε ^ 2 - (20 / 81) * ε ^ 3)) / t := by
    rw [← h1, h24, show ℓ ^ 2 / (3 * k) = (1 / 3) * (ε / t) by rw [h2]; ring,
      show 2 * (2 : ℝ) ^ ((1 : ℝ) / 3) * ℓ ^ 4 / (9 * k ^ ((7 : ℝ) / 3)) * lam ^ ((1 : ℝ) / 3) =
        (2 / 9) * (ε ^ 2 / t) by rw [h3]; ring,
      show (20 / 81) * ((2 : ℝ) ^ ((2 : ℝ) / 3) * ℓ ^ 6 / k ^ ((11 : ℝ) / 3)) *
        lam ^ ((2 : ℝ) / 3) = (20 / 81) * (ε ^ 3 / t) by rw [h4]; ring]
    field_simp [ht_pos.ne']; ring
  have hnum : |t * rMax_ds ℓ k lam - (1 - (1 / 3) * ε - (2 / 9) * ε ^ 2 - (20 / 81) * ε ^ 3)| ≤
      ε ^ 4 := by
    have h5 : ε ^ 5 ≤ (1 / 20) * ε ^ 4 := by nlinarith [pow_pos hε0 4]
    rw [abs_le]; constructor <;> linarith [(abs_le.mp hx_br).1, (abs_le.mp hx_br).2, pow_pos hε0 4]
  have ht3 : t ^ 3 = 2 * lam / k := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos hlam, hrew, abs_div, abs_of_pos ht_pos]
  exact (div_le_div_of_nonneg_right hnum ht_pos.le).trans_eq (by
    dsimp only [ε]
    rw [show (t * (ℓ ^ 2 / k)) ^ 4 / t = t ^ 3 * (ℓ ^ 8 / k ^ 4) by
      field_simp [ht_pos.ne', hk.ne'], ht3]
    field_simp [hk.ne'])

/-- Two-term asymptotic expansion `(1501)` of `V_eff_ds(r_M(λ))` as `λ → 0+`. -/
theorem V_eff_ds_rMax_asymptotic {ℓ k : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) :
    (fun lam ↦ V_eff_ds ℓ k lam (rMax_ds ℓ k lam) -
      (-3 * (k / 2) ^ ((2 : ℝ) / 3) * lam ^ ((1 : ℝ) / 3) +
        (ℓ ^ 2 / 2) * (2 / k) ^ ((2 : ℝ) / 3) * lam ^ ((2 : ℝ) / 3))) =O[𝓝[>] 0] id := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 * ℓ ^ 4 / k ^ 2, Filter.Eventually.mono (Filter.Eventually.and
    (self_mem_nhdsWithin : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < lam)
    (eps_small_eventually hℓ hk (by norm_num : (0 : ℝ) < 1 / 20))) fun lam ⟨hlam, heps⟩ ↦ ?_⟩
  let t := (2 * lam / k) ^ ((1 : ℝ) / 3); let ε := t * (ℓ ^ 2 / k); let x := t * rMax_ds ℓ k lam
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have hε0 : 0 < ε := by positivity
  obtain ⟨hbound, hx_gt, _, hx_br, hy_br⟩ := xyMax_ds_bracket hℓ hk hlam heps
  have hveff := (ds_crit_dimless_bounds hε0 heps hx_br hy_br).1
  have hrM_pos : 0 < rMax_ds ℓ k lam := (rMin_ds_pos_and_lt_rMax hℓ hk hlam hbound).1.trans
    (rMin_ds_pos_and_lt_rMax hℓ hk hlam hbound).2
  have ht3 : t ^ 3 = 2 * lam / k := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hV : V_eff_ds ℓ k lam (rMax_ds ℓ k lam) = -k * t * (1 / (2 * x) + x ^ 2) := by
    rw [V_eff_ds_at_crit_eq hrM_pos.ne' (crit_ds_eq_zero_rMin_rMax hℓ hk hlam hbound).2.1,
      show 2 * lam = k * t ^ 3 by rw [ht3]; field_simp [hk.ne']]
    dsimp only [x]; field_simp [ht_pos.ne', hrM_pos.ne']; ring
  have hk1 : k * t * (3 / 2) = 3 * (k / 2) ^ ((2 : ℝ) / 3) * lam ^ ((1 : ℝ) / 3) := by
    dsimp [t]; rw [Real.div_rpow (by positivity) hk.le, Real.mul_rpow (by norm_num) hlam.le,
      Real.div_rpow hk.le (by norm_num)]
    have hk23 : k = k ^ ((2 : ℝ) / 3) * k ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_add hk]; norm_num
    have h2 : (2 : ℝ) = (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    have hk13 : k ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hk _).ne'
    have h23 : (2 : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    calc k * ((2 : ℝ) ^ ((1 : ℝ) / 3) * lam ^ ((1 : ℝ) / 3) / k ^ ((1 : ℝ) / 3)) * (3 / 2)
        = (k ^ ((2 : ℝ) / 3) * k ^ ((1 : ℝ) / 3)) * ((2 : ℝ) ^ ((1 : ℝ) / 3) *
            lam ^ ((1 : ℝ) / 3) / k ^ ((1 : ℝ) / 3)) *
          (3 / ((2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3))) := by rw [← hk23, ← h2]
      _ = 3 * (k ^ ((2 : ℝ) / 3) / (2 : ℝ) ^ ((2 : ℝ) / 3)) * lam ^ ((1 : ℝ) / 3) := by
          field_simp [hk13, h23, (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)
            ((1 : ℝ) / 3)).ne']
  have hk2 : k * t * ((1 / 2) * ε) =
      (ℓ ^ 2 / 2) * (2 / k) ^ ((2 : ℝ) / 3) * lam ^ ((2 : ℝ) / 3) := by
    have hsq_t : t ^ 2 = (2 / k) ^ ((2 : ℝ) / 3) * lam ^ ((2 : ℝ) / 3) := by
      dsimp only [t]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (1 : ℝ) / 3 * (2 : ℕ) = 2 / 3 by norm_num,
        show 2 * lam / k = (2 / k) * lam by ring, Real.mul_rpow (by positivity) hlam.le]
    have h1 : k * t * ((1 / 2) * ε) = (ℓ ^ 2 / 2) * t ^ 2 := by
      dsimp only [ε]; field_simp [hk.ne']
    rw [h1, hsq_t]; ring
  have hneg1 : -3 * (k / 2) ^ ((2 : ℝ) / 3) * lam ^ ((1 : ℝ) / 3) = -(k * t * (3 / 2)) := by
    linarith [hk1]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos hlam, hV, hneg1, ← hk2,
    show -k * t * (1 / (2 * x) + x ^ 2) - (-(k * t * (3 / 2)) + k * t * ((1 / 2) * ε)) =
      -(k * t) * (1 / (2 * x) + x ^ 2 - (3 / 2 - (1 / 2) * ε)) by ring,
    abs_mul, abs_neg, abs_of_pos (by positivity : 0 < k * t)]
  exact (mul_le_mul_of_nonneg_left hveff (by positivity)).trans_eq (by
    dsimp only [ε]; rw [show k * t * (2 * (t * (ℓ ^ 2 / k)) ^ 2) =
      2 * k * t ^ 3 * (ℓ ^ 4 / k ^ 2) by ring, ht3]; field_simp [hk.ne']; ring)

private theorem crit_roots_in_xy {ℓ k lam : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lam)
    (hbound : lam < 27 * k ^ 4 / (512 * ℓ ^ 6)) :
    let t := (2 * lam / k) ^ ((1 : ℝ) / 3)
    let x := t * rMax_ds ℓ k lam
    let y := x * √x
    t * rCrit1_ds ℓ k lam = x / y - x ∧
    t * rCrit0_ds ℓ k lam = -(x / y + x) ∧
    rMax_ds ℓ k lam / rCrit0_ds ℓ k lam = -y / (1 + y) ∧
    (rMax_ds ℓ k lam + |rCrit0_ds ℓ k lam|) / (rMax_ds ℓ k lam - rCrit1_ds ℓ k lam) =
      (2 * y + 1) / (2 * y - 1) ∧
    -(|rCrit0_ds ℓ k lam| * (rMax_ds ℓ k lam - rCrit1_ds ℓ k lam)) /
      (rCrit1_ds ℓ k lam * (rMax_ds ℓ k lam + |rCrit0_ds ℓ k lam|)) =
      -(1 + y) * (2 * y - 1) / ((1 - y) * (2 * y + 1)) := by
  intro t x y
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have hrM_pos : 0 < rMax_ds ℓ k lam := (rMin_ds_pos_and_lt_rMax hℓ hk hlam hbound).1.trans
    (rMin_ds_pos_and_lt_rMax hℓ hk hlam hbound).2
  have hx_pos : 0 < x := mul_pos ht_pos hrM_pos
  have hy_pos : 0 < y := mul_pos hx_pos (Real.sqrt_pos.mpr hx_pos)
  have ht3 : t ^ 3 = 2 * lam / k := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hsq : t * √(k / (2 * lam * rMax_ds ℓ k lam)) = x / y := by
    have h1 : k / (2 * lam * rMax_ds ℓ k lam) = 1 / (t ^ 2 * x) := by
      dsimp only [x]; rw [show 2 * lam = k * t ^ 3 by rw [ht3]; field_simp [hk.ne']]
      field_simp [hk.ne', ht_pos.ne', hrM_pos.ne']
    rw [h1, Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_mul (sq_nonneg t),
      Real.sqrt_sq ht_pos.le]
    dsimp only [y]; field_simp [ht_pos.ne', hx_pos.ne', (Real.sqrt_pos.mpr hx_pos).ne']
  have h1 : t * rCrit1_ds ℓ k lam = x / y - x := by rw [rCrit1_ds_apply]; linarith
  have h0 : t * rCrit0_ds ℓ k lam = -(x / y + x) := by rw [rCrit0_ds_apply]; linarith
  have hr0_neg := (Q_ds_critical_factorization hℓ hk hlam hbound).1
  have hr1_pos := (Q_ds_critical_factorization hℓ hk hlam hbound).2.1
  have hr1_lt := (Q_ds_critical_factorization hℓ hk hlam hbound).2.2.1
  have h1my_ne : 1 - y ≠ 0 := by
    intro he; have : t * rCrit1_ds ℓ k lam = 0 := by rw [h1, show y = 1 by linarith]; simp
    linarith [mul_pos ht_pos hr1_pos]
  have h2y1_ne : 2 * y - 1 ≠ 0 := by
    intro he; have : t * (rMax_ds ℓ k lam - rCrit1_ds ℓ k lam) = 0 := by
      rw [mul_sub, h1, show y = 1 / 2 by linarith]; ring
    linarith [mul_pos ht_pos (sub_pos.mpr hr1_lt)]
  have h0abs : t * |rCrit0_ds ℓ k lam| = x / y + x := by rw [abs_of_neg hr0_neg]; linarith
  refine ⟨h1, h0, ?_, ?_, ?_⟩
  · rw [show rMax_ds ℓ k lam / rCrit0_ds ℓ k lam = x / (t * rCrit0_ds ℓ k lam) by
      dsimp only [x]; field_simp [ht_pos.ne', hr0_neg.ne], h0]
    field_simp [hx_pos.ne', hy_pos.ne', (by linarith : 1 + y ≠ 0)]
  · rw [show (rMax_ds ℓ k lam + |rCrit0_ds ℓ k lam|) / (rMax_ds ℓ k lam - rCrit1_ds ℓ k lam) =
      (x + t * |rCrit0_ds ℓ k lam|) / (x - t * rCrit1_ds ℓ k lam) by
      dsimp only [x]; field_simp [ht_pos.ne', (sub_pos.mpr hr1_lt).ne'], h0abs, h1]
    field_simp [hx_pos.ne', hy_pos.ne', h2y1_ne]; ring
  · rw [show -(|rCrit0_ds ℓ k lam| * (rMax_ds ℓ k lam - rCrit1_ds ℓ k lam)) /
      (rCrit1_ds ℓ k lam * (rMax_ds ℓ k lam + |rCrit0_ds ℓ k lam|)) =
      -(t * |rCrit0_ds ℓ k lam| * (x - t * rCrit1_ds ℓ k lam)) /
      ((t * rCrit1_ds ℓ k lam) * (x + t * |rCrit0_ds ℓ k lam|)) by
      dsimp only [x]; field_simp [ht_pos.ne', hr1_pos.ne',
        (by linarith [abs_nonneg (rCrit0_ds ℓ k lam)] : rMax_ds ℓ k lam + |rCrit0_ds ℓ k lam| ≠ 0)],
      h0abs, h1]
    field_simp [hx_pos.ne', hy_pos.ne', h1my_ne, (by linarith : 2 * y + 1 ≠ 0)]; ring

/-- Three-term asymptotic expansion `(1509)` of `rCrit1_ds` as `λ → 0+`. -/
theorem rCrit1_ds_asymptotic {ℓ k : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) :
    (fun lam ↦ rCrit1_ds ℓ k lam - (ℓ ^ 2 / (2 * k) +
      (3 / 8) * ((2 : ℝ) ^ ((1 : ℝ) / 3) * ℓ ^ 4 / k ^ ((7 : ℝ) / 3)) * lam ^ ((1 : ℝ) / 3) +
      (7 / 16) * ((2 : ℝ) ^ ((2 : ℝ) / 3) * ℓ ^ 6 / k ^ ((11 : ℝ) / 3)) *
        lam ^ ((2 : ℝ) / 3))) =O[𝓝[>] 0] id := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨10 * ℓ ^ 8 / k ^ 5, Filter.Eventually.mono (Filter.Eventually.and
    (self_mem_nhdsWithin : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < lam)
    (eps_small_eventually hℓ hk (by norm_num : (0 : ℝ) < 1 / 20))) fun lam ⟨hlam, heps⟩ ↦ ?_⟩
  let t := (2 * lam / k) ^ ((1 : ℝ) / 3); let ε := t * (ℓ ^ 2 / k)
  let x := t * rMax_ds ℓ k lam; let y := x * √x
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have hε0 : 0 < ε := by positivity
  obtain ⟨hbound, _, _, hx_br, hy_br⟩ := xyMax_ds_bracket hℓ hk hlam heps
  have hxy := (ds_crit_dimless_bounds hε0 heps hx_br hy_br).2.1
  have hr1 := (crit_roots_in_xy hℓ hk hlam hbound).1
  obtain ⟨_, h2, h3, h4, _, _⟩ := eps_rpow_identities (ℓ := ℓ) hk hlam
  have hrew : rCrit1_ds ℓ k lam - (ℓ ^ 2 / (2 * k) +
      (3 / 8) * ((2 : ℝ) ^ ((1 : ℝ) / 3) * ℓ ^ 4 / k ^ ((7 : ℝ) / 3)) * lam ^ ((1 : ℝ) / 3) +
      (7 / 16) * ((2 : ℝ) ^ ((2 : ℝ) / 3) * ℓ ^ 6 / k ^ ((11 : ℝ) / 3)) * lam ^ ((2 : ℝ) / 3)) =
      ((x / y - (1 + (1 / 6) * ε + (11 / 72) * ε ^ 2 + (247 / 1296) * ε ^ 3)) -
        (x - (1 - (1 / 3) * ε - (2 / 9) * ε ^ 2 - (20 / 81) * ε ^ 3))) / t := by
    have he2 : ℓ ^ 2 / (2 * k) = (1 / 2) * (ε / t) := by dsimp only [ε, t]; rw [h2]; ring
    have he3 : (3 / 8) * ((2 : ℝ) ^ ((1 : ℝ) / 3) * ℓ ^ 4 / k ^ ((7 : ℝ) / 3)) *
        lam ^ ((1 : ℝ) / 3) = (3 / 8) * (ε ^ 2 / t) := by dsimp only [ε, t]; rw [h3]; ring
    have he4 : (7 / 16) * ((2 : ℝ) ^ ((2 : ℝ) / 3) * ℓ ^ 6 / k ^ ((11 : ℝ) / 3)) *
        lam ^ ((2 : ℝ) / 3) = (7 / 16) * (ε ^ 3 / t) := by dsimp only [ε, t]; rw [h4]; ring
    rw [he2, he3, he4]
    have htr1 : rCrit1_ds ℓ k lam = (x / y - x) / t := by
      rw [eq_div_iff ht_pos.ne', mul_comm]; exact hr1
    rw [htr1]; field_simp [ht_pos.ne']; ring
  have hx4 : |x - (1 - (1 / 3) * ε - (2 / 9) * ε ^ 2 - (20 / 81) * ε ^ 3)| ≤ ε ^ 4 := by
    have h5 : ε ^ 5 ≤ (1 / 20) * ε ^ 4 := by
      have : ε ^ 5 = ε * ε ^ 4 := by ring
      nlinarith [pow_nonneg hε0.le 4]
    rw [abs_le]; constructor <;> linarith [(abs_le.mp hx_br).1, (abs_le.mp hx_br).2, pow_pos hε0 4]
  have ht3 : t ^ 3 = 2 * lam / k := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have h5e : |(x / y - (1 + (1 / 6) * ε + (11 / 72) * ε ^ 2 + (247 / 1296) * ε ^ 3)) -
      (x - (1 - (1 / 3) * ε - (2 / 9) * ε ^ 2 - (20 / 81) * ε ^ 3))| ≤ 5 * ε ^ 4 := by
    have := abs_sub_le (x / y - (1 + (1 / 6) * ε + (11 / 72) * ε ^ 2 + (247 / 1296) * ε ^ 3)) 0
      (x - (1 - (1 / 3) * ε - (2 / 9) * ε ^ 2 - (20 / 81) * ε ^ 3))
    rw [sub_zero, zero_sub, abs_neg] at this; linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos hlam, hrew, abs_div, abs_of_pos ht_pos]
  exact (div_le_div_of_nonneg_right h5e ht_pos.le).trans_eq (by
    dsimp only [ε]
    rw [show 5 * (t * (ℓ ^ 2 / k)) ^ 4 / t = 5 * t ^ 3 * (ℓ ^ 8 / k ^ 4) by
      field_simp [ht_pos.ne', hk.ne'], ht3]
    field_simp [hk.ne']; ring)

/-- Repaired four-term asymptotic expansion `(1513)` of `rCrit0_ds` (`+(5/72)`, `+(73/1296)`). -/
theorem rCrit0_ds_asymptotic {ℓ k : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) :
    (fun lam ↦ rCrit0_ds ℓ k lam - (-(2 : ℝ) ^ ((2 : ℝ) / 3) * (k / lam) ^ ((1 : ℝ) / 3) +
      ℓ ^ 2 / (6 * k) +
      (5 / 72) * ((2 : ℝ) ^ ((1 : ℝ) / 3) * ℓ ^ 4 / k ^ ((7 : ℝ) / 3)) * lam ^ ((1 : ℝ) / 3) +
      (73 / 1296) * ((2 : ℝ) ^ ((2 : ℝ) / 3) * ℓ ^ 6 / k ^ ((11 : ℝ) / 3)) *
        lam ^ ((2 : ℝ) / 3))) =O[𝓝[>] 0] id := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨10 * ℓ ^ 8 / k ^ 5, Filter.Eventually.mono (Filter.Eventually.and
    (self_mem_nhdsWithin : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < lam)
    (eps_small_eventually hℓ hk (by norm_num : (0 : ℝ) < 1 / 20))) fun lam ⟨hlam, heps⟩ ↦ ?_⟩
  let t := (2 * lam / k) ^ ((1 : ℝ) / 3); let ε := t * (ℓ ^ 2 / k)
  let x := t * rMax_ds ℓ k lam; let y := x * √x
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have hε0 : 0 < ε := by positivity
  obtain ⟨hbound, _, _, hx_br, hy_br⟩ := xyMax_ds_bracket hℓ hk hlam heps
  have hxy := (ds_crit_dimless_bounds hε0 heps hx_br hy_br).2.1
  have hr0 := (crit_roots_in_xy hℓ hk hlam hbound).2.1
  obtain ⟨h1, h2, h3, h4, _, _⟩ := eps_rpow_identities (ℓ := ℓ) hk hlam
  have hlead : (2 : ℝ) ^ ((2 : ℝ) / 3) * (k / lam) ^ ((1 : ℝ) / 3) = 2 / t := by
    have h1' : 1 / t = (k / (2 * lam)) ^ ((1 : ℝ) / 3) := h1
    have hdiv : (k / (2 * lam)) ^ ((1 : ℝ) / 3) =
        (k / lam) ^ ((1 : ℝ) / 3) / (2 : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [show k / (2 * lam) = (k / lam) / 2 by ring,
        Real.div_rpow (by positivity : 0 ≤ k / lam) (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show 2 / t = 2 * (1 / t) by ring, h1', hdiv]
    have h2e : (2 : ℝ) = (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    have h21 : (2 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    calc (2 : ℝ) ^ ((2 : ℝ) / 3) * (k / lam) ^ ((1 : ℝ) / 3)
        = (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) *
            ((k / lam) ^ ((1 : ℝ) / 3) / (2 : ℝ) ^ ((1 : ℝ) / 3)) := by field_simp [h21]
      _ = 2 * ((k / lam) ^ ((1 : ℝ) / 3) / (2 : ℝ) ^ ((1 : ℝ) / 3)) := by rw [← h2e]
  have hrew : rCrit0_ds ℓ k lam - (-(2 : ℝ) ^ ((2 : ℝ) / 3) * (k / lam) ^ ((1 : ℝ) / 3) +
      ℓ ^ 2 / (6 * k) +
      (5 / 72) * ((2 : ℝ) ^ ((1 : ℝ) / 3) * ℓ ^ 4 / k ^ ((7 : ℝ) / 3)) * lam ^ ((1 : ℝ) / 3) +
      (73 / 1296) * ((2 : ℝ) ^ ((2 : ℝ) / 3) * ℓ ^ 6 / k ^ ((11 : ℝ) / 3)) *
        lam ^ ((2 : ℝ) / 3)) =
      (-((x / y - (1 + (1 / 6) * ε + (11 / 72) * ε ^ 2 + (247 / 1296) * ε ^ 3)) +
        (x - (1 - (1 / 3) * ε - (2 / 9) * ε ^ 2 - (20 / 81) * ε ^ 3)))) / t := by
    have he2 : ℓ ^ 2 / (6 * k) = (1 / 6) * (ε / t) := by dsimp only [ε, t]; rw [h2]; ring
    have he3 : (5 / 72) * ((2 : ℝ) ^ ((1 : ℝ) / 3) * ℓ ^ 4 / k ^ ((7 : ℝ) / 3)) *
        lam ^ ((1 : ℝ) / 3) = (5 / 72) * (ε ^ 2 / t) := by dsimp only [ε, t]; rw [h3]; ring
    have he4 : (73 / 1296) * ((2 : ℝ) ^ ((2 : ℝ) / 3) * ℓ ^ 6 / k ^ ((11 : ℝ) / 3)) *
        lam ^ ((2 : ℝ) / 3) = (73 / 1296) * (ε ^ 3 / t) := by dsimp only [ε, t]; rw [h4]; ring
    have htr0 : rCrit0_ds ℓ k lam = -(x / y + x) / t := by
      rw [eq_div_iff ht_pos.ne', mul_comm]; exact hr0
    rw [show -(2 : ℝ) ^ ((2 : ℝ) / 3) * (k / lam) ^ ((1 : ℝ) / 3) = -(2 / t) by linarith,
      he2, he3, he4, htr0]
    field_simp [ht_pos.ne']; ring
  have hx4 : |x - (1 - (1 / 3) * ε - (2 / 9) * ε ^ 2 - (20 / 81) * ε ^ 3)| ≤ ε ^ 4 := by
    have h5 : ε ^ 5 ≤ (1 / 20) * ε ^ 4 := by
      have : ε ^ 5 = ε * ε ^ 4 := by ring
      nlinarith [pow_nonneg hε0.le 4]
    rw [abs_le]; constructor <;> linarith [(abs_le.mp hx_br).1, (abs_le.mp hx_br).2, pow_pos hε0 4]
  have ht3 : t ^ 3 = 2 * lam / k := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have h5e : |(x / y - (1 + (1 / 6) * ε + (11 / 72) * ε ^ 2 + (247 / 1296) * ε ^ 3)) +
      (x - (1 - (1 / 3) * ε - (2 / 9) * ε ^ 2 - (20 / 81) * ε ^ 3))| ≤ 5 * ε ^ 4 := by
    linarith [abs_add_le (x / y - (1 + (1 / 6) * ε + (11 / 72) * ε ^ 2 + (247 / 1296) * ε ^ 3))
      (x - (1 - (1 / 3) * ε - (2 / 9) * ε ^ 2 - (20 / 81) * ε ^ 3))]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos hlam, hrew, abs_div, abs_neg,
    abs_of_pos ht_pos]
  exact (div_le_div_of_nonneg_right h5e ht_pos.le).trans_eq (by
    dsimp only [ε]
    rw [show 5 * (t * (ℓ ^ 2 / k)) ^ 4 / t = 5 * t ^ 3 * (ℓ ^ 8 / k ^ 4) by
      field_simp [ht_pos.ne', hk.ne'], ht3]
    field_simp [hk.ne']; ring)

/-- Refutation of erratum `(1513)` (`-1/216`, `-5/3888` vs true `+5/72`, `+73/1296`). -/
theorem erratum_rCrit0_ds_asymptotic {ℓ k : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) :
    ¬ ((fun lam ↦ rCrit0_ds ℓ k lam - (-(2 : ℝ) ^ ((2 : ℝ) / 3) * (k / lam) ^ ((1 : ℝ) / 3) +
      ℓ ^ 2 / (6 * k) -
      ((2 : ℝ) ^ ((1 : ℝ) / 3) * ℓ ^ 4 / (216 * k ^ ((7 : ℝ) / 3))) * lam ^ ((1 : ℝ) / 3) -
      (5 / 3888) * ((2 : ℝ) ^ ((2 : ℝ) / 3) * ℓ ^ 6 / k ^ ((11 : ℝ) / 3)) *
        lam ^ ((2 : ℝ) / 3))) =O[𝓝[>] 0] id) :=
  not_isBigO_of_rpow_erratum
    (a := -((2 / 27) * ((2 : ℝ) ^ ((1 : ℝ) / 3) * ℓ ^ 4 / k ^ ((7 : ℝ) / 3))))
    (b := -((14 / 243) * ((2 : ℝ) ^ ((2 : ℝ) / 3) * ℓ ^ 6 / k ^ ((11 : ℝ) / 3))))
    (Or.inl (neg_ne_zero.mpr (by positivity)))
    (rCrit0_ds_asymptotic hℓ hk) fun _ _ ↦ by ring

/-- Repaired expansion `(1517)` of `r_M / r₀` (`+(5/48)` vs paper `+(53/432)`). -/
theorem rMax_div_rCrit0_asymptotic {ℓ k : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) :
    (fun lam ↦ rMax_ds ℓ k lam / rCrit0_ds ℓ k lam - (-(1 / 2) +
      ((2 : ℝ) ^ ((1 : ℝ) / 3) * ℓ ^ 2 / (8 * k ^ ((4 : ℝ) / 3))) * lam ^ ((1 : ℝ) / 3) +
      (5 / 48) * ((2 : ℝ) ^ ((2 : ℝ) / 3) * ℓ ^ 4 / k ^ ((8 : ℝ) / 3)) *
        lam ^ ((2 : ℝ) / 3))) =O[𝓝[>] 0] id := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 * ℓ ^ 6 / k ^ 4, Filter.Eventually.mono (Filter.Eventually.and
    (self_mem_nhdsWithin : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < lam)
    (eps_small_eventually hℓ hk (by norm_num : (0 : ℝ) < 1 / 20))) fun lam ⟨hlam, heps⟩ ↦ ?_⟩
  let t := (2 * lam / k) ^ ((1 : ℝ) / 3); let ε := t * (ℓ ^ 2 / k)
  obtain ⟨hbound, _, _, hx_br, hy_br⟩ := xyMax_ds_bracket hℓ hk hlam heps
  have hrat := (ds_crit_dimless_bounds (by positivity) heps hx_br hy_br).2.2.1
  have hr := (crit_roots_in_xy hℓ hk hlam hbound).2.2.1
  obtain ⟨_, _, _, _, h5, h6⟩ := eps_rpow_identities (ℓ := ℓ) hk hlam
  have ht3 : t ^ 3 = 2 * lam / k := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have he5 : (2 : ℝ) ^ ((1 : ℝ) / 3) * ℓ ^ 2 / (8 * k ^ ((4 : ℝ) / 3)) * lam ^ ((1 : ℝ) / 3) =
      (1 / 8) * ε := by dsimp only [ε, t]; rw [h5]; ring
  have he6 : (5 / 48) * ((2 : ℝ) ^ ((2 : ℝ) / 3) * ℓ ^ 4 / k ^ ((8 : ℝ) / 3)) *
      lam ^ ((2 : ℝ) / 3) = (5 / 48) * ε ^ 2 := by dsimp only [ε, t]; rw [h6]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos hlam, hr, he5, he6]
  exact hrat.trans_eq (by
    change 2 * ε ^ 3 = 4 * ℓ ^ 6 / k ^ 4 * lam
    dsimp only [ε]; rw [mul_pow, ht3]; field_simp [hk.ne']; ring)

/-- Refutation of erratum `(1517)` (`53/432` vs true `5/48 = 45/432`). -/
theorem erratum_rMax_div_rCrit0_asymptotic {ℓ k : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) :
    ¬ ((fun lam ↦ rMax_ds ℓ k lam / rCrit0_ds ℓ k lam - (-(1 / 2) +
      ((2 : ℝ) ^ ((1 : ℝ) / 3) * ℓ ^ 2 / (8 * k ^ ((4 : ℝ) / 3))) * lam ^ ((1 : ℝ) / 3) +
      (53 / 432) * ((2 : ℝ) ^ ((2 : ℝ) / 3) * ℓ ^ 4 / k ^ ((8 : ℝ) / 3)) *
        lam ^ ((2 : ℝ) / 3))) =O[𝓝[>] 0] id) :=
  not_isBigO_of_rpow_erratum (a := 0)
    (b := (1 / 54) * ((2 : ℝ) ^ ((2 : ℝ) / 3) * ℓ ^ 4 / k ^ ((8 : ℝ) / 3)))
    (Or.inr (by positivity))
    (rMax_div_rCrit0_asymptotic hℓ hk) fun _ _ ↦ by ring

/-- Repaired expansion `(1531)` of `√((r_M + |r₀|) / (r_M - r₁))` (`153 √3 / 324 = 17 √3 / 36`). -/
theorem sqrt_ratio_crit_ds_asymptotic {ℓ k : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) :
    (fun lam ↦ √((rMax_ds ℓ k lam + |rCrit0_ds ℓ k lam|) / (rMax_ds ℓ k lam - rCrit1_ds ℓ k lam)) -
      (√3 + ((2 : ℝ) ^ ((1 : ℝ) / 3) * ℓ ^ 2 / (√3 * k ^ ((4 : ℝ) / 3))) * lam ^ ((1 : ℝ) / 3) +
        (17 * √3 / 36) * ((2 : ℝ) ^ ((2 : ℝ) / 3) * ℓ ^ 4 / k ^ ((8 : ℝ) / 3)) *
          lam ^ ((2 : ℝ) / 3))) =O[𝓝[>] 0] id := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨18 * ℓ ^ 6 / k ^ 4, Filter.Eventually.mono (Filter.Eventually.and
    (self_mem_nhdsWithin : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < lam)
    (eps_small_eventually hℓ hk (by norm_num : (0 : ℝ) < 1 / 20))) fun lam ⟨hlam, heps⟩ ↦ ?_⟩
  let t := (2 * lam / k) ^ ((1 : ℝ) / 3); let ε := t * (ℓ ^ 2 / k)
  obtain ⟨hbound, _, _, hx_br, hy_br⟩ := xyMax_ds_bracket hℓ hk hlam heps
  have hsq := (ds_crit_dimless_bounds (by positivity) heps hx_br hy_br).2.2.2.1
  have hr := (crit_roots_in_xy hℓ hk hlam hbound).2.2.2.1
  obtain ⟨_, _, _, _, h5, h6⟩ := eps_rpow_identities (ℓ := ℓ) hk hlam
  have ht3 : t ^ 3 = 2 * lam / k := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have h3 : √(3 : ℝ) / 3 = 1 / √3 := by
    have h3p : √(3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h3p]; rw [Real.sq_sqrt (by norm_num)]
  have hsum : √3 + (2 : ℝ) ^ ((1 : ℝ) / 3) * ℓ ^ 2 / (√3 * k ^ ((4 : ℝ) / 3)) *
      lam ^ ((1 : ℝ) / 3) +
      17 * √3 / 36 * ((2 : ℝ) ^ ((2 : ℝ) / 3) * ℓ ^ 4 / k ^ ((8 : ℝ) / 3)) * lam ^ ((2 : ℝ) / 3) =
      √3 * (1 + (1 / 3) * ε + (17 / 36) * ε ^ 2) := by
    dsimp only [ε, t]
    rw [h6, h5, show √3 * (1 + (1 / 3) * ((2 : ℝ) ^ ((1 : ℝ) / 3) * ℓ ^ 2 / k ^ ((4 : ℝ) / 3) *
      lam ^ ((1 : ℝ) / 3)) + (17 / 36) * ((2 : ℝ) ^ ((2 : ℝ) / 3) * ℓ ^ 4 / k ^ ((8 : ℝ) / 3) *
      lam ^ ((2 : ℝ) / 3))) = √3 + (√3 / 3) * ((2 : ℝ) ^ ((1 : ℝ) / 3) * ℓ ^ 2 /
      k ^ ((4 : ℝ) / 3) * lam ^ ((1 : ℝ) / 3)) + 17 * √3 / 36 * ((2 : ℝ) ^ ((2 : ℝ) / 3) *
      ℓ ^ 4 / k ^ ((8 : ℝ) / 3)) * lam ^ ((2 : ℝ) / 3) by ring, h3]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos hlam, hr, hsum]
  exact hsq.trans_eq (by
    change 9 * ε ^ 3 = 18 * ℓ ^ 6 / k ^ 4 * lam
    dsimp only [ε]; rw [mul_pow, ht3]; field_simp [hk.ne']; ring)

/-- Refutation of erratum `(1531)` (`157 √3 / 324` vs true `153 √3 / 324 = 17 √3 / 36`). -/
theorem erratum_sqrt_ratio_crit_ds_asymptotic {ℓ k : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) :
    ¬ ((fun lam ↦
      √((rMax_ds ℓ k lam + |rCrit0_ds ℓ k lam|) / (rMax_ds ℓ k lam - rCrit1_ds ℓ k lam)) -
      (√3 + ((2 : ℝ) ^ ((1 : ℝ) / 3) * ℓ ^ 2 / (√3 * k ^ ((4 : ℝ) / 3))) * lam ^ ((1 : ℝ) / 3) +
        (157 * √3 / 324) * ((2 : ℝ) ^ ((2 : ℝ) / 3) * ℓ ^ 4 / k ^ ((8 : ℝ) / 3)) *
          lam ^ ((2 : ℝ) / 3))) =O[𝓝[>] 0] id) :=
  not_isBigO_of_rpow_erratum (a := 0)
    (b := (√3 / 81) * ((2 : ℝ) ^ ((2 : ℝ) / 3) * ℓ ^ 4 / k ^ ((8 : ℝ) / 3)))
    (Or.inr (by positivity))
    (sqrt_ratio_crit_ds_asymptotic hℓ hk) fun _ _ ↦ by ring

/-- Repaired expansion `(1532)` of `ξ̂` (`+(49/108)`, `+(907/1944)`). -/
theorem xiHat_crit_ds_asymptotic {ℓ k : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) :
    (fun lam ↦ -(|rCrit0_ds ℓ k lam| * (rMax_ds ℓ k lam - rCrit1_ds ℓ k lam)) /
        (rCrit1_ds ℓ k lam * (rMax_ds ℓ k lam + |rCrit0_ds ℓ k lam|)) -
      (-((2 : ℝ) ^ ((5 : ℝ) / 3) * k ^ ((4 : ℝ) / 3) / (3 * ℓ ^ 2)) * lam ^ (-(1 : ℝ) / 3) + 2 +
        (49 / 108) * ((2 : ℝ) ^ ((1 : ℝ) / 3) * ℓ ^ 2 / k ^ ((4 : ℝ) / 3)) * lam ^ ((1 : ℝ) / 3) +
        (907 / 1944) * ((2 : ℝ) ^ ((2 : ℝ) / 3) * ℓ ^ 4 / k ^ ((8 : ℝ) / 3)) *
          lam ^ ((2 : ℝ) / 3))) =O[𝓝[>] 0] id := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨84 * ℓ ^ 6 / k ^ 4, Filter.Eventually.mono (Filter.Eventually.and
    (self_mem_nhdsWithin : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < lam)
    (eps_small_eventually hℓ hk (by norm_num : (0 : ℝ) < 1 / 20))) fun lam ⟨hlam, heps⟩ ↦ ?_⟩
  let t := (2 * lam / k) ^ ((1 : ℝ) / 3); let ε := t * (ℓ ^ 2 / k)
  obtain ⟨hbound, _, _, hx_br, hy_br⟩ := xyMax_ds_bracket hℓ hk hlam heps
  have hxi := (ds_crit_dimless_bounds (by positivity) heps hx_br hy_br).2.2.2.2
  have hr := (crit_roots_in_xy hℓ hk hlam hbound).2.2.2.2
  obtain ⟨_, _, _, _, h5, h6⟩ := eps_rpow_identities (ℓ := ℓ) hk hlam
  have ht3 : t ^ 3 = 2 * lam / k := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hlead : (4 / 3) / ε =
      (2 : ℝ) ^ ((5 : ℝ) / 3) * k ^ ((4 : ℝ) / 3) / (3 * ℓ ^ 2) * lam ^ (-(1 : ℝ) / 3) := by
    dsimp only [ε, t]
    rw [h5, show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring, Real.rpow_neg hlam.le,
      show (4 : ℝ) = (2 : ℝ) ^ ((5 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) by
        rw [← Real.rpow_add (by norm_num)]; norm_num]
    have h21 : (2 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hl1 : lam ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
    have hk4 : k ^ ((4 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hk _).ne'
    field_simp [h21, hl1, hk4, hℓ.ne']
  have hsum : -((2 : ℝ) ^ ((5 : ℝ) / 3) * k ^ ((4 : ℝ) / 3) / (3 * ℓ ^ 2)) *
      lam ^ (-(1 : ℝ) / 3) + 2 +
      (49 / 108) * ((2 : ℝ) ^ ((1 : ℝ) / 3) * ℓ ^ 2 / k ^ ((4 : ℝ) / 3)) * lam ^ ((1 : ℝ) / 3) +
      (907 / 1944) * ((2 : ℝ) ^ ((2 : ℝ) / 3) * ℓ ^ 4 / k ^ ((8 : ℝ) / 3)) * lam ^ ((2 : ℝ) / 3) =
      -(4 / 3) / ε + 2 + (49 / 108) * ε + (907 / 1944) * ε ^ 2 := by
    have he5 : (2 : ℝ) ^ ((1 : ℝ) / 3) * ℓ ^ 2 / k ^ ((4 : ℝ) / 3) * lam ^ ((1 : ℝ) / 3) = ε :=
      h5.symm
    have he6 : (2 : ℝ) ^ ((2 : ℝ) / 3) * ℓ ^ 4 / k ^ ((8 : ℝ) / 3) * lam ^ ((2 : ℝ) / 3) = ε ^ 2 :=
      h6.symm
    rw [neg_mul, ← hlead]
    have h1 : (49 / 108) * ((2 : ℝ) ^ ((1 : ℝ) / 3) * ℓ ^ 2 / k ^ ((4 : ℝ) / 3)) *
        lam ^ ((1 : ℝ) / 3) = (49 / 108) * ε := by rw [← he5]; ring
    have h2 : (907 / 1944) * ((2 : ℝ) ^ ((2 : ℝ) / 3) * ℓ ^ 4 / k ^ ((8 : ℝ) / 3)) *
        lam ^ ((2 : ℝ) / 3) = (907 / 1944) * ε ^ 2 := by rw [← he6]; ring
    rw [h1, h2]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos hlam, hr, hsum]
  exact hxi.trans_eq (by
    change 42 * ε ^ 3 = 84 * ℓ ^ 6 / k ^ 4 * lam
    dsimp only [ε]; rw [mul_pow, ht3]; field_simp [hk.ne']; ring)

/-- Refutation of erratum `(1532)` (`425/972`, `-39829/34992` vs true `49/108`, `+907/1944`). -/
theorem erratum_xiHat_crit_ds_asymptotic {ℓ k : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) :
    ¬ ((fun lam ↦ -(|rCrit0_ds ℓ k lam| * (rMax_ds ℓ k lam - rCrit1_ds ℓ k lam)) /
        (rCrit1_ds ℓ k lam * (rMax_ds ℓ k lam + |rCrit0_ds ℓ k lam|)) -
      (-((2 : ℝ) ^ ((5 : ℝ) / 3) * k ^ ((4 : ℝ) / 3) / (3 * ℓ ^ 2)) * lam ^ (-(1 : ℝ) / 3) + 2 +
        (425 / 972) * ((2 : ℝ) ^ ((1 : ℝ) / 3) * ℓ ^ 2 / k ^ ((4 : ℝ) / 3)) * lam ^ ((1 : ℝ) / 3) -
        (39829 / 34992) * ((2 : ℝ) ^ ((2 : ℝ) / 3) * ℓ ^ 4 / k ^ ((8 : ℝ) / 3)) *
          lam ^ ((2 : ℝ) / 3))) =O[𝓝[>] 0] id) :=
  not_isBigO_of_rpow_erratum
    (a := -((4 / 243) * ((2 : ℝ) ^ ((1 : ℝ) / 3) * ℓ ^ 2 / k ^ ((4 : ℝ) / 3))))
    (b := -((56155 / 34992) * ((2 : ℝ) ^ ((2 : ℝ) / 3) * ℓ ^ 4 / k ^ ((8 : ℝ) / 3))))
    (Or.inl (neg_ne_zero.mpr (by positivity)))
    (xiHat_crit_ds_asymptotic hℓ hk) fun _ _ ↦ by ring

/-! ### Section 2: Numerical Figure Witnesses (`L1472`, `L1480`, `L1553`) -/

private theorem neg_of_mul_neg_of_pos {a b : ℝ} (h : a * b < 0) (hb : 0 < b) : a < 0 := by
  by_contra ha; push Not at ha; linarith [mul_nonneg ha hb.le]

private theorem pos_of_mul_neg_of_neg {a b : ℝ} (h : a * b < 0) (hb : b < 0) : 0 < a := by
  by_contra ha; push Not at ha; linarith [mul_nonneg_of_nonpos_of_nonpos ha hb.le]

private theorem neg_of_mul_pos_of_neg {a b : ℝ} (h : 0 < a * b) (hb : b < 0) : a < 0 := by
  by_contra ha; push Not at ha; linarith [mul_nonpos_of_nonneg_of_nonpos ha hb.le]

private theorem pos_of_mul_pos_of_pos {a b : ℝ} (h : 0 < a * b) (hb : 0 < b) : 0 < a := by
  by_contra ha; push Not at ha; linarith [mul_nonpos_of_nonpos_of_nonneg ha hb.le]

private theorem figureNM_roots_brackets {rm rM : ℝ} (hrm_gt : 1002 / 1000 < rm)
    (hrm_lt : rm < 1003 / 1000) (hrM_gt : 7570 / 1000 < rM) (hrM_lt : rM < 7572 / 1000)
    {r₀ r₁ r₂ r₃ : ℝ} (hr₀ : r₀ < 0) (hr₁p : 0 < r₁) (hr₁m : r₁ < rm) (hmr₂ : rm < r₂)
    (hr₂M : r₂ < rM) (hMr₃ : rM < r₃)
    (hpoly : ∀ r : ℝ, Q_ds 1 1 (1 / 1000) (-(182 / 1000)) r =
      2 * (1 / 1000) * (r - r₀) * (r - r₁) * (r₂ - r) * (r₃ - r)) :
    (-(15735 / 1000) < r₀ ∧ r₀ < -(15733 / 1000)) ∧
    (555 / 1000 < r₁ ∧ r₁ < 557 / 1000) ∧
    (6908 / 1000 < r₂ ∧ r₂ < 6910 / 1000) ∧
    (8269 / 1000 < r₃ ∧ r₃ < 8271 / 1000) := by
  have hQ_pos : ∀ r, 0 < Q_ds 1 1 (1 / 1000) (-(182 / 1000)) r →
      0 < (r - r₀) * (r - r₁) * (r₂ - r) * (r₃ - r) := fun r h ↦ by
    rw [hpoly r] at h
    exact pos_of_mul_pos_of_pos (h.trans_eq (by ring)) (by norm_num : (0 : ℝ) < 2 * (1 / 1000))
  have hQ_neg : ∀ r, Q_ds 1 1 (1 / 1000) (-(182 / 1000)) r < 0 →
      (r - r₀) * (r - r₁) * (r₂ - r) * (r₃ - r) < 0 := fun r h ↦ by
    rw [hpoly r] at h
    exact neg_of_mul_neg_of_pos ((by ring : _ = _).trans_lt h)
      (by norm_num : (0 : ℝ) < 2 * (1 / 1000))
  have hq0a := hQ_pos (-(15735 / 1000)) (by rw [Q_ds_apply]; norm_num)
  have hq0b := hQ_neg (-(15733 / 1000)) (by rw [Q_ds_apply]; norm_num)
  have hq1a := hQ_neg (555 / 1000) (by rw [Q_ds_apply]; norm_num)
  have hq1b := hQ_pos (557 / 1000) (by rw [Q_ds_apply]; norm_num)
  have hq2a := hQ_pos (6908 / 1000) (by rw [Q_ds_apply]; norm_num)
  have hq2b := hQ_neg (6910 / 1000) (by rw [Q_ds_apply]; norm_num)
  have hq3a := hQ_neg (8269 / 1000) (by rw [Q_ds_apply]; norm_num)
  have hq3b := hQ_pos (8271 / 1000) (by rw [Q_ds_apply]; norm_num)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hp : (-(15735 / 1000) - r₁) * (r₂ - -(15735 / 1000)) * (r₃ - -(15735 / 1000)) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by linarith)
    have h1 : 0 < (-(15735 / 1000) - r₀) * ((-(15735 / 1000) - r₁) *
        (r₂ - -(15735 / 1000)) * (r₃ - -(15735 / 1000))) := hq0a.trans_eq (by ring)
    linarith [neg_of_mul_pos_of_neg h1 hp]
  · have hp : (-(15733 / 1000) - r₁) * (r₂ - -(15733 / 1000)) * (r₃ - -(15733 / 1000)) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by linarith)
    have h1 : (-(15733 / 1000) - r₀) * ((-(15733 / 1000) - r₁) *
        (r₂ - -(15733 / 1000)) * (r₃ - -(15733 / 1000))) < 0 := (by ring : _ = _).trans_lt hq0b
    linarith [pos_of_mul_neg_of_neg h1 hp]
  · have hp : 0 < (555 / 1000 - r₀) * (r₂ - 555 / 1000) * (r₃ - 555 / 1000) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have h1 : (555 / 1000 - r₁) * ((555 / 1000 - r₀) * (r₂ - 555 / 1000) *
        (r₃ - 555 / 1000)) < 0 := (by ring : _ = _).trans_lt hq1a
    linarith [neg_of_mul_neg_of_pos h1 hp]
  · have hp : 0 < (557 / 1000 - r₀) * (r₂ - 557 / 1000) * (r₃ - 557 / 1000) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have h1 : 0 < (557 / 1000 - r₁) * ((557 / 1000 - r₀) * (r₂ - 557 / 1000) *
        (r₃ - 557 / 1000)) := hq1b.trans_eq (by ring)
    linarith [pos_of_mul_pos_of_pos h1 hp]
  · have hp : 0 < (6908 / 1000 - r₀) * (6908 / 1000 - r₁) * (r₃ - 6908 / 1000) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have h1 : 0 < (r₂ - 6908 / 1000) * ((6908 / 1000 - r₀) * (6908 / 1000 - r₁) *
        (r₃ - 6908 / 1000)) := hq2a.trans_eq (by ring)
    linarith [pos_of_mul_pos_of_pos h1 hp]
  · have hp : 0 < (6910 / 1000 - r₀) * (6910 / 1000 - r₁) * (r₃ - 6910 / 1000) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have h1 : (r₂ - 6910 / 1000) * ((6910 / 1000 - r₀) * (6910 / 1000 - r₁) *
        (r₃ - 6910 / 1000)) < 0 := (by ring : _ = _).trans_lt hq2b
    linarith [neg_of_mul_neg_of_pos h1 hp]
  · have hp : (8269 / 1000 - r₀) * (8269 / 1000 - r₁) * (r₂ - 8269 / 1000) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)
    have h1 : (r₃ - 8269 / 1000) * ((8269 / 1000 - r₀) * (8269 / 1000 - r₁) *
        (r₂ - 8269 / 1000)) < 0 := (by ring : _ = _).trans_lt hq3a
    linarith [pos_of_mul_neg_of_neg h1 hp]
  · have hp : (8271 / 1000 - r₀) * (8271 / 1000 - r₁) * (r₂ - 8271 / 1000) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)
    have h1 : 0 < (r₃ - 8271 / 1000) * ((8271 / 1000 - r₀) * (8271 / 1000 - r₁) *
        (r₂ - 8271 / 1000)) := hq3b.trans_eq (by ring)
    linarith [neg_of_mul_pos_of_neg h1 hp]

/-- Numerical witness for Fig. `figureNM` (`L1472`): `k = ℓ = 1`, `λ = 10⁻³`, `ℰ = -0.182`. -/
theorem figureNM_ds_witness :
    let lam : ℝ := 1 / 1000
    let ℰ : ℝ := -(182 / 1000)
    (1002 / 1000 < rMin_ds 1 1 lam ∧ rMin_ds 1 1 lam < 1003 / 1000) ∧
    (7570 / 1000 < rMax_ds 1 1 lam ∧ rMax_ds 1 1 lam < 7572 / 1000) ∧
    (-(1815 / 10000) < V_eff_ds 1 1 lam (rMax_ds 1 1 lam) ∧
      V_eff_ds 1 1 lam (rMax_ds 1 1 lam) < -(1805 / 10000)) ∧
    (∃ r₀ r₁ r₂ r₃ : ℝ,
      (-(15735 / 1000) < r₀ ∧ r₀ < -(15733 / 1000)) ∧
      (555 / 1000 < r₁ ∧ r₁ < 557 / 1000) ∧
      (6908 / 1000 < r₂ ∧ r₂ < 6910 / 1000) ∧
      (8269 / 1000 < r₃ ∧ r₃ < 8271 / 1000) ∧
      (∀ r : ℝ, Q_ds 1 1 lam ℰ r = 2 * lam * (r - r₀) * (r - r₁) * (r₂ - r) * (r₃ - r))) ∧
    (555 / 1000 < (1 - √(636 / 1000)) / (364 / 1000) ∧
      (1 - √(636 / 1000)) / (364 / 1000) < 557 / 1000 ∧
      4937 / 1000 < (1 + √(636 / 1000)) / (364 / 1000) ∧
      (1 + √(636 / 1000)) / (364 / 1000) < 4939 / 1000) := by
  intro lam ℰ
  have hlam : 0 < lam := by norm_num [lam]
  have hbound : lam < 27 * (1 : ℝ) ^ 4 / (512 * (1 : ℝ) ^ 6) := by norm_num [lam]
  obtain ⟨hrm_pos, hrmM⟩ := rMin_ds_pos_and_lt_rMax (by norm_num) (by norm_num) hlam hbound
  have hA : 0 < A_ds 1 1 lam := A_ds_pos (by norm_num) hlam
  have hsign : ∀ r : ℝ, (0 < 2 * lam * r ^ 4 - r + 1 →
      0 < (r - rMin_ds 1 1 lam) * (r - rMax_ds 1 1 lam)) ∧
      (2 * lam * r ^ 4 - r + 1 < 0 → (r - rMin_ds 1 1 lam) * (r - rMax_ds 1 1 lam) < 0) :=
    fun r ↦ by
      have hf := crit_ds_factorization (by norm_num) (by norm_num) hlam hbound r
      dsimp only at hf; rw [one_mul, one_pow] at hf
      set q := 2 * lam * ((r + A_ds 1 1 lam / 4) ^ 2 +
        (A_ds 1 1 lam ^ 4 + 8 * 1 * A_ds 1 1 lam / lam) / (16 * A_ds 1 1 lam ^ 2))
      have hqp : 0 < q := by positivity
      have hfe : 2 * lam * r ^ 4 - r + 1 = ((r - rMin_ds 1 1 lam) * (r - rMax_ds 1 1 lam)) * q := by
        rw [hf]; dsimp only [q]; ring
      exact ⟨fun h ↦ pos_of_mul_pos_of_pos (hfe ▸ h) hqp,
        fun h ↦ neg_of_mul_neg_of_pos (hfe ▸ h) hqp⟩
  have h1002 := (hsign (1002 / 1000)).1 (by norm_num [lam])
  have h1003 := (hsign (1003 / 1000)).2 (by norm_num [lam])
  have h7570 := (hsign (7570 / 1000)).2 (by norm_num [lam])
  have h7572 := (hsign (7572 / 1000)).1 (by norm_num [lam])
  have hrm_lt : rMin_ds 1 1 lam < 1003 / 1000 := by
    by_contra h; push Not at h
    linarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : (1003 / 1000 : ℝ) - rMin_ds 1 1 lam ≤ 0)
      (by linarith : (1003 / 1000 : ℝ) - rMax_ds 1 1 lam ≤ 0)]
  have hrM_gt : 7570 / 1000 < rMax_ds 1 1 lam := by
    by_contra h; push Not at h
    linarith [mul_nonneg (by linarith : 0 ≤ (7570 / 1000 : ℝ) - rMin_ds 1 1 lam)
      (by linarith : 0 ≤ (7570 / 1000 : ℝ) - rMax_ds 1 1 lam)]
  have hrm_gt : 1002 / 1000 < rMin_ds 1 1 lam := by
    linarith [neg_of_mul_pos_of_neg h1002 (by linarith : (1002 / 1000 : ℝ) - rMax_ds 1 1 lam < 0)]
  have hrM_lt : rMax_ds 1 1 lam < 7572 / 1000 := by
    have h7572' : 0 < (7572 / 1000 - rMax_ds 1 1 lam) * (7572 / 1000 - rMin_ds 1 1 lam) := by
      rw [mul_comm]; exact h7572
    linarith [pos_of_mul_pos_of_pos h7572'
      (by linarith : 0 < (7572 / 1000 : ℝ) - rMin_ds 1 1 lam)]
  have hVM : -(1815 / 10000) < V_eff_ds 1 1 lam (rMax_ds 1 1 lam) ∧
      V_eff_ds 1 1 lam (rMax_ds 1 1 lam) < -(1805 / 10000) := by
    rw [V_eff_ds_at_crit_eq (by linarith) (crit_ds_eq_zero_rMin_rMax (by norm_num) (by norm_num)
      hlam hbound).2.1]
    have hinv1 : 1 / (2 * rMax_ds 1 1 lam) < 1 / (2 * (7570 / 1000)) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
    have hinv2 : 1 / (2 * (7572 / 1000)) < 1 / (2 * rMax_ds 1 1 lam) :=
      div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
    have hsq1 : (7570 / 1000 : ℝ) ^ 2 < rMax_ds 1 1 lam ^ 2 :=
      pow_lt_pow_left₀ hrM_gt (by norm_num) (by norm_num)
    have hsq2 : rMax_ds 1 1 lam ^ 2 < (7572 / 1000 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hrM_lt (by linarith) (by norm_num)
    have hlam_eq : lam = 1 / 1000 := rfl
    rw [show (-1 : ℝ) / (2 * rMax_ds 1 1 lam) = -(1 / (2 * rMax_ds 1 1 lam)) by ring, hlam_eq]
    constructor <;> linarith
  have hVm_lt : V_eff_ds 1 1 lam (rMin_ds 1 1 lam) < ℰ :=
    ((V_eff_ds_monotonicity (by norm_num) (by norm_num) hlam hbound).2.1 ⟨le_rfl, hrmM.le⟩
      ⟨hrm_lt.le, by linarith⟩ hrm_lt).trans (by rw [V_eff_ds_apply]; norm_num [lam, ℰ])
  have hE_lt : ℰ < V_eff_ds 1 1 lam (rMax_ds 1 1 lam) :=
    lt_trans (show ℰ < -(1815 / 10000) by norm_num [ℰ]) hVM.1
  obtain ⟨r₀, r₁, r₂, r₃, hr₀, hr₁p, hr₁m, hmr₂, hr₂M, hMr₃, hpoly, _, _⟩ :=
    exists_unique_four_roots_ds (by norm_num) (by norm_num) hlam hbound hVm_lt hE_lt
  obtain ⟨hbr0, hbr1, hbr2, hbr3⟩ := figureNM_roots_brackets hrm_gt hrm_lt hrM_gt hrM_lt
    hr₀ hr₁p hr₁m hmr₂ hr₂M hMr₃ hpoly
  have hsq_lo : (7974 / 10000 : ℝ) < √(636 / 1000) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq_hi : √(636 / 1000 : ℝ) < 7976 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨⟨hrm_gt, hrm_lt⟩, ⟨hrM_gt, hrM_lt⟩, hVM,
    ⟨r₀, r₁, r₂, r₃, hbr0, hbr1, hbr2, hbr3, hpoly⟩,
    by linarith, by linarith, by linarith, by linarith⟩

/-- Refutation of erratum `L1480`: Kepler eccentricity for `k = ℓ = 1, ℰ = -0.182` is
`√0.636 < 0.8 ≠ 1.168`. -/
theorem erratum_figureNMM_kepler_eccentricity :
    let e := √(1 + 2 * (-(182 / 1000 : ℝ)) * 1 ^ 2 / 1 ^ 2)
    e = √(636 / 1000) ∧ e < 8 / 10 ∧ e ≠ 1168 / 1000 := by
  have he : √(1 + 2 * (-(182 / 1000 : ℝ)) * 1 ^ 2 / 1 ^ 2) = √(636 / 1000) := by norm_num
  have hlt : √(636 / 1000 : ℝ) < 8 / 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨he, by linarith, by linarith⟩

/-- Numerical witness for Fig. `figureN` (`L1553`): `k = ℓ = 1, λ = 10⁻⁵²`. -/
theorem figureN_ds_witness :
    let lam : ℝ := (10 : ℝ) ^ (-52 : ℤ)
    (170 / 100 * (10 : ℝ) ^ (17 : ℕ) < rMax_ds 1 1 lam ∧
      rMax_ds 1 1 lam < 172 / 100 * (10 : ℝ) ^ (17 : ℕ)) ∧
    (-(880 / 100) * (10 : ℝ) ^ (-18 : ℤ) < V_eff_ds 1 1 lam (rMax_ds 1 1 lam) ∧
      V_eff_ds 1 1 lam (rMax_ds 1 1 lam) < -(874 / 100) * (10 : ℝ) ^ (-18 : ℤ)) ∧
    (499 / 1000 < rCrit1_ds 1 1 lam ∧ rCrit1_ds 1 1 lam < 501 / 1000) := by
  intro lam
  have hlam : 0 < lam := by dsimp [lam]; positivity
  set t : ℝ := (2 * lam / 1) ^ ((1 : ℝ) / 3)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have ht3 : t ^ 3 = 2 * lam := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have ht_lo : (584 / 1000 : ℝ) * (10 : ℝ) ^ (-17 : ℤ) < t :=
    lt_of_pow_lt_pow_left₀ 3 ht_pos.le (by rw [ht3]; dsimp [lam]; norm_num)
  have ht_hi : t < (586 / 1000 : ℝ) * (10 : ℝ) ^ (-17 : ℤ) :=
    lt_of_pow_lt_pow_left₀ 3 (by positivity) (by rw [ht3]; dsimp [lam]; norm_num)
  have h586 : (586 / 1000 : ℝ) * (10 : ℝ) ^ (-17 : ℤ) ≤ 1 / 20 := by norm_num
  have heps : t * ((1 : ℝ) ^ 2 / 1) ≤ 1 / 20 := by linarith
  obtain ⟨hbound, _, _, hx_br, hy_br⟩ := xyMax_ds_bracket (by norm_num) (by norm_num) hlam heps
  obtain ⟨hv, hxy⟩ := ds_dimless_veff_xy (by linarith : 0 < t * ((1 : ℝ) ^ 2 / 1)) heps hx_br hy_br
  have ht_tiny : t < 1 / 100000 := ht_hi.trans (by norm_num)
  have ht_pow : ∀ n : ℕ, t ^ (n + 2) ≤ (1 / 100000) * t := fun n ↦ by
    rw [pow_succ]
    have h1 : t ^ (n + 1) ≤ 1 / 100000 := (pow_le_pow_left₀ ht_pos.le ht_tiny.le (n + 1)).trans
      (pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero n))
    exact mul_le_mul_of_nonneg_right h1 ht_pos.le
  set rM : ℝ := rMax_ds 1 1 lam
  set x : ℝ := t * rM
  have he1 : (2 * lam / 1) ^ ((1 : ℝ) / 3) * ((1 : ℝ) ^ 2 / 1) = t := by
    change t * ((1 : ℝ) ^ 2 / 1) = t; ring
  have he2 : t * ((1 : ℝ) ^ 2 / 1) = t := by ring
  have hx_br' : |x - (1 - (1 / 3) * t - (2 / 9) * t ^ 2 - (20 / 81) * t ^ 3 - (1 / 3) * t ^ 4)| ≤
      t ^ 5 := by rw [he1] at hx_br; exact hx_br
  have hx_lo : 999 / 1000 < x := by
    linarith [(abs_le.mp hx_br').1, ht_pow 0, ht_pow 1, ht_pow 2, ht_pow 3]
  have hx_hi : x < 1 := by
    linarith [(abs_le.mp hx_br').2, ht_pow 3, pow_pos ht_pos 2, pow_pos ht_pos 3, pow_pos ht_pos 4]
  have hrM_pos : 0 < rM := (rMin_ds_pos_and_lt_rMax (by norm_num) (by norm_num)
    hlam hbound).1.trans (rMin_ds_pos_and_lt_rMax (by norm_num) (by norm_num) hlam hbound).2
  have hrM_bd : 170 / 100 * (10 : ℝ) ^ (17 : ℕ) < rM ∧ rM < 172 / 100 * (10 : ℝ) ^ (17 : ℕ) := by
    refine ⟨?_, ?_⟩
    · have h1 : t * (170 / 100 * (10 : ℝ) ^ (17 : ℕ)) < 999 / 1000 :=
        (mul_lt_mul_of_pos_right ht_hi (by positivity)).trans (by norm_num)
      exact lt_of_mul_lt_mul_left (h1.trans hx_lo) ht_pos.le
    · have h1 : (1 : ℝ) < t * (172 / 100 * (10 : ℝ) ^ (17 : ℕ)) :=
        lt_trans (by norm_num) (mul_lt_mul_of_pos_right ht_lo (by positivity))
      exact lt_of_mul_lt_mul_left (hx_hi.trans h1) ht_pos.le
  have hVM_bd : -(880 / 100) * (10 : ℝ) ^ (-18 : ℤ) < V_eff_ds 1 1 lam rM ∧
      V_eff_ds 1 1 lam rM < -(874 / 100) * (10 : ℝ) ^ (-18 : ℤ) := by
    have hV : V_eff_ds 1 1 lam rM = -t * (1 / (2 * x) + x ^ 2) := by
      have hcrit := (crit_ds_eq_zero_rMin_rMax (by norm_num) (by norm_num) hlam hbound).2.1
      rw [V_eff_ds_at_crit_eq hrM_pos.ne' hcrit]
      have hlam_eq : 2 * lam = t ^ 3 := ht3.symm
      have hrew : (-1 : ℝ) / (2 * rM) - 2 * lam * rM ^ 2 = -t * (1 / (2 * (t * rM)) +
          (t * rM) ^ 2) := by rw [hlam_eq]; field_simp [ht_pos.ne', hrM_pos.ne']; ring
      exact hrew
    have hv' : |1 / (2 * x) + x ^ 2 - (3 / 2 - (1 / 2) * t)| ≤ 2 * t ^ 2 := by
      rw [he2] at hv; exact hv
    have hv_lo : 1499 / 1000 < 1 / (2 * x) + x ^ 2 := by
      linarith [(abs_le.mp hv').1, ht_pow 0]
    have hv_hi : 1 / (2 * x) + x ^ 2 < 1501 / 1000 := by
      linarith [(abs_le.mp hv').2, ht_pow 0]
    have h1 : t * (1 / (2 * x) + x ^ 2) < (880 / 100) * (10 : ℝ) ^ (-18 : ℤ) :=
      (mul_lt_mul'' ht_hi hv_hi ht_pos.le (by linarith)).trans (by norm_num)
    have h2 : (874 / 100) * (10 : ℝ) ^ (-18 : ℤ) < t * (1 / (2 * x) + x ^ 2) :=
      lt_trans (by norm_num) (mul_lt_mul'' ht_lo hv_lo (by positivity) (by norm_num))
    rw [hV]; exact ⟨by linarith, by linarith⟩
  have hr1_bd : 499 / 1000 < rCrit1_ds 1 1 lam ∧ rCrit1_ds 1 1 lam < 501 / 1000 := by
    have hr1 : t * rCrit1_ds 1 1 lam = x / (x * √x) - x :=
      (crit_roots_in_xy (by norm_num) (by norm_num) hlam hbound).1
    have hxy' : |x / (x * √x) - (1 + (1 / 6) * t + (11 / 72) * t ^ 2 + (247 / 1296) * t ^ 3)| ≤
        4 * t ^ 4 := by rw [he2] at hxy; exact hxy
    have hlo : t * (499 / 1000) < t * rCrit1_ds 1 1 lam := by
      rw [hr1]; linarith [(abs_le.mp hxy').1, (abs_le.mp hx_br').2, ht_pow 0, ht_pow 1,
        ht_pow 2, ht_pow 3, pow_pos ht_pos 2, pow_pos ht_pos 3, pow_pos ht_pos 4]
    have hhi : t * rCrit1_ds 1 1 lam < t * (501 / 1000) := by
      rw [hr1]; linarith [(abs_le.mp hxy').2, (abs_le.mp hx_br').1, ht_pow 0, ht_pow 1,
        ht_pow 2, ht_pow 3, pow_pos ht_pos 2, pow_pos ht_pos 3, pow_pos ht_pos 4]
    exact ⟨lt_of_mul_lt_mul_left hlo ht_pos.le, lt_of_mul_lt_mul_left hhi ht_pos.le⟩
  exact ⟨hrM_bd, hVM_bd, hr1_bd⟩

end Papers.arxiv_2305_04229
