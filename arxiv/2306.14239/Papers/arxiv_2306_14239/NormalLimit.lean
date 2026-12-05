module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Khartov, I. A. Limar, "Asymptotic
   analysis in multivariate worst case approximation with Gaussian kernels", arXiv:2306.14239
   (v1), https://arxiv.org/abs/2306.14239. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Papers.arxiv_2306_14239.MGFCalculus

import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Normal Limit Theorem for Optimally Tilted Geometric Sums

This module establishes the normal limit theorem (`\label{normal_proposition}`) of Khartov and
Limar: for any fixed `γ > 0` and any vanishing sequence `ε d ∈ (0, 1)` (`ε d → 0`), the
standardized tilted sums `(S_{d, ε_d} - 𝔼 S_{d, ε_d}) / √(Var S_{d, ε_d})` converge in
distribution to `gaussianReal 0 1`, and their cumulative distribution functions converge uniformly
on `ℝ` to `ProbabilityTheory.cdf (gaussianReal 0 1)`. It also includes a compiling disproof of the
literal `1 / √π` normalization typo in `main.tex:519`.

## Main declarations

- `Papers.«arxiv-2306.14239».tendsto_abs_log_sq_atTop`: divergence `|Real.log (ε d ^ 2)| → +∞`
  for `ε d ∈ (0, 1)` tending to `0`.
- `Papers.«arxiv-2306.14239».tendsto_charFun_tiltedSum_nuOpt`: pointwise characteristic function
  convergence of the standardized tilted sums at `ν_{d, ε_d}` to
  `Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ))`.
- `Papers.«arxiv-2306.14239».tendstoInDistribution_tiltedSum_nuOpt`: convergence in distribution
  (over `d + 1`) to `gaussianReal 0 1` via Lévy's continuity theorem.
- `Papers.«arxiv-2306.14239».proposition_normal`: uniform normal CDF convergence
  `sSup (Set.range fun x ↦ |(P ...).real {... ≤ x} - cdf (gaussianReal 0 1) x|) → 0`.
- `Papers.«arxiv-2306.14239».proposition_normal_canonical`: specialization of `proposition_normal`
  to the canonical product probability space `geomInfSpace` and coordinate variables
  `canonicalGeomRV`.
- `Papers.«arxiv-2306.14239».wrongNormalCdf`: literal `main.tex:519` formula
  `(√π)⁻¹ * ∫ u in Set.Iic x, exp (-(u ^ 2 / 2))`.
- `Papers.«arxiv-2306.14239».cdf_gaussianReal_zero_one_eq_inv_sqrt_two_pi`,
  `Papers.«arxiv-2306.14239».wrongNormalCdf_eq_sqrt_two_mul_cdf`: exact identity
  `wrongNormalCdf x = √2 * cdf (gaussianReal 0 1) x`.
- `Papers.«arxiv-2306.14239».not_tendsto_sup_abs_cdf_wrong_norm`,
  `Papers.«arxiv-2306.14239».not_tendsto_sup_abs_cdf_wrong_norm_canonical`: compiling disproofs
  showing the uniform supremum distance to `wrongNormalCdf` does not tend to `0` (in fact is
  `≥ √2 - 1 > 0` for all `d ≥ 1`).

## Source correspondence

- `main.tex` (`arXiv:2306.14239v1`):
  - Section 3 (`\label{normal_proposition}`, lines 512–521, 522–643):
    `tendsto_abs_log_sq_atTop`, `tendsto_charFun_tiltedSum_nuOpt`,
    `tendstoInDistribution_tiltedSum_nuOpt`, `proposition_normal`,
    `proposition_normal_canonical`.
-/

public section

namespace Papers.arxiv_2306_14239

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

/-! ### Asymptotic Divergence and Characteristic Function Convergence -/

private lemma abs_log_sq_pos_of_mem {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    0 < |Real.log (ε ^ 2)| := by
  have hsq : ε ^ 2 ∈ Ioo 0 1 :=
    ⟨sq_pos_of_pos hε.1, pow_lt_one₀ hε.1.le hε.2 (by norm_num)⟩
  exact abs_pos.mpr (Real.log_neg hsq.1 hsq.2).ne

/-- For any sequence `ε : ℕ → ℝ` with `ε d ∈ (0, 1)` for `d > 0` and `ε d → 0`,
`|Real.log (ε d ^ 2)| → +∞` as `d → ∞`. -/
theorem tendsto_abs_log_sq_atTop {ε : ℕ → ℝ} (hε : ∀ d, 0 < d → ε d ∈ Ioo 0 1)
    (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun d ↦ |Real.log (ε d ^ 2)|) atTop atTop := by
  have hsq_lim : Tendsto (fun d ↦ ε d ^ 2) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using hε_lim.pow 2
    · filter_upwards [eventually_ge_atTop 1] with d hd
      exact sq_pos_of_pos (hε d hd).1
  exact tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsq_lim)

private lemma charFun_sub_div_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℝ} (hS : Measurable S) (a b t : ℝ) :
    charFun (P.map (fun ω ↦ (S ω - a) / b)) t =
      charFun (P.map S) (t / b) *
        Complex.exp (-(Complex.I * (t : ℂ) * (a : ℂ) / (b : ℂ))) := by
  have hcomp : (fun ω ↦ (S ω - a) / b) =
      (fun y : ℝ ↦ b⁻¹ * y) ∘ (fun y : ℝ ↦ y + (-a)) ∘ S := by
    ext ω
    dsimp only [Function.comp_apply]
    ring
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) hS, charFun_map_mul, charFun_map_add_const]
  have h1 : b⁻¹ * t = t / b := by ring
  have h2 : (inner ℝ (-a) (t / b) : ℂ) * Complex.I =
      -(Complex.I * (t : ℂ) * (a : ℂ) / (b : ℂ)) := by
    rw [Real.inner_apply]
    push_cast
    ring
  rw [h1, h2]

private lemma tilted_var_eq_add {γ a : ℝ} (hγ : 0 < γ) {d : ℕ} :
    |Real.log (omega γ)| * (1 + cOmega γ * a / (d : ℝ)) * a =
      |Real.log (omega γ)| * a + a ^ 2 / (d : ℝ) := by
  have hc := cOmega_mul_abs_log_omega hγ
  calc
    |Real.log (omega γ)| * (1 + cOmega γ * a / (d : ℝ)) * a
        = |Real.log (omega γ)| * a + (cOmega γ * |Real.log (omega γ)|) * a ^ 2 / (d : ℝ) := by
          ring
    _ = |Real.log (omega γ)| * a + a ^ 2 / (d : ℝ) := by rw [hc, one_mul]

private lemma tendsto_tiltedStd_atTop {γ : ℝ} (hγ : 0 < γ) {ε : ℕ → ℝ}
    (hε : ∀ d, 0 < d → ε d ∈ Ioo 0 1) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto
      (fun d : ℕ ↦ Real.sqrt (|Real.log (omega γ)| *
        (1 + cOmega γ * |Real.log (ε d ^ 2)| / (d : ℝ)) * |Real.log (ε d ^ 2)|))
      atTop atTop := by
  have ha := tendsto_abs_log_sq_atTop hε hε_lim
  have hprod : Tendsto (fun d ↦ Real.sqrt (|Real.log (omega γ)| * |Real.log (ε d ^ 2)|))
      atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop (abs_log_omega_pos hγ) ha)
  refine tendsto_atTop_mono' atTop ?_ hprod
  filter_upwards [eventually_ge_atTop 1] with d _
  refine Real.sqrt_le_sqrt ?_
  rw [tilted_var_eq_add hγ]
  linarith [div_nonneg (sq_nonneg |Real.log (ε d ^ 2)|) (Nat.cast_nonneg d)]

private lemma norm_exp_sub_taylor_two_le {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖Complex.exp x - (1 + x + x ^ 2 / 2)‖ ≤ ‖x‖ ^ 3 := by
  have h := Complex.exp_bound hx (by norm_num : 0 < 3)
  have hsum : ∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℂ) = 1 + x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h
  have hcoeff : ((Nat.succ 3 : ℝ) * ((Nat.factorial 3 : ℝ) * 3)⁻¹) ≤ 1 := by norm_num
  exact h.trans (mul_le_of_le_one_right (pow_nonneg (norm_nonneg x) 3) hcoeff)

private lemma tilted_beta_le_div_sqrt {γ a t : ℝ} (hγ : 0 < γ) (ha : 0 < a) {d : ℕ}
    (hd : 1 ≤ d) :
    let b := Real.sqrt (|Real.log (omega γ)| * (1 + cOmega γ * a / (d : ℝ)) * a)
    ‖Complex.I * (t : ℂ) * (a : ℂ) / ((d : ℂ) * (b : ℂ))‖ ≤ |t| / Real.sqrt (d : ℝ) := by
  intro b
  have hlog_pos := abs_log_omega_pos hγ
  have hc_pos := cOmega_pos hγ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hvar : b ^ 2 = |Real.log (omega γ)| * a + a ^ 2 / (d : ℝ) := by
    dsimp only [b]
    rw [Real.sq_sqrt (by positivity), tilted_var_eq_add hγ]
  have ha_div_le : a ^ 2 / ((d : ℝ) * b) ^ 2 ≤ 1 / (d : ℝ) := by
    have hb2_ge : a ^ 2 / (d : ℝ) ≤ b ^ 2 := by linarith [mul_pos hlog_pos ha]
    have hden_ge : (d : ℝ) * a ^ 2 ≤ ((d : ℝ) * b) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hb2_ge (sq_nonneg (d : ℝ))
      have h1 : (d : ℝ) ^ 2 * (a ^ 2 / (d : ℝ)) = (d : ℝ) * a ^ 2 := by
        field_simp [hd_pos.ne']
      nlinarith [h1]
    rw [div_le_div_iff₀ (by positivity) hd_pos]
    nlinarith
  have hβn : ‖Complex.I * (t : ℂ) * (a : ℂ) / ((d : ℂ) * (b : ℂ))‖ =
      |t| * a / ((d : ℝ) * b) := by
    rw [norm_div, Complex.norm_mul, Complex.norm_mul, Complex.norm_I, one_mul,
      Complex.norm_mul, Complex.norm_natCast, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg hb_pos.le]
  have hnorm_sq : ‖Complex.I * (t : ℂ) * (a : ℂ) / ((d : ℂ) * (b : ℂ))‖ ^ 2 ≤
      (|t| / Real.sqrt (d : ℝ)) ^ 2 := by
    rw [hβn, div_pow, mul_pow, div_pow, Real.sq_sqrt hd_pos.le, sq_abs]
    calc
      t ^ 2 * a ^ 2 / ((d : ℝ) * b) ^ 2 = t ^ 2 * (a ^ 2 / ((d : ℝ) * b) ^ 2) := by ring
      _ ≤ t ^ 2 * (1 / (d : ℝ)) := by gcongr
      _ = t ^ 2 / (d : ℝ) := by ring
  exact le_of_sq_le_sq hnorm_sq (by positivity)

private lemma tilted_d_mul_r_mul_alpha_cube_le {γ a t : ℝ} (hγ : 0 < γ) (ha : 0 < a) {d : ℕ}
    (hd : 1 ≤ d) :
    let L := |Real.log (omega γ)|
    let b := Real.sqrt (L * (1 + cOmega γ * a / (d : ℝ)) * a)
    (d : ℝ) * (cOmega γ * a / (d : ℝ)) *
        ‖Complex.I * (t : ℂ) * (L : ℂ) / (b : ℂ)‖ ^ 3 ≤
      |t| ^ 3 * L / b := by
  intro L b
  have hlog_pos : 0 < L := abs_log_omega_pos hγ
  have hc_pos := cOmega_pos hγ
  have hc_mul : cOmega γ * L = 1 := cOmega_mul_abs_log_omega hγ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hvar : b ^ 2 = L * a + a ^ 2 / (d : ℝ) := by
    dsimp only [b, L]
    rw [Real.sq_sqrt (by positivity), tilted_var_eq_add hγ]
  have ha_le : a ≤ cOmega γ * b ^ 2 := by
    have h1 : L * a ≤ b ^ 2 := by linarith [div_nonneg (sq_nonneg a) hd_pos.le]
    calc
      a = cOmega γ * (L * a) := by rw [← mul_assoc, hc_mul, one_mul]
      _ ≤ cOmega γ * b ^ 2 := by gcongr
  have hα_eq : ‖Complex.I * (t : ℂ) * (L : ℂ) / (b : ℂ)‖ = |t| * L / b := by
    rw [norm_div, Complex.norm_mul, Complex.norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg hb_pos.le]
  have hdr_eq : (d : ℝ) * (cOmega γ * a / (d : ℝ)) = cOmega γ * a := by
    field_simp [hd_pos.ne']
  rw [hdr_eq, hα_eq, div_pow, mul_pow]
  calc
    cOmega γ * a * (|t| ^ 3 * L ^ 3 / b ^ 3)
        ≤ cOmega γ * (cOmega γ * b ^ 2) * (|t| ^ 3 * L ^ 3 / b ^ 3) := by gcongr
    _ = (cOmega γ * L) ^ 2 * |t| ^ 3 * L / b := by field_simp [hb_pos.ne']
    _ = |t| ^ 3 * L / b := by rw [hc_mul, one_pow, one_mul]

private lemma tiltedCharFunBase_sub_one_decomp {γ a t : ℝ} (hγ : 0 < γ) (ha : 0 < a) {d : ℕ}
    (hd : 1 ≤ d) :
    let L := |Real.log (omega γ)|
    let b := Real.sqrt (L * (1 + cOmega γ * a / (d : ℝ)) * a)
    let r := cOmega γ * a / (d : ℝ)
    let α : ℂ := Complex.I * (t : ℂ) * (L : ℂ) / (b : ℂ)
    let β : ℂ := Complex.I * (t : ℂ) * (a : ℂ) / ((d : ℂ) * (b : ℂ))
    let z : ℂ := (1 - (r : ℂ) * (Complex.exp α - 1)) * Complex.exp β
    let q₁ : ℂ := ((t ^ 2 / 2 : ℝ) : ℂ) * ((a * L / ((d : ℝ) * b ^ 2) : ℝ) : ℂ)
    let q₂ : ℂ := β ^ 2 / 2
    let Eα : ℂ := Complex.exp α - (1 + α + α ^ 2 / 2)
    let Eβ : ℂ := Complex.exp β - (1 + β + β ^ 2 / 2)
    (d : ℂ) * (z - 1) - ((t ^ 2 / 2 : ℝ) : ℂ) =
      (d : ℂ) * (q₁ * β) - (d : ℂ) * (β * q₂) + (d : ℂ) * (q₁ * q₂) +
        (1 - β + q₁) * ((d : ℂ) * Eβ) - ((d : ℂ) * (r : ℂ)) * Eα * Complex.exp β := by
  intro L b r α β z q₁ q₂ Eα Eβ
  have hlog_pos : 0 < L := abs_log_omega_pos hγ
  have hc_pos := cOmega_pos hγ
  have hc_mul : cOmega γ * L = 1 := cOmega_mul_abs_log_omega hγ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb_pos.ne'
  have hvar : b ^ 2 = L * a + a ^ 2 / (d : ℝ) := by
    dsimp only [b, L]
    rw [Real.sq_sqrt (by positivity), tilted_var_eq_add hγ]
  have hrα : (r : ℂ) * α = β := by
    dsimp only [r, α, β]
    push_cast
    have hcC : (cOmega γ : ℂ) * (L : ℂ) = 1 := by exact_mod_cast hc_mul
    calc
      (cOmega γ : ℂ) * (a : ℂ) / (d : ℂ) * (Complex.I * (t : ℂ) * (L : ℂ) / (b : ℂ))
          = ((cOmega γ : ℂ) * (L : ℂ)) *
              (Complex.I * (t : ℂ) * (a : ℂ) / ((d : ℂ) * (b : ℂ))) := by ring
      _ = Complex.I * (t : ℂ) * (a : ℂ) / ((d : ℂ) * (b : ℂ)) := by rw [hcC, one_mul]
  have hrα2 : -((r : ℂ) * (α ^ 2 / 2)) = q₁ := by
    dsimp only [r, α, q₁]
    push_cast
    have hcC : (cOmega γ : ℂ) * (L : ℂ) = 1 := by exact_mod_cast hc_mul
    calc
      -((cOmega γ : ℂ) * (a : ℂ) / (d : ℂ) *
          ((Complex.I * (t : ℂ) * (L : ℂ) / (b : ℂ)) ^ 2 / 2))
          = -((cOmega γ : ℂ) * (L : ℂ)) * Complex.I ^ 2 * ((t : ℂ) ^ 2 / 2) *
              ((a : ℂ) * (L : ℂ) / ((d : ℂ) * (b : ℂ) ^ 2)) := by
            field_simp [hdC, hbC]
      _ = (t : ℂ) ^ 2 / 2 * ((a : ℂ) * (L : ℂ) / ((d : ℂ) * (b : ℂ) ^ 2)) := by
          rw [hcC, Complex.I_sq]
          ring
  have hq₁₂ : q₁ - β ^ 2 + q₂ = ((t ^ 2 / 2 : ℝ) : ℂ) * (1 / (d : ℂ)) := by
    have hvarC : (b : ℂ) ^ 2 = (L : ℂ) * (a : ℂ) + (a : ℂ) ^ 2 / (d : ℂ) := by
      exact_mod_cast hvar
    dsimp only [q₁, q₂, β]
    push_cast
    calc
      (t : ℂ) ^ 2 / 2 * ((a : ℂ) * (L : ℂ) / ((d : ℂ) * (b : ℂ) ^ 2)) -
          (Complex.I * (t : ℂ) * (a : ℂ) / ((d : ℂ) * (b : ℂ))) ^ 2 +
          (Complex.I * (t : ℂ) * (a : ℂ) / ((d : ℂ) * (b : ℂ))) ^ 2 / 2
          = (t : ℂ) ^ 2 / 2 * ((a : ℂ) * (L : ℂ) / ((d : ℂ) * (b : ℂ) ^ 2)) -
              Complex.I ^ 2 * ((t : ℂ) ^ 2 / 2) * ((a : ℂ) ^ 2 / ((d : ℂ) ^ 2 * (b : ℂ) ^ 2)) := by
            field_simp [hdC, hbC]
            ring
      _ = (t : ℂ) ^ 2 / 2 *
            (((L : ℂ) * (a : ℂ) + (a : ℂ) ^ 2 / (d : ℂ)) / ((d : ℂ) * (b : ℂ) ^ 2)) := by
          rw [Complex.I_sq]
          field_simp [hdC, hbC]
          ring
      _ = (t : ℂ) ^ 2 / 2 * (1 / (d : ℂ)) := by
          rw [← hvarC]
          field_simp [hdC, hbC]
  have hfac1 : 1 - (r : ℂ) * (Complex.exp α - 1) = (1 - β + q₁) - (r : ℂ) * Eα := by
    have hexp : Complex.exp α - 1 = α + α ^ 2 / 2 + Eα := by
      dsimp only [Eα]
      ring
    rw [hexp]
    linear_combination -hrα + hrα2
  have hfac2 : Complex.exp β = 1 + β + q₂ + Eβ := by
    dsimp only [q₂, Eβ]
    ring
  have hz_sub : z - 1 =
      ((t ^ 2 / 2 : ℝ) : ℂ) * (1 / (d : ℂ)) + q₁ * β - β * q₂ + q₁ * q₂ +
        (1 - β + q₁) * Eβ - (r : ℂ) * Eα * Complex.exp β := by
    have hz_eq : z = (1 - (r : ℂ) * (Complex.exp α - 1)) * Complex.exp β := rfl
    rw [hz_eq, hfac1, sub_mul]
    conv_lhs =>
      lhs
      rw [hfac2]
    linear_combination hq₁₂
  rw [hz_sub]
  have hd1 : (d : ℂ) * (((t ^ 2 / 2 : ℝ) : ℂ) * (1 / (d : ℂ))) = ((t ^ 2 / 2 : ℝ) : ℂ) := by
    field_simp [hdC]
  linear_combination hd1

private lemma tiltedCharFunBase_sub_one_bound {γ a t : ℝ} (hγ : 0 < γ) (ha : 0 < a) {d : ℕ}
    (hd : 1 ≤ d) :
    let L := |Real.log (omega γ)|
    let b := Real.sqrt (L * (1 + cOmega γ * a / (d : ℝ)) * a)
    let r := cOmega γ * a / (d : ℝ)
    let α : ℂ := Complex.I * (t : ℂ) * (L : ℂ) / (b : ℂ)
    let β : ℂ := Complex.I * (t : ℂ) * (a : ℂ) / ((d : ℂ) * (b : ℂ))
    let z : ℂ := (1 - (r : ℂ) * (Complex.exp α - 1)) * Complex.exp β
    ‖α‖ ≤ 1 → ‖β‖ ≤ 1 →
      ‖(d : ℂ) * (z - 1) - ((t ^ 2 / 2 : ℝ) : ℂ)‖ ≤
        t ^ 2 / 2 * ‖β‖ + (d : ℝ) * ‖β‖ ^ 3 / 2 + t ^ 2 / 4 * ‖β‖ ^ 2 +
          (2 + t ^ 2 / 2) * ((d : ℝ) * ‖β‖ ^ 3) + (d : ℝ) * r * ‖α‖ ^ 3 := by
  intro L b r α β z hα1 hβ1
  have hlog_pos : 0 < L := abs_log_omega_pos hγ
  have hc_pos := cOmega_pos hγ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
  let q₁ : ℂ := ((t ^ 2 / 2 : ℝ) : ℂ) * ((a * L / ((d : ℝ) * b ^ 2) : ℝ) : ℂ)
  let q₂ : ℂ := β ^ 2 / 2
  let Eα : ℂ := Complex.exp α - (1 + α + α ^ 2 / 2)
  let Eβ : ℂ := Complex.exp β - (1 + β + β ^ 2 / 2)
  have hq₁_eq : ‖q₁‖ = t ^ 2 / 2 * (a * L / ((d : ℝ) * b ^ 2)) := by
    dsimp only [q₁]
    rw [Complex.norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hle1 : a * L / b ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity), Real.sq_sqrt (by positivity), tilted_var_eq_add hγ]
    linarith [div_nonneg (sq_nonneg a) hd_pos.le]
  have hdq : (d : ℝ) * ‖q₁‖ ≤ t ^ 2 / 2 := by
    rw [hq₁_eq]
    have hid : (d : ℝ) * (t ^ 2 / 2 * (a * L / ((d : ℝ) * b ^ 2))) =
        t ^ 2 / 2 * (a * L / b ^ 2) := by
      field_simp [hd_pos.ne']
    rw [hid]
    exact mul_le_of_le_one_right (by positivity) hle1
  have hq_le : ‖q₁‖ ≤ t ^ 2 / 2 := by
    have h1d : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact (le_mul_of_one_le_left (norm_nonneg _) h1d).trans hdq
  have hEα : ‖Eα‖ ≤ ‖α‖ ^ 3 := norm_exp_sub_taylor_two_le hα1
  have hEβ : ‖Eβ‖ ≤ ‖β‖ ^ 3 := norm_exp_sub_taylor_two_le hβ1
  have hExpβ_norm : ‖Complex.exp β‖ = 1 := by
    dsimp only [β]
    have harg : Complex.I * (t : ℂ) * (a : ℂ) / ((d : ℂ) * (b : ℂ)) =
        Complex.I * ((t * a / ((d : ℝ) * b) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_I_mul_ofReal]
  have hdiff_eq := tiltedCharFunBase_sub_one_decomp (t := t) hγ ha hd
  rw [show (d : ℂ) * (z - 1) - ((t ^ 2 / 2 : ℝ) : ℂ) =
      (d : ℂ) * (q₁ * β) - (d : ℂ) * (β * q₂) + (d : ℂ) * (q₁ * q₂) +
        (1 - β + q₁) * ((d : ℂ) * Eβ) - ((d : ℂ) * (r : ℂ)) * Eα * Complex.exp β
      from hdiff_eq]
  have hnorm_d : ‖(d : ℂ)‖ = (d : ℝ) := Complex.norm_natCast d
  have hnorm_r : ‖(r : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by dsimp only [r]; positivity)]
  have hq2_norm : ‖q₂‖ = ‖β‖ ^ 2 / 2 := by
    dsimp only [q₂]
    rw [norm_div, Complex.norm_pow, Complex.norm_ofNat]
  have h1 : ‖(d : ℂ) * (q₁ * β)‖ ≤ t ^ 2 / 2 * ‖β‖ := by
    rw [Complex.norm_mul, Complex.norm_mul, hnorm_d, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hdq (norm_nonneg _)
  have h2 : ‖(d : ℂ) * (β * q₂)‖ = (d : ℝ) * ‖β‖ ^ 3 / 2 := by
    rw [Complex.norm_mul, Complex.norm_mul, hnorm_d, hq2_norm]
    ring
  have h3 : ‖(d : ℂ) * (q₁ * q₂)‖ ≤ t ^ 2 / 4 * ‖β‖ ^ 2 := by
    rw [Complex.norm_mul, Complex.norm_mul, hnorm_d, ← mul_assoc, hq2_norm]
    calc
      (d : ℝ) * ‖q₁‖ * (‖β‖ ^ 2 / 2) ≤ t ^ 2 / 2 * (‖β‖ ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right hdq (by positivity)
      _ = t ^ 2 / 4 * ‖β‖ ^ 2 := by ring
  have h4 : ‖(1 - β + q₁) * ((d : ℂ) * Eβ)‖ ≤ (2 + t ^ 2 / 2) * ((d : ℝ) * ‖β‖ ^ 3) := by
    rw [Complex.norm_mul, Complex.norm_mul, hnorm_d]
    have hfront : ‖1 - β + q₁‖ ≤ 2 + t ^ 2 / 2 :=
      (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (by
        rw [norm_one]; linarith)) hq_le)
    exact mul_le_mul hfront (mul_le_mul_of_nonneg_left hEβ hd_pos.le)
      (by positivity) (by positivity)
  have h5 : ‖((d : ℂ) * (r : ℂ)) * Eα * Complex.exp β‖ ≤ (d : ℝ) * r * ‖α‖ ^ 3 := by
    rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_mul, hnorm_d, hnorm_r, hExpβ_norm,
      mul_one]
    exact mul_le_mul_of_nonneg_left hEα (by dsimp only [r]; positivity)
  have t1 := norm_sub_le ((d : ℂ) * (q₁ * β) - (d : ℂ) * (β * q₂) + (d : ℂ) * (q₁ * q₂) +
    (1 - β + q₁) * ((d : ℂ) * Eβ)) (((d : ℂ) * (r : ℂ)) * Eα * Complex.exp β)
  have t2 := norm_add_le ((d : ℂ) * (q₁ * β) - (d : ℂ) * (β * q₂) + (d : ℂ) * (q₁ * q₂))
    ((1 - β + q₁) * ((d : ℂ) * Eβ))
  have t3 := norm_add_le ((d : ℂ) * (q₁ * β) - (d : ℂ) * (β * q₂)) ((d : ℂ) * (q₁ * q₂))
  have t4 := norm_sub_le ((d : ℂ) * (q₁ * β)) ((d : ℂ) * (β * q₂))
  linarith

private lemma tendsto_natCast_mul_tiltedCharFunBase_sub_one {γ : ℝ} (hγ : 0 < γ)
    {ε : ℕ → ℝ} (hε : ∀ d, 0 < d → ε d ∈ Ioo 0 1) (hε_lim : Tendsto ε atTop (𝓝 0)) (t : ℝ) :
    let L := |Real.log (omega γ)|
    let a : ℕ → ℝ := fun d ↦ |Real.log (ε d ^ 2)|
    let b : ℕ → ℝ := fun d ↦ Real.sqrt (L * (1 + cOmega γ * a d / (d : ℝ)) * a d)
    let z : ℕ → ℂ := fun d ↦
      (1 - ((cOmega γ * a d / (d : ℝ) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (t : ℂ) * (L : ℂ) / (b d : ℂ)) - 1)) *
      Complex.exp (Complex.I * (t : ℂ) * (a d : ℂ) / ((d : ℂ) * (b d : ℂ)))
    Tendsto (fun d : ℕ ↦ (d : ℂ) * (z d - 1)) atTop (𝓝 ((t ^ 2 / 2 : ℝ) : ℂ)) := by
  intro L a b z
  have hb_lim : Tendsto b atTop atTop := tendsto_tiltedStd_atTop hγ hε hε_lim
  have hlog_pos : 0 < L := abs_log_omega_pos hγ
  let α : ℕ → ℂ := fun d ↦ Complex.I * (t : ℂ) * (L : ℂ) / (b d : ℂ)
  let β : ℕ → ℂ := fun d ↦ Complex.I * (t : ℂ) * (a d : ℂ) / ((d : ℂ) * (b d : ℂ))
  let r : ℕ → ℝ := fun d ↦ cOmega γ * a d / (d : ℝ)
  have hα_lim : Tendsto (fun d ↦ ‖α d‖) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun d ↦ |t| * L / b d) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hb_lim
    refine hdiv.congr' ?_
    filter_upwards [hb_lim.eventually (eventually_gt_atTop 0)] with d hbd
    dsimp only [α]
    rw [norm_div, Complex.norm_mul, Complex.norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg hbd.le]
  have hβ_le : ∀ᶠ d : ℕ in atTop, ‖β d‖ ≤ |t| / Real.sqrt (d : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with d hd
    exact tilted_beta_le_div_sqrt hγ (abs_log_sq_pos_of_mem (hε d hd)) hd
  have hsqrt_inv : Tendsto (fun d : ℕ ↦ (Real.sqrt (d : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hβ_lim : Tendsto (fun d ↦ ‖β d‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hβ_le ?_
    simpa [div_eq_mul_inv] using hsqrt_inv.const_mul |t|
  have hdβ3_lim : Tendsto (fun d : ℕ ↦ (d : ℝ) * ‖β d‖ ^ 3) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      (by simpa [div_eq_mul_inv] using hsqrt_inv.const_mul (|t| ^ 3))
    filter_upwards [eventually_ge_atTop 1, hβ_le] with d hd hbd
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hpow : ‖β d‖ ^ 3 ≤ (|t| / Real.sqrt (d : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (norm_nonneg _) hbd 3
    have hcalc : (d : ℝ) * (|t| / Real.sqrt (d : ℝ)) ^ 3 = |t| ^ 3 / Real.sqrt (d : ℝ) := by
      have hsq : Real.sqrt (d : ℝ) ^ 3 = (d : ℝ) * Real.sqrt (d : ℝ) := by
        rw [pow_succ, Real.sq_sqrt hd_pos.le]
      rw [div_pow, hsq]
      field_simp [hd_pos.ne', (Real.sqrt_pos.mpr hd_pos).ne']
    exact (mul_le_mul_of_nonneg_left hpow hd_pos.le).trans_eq hcalc
  have hdrα3_lim : Tendsto (fun d : ℕ ↦ (d : ℝ) * r d * ‖α d‖ ^ 3) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun d ↦ by
      dsimp only [r]
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · have ha_pos := abs_log_sq_pos_of_mem (hε d hd)
        have hc_pos := cOmega_pos hγ
        positivity) ?_
      (tendsto_const_nhds.div_atTop hb_lim : Tendsto (fun d ↦ |t| ^ 3 * L / b d) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop 1] with d hd
    exact tilted_d_mul_r_mul_alpha_cube_le hγ (abs_log_sq_pos_of_mem (hε d hd)) hd
  have hrem_lim : Tendsto (fun d : ℕ ↦ ‖(d : ℂ) * (z d - 1) - ((t ^ 2 / 2 : ℝ) : ℂ)‖)
      atTop (𝓝 0) := by
    have hdom : Tendsto (fun d : ℕ ↦
        (t ^ 2 / 2) * ‖β d‖ + ((d : ℝ) * ‖β d‖ ^ 3) / 2 + (t ^ 2 / 4) * ‖β d‖ ^ 2 +
          (2 + t ^ 2 / 2) * ((d : ℝ) * ‖β d‖ ^ 3) + (d : ℝ) * r d * ‖α d‖ ^ 3) atTop (𝓝 0) := by
      have h1 := hβ_lim.const_mul (t ^ 2 / 2)
      have h2 := hdβ3_lim.div_const 2
      have h3 := (hβ_lim.pow 2).const_mul (t ^ 2 / 4)
      have h4 := hdβ3_lim.const_mul (2 + t ^ 2 / 2)
      simpa using (((h1.add h2).add h3).add h4).add hdrα3_lim
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
    filter_upwards [eventually_ge_atTop 1,
      hα_lim.eventually (ge_mem_nhds zero_lt_one),
      hβ_lim.eventually (ge_mem_nhds zero_lt_one)] with d hd hα1 hβ1
    exact tiltedCharFunBase_sub_one_bound hγ (abs_log_sq_pos_of_mem (hε d hd)) hd hα1 hβ1
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hrem_lim

/-- Pointwise convergence of the characteristic functions of standardized optimally tilted sums
to `exp (-t² / 2)`. -/
theorem tendsto_charFun_tiltedSum_nuOpt {Ω : ℝ → Type*} [∀ ν, MeasurableSpace (Ω ν)]
    {P : ∀ ν, Measure (Ω ν)} {U : ∀ ν, ℕ → Ω ν → ℝ}
    (hU_indep : ∀ ν < 1, iIndepFun (U ν) (P ν))
    (hU_meas : ∀ ν < 1, ∀ j, Measurable (U ν j))
    {γ : ℝ} (hγ : 0 < γ) {ε : ℕ → ℝ} (hε : ∀ d, 0 < d → ε d ∈ Ioo 0 1)
    (hε_lim : Tendsto ε atTop (𝓝 0))
    (hU_pmf : ∀ ν < 1, ∀ (j k : ℕ),
      (P ν).real {x | U ν j x = (k : ℝ) * |Real.log (omega γ)|} = tiltedAtomPMF γ ν k)
    (t : ℝ) :
    Tendsto (fun d : ℕ ↦
      charFun ((P (nuOpt d γ (ε d))).map (fun ω ↦
        (∑ j ∈ Finset.range d, U (nuOpt d γ (ε d)) j ω -
          ∫ y, ∑ j ∈ Finset.range d, U (nuOpt d γ (ε d)) j y ∂P (nuOpt d γ (ε d))) /
        Real.sqrt (variance (fun ω ↦ ∑ j ∈ Finset.range d, U (nuOpt d γ (ε d)) j ω)
          (P (nuOpt d γ (ε d)))))) t)
      atTop (𝓝 (Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ)))) := by
  let L : ℝ := |Real.log (omega γ)|
  let a : ℕ → ℝ := fun d ↦ |Real.log (ε d ^ 2)|
  let b : ℕ → ℝ := fun d ↦ Real.sqrt (L * (1 + cOmega γ * a d / (d : ℝ)) * a d)
  let z : ℕ → ℂ := fun d ↦
    (1 - ((cOmega γ * a d / (d : ℝ) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * (t : ℂ) * (L : ℂ) / (b d : ℂ)) - 1)) *
    Complex.exp (Complex.I * (t : ℂ) * (a d : ℂ) / ((d : ℂ) * (b d : ℂ)))
  have hz_pow : Tendsto (fun d : ℕ ↦ z d ^ d) atTop (𝓝 (Complex.exp ((t ^ 2 / 2 : ℝ) : ℂ))) := by
    simpa only [add_sub_cancel] using Complex.tendsto_one_add_pow_exp_of_tendsto
      (tendsto_natCast_mul_tiltedCharFunBase_sub_one hγ hε hε_lim t)
  have hz_inv : Tendsto (fun d : ℕ ↦ (z d ^ d)⁻¹) atTop
      (𝓝 (Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ)))) := by
    simpa only [← Complex.exp_neg] using hz_pow.inv₀ (Complex.exp_ne_zero _)
  refine hz_inv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd1
  have hd : 0 < d := hd1
  have hν : nuOpt d γ (ε d) < 1 := nuOpt_lt_one hd hγ (hε d hd)
  let Ufin : Fin d → Ω (nuOpt d γ (ε d)) → ℝ := fun j ω ↦ U (nuOpt d γ (ε d)) j.val ω
  have hUfin_indep : iIndepFun Ufin (P (nuOpt d γ (ε d))) :=
    (hU_indep _ hν).precomp Fin.val_injective
  have hUfin_meas : ∀ j : Fin d, Measurable (Ufin j) :=
    fun j ↦ hU_meas _ hν j.val
  have hUfin_pmf : ∀ (j : Fin d) (k : ℕ),
      (P (nuOpt d γ (ε d))).real {x | Ufin j x = (k : ℝ) * L} =
        tiltedAtomPMF γ (nuOpt d γ (ε d)) k :=
    fun j k ↦ hU_pmf _ hν j.val k
  have hsum_eq : (fun ω ↦ ∑ j ∈ Finset.range d, U (nuOpt d γ (ε d)) j ω) =
      fun ω ↦ ∑ j : Fin d, Ufin j ω := by
    ext ω
    exact (Fin.sum_univ_eq_sum_range (fun j ↦ U (nuOpt d γ (ε d)) j ω) d).symm
  have hmean : ∫ y, ∑ j ∈ Finset.range d, U (nuOpt d γ (ε d)) j y ∂P (nuOpt d γ (ε d)) = a d := by
    rw [hsum_eq]
    exact integral_tiltedSum_nuOpt hd hUfin_indep hUfin_meas hγ (hε d hd) hUfin_pmf
  have hvar : Real.sqrt (variance (fun ω ↦ ∑ j ∈ Finset.range d, U (nuOpt d γ (ε d)) j ω)
      (P (nuOpt d γ (ε d)))) = b d := by
    rw [hsum_eq, variance_tiltedSum_nuOpt hd hUfin_indep hUfin_meas hγ (hε d hd) hUfin_pmf]
  have hS_meas : Measurable (fun ω ↦ ∑ j ∈ Finset.range d, U (nuOpt d γ (ε d)) j ω) :=
    Finset.measurable_fun_sum _ fun j _ ↦ hU_meas _ hν j
  rw [hmean, hvar, charFun_sub_div_eq hS_meas (a d) (b d) t, hsum_eq,
    charFun_tiltedSum_nuOpt hd hUfin_indep hUfin_meas hγ (hε d hd) hUfin_pmf (t / b d)]
  have harg1 : Complex.I * ((t / b d : ℝ) : ℂ) * (L : ℂ) =
      Complex.I * (t : ℂ) * (L : ℂ) / (b d : ℂ) := by
    push_cast
    ring
  have hfac1 : ((1 : ℂ) - ((cOmega γ * a d / (d : ℝ) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((t / b d : ℝ) : ℂ) * (L : ℂ)) - 1)) ^ (-(d : ℤ)) =
      ((1 - ((cOmega γ * a d / (d : ℝ) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (t : ℂ) * (L : ℂ) / (b d : ℂ)) - 1)) ^ d)⁻¹ := by
    rw [zpow_neg, zpow_natCast, harg1]
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hfac2 : Complex.exp (-(Complex.I * (t : ℂ) * (a d : ℂ) / (b d : ℂ))) =
      ((Complex.exp (Complex.I * (t : ℂ) * (a d : ℂ) / ((d : ℂ) * (b d : ℂ)))) ^ d)⁻¹ := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 1
    field_simp [hdC]
  rw [hfac1, hfac2, ← mul_inv, ← mul_pow]

/-! ### Distributional Convergence and Uniform Normal CDF Convergence -/

/-- Convergence in distribution of standardized optimally tilted sums (shifted over `d + 1`) to
the standard Gaussian law `gaussianReal 0 1`. -/
theorem tendstoInDistribution_tiltedSum_nuOpt {Ω : ℝ → Type*} [∀ ν, MeasurableSpace (Ω ν)]
    {P : ∀ ν, Measure (Ω ν)} {U : ∀ ν, ℕ → Ω ν → ℝ}
    (hU_indep : ∀ ν < 1, iIndepFun (U ν) (P ν))
    (hU_meas : ∀ ν < 1, ∀ j, Measurable (U ν j))
    {γ : ℝ} (hγ : 0 < γ) {ε : ℕ → ℝ} (hε : ∀ d, 0 < d → ε d ∈ Ioo 0 1)
    (hε_lim : Tendsto ε atTop (𝓝 0))
    (hU_pmf : ∀ ν < 1, ∀ (j k : ℕ),
      (P ν).real {x | U ν j x = (k : ℝ) * |Real.log (omega γ)|} = tiltedAtomPMF γ ν k) :
    have : ∀ d : ℕ, IsProbabilityMeasure (P (nuOpt (d + 1) γ (ε (d + 1)))) :=
      fun d ↦ (hU_indep _ (nuOpt_lt_one (Nat.succ_pos d) hγ
        (hε (d + 1) (Nat.succ_pos d)))).isProbabilityMeasure
    TendstoInDistribution
      (fun d : ℕ ↦ fun ω ↦
        (∑ j ∈ Finset.range (d + 1), U (nuOpt (d + 1) γ (ε (d + 1))) j ω -
          ∫ y, ∑ j ∈ Finset.range (d + 1), U (nuOpt (d + 1) γ (ε (d + 1))) j y
            ∂P (nuOpt (d + 1) γ (ε (d + 1)))) /
        Real.sqrt (variance
          (fun ω ↦ ∑ j ∈ Finset.range (d + 1), U (nuOpt (d + 1) γ (ε (d + 1))) j ω)
          (P (nuOpt (d + 1) γ (ε (d + 1))))))
      atTop (id : ℝ → ℝ) (fun d ↦ P (nuOpt (d + 1) γ (ε (d + 1)))) (gaussianReal 0 1) := by
  have : ∀ d : ℕ, IsProbabilityMeasure (P (nuOpt (d + 1) γ (ε (d + 1)))) :=
    fun d ↦ (hU_indep _ (nuOpt_lt_one (Nat.succ_pos d) hγ
      (hε (d + 1) (Nat.succ_pos d)))).isProbabilityMeasure
  refine TendstoInDistribution.of_tendsto_charFun (fun d ↦ ?_) aemeasurable_id fun t ↦ ?_
  · have hν := nuOpt_lt_one (Nat.succ_pos d) hγ (hε (d + 1) (Nat.succ_pos d))
    have hsum : Measurable (fun ω ↦
        ∑ j ∈ Finset.range (d + 1), U (nuOpt (d + 1) γ (ε (d + 1))) j ω) :=
      Finset.measurable_fun_sum _ fun j _ ↦ hU_meas _ hν j
    exact ((hsum.sub_const _).div_const _).aemeasurable
  · rw [Measure.map_id, charFun_gaussianReal]
    have hcf := (tendsto_charFun_tiltedSum_nuOpt hU_indep hU_meas hγ hε hε_lim hU_pmf t).comp
      (tendsto_add_atTop_nat 1)
    have hgauss : Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ)) =
        Complex.exp ((t : ℂ) * ((0 : ℝ) : ℂ) * Complex.I -
          (((1 : NNReal) : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) := by
      push_cast
      ring_nf
    simpa only [Function.comp_def, hgauss] using hcf

/-- Uniform convergence of the cumulative distribution functions of standardized optimally
tilted sums to the standard normal distribution function `cdf (gaussianReal 0 1)`. -/
theorem proposition_normal {Ω : ℝ → Type*} [∀ ν, MeasurableSpace (Ω ν)]
    {P : ∀ ν, Measure (Ω ν)} {U : ∀ ν, ℕ → Ω ν → ℝ}
    (hU_indep : ∀ ν < 1, iIndepFun (U ν) (P ν))
    (hU_meas : ∀ ν < 1, ∀ j, Measurable (U ν j))
    {γ : ℝ} (hγ : 0 < γ) {ε : ℕ → ℝ} (hε : ∀ d, 0 < d → ε d ∈ Ioo 0 1)
    (hε_lim : Tendsto ε atTop (𝓝 0))
    (hU_pmf : ∀ ν < 1, ∀ (j k : ℕ),
      (P ν).real {x | U ν j x = (k : ℝ) * |Real.log (omega γ)|} = tiltedAtomPMF γ ν k) :
    Tendsto (fun d : ℕ ↦ sSup (Set.range fun x : ℝ ↦
      |(P (nuOpt d γ (ε d))).real
        {ω | (∑ j ∈ Finset.range d, U (nuOpt d γ (ε d)) j ω -
          ∫ y, ∑ j ∈ Finset.range d, U (nuOpt d γ (ε d)) j y ∂P (nuOpt d γ (ε d))) /
          Real.sqrt (variance (fun ω ↦ ∑ j ∈ Finset.range d, U (nuOpt d γ (ε d)) j ω)
            (P (nuOpt d γ (ε d)))) ≤ x} -
        cdf (gaussianReal 0 1) x|)) atTop (𝓝 0) := by
  have : ∀ d : ℕ, IsProbabilityMeasure (P (nuOpt (d + 1) γ (ε (d + 1)))) :=
    fun d ↦ (hU_indep _ (nuOpt_lt_one (Nat.succ_pos d) hγ
      (hε (d + 1) (Nat.succ_pos d)))).isProbabilityMeasure
  have hdist := tendstoInDistribution_tiltedSum_nuOpt hU_indep hU_meas hγ hε hε_lim hU_pmf
  have hae : ∀ d : ℕ, AEMeasurable (fun ω ↦
      (∑ j ∈ Finset.range (d + 1), U (nuOpt (d + 1) γ (ε (d + 1))) j ω -
        ∫ y, ∑ j ∈ Finset.range (d + 1), U (nuOpt (d + 1) γ (ε (d + 1))) j y
          ∂P (nuOpt (d + 1) γ (ε (d + 1)))) /
      Real.sqrt (variance
        (fun ω ↦ ∑ j ∈ Finset.range (d + 1), U (nuOpt (d + 1) γ (ε (d + 1))) j ω)
        (P (nuOpt (d + 1) γ (ε (d + 1))))))
      (P (nuOpt (d + 1) γ (ε (d + 1)))) := fun d ↦ by
    have hν := nuOpt_lt_one (Nat.succ_pos d) hγ (hε (d + 1) (Nat.succ_pos d))
    exact (((Finset.measurable_fun_sum _ fun j _ ↦
      hU_meas _ hν j).sub_const _).div_const _).aemeasurable
  have hshift := (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
    (m := 0) (v := 1) one_ne_zero hae (HasLaw.id (μ := gaussianReal 0 1))).mp hdist
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- Specialization of `proposition_normal` to the canonical infinite product probability space
`geomInfSpace` and coordinate variables `canonicalGeomRV`. -/
theorem proposition_normal_canonical {γ : ℝ} (hγ : 0 < γ) {ε : ℕ → ℝ}
    (hε : ∀ d, 0 < d → ε d ∈ Ioo 0 1) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun d : ℕ ↦ sSup (Set.range fun x : ℝ ↦
      |(geomInfSpace (tiltedSuccessProb γ (nuOpt d γ (ε d)))).real
        {ω | (∑ j ∈ Finset.range d,
            canonicalGeomRV (tiltedSuccessProb γ (nuOpt d γ (ε d))) γ j ω -
          ∫ y, ∑ j ∈ Finset.range d,
            canonicalGeomRV (tiltedSuccessProb γ (nuOpt d γ (ε d))) γ j y
            ∂geomInfSpace (tiltedSuccessProb γ (nuOpt d γ (ε d)))) /
          Real.sqrt (variance
            (fun ω ↦ ∑ j ∈ Finset.range d,
              canonicalGeomRV (tiltedSuccessProb γ (nuOpt d γ (ε d))) γ j ω)
            (geomInfSpace (tiltedSuccessProb γ (nuOpt d γ (ε d))))) ≤ x} -
        cdf (gaussianReal 0 1) x|)) atTop (𝓝 0) :=
  proposition_normal
    (Ω := fun _ ↦ ℕ → ℕ)
    (P := fun ν ↦ geomInfSpace (tiltedSuccessProb γ ν))
    (U := fun ν ↦ canonicalGeomRV (tiltedSuccessProb γ ν) γ)
    (fun _ _ ↦ iIndepFun_canonicalGeomRV (tiltedSuccessProb γ _) γ)
    (fun _ _ j ↦ measurable_canonicalGeomRV (tiltedSuccessProb γ _) γ j)
    hγ hε hε_lim
    (fun _ hν j k ↦ geomInfSpace_real_canonicalGeomRV_tiltedPMF hγ hν j k)

/-! ### Disproof of the Unnormalized `1 / √π` Formula -/

/-- The unnormalized normal-like integral `(√π)⁻¹ * ∫ u in Set.Iic x, exp (-(u ^ 2 / 2))`,
missing the factor `2` inside the square root. -/
noncomputable def wrongNormalCdf (x : ℝ) : ℝ :=
  (Real.sqrt Real.pi)⁻¹ * ∫ u in Set.Iic x, Real.exp (-(u ^ 2 / 2))

/-- Defining equation for `wrongNormalCdf`. -/
lemma wrongNormalCdf_def (x : ℝ) :
    wrongNormalCdf x = (Real.sqrt Real.pi)⁻¹ * ∫ u in Set.Iic x, Real.exp (-(u ^ 2 / 2)) :=
  wrongNormalCdf.eq_1 x

/-- Integral representation of the true standard normal cumulative distribution function
`cdf (gaussianReal 0 1) x = (√(2 * π))⁻¹ * ∫ u in Set.Iic x, exp (-(u ^ 2 / 2))`. -/
theorem cdf_gaussianReal_zero_one_eq_inv_sqrt_two_pi (x : ℝ) :
    cdf (gaussianReal 0 1) x =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in Set.Iic x, Real.exp (-(u ^ 2 / 2)) := by
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun u _ ↦
      gaussianPDFReal_nonneg 0 1 u)]
  have hdens : ∀ u ∈ Set.Iic x,
      gaussianPDFReal 0 1 u = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2)) := by
    intro u _
    rw [gaussianPDFReal_def]
    simp [neg_div]
  rw [setIntegral_congr_fun measurableSet_Iic hdens, integral_const_mul]

/-- The unnormalized integral `wrongNormalCdf x` equals `√2 * cdf (gaussianReal 0 1) x` for
every `x : ℝ`. -/
theorem wrongNormalCdf_eq_sqrt_two_mul_cdf (x : ℝ) :
    wrongNormalCdf x = Real.sqrt 2 * cdf (gaussianReal 0 1) x := by
  rw [wrongNormalCdf_def, cdf_gaussianReal_zero_one_eq_inv_sqrt_two_pi, ← mul_assoc,
    Real.sqrt_mul zero_le_two Real.pi, mul_inv]
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp [hsq2]

private lemma tendsto_wrongNormalCdf_atTop :
    Tendsto wrongNormalCdf atTop (𝓝 (Real.sqrt 2)) := by
  have hfun : wrongNormalCdf = fun x ↦ Real.sqrt 2 * cdf (gaussianReal 0 1) x := by
    ext x
    exact wrongNormalCdf_eq_sqrt_two_mul_cdf x
  rw [hfun]
  simpa only [mul_one] using tendsto_const_nhds.mul (tendsto_cdf_atTop (gaussianReal 0 1))

private lemma sqrt_two_sub_one_le_sSup_abs_sub_wrongNormalCdf {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] (X : α → ℝ) :
    Real.sqrt 2 - 1 ≤ sSup (Set.range fun x : ℝ ↦ |μ.real {ω | X ω ≤ x} - wrongNormalCdf x|) := by
  have hbdd : BddAbove (Set.range fun x : ℝ ↦ |μ.real {ω | X ω ≤ x} - wrongNormalCdf x|) := by
    refine ⟨1 + Real.sqrt 2, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hw_nn : 0 ≤ wrongNormalCdf x := by
      rw [wrongNormalCdf_eq_sqrt_two_mul_cdf]
      exact mul_nonneg (Real.sqrt_nonneg 2) (cdf_nonneg _ _)
    have hw_le : wrongNormalCdf x ≤ Real.sqrt 2 := by
      rw [wrongNormalCdf_eq_sqrt_two_mul_cdf]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (cdf_le_one _ _)
    exact (abs_sub _ _).trans (add_le_add
      ((abs_of_nonneg measureReal_nonneg).trans_le measureReal_le_one)
      ((abs_of_nonneg hw_nn).trans_le hw_le))
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨x, hx⟩ :=
    (tendsto_wrongNormalCdf_atTop.eventually (lt_mem_nhds (sub_lt_self (Real.sqrt 2) hδ))).exists
  have hμ_le : μ.real {ω | X ω ≤ x} ≤ 1 := measureReal_le_one
  have hpt : Real.sqrt 2 - 1 ≤ |μ.real {ω | X ω ≤ x} - wrongNormalCdf x| + δ := by
    have hdiff : Real.sqrt 2 - 1 - δ < wrongNormalCdf x - μ.real {ω | X ω ≤ x} := by linarith
    have habs : wrongNormalCdf x - μ.real {ω | X ω ≤ x} ≤
        |μ.real {ω | X ω ≤ x} - wrongNormalCdf x| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith
  linarith [le_csSup hbdd ⟨x, rfl⟩]

/-- Disproof of uniform convergence to `wrongNormalCdf`: replacing `cdf (gaussianReal 0 1)` by
`wrongNormalCdf`, the uniform supremum distance is at least `√2 - 1 > 0` for all `d ≥ 1` and
therefore does not tend to `0` as `d → ∞`. -/
theorem not_tendsto_sup_abs_cdf_wrong_norm {Ω : ℝ → Type*} [∀ ν, MeasurableSpace (Ω ν)]
    {P : ∀ ν, Measure (Ω ν)} {U : ∀ ν, ℕ → Ω ν → ℝ}
    (hU_indep : ∀ ν < 1, iIndepFun (U ν) (P ν)) {γ : ℝ} (hγ : 0 < γ)
    {ε : ℕ → ℝ} (hε : ∀ d, 0 < d → ε d ∈ Ioo 0 1) :
    ¬ Tendsto (fun d : ℕ ↦ sSup (Set.range fun x : ℝ ↦
      |(P (nuOpt d γ (ε d))).real
        {ω | (∑ j ∈ Finset.range d, U (nuOpt d γ (ε d)) j ω -
          ∫ y, ∑ j ∈ Finset.range d, U (nuOpt d γ (ε d)) j y ∂P (nuOpt d γ (ε d))) /
          Real.sqrt (variance (fun ω ↦ ∑ j ∈ Finset.range d, U (nuOpt d γ (ε d)) j ω)
            (P (nuOpt d γ (ε d)))) ≤ x} -
        wrongNormalCdf x|)) atTop (𝓝 0) := by
  intro hlim
  have hpos : 0 < Real.sqrt 2 - 1 := by
    rw [sub_pos]
    exact Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)
  obtain ⟨d, hd1, hdlt⟩ :=
    ((eventually_ge_atTop 1).and (hlim.eventually (gt_mem_nhds hpos))).exists
  have hν : nuOpt d γ (ε d) < 1 := nuOpt_lt_one hd1 hγ (hε d hd1)
  have hprob : IsProbabilityMeasure (P (nuOpt d γ (ε d))) :=
    (hU_indep _ hν).isProbabilityMeasure
  exact not_lt_of_ge (sqrt_two_sub_one_le_sSup_abs_sub_wrongNormalCdf _) hdlt

/-- Concrete witness showing failure of uniform convergence to `wrongNormalCdf` on
`geomInfSpace` and `canonicalGeomRV` with `γ = 1` and `ε d = 1 / (d + 2)`. -/
theorem not_tendsto_sup_abs_cdf_wrong_norm_canonical :
    ¬ Tendsto (fun d : ℕ ↦ sSup (Set.range fun x : ℝ ↦
      |(geomInfSpace (tiltedSuccessProb 1 (nuOpt d 1 (1 / ((d : ℝ) + 2))))).real
        {ω | (∑ j ∈ Finset.range d,
            canonicalGeomRV (tiltedSuccessProb 1 (nuOpt d 1 (1 / ((d : ℝ) + 2)))) 1 j ω -
          ∫ y, ∑ j ∈ Finset.range d,
            canonicalGeomRV (tiltedSuccessProb 1 (nuOpt d 1 (1 / ((d : ℝ) + 2)))) 1 j y
            ∂geomInfSpace (tiltedSuccessProb 1 (nuOpt d 1 (1 / ((d : ℝ) + 2))))) /
          Real.sqrt (variance
            (fun ω ↦ ∑ j ∈ Finset.range d,
              canonicalGeomRV (tiltedSuccessProb 1 (nuOpt d 1 (1 / ((d : ℝ) + 2)))) 1 j ω)
            (geomInfSpace (tiltedSuccessProb 1 (nuOpt d 1 (1 / ((d : ℝ) + 2)))))) ≤ x} -
        wrongNormalCdf x|)) atTop (𝓝 0) :=
  not_tendsto_sup_abs_cdf_wrong_norm
    (Ω := fun _ ↦ ℕ → ℕ)
    (P := fun ν ↦ geomInfSpace (tiltedSuccessProb 1 ν))
    (U := fun ν ↦ canonicalGeomRV (tiltedSuccessProb 1 ν) 1)
    (fun _ _ ↦ iIndepFun_canonicalGeomRV (tiltedSuccessProb 1 _) 1)
    zero_lt_one
    (fun d _ ↦ ⟨by positivity, by
      rw [div_lt_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) d]⟩)

end Papers.arxiv_2306_14239
