module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. N. Koutsokostas, S. Sypsas, O. Evnin, T.
   P. Horikis, D. J. Frantzeskakis, "Nonlinear instability and solitons in a self-gravitating
   fluid", arXiv:2312.16577 (v1), https://arxiv.org/abs/2312.16577v1, DOI:
   https://doi.org/10.1002/mma.9912. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2312_16577.ModulationalInstability

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Modulational Instability Growth Rate, Arrest Time, and Integrated Amplification

Formalization of the second half of Section 4 of G. N. Koutsokostas, S. Sypsas, O. Evnin, T. P.
Horikis, and D. J. Frantzeskakis, *Nonlinear instability and solitons in a self-gravitating fluid*,
`arXiv:2312.16577v1` (compiled source `fluid14.tex`, Section 4, lines 974–1104), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_16577.miGrowthRate`,
  `Papers.arxiv_2312_16577.miGrowthRate_sq_eq_neg_modulationFreqSq`,
  `Papers.arxiv_2312_16577.arrestTime`,
  `Papers.arxiv_2312_16577.criticalWavenumberSq_eq_K_sq_at_arrestTime`,
  `Papers.arxiv_2312_16577.miGrowthRate_strictAntiOn_T2`: time-dependent growth rate
  $\mathrm{Im}(\Omega)(K, T_2)$ (`ngr`), critical arrest time $T_2^{(c)}$ (`line 1023`), and
  monotonic decrease of the growth rate and instability bandwidth with $T_2$.
- `Papers.arxiv_2312_16577.miRatioW`, `Papers.arxiv_2312_16577.growthFunctionF`,
  `Papers.arxiv_2312_16577.integral_miGrowthRate_eq_growthFunctionF`,
  `Papers.arxiv_2312_16577.exp_integral_miGrowthRate_eq`: Fundamental Theorem of Calculus
  evaluation of the integrated growth exponent $\int_{T_0}^{T_2^{(c)}} \mathrm{Im}(\Omega)\,dT_2'
  = A_0^2 T_0 |\gamma(k)| F(w)$ (`Fofw`, lines 1029–1038).
- `Papers.arxiv_2312_16577.hasDerivAt_growthFunctionF`,
  `Papers.arxiv_2312_16577.growthFunctionF_critical_point_iff`,
  `Papers.arxiv_2312_16577.exists_growthFunctionF_critical_point`,
  `Papers.arxiv_2312_16577.tendsto_growthFunctionF_atTop`: critical point $w_c \in (11.9, 12.1)$
  with $F(w_c) = 2\sqrt{w_c - 1}/w_c \in (0.55, 0.56)$ and asymptotic decay
  $\lim_{w\to\infty} F(w) = 0$.
- `Papers.arxiv_2312_16577.miWavenumber`,
  `Papers.arxiv_2312_16577.miRatioW_at_miWavenumber`: most unstable modulation wavenumber
  $k_{\mathrm{MI}}(k) = \epsilon \sqrt{\gamma(k)/(3\omega''(k))} A_0$ (line 1080).

## Source correspondence

- Equation `ngr` (line 982) and Figure `imo2` (lines 997–1009): `miGrowthRate`,
  `miGrowthRate_sq_eq_neg_modulationFreqSq`, `miGrowthRate_strictAntiOn_T2`.
- Critical arrest time (line 1023): `arrestTime`, `arrestTime_pos`,
  `criticalWavenumberSq_eq_K_sq_mul_arrestTime_ratio`, `criticalWavenumberSq_eq_K_sq_at_arrestTime`.
- Integrated growth factor and Equation `Fofw` (lines 1029–1038): `miRatioW`, `growthFunctionF`,
  `integral_miGrowthRate_eq_growthFunctionF`, `exp_integral_miGrowthRate_eq`.
- Critical point $w_c$, maximum of $F(w)$, and asymptotic decay (lines 1052–1062, Figure `gr`):
  `hasDerivAt_growthFunctionF`, `growthFunctionF_critical_point_iff`,
  `growthFunctionF_eq_at_critical_point`, `exists_growthFunctionF_critical_point`,
  `tendsto_growthFunctionF_atTop`.
- Most unstable wavenumber $k_{\mathrm{MI}}(k)$ (line 1080): `miWavenumber`,
  `miRatioW_at_miWavenumber`.
-/

public section

namespace Papers.arxiv_2312_16577

open Filter Topology MeasureTheory intervalIntegral

/-! ### Time-dependent growth rate, arrest time, and integrated growth factor -/

/-- Time-dependent modulational instability growth rate
$\mathrm{Im}(\Omega)(K, T_2) = \frac{1}{2}|\omega''(k)| |K| \sqrt{K_c^2(T_2) - K^2}$
(`ngr`, line 982). -/
@[expose] noncomputable def miGrowthRate (ω'' γ A₀ T0 K T2 : ℝ) : ℝ :=
  (1 / 2) * |ω''| * |K| * Real.sqrt (criticalWavenumberSq ω'' γ A₀ T0 T2 - K ^ 2)

/-- Unfolding lemma for `miGrowthRate`. -/
theorem miGrowthRate_def :
    miGrowthRate = fun ω'' γ A₀ T0 K T2 ↦
      (1 / 2) * |ω''| * |K| * Real.sqrt (criticalWavenumberSq ω'' γ A₀ T0 T2 - K ^ 2) :=
  rfl

/-- Evaluation lemma for `miGrowthRate`. -/
@[simp]
theorem miGrowthRate_apply (ω'' γ A₀ T0 K T2 : ℝ) :
    miGrowthRate ω'' γ A₀ T0 K T2 =
      (1 / 2) * |ω''| * |K| * Real.sqrt (criticalWavenumberSq ω'' γ A₀ T0 T2 - K ^ 2) :=
  rfl

/-- Identity $(\mathrm{Im}\Omega)^2 = -\Omega^2(T_2)$ in the unstable regime
$K^2 \le K_c^2(T_2)$ (`ngr`, line 982). -/
theorem miGrowthRate_sq_eq_neg_modulationFreqSq {ω'' γ A₀ T0 K T2 : ℝ}
    (hω : ω'' ≠ 0) (hT2 : T2 ≠ 0)
    (hle : K ^ 2 ≤ criticalWavenumberSq ω'' γ A₀ T0 T2) :
    miGrowthRate ω'' γ A₀ T0 K T2 ^ 2 = -modulationFreqSq ω'' γ A₀ T0 K T2 := by
  rw [miGrowthRate_apply, modulationFreqSq_apply, mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt (sub_nonneg.mpr hle), sq_abs, sq_abs, criticalWavenumberSq_apply]
  field_simp [hω, hT2]
  ring

/-- Critical arrest time $T_2^{(c)} = \frac{T_0 |A_0|}{|K|} \sqrt{\frac{4|\gamma|}{|\omega''|}}$
at which $K_c^2(T_2^{(c)}) = K^2$ (`line 1023`). -/
@[expose] noncomputable def arrestTime (ω'' γ A₀ T0 K : ℝ) : ℝ :=
  (T0 * |A₀| / |K|) * Real.sqrt (4 * |γ| / |ω''|)

/-- Unfolding lemma for `arrestTime`. -/
theorem arrestTime_def :
    arrestTime = fun ω'' γ A₀ T0 K ↦ (T0 * |A₀| / |K|) * Real.sqrt (4 * |γ| / |ω''|) :=
  rfl

/-- Evaluation lemma for `arrestTime`. -/
@[simp]
theorem arrestTime_apply (ω'' γ A₀ T0 K : ℝ) :
    arrestTime ω'' γ A₀ T0 K = (T0 * |A₀| / |K|) * Real.sqrt (4 * |γ| / |ω''|) :=
  rfl

private lemma gamma_div_omega_eq_abs {ω'' γ : ℝ} (hω : ω'' ≠ 0) (hγω : 0 < γ * ω'') :
    γ / ω'' = |γ| / |ω''| := by
  rcases lt_trichotomy ω'' 0 with hω_neg | rfl | hω_pos
  · have hγ_neg : γ < 0 := by nlinarith
    rw [abs_of_neg hγ_neg, abs_of_neg hω_neg, neg_div_neg_eq]
  · exact absurd rfl hω
  · have hγ_pos : 0 < γ := pos_of_mul_pos_left hγω hω_pos.le
    rw [abs_of_pos hγ_pos, abs_of_pos hω_pos]

/-- Positivity of the arrest time $T_2^{(c)} > 0$. -/
theorem arrestTime_pos {ω'' γ A₀ T0 K : ℝ}
    (hω : ω'' ≠ 0) (hγω : 0 < γ * ω'') (hA₀ : A₀ ≠ 0) (hT0 : 0 < T0) (hK : K ≠ 0) :
    0 < arrestTime ω'' γ A₀ T0 K := by
  have hγ : γ ≠ 0 := left_ne_zero_of_mul hγω.ne'
  rw [arrestTime_apply]
  have h1 : 0 < T0 * |A₀| / |K| := div_pos (mul_pos hT0 (abs_pos.mpr hA₀)) (abs_pos.mpr hK)
  have h2 : 0 < Real.sqrt (4 * |γ| / |ω''|) :=
    Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) (abs_pos.mpr hγ)) (abs_pos.mpr hω))
  exact mul_pos h1 h2

/-- Relation $K_c^2(T_2) = K^2 (T_2^{(c)} / T_2)^2$ for $T_2 \ne 0$. -/
theorem criticalWavenumberSq_eq_K_sq_mul_arrestTime_ratio {ω'' γ A₀ T0 K T2 : ℝ}
    (hω : ω'' ≠ 0) (hγω : 0 < γ * ω'') (hK : K ≠ 0) (hT2 : T2 ≠ 0) :
    criticalWavenumberSq ω'' γ A₀ T0 T2 = K ^ 2 * (arrestTime ω'' γ A₀ T0 K / T2) ^ 2 := by
  rw [criticalWavenumberSq_apply, arrestTime_apply]
  simp only [div_pow, mul_pow]
  rw [Real.sq_sqrt (by positivity), sq_abs]
  have hrat : γ / ω'' = |γ| / |ω''| := gamma_div_omega_eq_abs hω hγω
  have h1 : 4 * γ * A₀ ^ 2 / ω'' = 4 * (γ / ω'') * A₀ ^ 2 := by ring
  rw [h1, hrat]
  have hK_abs : |K| ≠ 0 := abs_ne_zero.mpr hK
  have hω_abs : |ω''| ≠ 0 := abs_ne_zero.mpr hω
  field_simp [hK, hK_abs, hT2, hω_abs]
  rw [sq_abs]

/-- At the critical time $T_2 = T_2^{(c)}$, $K_c^2(T_2^{(c)}) = K^2$, and the instability is
quenched for $T_2 \ge T_2^{(c)}$ (`line 1023`). -/
theorem criticalWavenumberSq_eq_K_sq_at_arrestTime {ω'' γ A₀ T0 K : ℝ}
    (hω : ω'' ≠ 0) (hγω : 0 < γ * ω'') (hA₀ : A₀ ≠ 0) (hT0 : 0 < T0) (hK : K ≠ 0) :
    criticalWavenumberSq ω'' γ A₀ T0 (arrestTime ω'' γ A₀ T0 K) = K ^ 2 := by
  have hTc := (arrestTime_pos hω hγω hA₀ hT0 hK).ne'
  rw [criticalWavenumberSq_eq_K_sq_mul_arrestTime_ratio hω hγω hK hTc, div_self hTc, one_pow,
    mul_one]

/-- Monotonic decrease of the critical instability bandwidth $K_c^2(T_2)$ with respect to
$T_2 > 0$ (`Fig. imo2`, lines 997–1009). -/
theorem criticalWavenumberSq_strictAntiOn_T2 {ω'' γ A₀ T0 : ℝ}
    (hω : ω'' ≠ 0) (hγω : 0 < γ * ω'') (hA₀ : A₀ ≠ 0) (hT0 : T0 ≠ 0) :
    StrictAntiOn (criticalWavenumberSq ω'' γ A₀ T0) (Set.Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have h1 : 0 < t₁ := ht₁
  have h2 : 0 < t₂ := ht₂
  have hrat : γ / ω'' = |γ| / |ω''| := gamma_div_omega_eq_abs hω hγω
  have hγ : γ ≠ 0 := left_ne_zero_of_mul hγω.ne'
  have hpref : 0 < 4 * |γ| / |ω''| * A₀ ^ 2 := by
    have : 0 < |γ| := abs_pos.mpr hγ
    have : 0 < |ω''| := abs_pos.mpr hω
    have : 0 < A₀ ^ 2 := sq_pos_of_ne_zero hA₀
    positivity
  have hsq : (T0 / t₂) ^ 2 < (T0 / t₁) ^ 2 := by
    have hs1 : (T0 / t₁) ^ 2 = T0 ^ 2 * (t₁ ^ 2)⁻¹ := by ring
    have hs2 : (T0 / t₂) ^ 2 = T0 ^ 2 * (t₂ ^ 2)⁻¹ := by ring
    rw [hs1, hs2]
    have ht_sq : t₁ ^ 2 < t₂ ^ 2 := by nlinarith
    have hinv : (t₂ ^ 2)⁻¹ < (t₁ ^ 2)⁻¹ := inv_strictAnti₀ (sq_pos_of_ne_zero h1.ne') ht_sq
    exact mul_lt_mul_of_pos_left hinv (sq_pos_of_ne_zero hT0)
  rw [criticalWavenumberSq_apply, criticalWavenumberSq_apply]
  have heq : 4 * γ * A₀ ^ 2 / ω'' = 4 * |γ| / |ω''| * A₀ ^ 2 := by
    calc
      4 * γ * A₀ ^ 2 / ω'' = 4 * (γ / ω'') * A₀ ^ 2 := by ring
      _ = 4 * (|γ| / |ω''|) * A₀ ^ 2 := by rw [hrat]
      _ = 4 * |γ| / |ω''| * A₀ ^ 2 := by ring
  rw [heq]
  exact mul_lt_mul_of_pos_left hsq hpref

/-- Monotonic decrease of the growth rate $\mathrm{Im}(\Omega)(K, T_2)$ with respect to
$T_2 \in (0, T_2^{(c)})$ (`Fig. imo2`, lines 997–1009). -/
theorem miGrowthRate_strictAntiOn_T2 {ω'' γ A₀ T0 K : ℝ}
    (hω : ω'' ≠ 0) (hγω : 0 < γ * ω'') (hA₀ : A₀ ≠ 0) (hT0 : 0 < T0) (hK : K ≠ 0) :
    StrictAntiOn (miGrowthRate ω'' γ A₀ T0 K) (Set.Ioo 0 (arrestTime ω'' γ A₀ T0 K)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hTc := arrestTime_pos hω hγω hA₀ hT0 hK
  have hKc1 : criticalWavenumberSq ω'' γ A₀ T0 t₁ = K ^ 2 * (arrestTime ω'' γ A₀ T0 K / t₁) ^ 2 :=
    criticalWavenumberSq_eq_K_sq_mul_arrestTime_ratio hω hγω hK ht₁.1.ne'
  have hKc2 : criticalWavenumberSq ω'' γ A₀ T0 t₂ = K ^ 2 * (arrestTime ω'' γ A₀ T0 K / t₂) ^ 2 :=
    criticalWavenumberSq_eq_K_sq_mul_arrestTime_ratio hω hγω hK ht₂.1.ne'
  have hratio : arrestTime ω'' γ A₀ T0 K / t₂ < arrestTime ω'' γ A₀ T0 K / t₁ :=
    div_lt_div_of_pos_left hTc ht₁.1 hlt
  have hratio_pos : 0 < arrestTime ω'' γ A₀ T0 K / t₂ := div_pos hTc ht₂.1
  have hsq : (arrestTime ω'' γ A₀ T0 K / t₂) ^ 2 < (arrestTime ω'' γ A₀ T0 K / t₁) ^ 2 :=
    sq_lt_sq.mpr
      (by rw [abs_of_pos hratio_pos, abs_of_pos (lt_trans hratio_pos hratio)]; exact hratio)
  have hK2 : 0 < K ^ 2 := sq_pos_of_ne_zero hK
  have hKc_lt : criticalWavenumberSq ω'' γ A₀ T0 t₂ < criticalWavenumberSq ω'' γ A₀ T0 t₁ := by
    rw [hKc1, hKc2]; exact mul_lt_mul_of_pos_left hsq hK2
  have hnonneg2 : 0 ≤ criticalWavenumberSq ω'' γ A₀ T0 t₂ - K ^ 2 := by
    rw [hKc2, sub_nonneg]
    have hgt1 : 1 < arrestTime ω'' γ A₀ T0 K / t₂ := (one_lt_div ht₂.1).mpr ht₂.2
    nlinarith [sq_nonneg (arrestTime ω'' γ A₀ T0 K / t₂ - 1)]
  rw [miGrowthRate_apply, miGrowthRate_apply]
  have hpre : 0 < (1 / 2 : ℝ) * |ω''| * |K| := by
    have : 0 < |ω''| := abs_pos.mpr hω
    have : 0 < |K| := abs_pos.mpr hK
    positivity
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hnonneg2 (by linarith)) hpre

/-- Dimensionless wavenumber ratio $w = K_c^2(T_0) / K^2 = \frac{4\gamma A_0^2}{\omega'' K^2}$
(`Fofw`, line 1037). -/
@[expose] noncomputable def miRatioW (ω'' γ A₀ K : ℝ) : ℝ :=
  4 * γ * A₀ ^ 2 / (ω'' * K ^ 2)

/-- Unfolding lemma for `miRatioW`. -/
theorem miRatioW_def :
    miRatioW = fun ω'' γ A₀ K ↦ 4 * γ * A₀ ^ 2 / (ω'' * K ^ 2) :=
  rfl

/-- Evaluation lemma for `miRatioW`. -/
@[simp]
theorem miRatioW_apply (ω'' γ A₀ K : ℝ) :
    miRatioW ω'' γ A₀ K = 4 * γ * A₀ ^ 2 / (ω'' * K ^ 2) :=
  rfl

/-- Universal integrated growth function
$F(w) = \frac{2}{w}\left[\sqrt{w}\ln\left(\sqrt{w} + \sqrt{w - 1}\right) - \sqrt{w - 1}\right]$
(`Fofw`, line 1036). -/
@[expose] noncomputable def growthFunctionF (w : ℝ) : ℝ :=
  (2 / w) * (Real.sqrt w * Real.log (Real.sqrt w + Real.sqrt (w - 1)) - Real.sqrt (w - 1))

/-- Unfolding lemma for `growthFunctionF`. -/
theorem growthFunctionF_def :
    growthFunctionF = fun w ↦
      (2 / w) * (Real.sqrt w * Real.log (Real.sqrt w + Real.sqrt (w - 1)) - Real.sqrt (w - 1)) :=
  rfl

/-- Evaluation lemma for `growthFunctionF`. -/
@[simp]
theorem growthFunctionF_apply (w : ℝ) :
    growthFunctionF w =
      (2 / w) * (Real.sqrt w * Real.log (Real.sqrt w + Real.sqrt (w - 1)) - Real.sqrt (w - 1)) :=
  rfl

private noncomputable def growthAuxPsi (x : ℝ) : ℝ :=
  Real.log (x + Real.sqrt (x ^ 2 - 1)) - Real.sqrt (x ^ 2 - 1) / x

private lemma hasDerivAt_growthAuxPsi {x : ℝ} (hx : 1 < x) :
    HasDerivAt growthAuxPsi (Real.sqrt (x ^ 2 - 1) / x ^ 2) x := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hx2 : 0 < x ^ 2 - 1 := by nlinarith
  have hs_ne : Real.sqrt (x ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hx2).ne'
  have hsum_pos : 0 < x + Real.sqrt (x ^ 2 - 1) := by positivity
  have hsq : Real.sqrt (x ^ 2 - 1) ^ 2 = x ^ 2 - 1 := Real.sq_sqrt hx2.le
  have hsq_deriv : HasDerivAt (fun u : ℝ ↦ u ^ 2 - 1) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).sub_const (1 : ℝ))
  have hsqrt_deriv :
      HasDerivAt (fun u : ℝ ↦ Real.sqrt (u ^ 2 - 1)) (x / Real.sqrt (x ^ 2 - 1)) x := by
    convert hsq_deriv.sqrt hx2.ne' using 1
    field_simp [hs_ne]
  have hsum_deriv :
      HasDerivAt (fun u : ℝ ↦ u + Real.sqrt (u ^ 2 - 1)) (1 + x / Real.sqrt (x ^ 2 - 1)) x :=
    (hasDerivAt_id x).add hsqrt_deriv
  have hlog_deriv :
      HasDerivAt (fun u : ℝ ↦ Real.log (u + Real.sqrt (u ^ 2 - 1)))
        (1 / Real.sqrt (x ^ 2 - 1)) x := by
    convert hsum_deriv.log hsum_pos.ne' using 1
    have hsum_ne : x + Real.sqrt (x ^ 2 - 1) ≠ 0 := hsum_pos.ne'
    field_simp [hs_ne, hsum_ne]
    nlinarith [hsq]
  have hquot_deriv :
      HasDerivAt (fun u : ℝ ↦ Real.sqrt (u ^ 2 - 1) / u)
        ((x ^ 2 - (x ^ 2 - 1)) / (x ^ 2 * Real.sqrt (x ^ 2 - 1))) x := by
    have h1 := hsqrt_deriv.div (hasDerivAt_id x) hx0.ne'
    change HasDerivAt (fun u : ℝ ↦ Real.sqrt (u ^ 2 - 1) / u)
      ((x / Real.sqrt (x ^ 2 - 1) * x - Real.sqrt (x ^ 2 - 1) * 1) / x ^ 2) x at h1
    convert h1 using 1
    field_simp [hs_ne, hx0.ne']
    linear_combination hsq
  have hdiff := hlog_deriv.sub hquot_deriv
  change HasDerivAt growthAuxPsi _ x at hdiff
  convert hdiff using 1
  field_simp [hs_ne, hx0.ne']
  linear_combination hsq

private lemma continuousOn_growthAuxPsi : ContinuousOn growthAuxPsi (Set.Ici 1) := by
  have h1 : ContinuousOn (fun x : ℝ ↦ x + Real.sqrt (x ^ 2 - 1)) (Set.Ici 1) :=
    continuousOn_id.add (Real.continuous_sqrt.comp_continuousOn
      ((continuousOn_pow 2).sub continuousOn_const))
  have hne : ∀ x ∈ Set.Ici (1 : ℝ), x + Real.sqrt (x ^ 2 - 1) ≠ 0 := by
    intro x hx
    have hx1 : 1 ≤ x := hx
    have hs : 0 ≤ Real.sqrt (x ^ 2 - 1) := Real.sqrt_nonneg _
    linarith
  have hlog : ContinuousOn (fun x : ℝ ↦ Real.log (x + Real.sqrt (x ^ 2 - 1))) (Set.Ici 1) :=
    ContinuousOn.log h1 hne
  have hquot : ContinuousOn (fun x : ℝ ↦ Real.sqrt (x ^ 2 - 1) / x) (Set.Ici 1) :=
    (Real.continuous_sqrt.comp_continuousOn
      ((continuousOn_pow 2).sub continuousOn_const)).div continuousOn_id
      (fun x hx ↦ (lt_of_lt_of_le zero_lt_one hx).ne')
  exact hlog.sub hquot

private lemma miRatioW_eq_arrestTime_ratio_sq {ω'' γ A₀ T0 K : ℝ}
    (hω : ω'' ≠ 0) (hγω : 0 < γ * ω'') (hT0 : 0 < T0) (hK : K ≠ 0) :
    miRatioW ω'' γ A₀ K = (arrestTime ω'' γ A₀ T0 K / T0) ^ 2 := by
  dsimp [miRatioW, arrestTime]
  rw [div_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity), sq_abs]
  have hrat : γ / ω'' = |γ| / |ω''| := gamma_div_omega_eq_abs hω hγω
  have h1 : 4 * γ * A₀ ^ 2 / (ω'' * K ^ 2) = 4 * (γ / ω'') * A₀ ^ 2 / K ^ 2 := by ring
  rw [h1, hrat]
  have hω_abs : |ω''| ≠ 0 := abs_ne_zero.mpr hω
  field_simp [hT0.ne', hK, hω_abs]
  rw [sq_abs]

private lemma integral_miGrowthRate_eq_growthFunctionF_of_lt {ω'' γ A₀ T0 K : ℝ}
    (hω : ω'' ≠ 0) (hγω : 0 < γ * ω'') (hA₀ : A₀ ≠ 0) (hT0 : 0 < T0) (hK : 0 < K)
    (hw : 1 < miRatioW ω'' γ A₀ K) :
    (∫ T2' in T0..(arrestTime ω'' γ A₀ T0 K), miGrowthRate ω'' γ A₀ T0 K T2') =
      A₀ ^ 2 * T0 * |γ| * growthFunctionF (miRatioW ω'' γ A₀ K) := by
  set Tc := arrestTime ω'' γ A₀ T0 K
  set w := miRatioW ω'' γ A₀ K
  have hTc_pos : 0 < Tc := arrestTime_pos hω hγω hA₀ hT0 hK.ne'
  have hw_eq_ratio : w = (Tc / T0) ^ 2 := miRatioW_eq_arrestTime_ratio_sq hω hγω hT0 hK.ne'
  have hT0_lt_Tc : T0 < Tc := by
    have hgt1 : 1 < (Tc / T0) ^ 2 := hw_eq_ratio ▸ hw
    have hpos : 0 < Tc / T0 := div_pos hTc_pos hT0
    have : 1 < Tc / T0 := by nlinarith
    exact (one_lt_div hT0).mp this
  let c := (1 / 2 : ℝ) * |ω''| * K ^ 2
  let H : ℝ → ℝ := fun t ↦ -(c * Tc) * growthAuxPsi (Tc / t)
  have hH_cont : ContinuousOn H (Set.Icc T0 Tc) := by
    have hdiv : ContinuousOn (fun t : ℝ ↦ Tc / t) (Set.Icc T0 Tc) :=
      continuousOn_const.div continuousOn_id (fun t ht ↦ (lt_of_lt_of_le hT0 ht.1).ne')
    have hmaps : Set.MapsTo (fun t : ℝ ↦ Tc / t) (Set.Icc T0 Tc) (Set.Ici 1) := by
      intro t ht
      exact (one_le_div (lt_of_lt_of_le hT0 ht.1)).mpr ht.2
    exact continuousOn_const.mul (continuousOn_growthAuxPsi.comp hdiv hmaps)
  have hH_deriv : ∀ t ∈ Set.Ioo T0 Tc, HasDerivAt H (miGrowthRate ω'' γ A₀ T0 K t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_trans hT0 ht.1
    have hx_gt1 : 1 < Tc / t := (one_lt_div ht_pos).mpr ht.2
    have hdiv_d : HasDerivAt (fun s : ℝ ↦ Tc / s) (-(Tc / t ^ 2)) t := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_inv ht_pos.ne').const_mul Tc)
    have hcomp : HasDerivAt H
        (-(c * Tc) * (Real.sqrt ((Tc / t) ^ 2 - 1) / (Tc / t) ^ 2 * -(Tc / t ^ 2))) t := by
      simpa [H, Function.comp_def] using
        ((hasDerivAt_growthAuxPsi hx_gt1).comp t hdiv_d).const_mul (-(c * Tc))
    convert hcomp using 1
    rw [miGrowthRate_apply, criticalWavenumberSq_eq_K_sq_mul_arrestTime_ratio hω hγω hK.ne'
      ht_pos.ne', abs_of_pos hK]
    change 1 / 2 * |ω''| * K * Real.sqrt (K ^ 2 * (Tc / t) ^ 2 - K ^ 2) =
      -(c * Tc) * (Real.sqrt ((Tc / t) ^ 2 - 1) / (Tc / t) ^ 2 * -(Tc / t ^ 2))
    have hfact : K ^ 2 * (Tc / t) ^ 2 - K ^ 2 = K ^ 2 * ((Tc / t) ^ 2 - 1) := by ring
    rw [hfact, Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK.le]
    dsimp [c]
    field_simp [hTc_pos.ne', ht_pos.ne']
  have hcont_int : ContinuousOn (miGrowthRate ω'' γ A₀ T0 K) (Set.uIcc T0 Tc) := by
    rw [Set.uIcc_of_le hT0_lt_Tc.le]
    have hkc : ContinuousOn (fun t : ℝ ↦ criticalWavenumberSq ω'' γ A₀ T0 t - K ^ 2)
        (Set.Icc T0 Tc) := by
      have hdiv2 : ContinuousOn (fun t : ℝ ↦ (T0 / t) ^ 2) (Set.Icc T0 Tc) :=
        (continuousOn_const.div continuousOn_id
          (fun t (ht : t ∈ Set.Icc T0 Tc) ↦ (lt_of_lt_of_le hT0 ht.1).ne')).pow 2
      exact (continuousOn_const.mul hdiv2).sub continuousOn_const
    exact continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hkc)
  have hftc : (∫ T2' in T0..Tc, miGrowthRate ω'' γ A₀ T0 K T2') = H Tc - H T0 :=
    integral_eq_sub_of_hasDerivAt_of_le hT0_lt_Tc.le hH_cont hH_deriv hcont_int.intervalIntegrable
  rw [hftc]
  have hHTc : H Tc = 0 := by
    dsimp [H, growthAuxPsi]
    rw [div_self hTc_pos.ne']
    norm_num
  have hHT0 : H T0 = -(c * T0 * (Real.sqrt w * Real.log (Real.sqrt w + Real.sqrt (w - 1)) -
      Real.sqrt (w - 1))) := by
    dsimp [H, growthAuxPsi]
    rw [hw_eq_ratio, Real.sqrt_sq (div_pos hTc_pos hT0).le]
    have hratio_ne : Tc / T0 ≠ 0 := (div_pos hTc_pos hT0).ne'
    field_simp [hratio_ne]
  rw [hHTc, hHT0, zero_sub, neg_neg, growthFunctionF_apply]
  have hc_eq : c * w = 2 * A₀ ^ 2 * |γ| := by
    dsimp [c, w, miRatioW]
    have hrat : γ / ω'' = |γ| / |ω''| := gamma_div_omega_eq_abs hω hγω
    have h1 : 4 * γ * A₀ ^ 2 / (ω'' * K ^ 2) = 4 * (γ / ω'') * A₀ ^ 2 / K ^ 2 := by ring
    rw [h1, hrat]
    have hω_abs : |ω''| ≠ 0 := abs_ne_zero.mpr hω
    field_simp [hK.ne', hω_abs]
    ring
  have hw_ne : w ≠ 0 := (lt_trans zero_lt_one hw).ne'
  calc
    c * T0 * (Real.sqrt w * Real.log (Real.sqrt w + Real.sqrt (w - 1)) - Real.sqrt (w - 1))
      = (c * w) * T0 * ((1 / w) *
          (Real.sqrt w * Real.log (Real.sqrt w + Real.sqrt (w - 1)) - Real.sqrt (w - 1))) := by
          field_simp [hw_ne]
    _ = A₀ ^ 2 * T0 * |γ| *
          ((2 / w) * (Real.sqrt w * Real.log (Real.sqrt w + Real.sqrt (w - 1)) -
            Real.sqrt (w - 1))) := by
          rw [hc_eq]; ring

/-- Exact Fundamental Theorem of Calculus evaluation of the accumulated growth exponent
$\int_{T_0}^{T_2^{(c)}} \mathrm{Im}(\Omega)(K, T_2')\,dT_2' = A_0^2 T_0 |\gamma(k)| F(w)$
for $w \ge 1$ (`Fofw`, lines 1029–1038). -/
theorem integral_miGrowthRate_eq_growthFunctionF {ω'' γ A₀ T0 K : ℝ}
    (hω : ω'' ≠ 0) (hγω : 0 < γ * ω'') (hA₀ : A₀ ≠ 0) (hT0 : 0 < T0) (hK : 0 < K)
    (hw : 1 ≤ miRatioW ω'' γ A₀ K) :
    (∫ T2' in T0..(arrestTime ω'' γ A₀ T0 K), miGrowthRate ω'' γ A₀ T0 K T2') =
      A₀ ^ 2 * T0 * |γ| * growthFunctionF (miRatioW ω'' γ A₀ K) := by
  rcases eq_or_lt_of_le hw with hw_eq | hw_lt
  · have hTc_pos : 0 < arrestTime ω'' γ A₀ T0 K := arrestTime_pos hω hγω hA₀ hT0 hK.ne'
    have hsq1 : (arrestTime ω'' γ A₀ T0 K / T0) ^ 2 = 1 := by
      rw [← miRatioW_eq_arrestTime_ratio_sq hω hγω hT0 hK.ne', ← hw_eq]
    have hratio_pos : 0 < arrestTime ω'' γ A₀ T0 K / T0 := div_pos hTc_pos hT0
    have hratio1 : arrestTime ω'' γ A₀ T0 K / T0 = 1 := by nlinarith
    have hTc_eq : arrestTime ω'' γ A₀ T0 K = T0 := (div_eq_one_iff_eq hT0.ne').mp hratio1
    have hF1 : growthFunctionF 1 = 0 := by simp [growthFunctionF_apply]
    rw [hTc_eq, intervalIntegral.integral_same, ← hw_eq, hF1, mul_zero]
  · exact integral_miGrowthRate_eq_growthFunctionF_of_lt hω hγω hA₀ hT0 hK hw_lt

/-- Exponential amplification factor $\Gamma(K) = \exp\left(\int_{T_0}^{T_2^{(c)}}
\mathrm{Im}(\Omega)\,dT_2'\right) = \exp\left(A_0^2 T_0 |\gamma(k)| F(w)\right)$
for $w \ge 1$ (lines 1029–1038). -/
theorem exp_integral_miGrowthRate_eq {ω'' γ A₀ T0 K : ℝ}
    (hω : ω'' ≠ 0) (hγω : 0 < γ * ω'') (hA₀ : A₀ ≠ 0) (hT0 : 0 < T0) (hK : 0 < K)
    (hw : 1 ≤ miRatioW ω'' γ A₀ K) :
    Real.exp (∫ T2' in T0..(arrestTime ω'' γ A₀ T0 K), miGrowthRate ω'' γ A₀ T0 K T2') =
      Real.exp (A₀ ^ 2 * T0 * |γ| * growthFunctionF (miRatioW ω'' γ A₀ K)) := by
  rw [integral_miGrowthRate_eq_growthFunctionF hω hγω hA₀ hT0 hK hw]

/-! ### Critical point $w_c$, maximum of $F(w)$, and asymptotic decay -/

private lemma hasDerivAt_log_sqrt_add {w : ℝ} (hw : 1 < w) :
    HasDerivAt (fun u : ℝ ↦ Real.log (Real.sqrt u + Real.sqrt (u - 1)))
      (1 / (2 * Real.sqrt w * Real.sqrt (w - 1))) w := by
  have hw0 : 0 < w := lt_trans zero_lt_one hw
  have hw1 : 0 < w - 1 := sub_pos.mpr hw
  have hsw_ne : Real.sqrt w ≠ 0 := (Real.sqrt_pos.mpr hw0).ne'
  have hsw1_ne : Real.sqrt (w - 1) ≠ 0 := (Real.sqrt_pos.mpr hw1).ne'
  have hsum_pos : 0 < Real.sqrt w + Real.sqrt (w - 1) := by positivity
  have hsw : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt w)) w := by
    simpa using (hasDerivAt_id w).sqrt hw0.ne'
  have hsw1 : HasDerivAt (fun u : ℝ ↦ Real.sqrt (u - 1)) (1 / (2 * Real.sqrt (w - 1))) w := by
    simpa using ((hasDerivAt_id w).sub_const (1 : ℝ)).sqrt hw1.ne'
  convert (hsw.add hsw1).log hsum_pos.ne' using 1
  have hsum_ne : Real.sqrt w + Real.sqrt (w - 1) ≠ 0 := hsum_pos.ne'
  dsimp only [Pi.add_apply]
  field_simp [hsw_ne, hsw1_ne, hsum_ne]
  ring

/-- Exact derivative of $F(w)$ for $w > 1$:
$F'(w) = \frac{2\sqrt{w - 1} - \sqrt{w}\ln(\sqrt{w} + \sqrt{w - 1})}{w^2}$. -/
theorem hasDerivAt_growthFunctionF {w : ℝ} (hw : 1 < w) :
    HasDerivAt growthFunctionF
      ((2 * Real.sqrt (w - 1) - Real.sqrt w * Real.log (Real.sqrt w + Real.sqrt (w - 1))) /
        w ^ 2) w := by
  have hw0 : 0 < w := lt_trans zero_lt_one hw
  have hw1 : 0 < w - 1 := sub_pos.mpr hw
  have hsw_ne : Real.sqrt w ≠ 0 := (Real.sqrt_pos.mpr hw0).ne'
  have hsw1_ne : Real.sqrt (w - 1) ≠ 0 := (Real.sqrt_pos.mpr hw1).ne'
  have hsq_w : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw0.le
  have hsw : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt w)) w := by
    simpa using (hasDerivAt_id w).sqrt hw0.ne'
  have hsw1 : HasDerivAt (fun u : ℝ ↦ Real.sqrt (u - 1)) (1 / (2 * Real.sqrt (w - 1))) w := by
    simpa using ((hasDerivAt_id w).sub_const (1 : ℝ)).sqrt hw1.ne'
  have hlog := hasDerivAt_log_sqrt_add hw
  have hpre : HasDerivAt (fun u : ℝ ↦ 2 / u) (-(2 / w ^ 2)) w := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_inv hw0.ne').const_mul (2 : ℝ))
  have hinner := (hsw.mul hlog).sub hsw1
  have hprod : HasDerivAt growthFunctionF _ w := hpre.mul hinner
  convert hprod using 1
  field_simp [hw0.ne', hsw_ne, hsw1_ne]
  linear_combination Real.sqrt (w - 1) * Real.log (Real.sqrt w + Real.sqrt (w - 1)) * hsq_w

/-- Critical point equation (line 1058) and value at extremum
$F(w_c) = \frac{2\sqrt{w_c - 1}}{w_c}$ (line 1052). -/
theorem growthFunctionF_critical_point_iff {w : ℝ} (hw : 1 < w) :
    deriv growthFunctionF w = 0 ↔
      2 * Real.sqrt (w - 1) = Real.sqrt w * Real.log (Real.sqrt w + Real.sqrt (w - 1)) := by
  rw [(hasDerivAt_growthFunctionF hw).deriv, div_eq_zero_iff]
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 (lt_trans zero_lt_one hw).ne'
  simp [hw2, sub_eq_zero]

/-- At any root $w_c > 1$ of $2\sqrt{w_c - 1} = \sqrt{w_c}\ln(\sqrt{w_c} + \sqrt{w_c - 1})$,
$F(w_c) = \frac{2\sqrt{w_c - 1}}{w_c}$ (line 1052). -/
theorem growthFunctionF_eq_at_critical_point {wc : ℝ} (hwc : 1 < wc)
    (heq : 2 * Real.sqrt (wc - 1) = Real.sqrt wc * Real.log (Real.sqrt wc + Real.sqrt (wc - 1))) :
    growthFunctionF wc = 2 * Real.sqrt (wc - 1) / wc ∧ 0 < growthFunctionF wc := by
  have hF : growthFunctionF wc = 2 * Real.sqrt (wc - 1) / wc := by
    rw [growthFunctionF_apply, ← heq]
    ring
  have hpos : 0 < growthFunctionF wc := by
    rw [hF]
    exact div_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr (sub_pos.mpr hwc)))
      (lt_trans zero_lt_one hwc)
  exact ⟨hF, hpos⟩

private lemma exp_one_bounds : (2.71828 : ℝ) ≤ Real.exp 1 ∧ Real.exp 1 ≤ 2.71829 :=
  ⟨by linarith [Real.exp_one_gt_d9], by linarith [Real.exp_one_lt_d9]⟩

private lemma log_bounds_via_exp2 {y : ℝ} (hy : 0 < y) :
    2 - 2 * (Real.exp 1 / Real.sqrt y - 1) ≤ Real.log y ∧
      Real.log y ≤ 2 + (y / Real.exp 1 ^ 2 - 1) := by
  have he2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    simp [← Real.exp_nat_mul]
  have he2_pos : 0 < Real.exp 2 := Real.exp_pos 2
  have hlog_eq : Real.log y = 2 + Real.log (y / Real.exp 2) := by
    rw [Real.log_div hy.ne' he2_pos.ne', Real.log_exp]
    ring
  have hup : Real.log (y / Real.exp 2) ≤ y / Real.exp 2 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hy he2_pos)
  have hsw_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hsqrt_rel : Real.log (y / Real.exp 2) = -2 * Real.log (Real.exp 1 / Real.sqrt y) := by
    have h1 : y / Real.exp 2 = (Real.exp 1 / Real.sqrt y)⁻¹ ^ 2 := by
      rw [inv_div, div_pow, Real.sq_sqrt hy.le, he2]
    rw [h1, Real.log_pow, Real.log_inv]
    push_cast
    ring
  have hdn_raw : Real.log (Real.exp 1 / Real.sqrt y) ≤ Real.exp 1 / Real.sqrt y - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos 1) hsw_pos)
  rw [hlog_eq]
  refine ⟨?_, ?_⟩
  · rw [hsqrt_rel]; linarith
  · rw [← he2]; linarith

/-- Existence of the unique critical point $w_c \in (11.9, 12.1)$ of $F(w)$ satisfying
$2\sqrt{w_c - 1} = \sqrt{w_c}\ln(\sqrt{w_c} + \sqrt{w_c - 1})$ (line 1058), with peak value
$F(w_c) = \frac{2\sqrt{w_c - 1}}{w_c} \in (0.55, 0.56)$ (lines 1052–1062). -/
theorem exists_growthFunctionF_critical_point :
    ∃ wc ∈ Set.Ioo (11.9 : ℝ) 12.1,
      2 * Real.sqrt (wc - 1) = Real.sqrt wc * Real.log (Real.sqrt wc + Real.sqrt (wc - 1)) ∧
        deriv growthFunctionF wc = 0 ∧
        growthFunctionF wc = 2 * Real.sqrt (wc - 1) / wc ∧
        0.55 < growthFunctionF wc ∧ growthFunctionF wc < 0.56 := by
  let g : ℝ → ℝ := fun w ↦
    2 * Real.sqrt (w - 1) - Real.sqrt w * Real.log (Real.sqrt w + Real.sqrt (w - 1))
  have hg_cont : ContinuousOn g (Set.Icc (11.9 : ℝ) 12.1) := by
    have h1 : ContinuousOn (fun w : ℝ ↦ 2 * Real.sqrt (w - 1)) (Set.Icc 11.9 12.1) :=
      continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
        (continuousOn_id.sub continuousOn_const))
    have hsum : ContinuousOn (fun w : ℝ ↦ Real.sqrt w + Real.sqrt (w - 1)) (Set.Icc 11.9 12.1) :=
      (Real.continuous_sqrt.comp_continuousOn continuousOn_id).add
        (Real.continuous_sqrt.comp_continuousOn (continuousOn_id.sub continuousOn_const))
    have hne : ∀ w ∈ Set.Icc (11.9 : ℝ) 12.1, Real.sqrt w + Real.sqrt (w - 1) ≠ 0 := by
      intro w hw
      have : 0 < Real.sqrt w := Real.sqrt_pos.mpr (by linarith [hw.1])
      have : 0 ≤ Real.sqrt (w - 1) := Real.sqrt_nonneg _
      linarith
    exact h1.sub ((Real.continuous_sqrt.comp_continuousOn continuousOn_id).mul
      (ContinuousOn.log hsum hne))
  obtain ⟨he_lo, he_hi⟩ := exp_one_bounds
  have he2_lo : (7.3890 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith
  -- Lower endpoint w = 11.9: g(11.9) > 0
  have hg_lo : 0 < g 11.9 := by
    have hs119_lo : (3.4496 : ℝ) < Real.sqrt 11.9 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.4496)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hs119_hi : Real.sqrt 11.9 < 3.4497 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.4497)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hs109_lo : (3.3015 : ℝ) < Real.sqrt (11.9 - 1) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.3015)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hs109_hi : Real.sqrt (11.9 - 1) < 3.3016 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.3016)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    let y₁ := Real.sqrt 11.9 + Real.sqrt (11.9 - 1)
    have hy₁_pos : 0 < y₁ := by dsimp [y₁]; linarith
    have hy₁_hi : y₁ < 6.7513 := by dsimp [y₁]; linarith
    have hlog₁ : Real.log y₁ ≤ 2 + (y₁ / Real.exp 1 ^ 2 - 1) := (log_bounds_via_exp2 hy₁_pos).2
    have hdiv₁ : y₁ / Real.exp 1 ^ 2 < 6.7513 / 7.3890 :=
      (div_le_div_of_nonneg_left hy₁_pos.le (by norm_num) he2_lo).trans_lt
        (div_lt_div_of_pos_right hy₁_hi (by norm_num))
    have hlog₁_hi : Real.log y₁ < 1.9137 := by linarith
    dsimp [g, y₁] at hlog₁_hi ⊢
    nlinarith
  -- Upper endpoint w = 12.1: g(12.1) < 0
  have hg_hi : g 12.1 < 0 := by
    have hs121_lo : (3.4785 : ℝ) < Real.sqrt 12.1 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.4785)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hs111_lo : (3.3316 : ℝ) < Real.sqrt (12.1 - 1) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.3316)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hs111_hi : Real.sqrt (12.1 - 1) < 3.3317 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.3317)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    let y₂ := Real.sqrt 12.1 + Real.sqrt (12.1 - 1)
    have hy₂_lo : (6.8101 : ℝ) < y₂ := by dsimp [y₂]; linarith
    have hy₂_pos : 0 < y₂ := by linarith
    have hsy₂_lo : (2.6096 : ℝ) < Real.sqrt y₂ := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.6096)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hlog₂ : 2 - 2 * (Real.exp 1 / Real.sqrt y₂ - 1) ≤ Real.log y₂ :=
      (log_bounds_via_exp2 hy₂_pos).1
    have hdiv₂ : Real.exp 1 / Real.sqrt y₂ < 2.71829 / 2.6096 :=
      (div_le_div_of_nonneg_right he_hi (Real.sqrt_nonneg y₂)).trans_lt
        (div_lt_div_of_pos_left (by norm_num) (by norm_num) hsy₂_lo)
    have hlog₂_lo : (1.9166 : ℝ) < Real.log y₂ := by linarith
    dsimp [g, y₂] at hlog₂_lo ⊢
    nlinarith
  obtain ⟨wc, hwc_mem, hwc_zero⟩ :=
    intermediate_value_Icc' (by norm_num : (11.9 : ℝ) ≤ 12.1) hg_cont ⟨hg_hi.le, hg_lo.le⟩
  have hwc_ne_lo : wc ≠ 11.9 := fun h ↦ by rw [h] at hwc_zero; linarith
  have hwc_ne_hi : wc ≠ 12.1 := fun h ↦ by rw [h] at hwc_zero; linarith
  have hwc_ioo : wc ∈ Set.Ioo (11.9 : ℝ) 12.1 :=
    ⟨lt_of_le_of_ne hwc_mem.1 hwc_ne_lo.symm, lt_of_le_of_ne hwc_mem.2 hwc_ne_hi⟩
  have heq : 2 * Real.sqrt (wc - 1) = Real.sqrt wc * Real.log (Real.sqrt wc + Real.sqrt (wc - 1)) :=
    sub_eq_zero.mp hwc_zero
  have hFwc : growthFunctionF wc = 2 * Real.sqrt (wc - 1) / wc :=
    (growthFunctionF_eq_at_critical_point (by linarith [hwc_ioo.1]) heq).1
  have hs_hi : Real.sqrt (wc - 1) < 3.3317 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.3317)]
    exact Real.sqrt_lt_sqrt (by linarith [hwc_ioo.1]) (by linarith [hwc_ioo.2])
  have hF_lo : 0.55 < growthFunctionF wc := by
    rw [hFwc, lt_div_iff₀ (by linarith [hwc_ioo.1])]
    have hsq_lt : (0.55 * wc) ^ 2 < (2 * Real.sqrt (wc - 1)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith [hwc_ioo.1])]
      have hquad :
          4 * (wc - 1) - (0.55 * wc) ^ 2 =
            0.3025 * (12.1 - wc) * (wc - 11.9) + (39.556975 - 3.26 * wc) := by
        ring
      have h1 : 0 < 0.3025 * (12.1 - wc) * (wc - 11.9) := by
        have : 0 < 12.1 - wc := sub_pos.mpr hwc_ioo.2
        have : 0 < wc - 11.9 := sub_pos.mpr hwc_ioo.1
        positivity
      linarith [hwc_ioo.1, hwc_ioo.2]
    nlinarith [hwc_ioo.1, Real.sqrt_nonneg (wc - 1)]
  have hF_hi : growthFunctionF wc < 0.56 := by
    rw [hFwc, div_lt_iff₀ (by linarith [hwc_ioo.1])]
    nlinarith [hwc_ioo.1, hs_hi]
  exact ⟨wc, hwc_ioo, heq,
    (growthFunctionF_critical_point_iff (by linarith [hwc_ioo.1])).mpr heq,
    hFwc, hF_lo, hF_hi⟩

private noncomputable def growthDerivFactor (w : ℝ) : ℝ :=
  2 * Real.sqrt (1 - 1 / w) - Real.log (Real.sqrt w + Real.sqrt (w - 1))

private lemma continuousOn_growthDerivFactor : ContinuousOn growthDerivFactor (Set.Ici 1) := by
  have h1 : ContinuousOn (fun w : ℝ ↦ 2 * Real.sqrt (1 - 1 / w)) (Set.Ici 1) :=
    continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.sub (continuousOn_const.div continuousOn_id
        (fun w hw ↦ (lt_of_lt_of_le zero_lt_one hw).ne'))))
  have hsum : ContinuousOn (fun w : ℝ ↦ Real.sqrt w + Real.sqrt (w - 1)) (Set.Ici 1) :=
    (Real.continuous_sqrt.comp_continuousOn continuousOn_id).add
      (Real.continuous_sqrt.comp_continuousOn (continuousOn_id.sub continuousOn_const))
  have hne : ∀ w ∈ Set.Ici (1 : ℝ), Real.sqrt w + Real.sqrt (w - 1) ≠ 0 := by
    intro w hw
    have : 0 < Real.sqrt w := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hw)
    have : 0 ≤ Real.sqrt (w - 1) := Real.sqrt_nonneg _
    linarith
  exact h1.sub (ContinuousOn.log hsum hne)

private lemma growthDerivFactor_one : growthDerivFactor 1 = 0 := by
  simp [growthDerivFactor]

private lemma growthDerivFactor_mul_sqrt {w : ℝ} (hw : 1 ≤ w) :
    Real.sqrt w * growthDerivFactor w =
      2 * Real.sqrt (w - 1) - Real.sqrt w * Real.log (Real.sqrt w + Real.sqrt (w - 1)) := by
  have hw0 : 0 < w := lt_of_lt_of_le zero_lt_one hw
  have hmul : Real.sqrt w * Real.sqrt (1 - 1 / w) = Real.sqrt (w - 1) := by
    rw [← Real.sqrt_mul hw0.le, show w * (1 - 1 / w) = w - 1 by field_simp [hw0.ne']]
  dsimp [growthDerivFactor]
  linarith

private lemma hasDerivAt_growthDerivFactor {w : ℝ} (hw : 1 < w) :
    HasDerivAt growthDerivFactor
      ((2 - w) / (2 * w * Real.sqrt w * Real.sqrt (w - 1))) w := by
  have hw0 : 0 < w := lt_trans zero_lt_one hw
  have hw1 : 0 < w - 1 := sub_pos.mpr hw
  have h1w : 0 < 1 - 1 / w := by rw [sub_pos, div_lt_one hw0]; exact hw
  have hsub_inv : HasDerivAt (fun u : ℝ ↦ 1 - 1 / u) (1 / w ^ 2) w := by
    have hd : HasDerivAt (fun u : ℝ ↦ 1 - u⁻¹) (0 - -(w ^ 2)⁻¹) w :=
      (hasDerivAt_const w (1 : ℝ)).sub (hasDerivAt_inv hw0.ne')
    have hfn : (fun u : ℝ ↦ 1 - u⁻¹) = fun u : ℝ ↦ 1 - 1 / u := by ext u; simp [one_div]
    rw [hfn] at hd
    exact hd.congr_deriv (by simp [one_div])
  have hsqrt1 :
      HasDerivAt (fun u : ℝ ↦ 2 * Real.sqrt (1 - 1 / u))
        (1 / (w * Real.sqrt w * Real.sqrt (w - 1))) w := by
    have hs := (hsub_inv.sqrt h1w.ne').const_mul (2 : ℝ)
    refine hs.congr_deriv ?_
    have hsr : Real.sqrt (1 - 1 / w) = Real.sqrt (w - 1) / Real.sqrt w := by
      rw [show 1 - 1 / w = (w - 1) / w by field_simp [hw0.ne'], Real.sqrt_div hw1.le w]
    have hsq : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw0.le
    have hsw_ne : Real.sqrt w ≠ 0 := (Real.sqrt_pos.mpr hw0).ne'
    have hsw1_ne : Real.sqrt (w - 1) ≠ 0 := (Real.sqrt_pos.mpr hw1).ne'
    rw [hsr]
    field_simp [hw0.ne', hsw_ne, hsw1_ne]
    linarith [hsq]
  have hd := hsqrt1.sub (hasDerivAt_log_sqrt_add hw)
  change HasDerivAt growthDerivFactor _ w at hd
  refine hd.congr_deriv ?_
  have hsw_ne : Real.sqrt w ≠ 0 := (Real.sqrt_pos.mpr hw0).ne'
  have hsw1_ne : Real.sqrt (w - 1) ≠ 0 := (Real.sqrt_pos.mpr hw1).ne'
  field_simp [hw0.ne', hsw_ne, hsw1_ne]

private lemma strictMonoOn_growthDerivFactor : StrictMonoOn growthDerivFactor (Set.Icc 1 2) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 1 2)
    (continuousOn_growthDerivFactor.mono Set.Icc_subset_Ici_self) fun w hw ↦ ?_
  rw [interior_Icc] at hw
  have hw0 : 0 < w := lt_trans zero_lt_one hw.1
  rw [(hasDerivAt_growthDerivFactor hw.1).deriv]
  have hnum : 0 < 2 - w := sub_pos.mpr hw.2
  have hsw : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw0
  have hsw1 : 0 < Real.sqrt (w - 1) := Real.sqrt_pos.mpr (sub_pos.mpr hw.1)
  positivity

private lemma strictAntiOn_growthDerivFactor : StrictAntiOn growthDerivFactor (Set.Ici 2) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 2)
    (continuousOn_growthDerivFactor.mono (Set.Ici_subset_Ici.mpr (by norm_num))) fun w hw ↦ ?_
  rw [interior_Ici] at hw
  have hw1 : 1 < w := lt_trans (by norm_num) hw
  have hw0 : 0 < w := lt_trans zero_lt_one hw1
  rw [(hasDerivAt_growthDerivFactor hw1).deriv]
  have hnum : 2 - w < 0 := sub_neg.mpr hw
  have hden : 0 < 2 * w * Real.sqrt w * Real.sqrt (w - 1) := by positivity
  exact div_neg_of_neg_of_pos hnum hden

private lemma continuousOn_growthFunctionF : ContinuousOn growthFunctionF (Set.Ici 1) := by
  have hpre : ContinuousOn (fun w : ℝ ↦ 2 / w) (Set.Ici 1) :=
    continuousOn_const.div continuousOn_id (fun w hw ↦ (lt_of_lt_of_le zero_lt_one hw).ne')
  have hsum : ContinuousOn (fun w : ℝ ↦ Real.sqrt w + Real.sqrt (w - 1)) (Set.Ici 1) :=
    (Real.continuous_sqrt.comp_continuousOn continuousOn_id).add
      (Real.continuous_sqrt.comp_continuousOn (continuousOn_id.sub continuousOn_const))
  have hne : ∀ w ∈ Set.Ici (1 : ℝ), Real.sqrt w + Real.sqrt (w - 1) ≠ 0 := by
    intro w hw
    have : 0 < Real.sqrt w := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hw)
    have : 0 ≤ Real.sqrt (w - 1) := Real.sqrt_nonneg _
    linarith
  have hinner :
      ContinuousOn
        (fun w : ℝ ↦ Real.sqrt w * Real.log (Real.sqrt w + Real.sqrt (w - 1)) - Real.sqrt (w - 1))
        (Set.Ici 1) :=
    ((Real.continuous_sqrt.comp_continuousOn continuousOn_id).mul
      (ContinuousOn.log hsum hne)).sub
      (Real.continuous_sqrt.comp_continuousOn (continuousOn_id.sub continuousOn_const))
  exact hpre.mul hinner

/-- The critical point $w_c \in (11.9, 12.1)$ is the unique critical point and strict global
maximum of $F$ on $[1, \infty)$: $F$ is strictly increasing on $[1, w_c]$ and strictly decreasing
on $[w_c, \infty)$ (`Fig. gr`, lines 1048–1062, 1098–1100). -/
theorem growthFunctionF_unique_maximum :
    ∃ wc ∈ Set.Ioo (11.9 : ℝ) 12.1,
      (∀ w, 1 < w → (deriv growthFunctionF w = 0 ↔ w = wc)) ∧
      (∀ w ∈ Set.Ioo 1 wc, 0 < deriv growthFunctionF w) ∧
      (∀ w ∈ Set.Ioi wc, deriv growthFunctionF w < 0) ∧
      StrictMonoOn growthFunctionF (Set.Icc 1 wc) ∧
      StrictAntiOn growthFunctionF (Set.Ici wc) ∧
      (∀ w ∈ Set.Ici 1, w ≠ wc → growthFunctionF w < growthFunctionF wc) ∧
      (0.55 < growthFunctionF wc ∧ growthFunctionF wc < 0.56) := by
  obtain ⟨wc, hwc_ioo, heq, hderiv_wc, _, hF_lo, hF_hi⟩ := exists_growthFunctionF_critical_point
  have hwc_gt1 : 1 < wc := by linarith [hwc_ioo.1]
  have hwc_gt2 : 2 < wc := by linarith [hwc_ioo.1]
  have hfactor_wc : growthDerivFactor wc = 0 := by
    have hsw : Real.sqrt wc ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have hmul := growthDerivFactor_mul_sqrt hwc_gt1.le
    have h0 : Real.sqrt wc * growthDerivFactor wc = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left hsw
  have hderiv_pos : ∀ w ∈ Set.Ioo 1 wc, 0 < deriv growthFunctionF w := by
    intro w hw
    have hw0 : 0 < w := lt_trans zero_lt_one hw.1
    have hfac_pos : 0 < growthDerivFactor w := by
      rcases le_or_gt w 2 with hw2 | hw2
      · rw [← growthDerivFactor_one]
        exact strictMonoOn_growthDerivFactor ⟨le_rfl, by norm_num⟩ ⟨hw.1.le, hw2⟩ hw.1
      · rw [← hfactor_wc]
        exact strictAntiOn_growthDerivFactor hw2.le hwc_gt2.le hw.2
    rw [(hasDerivAt_growthFunctionF hw.1).deriv, ← growthDerivFactor_mul_sqrt hw.1.le]
    have hsw : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw0
    positivity
  have hderiv_neg : ∀ w ∈ Set.Ioi wc, deriv growthFunctionF w < 0 := by
    intro w hw
    have hw1 : 1 < w := lt_trans hwc_gt1 hw
    have hw0 : 0 < w := lt_trans zero_lt_one hw1
    have hfac_neg : growthDerivFactor w < 0 := by
      rw [← hfactor_wc]
      exact strictAntiOn_growthDerivFactor hwc_gt2.le (lt_trans hwc_gt2 hw).le hw
    rw [(hasDerivAt_growthFunctionF hw1).deriv, ← growthDerivFactor_mul_sqrt hw1.le]
    have hnum : Real.sqrt w * growthDerivFactor w < 0 :=
      mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr hw0) hfac_neg
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_ne_zero hw0.ne')
  have hmono : StrictMonoOn growthFunctionF (Set.Icc 1 wc) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 1 wc)
      (continuousOn_growthFunctionF.mono (fun _ hx ↦ hx.1)) fun w hw ↦ ?_
    rw [interior_Icc] at hw
    exact hderiv_pos w hw
  have hanti : StrictAntiOn growthFunctionF (Set.Ici wc) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici wc)
      (continuousOn_growthFunctionF.mono (Set.Ici_subset_Ici.mpr hwc_gt1.le)) fun w hw ↦ ?_
    rw [interior_Ici] at hw
    exact hderiv_neg w hw
  refine ⟨wc, hwc_ioo, ?_, hderiv_pos, hderiv_neg, hmono, hanti, ?_, hF_lo, hF_hi⟩
  · intro w hw
    constructor
    · intro hdw
      rcases lt_trichotomy w wc with hlt | rfl | hgt
      · exact absurd hdw (hderiv_pos w ⟨hw, hlt⟩).ne'
      · rfl
      · exact absurd hdw (hderiv_neg w hgt).ne
    · rintro rfl; exact hderiv_wc
  · intro w hw hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmono ⟨hw, hlt.le⟩ ⟨hwc_gt1.le, le_rfl⟩ hlt
    · exact hanti le_rfl hgt.le hgt

/-- Asymptotic vanishing of the integrated growth function: $\lim_{w \to \infty} F(w) = 0$
(line 1061). -/
theorem tendsto_growthFunctionF_atTop : Tendsto growthFunctionF atTop (nhds 0) := by
  have hbound : ∀ᶠ w : ℝ in atTop, 0 ≤ growthFunctionF w ∧
      growthFunctionF w ≤ 8 * Real.sqrt 2 * (w ^ ((1 / 4 : ℝ)))⁻¹ := by
    filter_upwards [eventually_gt_atTop (Real.exp 1 ^ 2)] with w hw_exp
    have he_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hw : 1 < w := by nlinarith
    have hw0 : 0 < w := lt_trans zero_lt_one hw
    have hw1 : 0 < w - 1 := sub_pos.mpr hw
    have hsw_pos : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw0
    have hsw1_le : Real.sqrt (w - 1) ≤ Real.sqrt w := Real.sqrt_le_sqrt (by linarith)
    have hsw_ge_e : Real.exp 1 ≤ Real.sqrt w := by
      rw [← Real.sqrt_sq (Real.exp_pos 1).le]
      exact Real.sqrt_le_sqrt hw_exp.le
    have hsum_ge_e : Real.exp 1 ≤ Real.sqrt w + Real.sqrt (w - 1) := by
      linarith [Real.sqrt_nonneg (w - 1)]
    have hsum_le : Real.sqrt w + Real.sqrt (w - 1) ≤ 2 * Real.sqrt w := by linarith
    have hlog_ge1 : 1 ≤ Real.log (Real.sqrt w + Real.sqrt (w - 1)) := by
      calc
        (1 : ℝ) = Real.log (Real.exp 1) := Real.log_exp 1 |>.symm
        _ ≤ Real.log (Real.sqrt w + Real.sqrt (w - 1)) :=
            Real.log_le_log (Real.exp_pos 1) hsum_ge_e
    have hnum_nonneg :
        0 ≤ Real.sqrt w * Real.log (Real.sqrt w + Real.sqrt (w - 1)) - Real.sqrt (w - 1) := by
      nlinarith [hsw1_le, hsw_pos]
    refine ⟨mul_nonneg (by positivity) hnum_nonneg, ?_⟩
    have hlog_le : Real.log (Real.sqrt w + Real.sqrt (w - 1)) ≤ Real.log (2 * Real.sqrt w) :=
      Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 1) hsum_ge_e) hsum_le
    have hq_pos : 0 < Real.sqrt 2 * w ^ ((1 / 4 : ℝ)) := by positivity
    have hq_pow : (Real.sqrt 2 * w ^ ((1 / 4 : ℝ))) ^ 4 = (2 * Real.sqrt w) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (w ^ ((1 / 4 : ℝ))) 4, ← Real.rpow_mul hw0.le]
      norm_num
      have hs2 : Real.sqrt 2 ^ 4 = 4 := by
        calc
          Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
          _ = 4 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      rw [hs2, mul_pow, Real.sq_sqrt hw0.le]
      ring
    have hq_sq : (Real.sqrt 2 * w ^ ((1 / 4 : ℝ))) ^ 2 = 2 * Real.sqrt w := by
      have hnonneg1 : 0 ≤ (Real.sqrt 2 * w ^ ((1 / 4 : ℝ))) ^ 2 := sq_nonneg _
      have hnonneg2 : 0 ≤ 2 * Real.sqrt w := by positivity
      nlinarith
    have hlog_root : Real.log (2 * Real.sqrt w) ≤ 2 * (Real.sqrt 2 * w ^ ((1 / 4 : ℝ))) := by
      rw [← hq_sq, Real.log_pow]
      push_cast
      linarith [Real.log_le_sub_one_of_pos hq_pos]
    rw [growthFunctionF_apply]
    have hlog_bound :
        Real.log (Real.sqrt w + Real.sqrt (w - 1)) ≤ 2 * (Real.sqrt 2 * w ^ ((1 / 4 : ℝ))) :=
      hlog_le.trans hlog_root
    have hnum_le :
        Real.sqrt w * Real.log (Real.sqrt w + Real.sqrt (w - 1)) - Real.sqrt (w - 1) ≤
          Real.sqrt w * (2 * (Real.sqrt 2 * w ^ ((1 / 4 : ℝ)))) := by
      have hmul :
          Real.sqrt w * Real.log (Real.sqrt w + Real.sqrt (w - 1)) ≤
            Real.sqrt w * (2 * (Real.sqrt 2 * w ^ ((1 / 4 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hlog_bound hsw_pos.le
      linarith [Real.sqrt_nonneg (w - 1)]
    have hstep1 :
        (2 / w) * (Real.sqrt w * Real.log (Real.sqrt w + Real.sqrt (w - 1)) - Real.sqrt (w - 1)) ≤
          (2 / w) * (Real.sqrt w * (2 * (Real.sqrt 2 * w ^ ((1 / 4 : ℝ))))) :=
      mul_le_mul_of_nonneg_left hnum_le (by positivity)
    have hw_split : w = Real.sqrt w * (w ^ ((1 / 4 : ℝ))) ^ 2 := by
      rw [← Real.rpow_natCast (w ^ ((1 / 4 : ℝ))) 2, ← Real.rpow_mul hw0.le]
      norm_num
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hw0]
      norm_num
    refine hstep1.trans ?_
    have hq4_ne : w ^ ((1 / 4 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hw0 _).ne'
    calc
      (2 / w) * (Real.sqrt w * (2 * (Real.sqrt 2 * w ^ ((1 / 4 : ℝ)))))
        = (2 / (Real.sqrt w * (w ^ ((1 / 4 : ℝ))) ^ 2)) *
            (Real.sqrt w * (2 * (Real.sqrt 2 * w ^ ((1 / 4 : ℝ))))) := by
            conv_lhs => arg 1; arg 2; rw [hw_split]
      _ = 4 * Real.sqrt 2 * (w ^ ((1 / 4 : ℝ)))⁻¹ := by
            field_simp [hsw_pos.ne', hq4_ne]
            ring
      _ ≤ 8 * Real.sqrt 2 * (w ^ ((1 / 4 : ℝ)))⁻¹ := by
            have : 0 ≤ Real.sqrt 2 * (w ^ ((1 / 4 : ℝ)))⁻¹ := by positivity
            linarith
  have hlim : Tendsto (fun w : ℝ ↦ 8 * Real.sqrt 2 * (w ^ ((1 / 4 : ℝ)))⁻¹) atTop (nhds 0) := by
    have hpow : Tendsto (fun w : ℝ ↦ w ^ ((1 / 4 : ℝ))) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    simpa using (tendsto_inv_atTop_zero.comp hpow).const_mul (8 * Real.sqrt 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-! ### Most unstable modulation wavenumber $k_{\mathrm{MI}}(k)$ -/

/-- Wavenumber of the maximally growing modulation mode at the approximate peak $w_c = 12$:
$k_{\mathrm{MI}}(k) = \epsilon \sqrt{\frac{\gamma(k)}{3\omega''(k)}} A_0$ (line 1080). -/
@[expose] noncomputable def miWavenumber (eps ω'' γ A₀ : ℝ) : ℝ :=
  eps * Real.sqrt (γ / (3 * ω'')) * A₀

/-- Unfolding lemma for `miWavenumber`. -/
theorem miWavenumber_def :
    miWavenumber = fun eps ω'' γ A₀ ↦ eps * Real.sqrt (γ / (3 * ω'')) * A₀ :=
  rfl

/-- Evaluation lemma for `miWavenumber`. -/
@[simp]
theorem miWavenumber_apply (eps ω'' γ A₀ : ℝ) :
    miWavenumber eps ω'' γ A₀ = eps * Real.sqrt (γ / (3 * ω'')) * A₀ :=
  rfl

/-- Verification that $K_{\mathrm{MI}} = k_{\mathrm{MI}}(k)/\epsilon$ satisfies
$w = K_c^2(T_0)/K_{\mathrm{MI}}^2 = 12$ (`line 1077–1080`). -/
theorem miRatioW_at_miWavenumber {eps ω'' γ A₀ : ℝ}
    (heps : eps ≠ 0) (hω : ω'' ≠ 0) (hγω : 0 < γ * ω'') (hA₀ : A₀ ≠ 0) :
    miRatioW ω'' γ A₀ (miWavenumber eps ω'' γ A₀ / eps) = 12 := by
  have hγ : γ ≠ 0 := left_ne_zero_of_mul hγω.ne'
  have hrat_pos : 0 < γ / (3 * ω'') := by
    have hprod : 0 < γ * (3 * ω'') := by linarith
    rcases lt_trichotomy (3 * ω'') 0 with hneg | hzero | hpos
    · exact div_pos_of_neg_of_neg (by nlinarith) hneg
    · exact absurd hzero (mul_ne_zero (by norm_num) hω)
    · exact div_pos (pos_of_mul_pos_left hprod hpos.le) hpos
  rw [miRatioW_apply, miWavenumber_apply]
  have hsimp : eps * Real.sqrt (γ / (3 * ω'')) * A₀ / eps =
      Real.sqrt (γ / (3 * ω'')) * A₀ := by
    field_simp [heps]
  rw [hsimp, mul_pow, Real.sq_sqrt hrat_pos.le]
  field_simp [hω, hγ, hA₀]
  ring

end Papers.arxiv_2312_16577
