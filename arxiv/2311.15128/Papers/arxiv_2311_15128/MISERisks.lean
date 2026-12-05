module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Liang, Venugopal V. Veeravalli,
   "Quickest Change Detection With Post-Change Density Estimation", arXiv:2311.15128,
   https://arxiv.org/abs/2311.15128, DOI: https://doi.org/10.1109/tit.2024.3418379. Original
   paper copyright (c) 2024 Yuchen Liang, Venugopal V. Veeravalli, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15128.Estimators

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# MISE-to-KL and Log-Ratio Second-Moment Risk Bounds

Formalization under standard Lean axioms of Lemma II.1 and
Corollary II.1.1 connecting polynomial mean-integrated squared error
(MISE) convergence rates with uniform upper and lower density bounds on `Function.support p` to
Kullback–Leibler and log-likelihood-ratio second-moment decay rates for sliding-window and
leave-one-out non-parametric density estimators.

## Main declarations

* `Papers.arxiv_2311_15128.miseRatioConst`,
  `Papers.arxiv_2311_15128.one_lt_miseRatioConst`,
  `Papers.arxiv_2311_15128.sq_log_le_miseRatioConst_mul_sq_sub_one`.
* `Papers.arxiv_2311_15128.densityKLDiv_le_ofReal_mul_lintegral_sq`,
  `Papers.arxiv_2311_15128.lintegral_sq_log_div_le_ofReal_mul_lintegral_sq`,
  `Papers.arxiv_2311_15128.satisfiesLOOMomentTwoBound_of_satisfiesWindowMomentTwoBound`.
* `Papers.arxiv_2311_15128.satisfiesWindowBounds_of_miseBound` (Lemma II.1),
  `Papers.arxiv_2311_15128.exists_nontrivial_miseBound_witness`,
  `Papers.arxiv_2311_15128.satisfiesWindowBounds_of_polySupportBounds` (Corollary II.1.1),
  `Papers.arxiv_2311_15128.exists_mise_support_counterexample`.

## Source correspondence

From `main.tex`:

* Lemma II.1 (`\label{lem:Dest}`, lines 211–229; proof lines 1102–1129):
  `miseRatioConst`, `sq_log_le_miseRatioConst_mul_sq_sub_one`,
  `satisfiesWindowBounds_of_miseBound`, `exists_nontrivial_miseBound_witness`.
* Corollary II.1.1 (`\label{cor:lem_Dest}`, lines 237–247; proof lines 1131–1147):
  `satisfiesWindowBounds_of_polySupportBounds`.

## Formalization Notes

1. In Lemma II.1 (`\label{lem:Dest}`, line 224) and its proof (line 1126), the leave-one-out
   estimator $\widehat{p}^{n,k}_{-i}$ uses $w = n - k$ samples, yielding single-sample
   second-moment decay $(n - k)^{-\beta_3}$ rather than $(n - k + 1)^{-\beta_3}$. For Lemma II.1,
   strict slack $\max(\underline{\zeta}/\overline{\zeta}, 1/r) < 1$ still yields the literal
   constant $C_2 = \overline{\zeta} r C_3 / \underline{\zeta}^2$ for `SatisfiesLOOMomentTwoBound`
   eventually as $w \to \infty$, while Corollary II.1.1 adjusts the existential constant by
   $\max(2^{\beta_2}, 1)$.
2. In Lemma II.1 (`\label{lem:Dest}`, line 215) and Corollary II.1.1 (`\label{cor:lem_Dest}`, line
   238), `Function.support (windowEstimate ...)` must lie inside `Function.support p` so that
   $D(p \Vert \widehat{p}^w_n) \le \underline{\zeta}^{-1} \mathrm{MISE}(p, \widehat{p}^w_n)$; see
   `exists_mise_support_counterexample` and `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_15128

local notation "ObsSpace " d:arg => EuclideanSpace ℝ (Fin d)
local notation "TrajSpace " d:arg => ℕ → EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {μ : Measure (ObsSpace d)}

/-! ### 1. Log-ratio quadratic constant and elementary calculus inequalities -/

section LogRatioInequalities

/-- Constant $r := (\log(\underline{\zeta}/\overline{\zeta}) /
(\underline{\zeta}/\overline{\zeta} - 1))^2$ from Lemma II.1. -/
noncomputable def miseRatioConst (ζ_low ζ_high : ℝ) : ℝ :=
  (Real.log (ζ_low / ζ_high) / (ζ_low / ζ_high - 1)) ^ 2

theorem miseRatioConst_def (ζ_low ζ_high : ℝ) :
    miseRatioConst ζ_low ζ_high = (Real.log (ζ_low / ζ_high) / (ζ_low / ζ_high - 1)) ^ 2 := rfl

@[simp, grind =] theorem miseRatioConst_apply (ζ_low ζ_high : ℝ) :
    miseRatioConst ζ_low ζ_high = (Real.log (ζ_low / ζ_high) / (ζ_low / ζ_high - 1)) ^ 2 := rfl

/-- Nonnegativity of `miseRatioConst`. -/
theorem miseRatioConst_nonneg (ζ_low ζ_high : ℝ) : 0 ≤ miseRatioConst ζ_low ζ_high := sq_nonneg _

/-- Strictly greater than `1` whenever `0 < ζ_low < ζ_high`. -/
theorem one_lt_miseRatioConst {ζ_low ζ_high : ℝ} (hlow : 0 < ζ_low) (hlh : ζ_low < ζ_high) :
    1 < miseRatioConst ζ_low ζ_high := by
  have hhigh : 0 < ζ_high := hlow.trans hlh
  set u : ℝ := ζ_low / ζ_high
  have hu_pos : 0 < u := div_pos hlow hhigh
  have hu_lt_one : u < 1 := (div_lt_one hhigh).mpr hlh
  have hlog : Real.log u < u - 1 := Real.log_lt_sub_one_of_pos hu_pos hu_lt_one.ne
  have h1u : 0 < 1 - u := sub_pos.mpr hu_lt_one
  have hq : 1 < Real.log u / (u - 1) := by
    have hdiv : 1 < (-Real.log u) / (1 - u) := (lt_div_iff₀ h1u).mpr (by linarith)
    have heq : (-Real.log u) / (1 - u) = Real.log u / (u - 1) := by
      field_simp [h1u.ne', sub_ne_zero.mpr hu_lt_one.ne]; ring
    rwa [heq] at hdiv
  rw [miseRatioConst_apply]
  nlinarith

/-- Quadratic upper bound `(Real.log s) ^ 2 ≤ miseRatioConst ζ_low ζ_high * (s - 1) ^ 2` for all
`s ≥ ζ_low / ζ_high` when `0 < ζ_low < ζ_high`. -/
theorem sq_log_le_miseRatioConst_mul_sq_sub_one {ζ_low ζ_high s : ℝ}
    (hlow : 0 < ζ_low) (hlh : ζ_low < ζ_high) (hs : ζ_low / ζ_high ≤ s) :
    (Real.log s) ^ 2 ≤ miseRatioConst ζ_low ζ_high * (s - 1) ^ 2 := by
  have hhigh : 0 < ζ_high := hlow.trans hlh
  set u : ℝ := ζ_low / ζ_high
  have hu_pos : 0 < u := div_pos hlow hhigh
  have hu_lt_one : u < 1 := (div_lt_one hhigh).mpr hlh
  rcases lt_trichotomy s 1 with hs1 | rfl | hs1
  · have hs_pos : 0 < s := hu_pos.trans_le hs
    have h1u : 0 < 1 - u := sub_pos.mpr hu_lt_one
    set t : ℝ := (s - u) / (1 - u)
    have ht_nn : 0 ≤ t := div_nonneg (sub_nonneg.mpr hs) h1u.le
    have h1t_eq : 1 - t = (1 - s) / (1 - u) := by
      dsimp [t]; field_simp [h1u.ne']; ring
    have h1t_nn : 0 ≤ 1 - t := by rw [h1t_eq]; exact div_nonneg (sub_nonneg.mpr hs1.le) h1u.le
    have hsum : (1 - t) + t = 1 := sub_add_cancel 1 t
    have hcomb : (1 - t) * u + t * 1 = s := by
      dsimp [t]; field_simp [h1u.ne']; ring
    have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.mpr hu_pos) (mem_Ioi.mpr zero_lt_one)
      h1t_nn ht_nn hsum
    simp only [smul_eq_mul] at hconc
    rw [hcomb, Real.log_one, mul_zero, add_zero, h1t_eq] at hconc
    have hlin : (Real.log u / (u - 1)) * (s - 1) ≤ Real.log s := by
      have heq : (1 - s) / (1 - u) * Real.log u = (Real.log u / (u - 1)) * (s - 1) := by
        field_simp [h1u.ne', sub_ne_zero.mpr hu_lt_one.ne]; ring
      rwa [heq] at hconc
    have hlog_nonpos : Real.log s ≤ 0 := Real.log_nonpos hs_pos.le hs1.le
    rw [miseRatioConst_apply, ← mul_pow]
    nlinarith
  · simp
  · have hlog_pos : 0 < Real.log s := Real.log_pos hs1
    have hlog_le : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos (zero_lt_one.trans hs1)
    have hr1 : 1 ≤ miseRatioConst ζ_low ζ_high := (one_lt_miseRatioConst hlow hlh).le
    have hsq1 : (Real.log s) ^ 2 ≤ (s - 1) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (s - 1)]

/-- Growth bound `miseRatioConst ζ_low ζ_high ≤ 4 * (1 + (Real.log (ζ_high / ζ_low)) ^ 2)`
for `0 < ζ_low < ζ_high`. -/
theorem miseRatioConst_le_four_mul_one_add_sq_log {ζ_low ζ_high : ℝ}
    (hlow : 0 < ζ_low) (hlh : ζ_low < ζ_high) :
    miseRatioConst ζ_low ζ_high ≤ 4 * (1 + (Real.log (ζ_high / ζ_low)) ^ 2) := by
  have hhigh : 0 < ζ_high := hlow.trans hlh
  set u : ℝ := ζ_low / ζ_high
  have hu_pos : 0 < u := div_pos hlow hhigh
  have hu_lt_one : u < 1 := (div_lt_one hhigh).mpr hlh
  have h1u : 0 < 1 - u := sub_pos.mpr hu_lt_one
  have hlog_inv : -Real.log u = Real.log (ζ_high / ζ_low) := by
    rw [← Real.log_inv, inv_div]
  have hratio_nn : 0 ≤ Real.log u / (u - 1) := by
    have : Real.log u / (u - 1) = (-Real.log u) / (1 - u) := by
      field_simp [h1u.ne', sub_ne_zero.mpr hu_lt_one.ne]; ring
    rw [this]
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hu_pos.le hu_lt_one.le)) h1u.le
  rw [miseRatioConst_apply]
  by_cases hu_half : 1 / 2 ≤ u
  · have hlog_le : -Real.log u ≤ 2 * (1 - u) := by
      have h1 : Real.log u⁻¹ ≤ u⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
      rw [Real.log_inv] at h1
      have h2 : u⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hu_pos zero_lt_two]
        linarith
      have h3 : u⁻¹ - 1 = (1 - u) * u⁻¹ := by field_simp [hu_pos.ne']
      nlinarith
    have hq_le : Real.log u / (u - 1) ≤ 2 := by
      have heq : Real.log u / (u - 1) = (-Real.log u) / (1 - u) := by
        field_simp [h1u.ne', sub_ne_zero.mpr hu_lt_one.ne]; ring
      rw [heq, div_le_iff₀ h1u]
      exact hlog_le
    have hsq_nn : 0 ≤ (Real.log (ζ_high / ζ_low)) ^ 2 := sq_nonneg _
    nlinarith
  · push Not at hu_half
    have hq_le : Real.log u / (u - 1) ≤ 2 * Real.log (ζ_high / ζ_low) := by
      have heq : Real.log u / (u - 1) = Real.log (ζ_high / ζ_low) / (1 - u) := by
        rw [← hlog_inv]; field_simp [h1u.ne', sub_ne_zero.mpr hu_lt_one.ne]; ring
      rw [heq, div_le_iff₀ h1u]
      have hlog_pos : 0 < Real.log (ζ_high / ζ_low) := Real.log_pos ((one_lt_div hlow).mpr hlh)
      nlinarith
    nlinarith

end LogRatioInequalities

/-! ### 2. Single-estimate KL and second-moment bounds and LOO averaging -/

section SingleEstimateBounds

private lemma densityMeasure_eq_withDensity_ratio {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p q : α → ℝ} (hp : IsProbDensity μ p) (hq : IsProbDensity μ q)
    {ζ_low : ℝ} (hlow : 0 < ζ_low) (h_bound : ∀ x ∈ Function.support p, ζ_low ≤ q x) :
    (densityMeasure μ q).withDensity (fun x ↦ ENNReal.ofReal (p x / q x)) = densityMeasure μ p := by
  have hr_meas : Measurable (fun x ↦ ENNReal.ofReal (p x / q x)) :=
    (hp.measurable.div hq.measurable).ennreal_ofReal
  rw [densityMeasure_def, densityMeasure_def,
    ← withDensity_mul _ hq.measurable.ennreal_ofReal hr_meas]
  congr 1; ext x
  dsimp only [Pi.mul_apply]
  by_cases hx : x ∈ Function.support p
  · have hqx : 0 < q x := hlow.trans_le (h_bound x hx)
    rw [← ENNReal.ofReal_mul (hq.nonneg x), mul_div_cancel₀ _ hqx.ne']
  · have hpx : p x = 0 := Function.notMem_support.mp hx
    simp [hpx]

/-- Pointwise-bounded KL divergence bound `D(p ‖ q) ≤ (1 / ζ_low) ∫ (q - p)^2 dμ`. -/
theorem densityKLDiv_le_ofReal_mul_lintegral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p q : α → ℝ} (hp : IsProbDensity μ p) (hq : IsProbDensity μ q)
    {ζ_low : ℝ} (hlow : 0 < ζ_low)
    (h_supp : Function.support q ⊆ Function.support p)
    (h_bound : ∀ x ∈ Function.support p, ζ_low ≤ q x) :
    densityKLDiv μ p q ≤
      ENNReal.ofReal (1 / ζ_low) * ∫⁻ x, ENNReal.ofReal ((q x - p x) ^ 2) ∂μ := by
  let _ := hp.isProbabilityMeasure_densityMeasure
  let _ := hq.isProbabilityMeasure_densityMeasure
  have hr_meas : Measurable (fun x ↦ ENNReal.ofReal (p x / q x)) :=
    (hp.measurable.div hq.measurable).ennreal_ofReal
  have hQ_eq : (densityMeasure μ q).withDensity (fun x ↦ ENNReal.ofReal (p x / q x)) =
      densityMeasure μ p :=
    densityMeasure_eq_withDensity_ratio hp hq hlow h_bound
  have hac : densityMeasure μ p ≪ densityMeasure μ q := by
    rw [← hQ_eq]; exact withDensity_absolutelyContinuous _ _
  have hrn : (densityMeasure μ p).rnDeriv (densityMeasure μ q) =ᵐ[densityMeasure μ q]
      fun x ↦ ENNReal.ofReal (p x / q x) := by
    have h := Measure.rnDeriv_withDensity (densityMeasure μ q) hr_meas
    rwa [hQ_eq] at h
  rw [densityKLDiv_def, InformationTheory.klDiv_eq_lintegral_klFun_of_ac hac]
  have hcongr :
      ∫⁻ x, ENNReal.ofReal
        (InformationTheory.klFun ((densityMeasure μ p).rnDeriv (densityMeasure μ q) x).toReal)
        ∂densityMeasure μ q =
      ∫⁻ x, ENNReal.ofReal (InformationTheory.klFun (p x / q x)) ∂densityMeasure μ q := by
    refine lintegral_congr_ae (hrn.mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    rw [hx, ENNReal.toReal_ofReal (div_nonneg (hp.nonneg x) (hq.nonneg x))]
  have hkl_meas : Measurable (fun x ↦ ENNReal.ofReal (InformationTheory.klFun (p x / q x))) :=
    (InformationTheory.measurable_klFun.comp (hp.measurable.div hq.measurable)).ennreal_ofReal
  rw [hcongr, lintegral_densityMeasure hq.measurable hkl_meas,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x ↦ ?_
  rw [← ENNReal.ofReal_mul (hq.nonneg x), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hx : x ∈ Function.support p
  · have hqx : 0 < q x := hlow.trans_le (h_bound x hx)
    have hpx : 0 < p x := lt_of_le_of_ne (hp.nonneg x) (Ne.symm (Function.mem_support.mp hx))
    rw [InformationTheory.klFun_apply]
    have hlog : Real.log (p x / q x) ≤ p x / q x - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hpx hqx)
    have h1 : q x * (p x / q x * Real.log (p x / q x) + 1 - p x / q x) =
        p x * Real.log (p x / q x) + q x - p x := by
      field_simp [hqx.ne']
    have h2 : p x * (p x / q x - 1) + q x - p x = (q x - p x) ^ 2 / q x := by
      field_simp [hqx.ne']; ring
    have h3 : (q x - p x) ^ 2 / q x ≤ (1 / ζ_low) * (q x - p x) ^ 2 := by
      rw [one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hlow (h_bound x hx)
    nlinarith [hp.nonneg x]
  · have hpx : p x = 0 := Function.notMem_support.mp hx
    have hqx : q x = 0 := Function.notMem_support.mp fun hqmem ↦ hx (h_supp hqmem)
    simp [hpx, hqx]

/-- Pointwise-bounded second-moment log-ratio bound under `densityMeasure μ p`. -/
theorem lintegral_sq_log_div_le_ofReal_mul_lintegral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p q : α → ℝ} (hp : IsProbDensity μ p) (hq : IsProbDensity μ q)
    {ζ_low ζ_high : ℝ} (hlow : 0 < ζ_low) (hlh : ζ_low < ζ_high)
    (h_bound : ∀ x ∈ Function.support p,
      ζ_low ≤ p x ∧ p x ≤ ζ_high ∧ ζ_low ≤ q x ∧ q x ≤ ζ_high) :
    ∫⁻ x, ENNReal.ofReal ((Real.log (p x / q x)) ^ 2) ∂densityMeasure μ p ≤
      ENNReal.ofReal (ζ_high * miseRatioConst ζ_low ζ_high / ζ_low ^ 2) *
        ∫⁻ x, ENNReal.ofReal ((q x - p x) ^ 2) ∂μ := by
  have hmeas : Measurable (fun x ↦ ENNReal.ofReal ((Real.log (p x / q x)) ^ 2)) :=
    ((Real.measurable_log.comp (hp.measurable.div hq.measurable)).pow_const 2).ennreal_ofReal
  rw [lintegral_densityMeasure hp.measurable hmeas,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x ↦ ?_
  by_cases hx : x ∈ Function.support p
  · obtain ⟨_, hp_hi, hq_lo, _⟩ := h_bound x hx
    have hhigh : 0 < ζ_high := hlow.trans hlh
    have hqx : 0 < q x := hlow.trans_le hq_lo
    have hpx : 0 < p x := lt_of_le_of_ne (hp.nonneg x) (Ne.symm (Function.mem_support.mp hx))
    have hratio : ζ_low / ζ_high ≤ p x / q x := by
      have : ζ_low / ζ_high ≤ ζ_low / q x :=
        div_le_div_of_nonneg_left hlow.le hqx (h_bound x hx).2.2.2
      exact this.trans (div_le_div_of_nonneg_right (h_bound x hx).1 hqx.le)
    have hlog_sq := sq_log_le_miseRatioConst_mul_sq_sub_one hlow hlh hratio
    have hsub : (p x / q x - 1) ^ 2 = (q x - p x) ^ 2 / q x ^ 2 := by
      field_simp [hqx.ne']; ring
    have hden : (q x - p x) ^ 2 / q x ^ 2 ≤ (q x - p x) ^ 2 / ζ_low ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hlow)
        (sq_le_sq.mpr (by rw [abs_of_pos hlow, abs_of_pos hqx]; exact hq_lo))
    have hr_nn : 0 ≤ miseRatioConst ζ_low ζ_high := miseRatioConst_nonneg ζ_low ζ_high
    rw [hsub] at hlog_sq
    have hlog_sq' : (Real.log (p x / q x)) ^ 2 ≤
        miseRatioConst ζ_low ζ_high * ((q x - p x) ^ 2 / ζ_low ^ 2) :=
      hlog_sq.trans (mul_le_mul_of_nonneg_left hden hr_nn)
    have hprod : p x * (Real.log (p x / q x)) ^ 2 ≤
        (ζ_high * miseRatioConst ζ_low ζ_high / ζ_low ^ 2) * (q x - p x) ^ 2 := by
      have h1 : p x * (Real.log (p x / q x)) ^ 2 ≤
          ζ_high * (miseRatioConst ζ_low ζ_high * ((q x - p x) ^ 2 / ζ_low ^ 2)) :=
        mul_le_mul hp_hi hlog_sq' (sq_nonneg _) hhigh.le
      have h2 : ζ_high * (miseRatioConst ζ_low ζ_high * ((q x - p x) ^ 2 / ζ_low ^ 2)) =
          (ζ_high * miseRatioConst ζ_low ζ_high / ζ_low ^ 2) * (q x - p x) ^ 2 := by ring
      linarith
    rw [← ENNReal.ofReal_mul (hp.nonneg x), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hprod
  · have hpx : p x = 0 := Function.notMem_support.mp hx
    simp [hpx]

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (a i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.card_insert_of_notMem hx, Nat.cast_add,
      Nat.cast_one]
    have hcross : 2 * a x * (∑ i ∈ s, a i) ≤
        (s.card : ℝ) * (a x) ^ 2 + ∑ i ∈ s, (a i) ^ 2 := by
      calc 2 * a x * (∑ i ∈ s, a i)
          = ∑ i ∈ s, 2 * a x * a i := by rw [Finset.mul_sum]
        _ ≤ ∑ i ∈ s, ((a x) ^ 2 + (a i) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (a x - a i)]
        _ = (s.card : ℝ) * (a x) ^ 2 + ∑ i ∈ s, (a i) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    nlinarith

private lemma sq_avg_le_avg_sq {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (a : ι → ℝ) :
    ((1 / (s.card : ℝ)) * ∑ i ∈ s, a i) ^ 2 ≤ (1 / (s.card : ℝ)) * ∑ i ∈ s, (a i) ^ 2 := by
  have hc_pos : 0 < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have h1 := sq_sum_le_card_mul_sum_sq s a
  calc ((1 / (s.card : ℝ)) * ∑ i ∈ s, a i) ^ 2
      = ((∑ i ∈ s, a i) ^ 2) / (s.card : ℝ) ^ 2 := by ring
    _ ≤ ((s.card : ℝ) * ∑ i ∈ s, (a i) ^ 2) / (s.card : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right h1 (sq_nonneg _)
    _ = (1 / (s.card : ℝ)) * ∑ i ∈ s, (a i) ^ 2 := by field_simp [hc_pos.ne']

private lemma lintegral_finset_sum_of_measurable {α ι : Type*} [MeasurableSpace α]
    (P : Measure α) (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫⁻ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    rw [lintegral_add_left (hf x), ih]

private lemma loo_ae_pos_and_sq_moment_eq_window {p : ObsSpace d → ℝ}
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hp : IsProbDensity μ p) (hT : IsLOODensityEstimator μ T)
    {k n i : ℕ} (hk1 : 1 ≤ k) (hki : k ≤ i) (hin : i ≤ n) (hkn : k < n) :
    ((∀ᵐ ω ∂iidSeqMeasure μ p, 0 < windowEstimate T (n - k) (n - k + 1) ω
        (seqObs d (n - k + 1) ω)) →
      ∀ᵐ ω ∂iidSeqMeasure μ p, 0 < looEstimate T k n i ω (seqObs d i ω)) ∧
    ∫⁻ ω, ENNReal.ofReal
        ((Real.log (p (seqObs d i ω) / looEstimate T k n i ω (seqObs d i ω))) ^ 2)
        ∂iidSeqMeasure μ p =
      ∫⁻ ω, ENNReal.ofReal
        ((Real.log (p (seqObs d (n - k + 1) ω) /
          windowEstimate T (n - k) (n - k + 1) ω (seqObs d (n - k + 1) ω))) ^ 2)
        ∂iidSeqMeasure μ p := by
  let w := n - k
  have hw_pos : 1 ≤ w := Nat.sub_pos_of_lt hkn
  have hwn : w < w + 1 := Nat.lt_succ_self w
  let P_prod := (Measure.pi (fun _ : Fin w ↦ densityMeasure μ p)).prod (densityMeasure μ p)
  let fLoo : TrajSpace d → (Fin w → ObsSpace d) × ObsSpace d :=
    fun ω ↦ (looSample k n i ω, seqObs d i ω)
  let fWin : TrajSpace d → (Fin w → ObsSpace d) × ObsSpace d :=
    fun ω ↦ (fun j : Fin w ↦ seqObs d (w + 1 - w + j.1) ω, seqObs d (w + 1) ω)
  have hfLoo_meas : Measurable fLoo :=
    (measurable_looSample k n i).prodMk (measurable_seqObs d i)
  have hfWin_meas : Measurable fWin :=
    (Measurable.of_eval fun j : Fin w ↦ measurable_seqObs d (w + 1 - w + j.1)).prodMk
      (measurable_seqObs d (w + 1))
  have hmapLoo : (iidSeqMeasure μ p).map fLoo = P_prod :=
    map_looSample_prod_seqObs_iidSeqMeasure hp hk1 hki hin
  have hmapWin : (iidSeqMeasure μ p).map fWin = P_prod :=
    map_windowTuple_prod_seqObs_iidSeqMeasure hp hwn
  have hT_meas : Measurable (Function.uncurry (T w)) := hT.measurable_uncurry hw_pos
  refine ⟨fun hwin_pos ↦ ?_, ?_⟩
  · have hs_pos : MeasurableSet {z : (Fin w → ObsSpace d) × ObsSpace d | 0 < T w z.1 z.2} :=
      measurableSet_lt measurable_const hT_meas
    have h1 : ∀ᵐ z ∂P_prod, 0 < T w z.1 z.2 := by
      rw [← hmapWin, ae_map_iff hfWin_meas.aemeasurable hs_pos]
      exact hwin_pos
    rw [← hmapLoo, ae_map_iff hfLoo_meas.aemeasurable hs_pos] at h1
    exact h1
  · have hg_meas : Measurable (fun z : (Fin w → ObsSpace d) × ObsSpace d ↦
        ENNReal.ofReal ((Real.log (p z.2 / T w z.1 z.2)) ^ 2)) :=
      ((Real.measurable_log.comp
        ((hp.measurable.comp measurable_snd).div hT_meas)).pow_const 2).ennreal_ofReal
    have hLoo_int :
        ∫⁻ ω, ENNReal.ofReal
          ((Real.log (p (seqObs d i ω) / looEstimate T k n i ω (seqObs d i ω))) ^ 2)
          ∂iidSeqMeasure μ p =
        ∫⁻ z, ENNReal.ofReal ((Real.log (p z.2 / T w z.1 z.2)) ^ 2) ∂P_prod := by
      rw [← hmapLoo, lintegral_map hg_meas hfLoo_meas]; rfl
    have hWin_int :
        ∫⁻ ω, ENNReal.ofReal
          ((Real.log (p (seqObs d (w + 1) ω) /
            windowEstimate T w (w + 1) ω (seqObs d (w + 1) ω))) ^ 2)
          ∂iidSeqMeasure μ p =
        ∫⁻ z, ENNReal.ofReal ((Real.log (p z.2 / T w z.1 z.2)) ^ 2) ∂P_prod := by
      rw [← hmapWin, lintegral_map hg_meas hfWin_meas]; rfl
    exact hLoo_int.trans hWin_int.symm

/-- Bridge from `SatisfiesWindowMomentTwoBound` to `SatisfiesLOOMomentTwoBound` with constant
`max ((2 : ℝ) ^ β₂) 1 * C₂`, valid for every exponent `β₂ : ℝ`. -/
theorem satisfiesLOOMomentTwoBound_of_satisfiesWindowMomentTwoBound_general {p : ObsSpace d → ℝ}
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hp : IsProbDensity μ p) (hT : IsLOODensityEstimator μ T)
    {C₂ : ℝ} (β₂ : ℝ) (hC₂ : 0 ≤ C₂)
    (hwin : SatisfiesWindowMomentTwoBound μ p T C₂ β₂) :
    SatisfiesLOOMomentTwoBound μ p T (max ((2 : ℝ) ^ β₂) 1 * C₂) β₂ := by
  rw [satisfiesLOOMomentTwoBound_iff]
  filter_upwards [hwin, eventually_ge_atTop 1] with w hw hw1 k n hk1 hkn hnk
  subst hnk
  obtain ⟨hpos_w, hmom_w⟩ := hw (n - k + 1) (Nat.lt_succ_self _)
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · rw [Finset.mem_Icc] at hi
    exact (loo_ae_pos_and_sq_moment_eq_window hp hT hk1 hi.1 hi.2 hkn).1 hpos_w
  · let s := Finset.Icc k n
    have hs_ne : s.Nonempty := ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, hkn.le⟩⟩
    have hs_card : s.card = n - k + 1 := (Nat.card_Icc k n).trans (by omega)
    have hm_pos : 0 < ((n - k + 1 : ℕ) : ℝ) := by positivity
    let a : ℕ → TrajSpace d → ℝ := fun i ω ↦
      Real.log (p (seqObs d i ω) / looEstimate T k n i ω (seqObs d i ω))
    have ha_meas : ∀ i, Measurable (a i) := fun i ↦
      Real.measurable_log.comp ((hp.measurable.comp (measurable_seqObs d i)).div
        ((hT.measurable_looEstimate hkn i).comp (measurable_id.prodMk (measurable_seqObs d i))))
    have hpoint : ∀ ω, ENNReal.ofReal (((1 / ((n - k + 1 : ℕ) : ℝ)) * ∑ i ∈ s, a i ω) ^ 2) ≤
        ENNReal.ofReal (1 / ((n - k + 1 : ℕ) : ℝ)) *
          ∑ i ∈ s, ENNReal.ofReal ((a i ω) ^ 2) := by
      intro ω
      have havg := sq_avg_le_avg_sq hs_ne (fun i ↦ a i ω)
      rw [hs_card] at havg
      refine (ENNReal.ofReal_le_ofReal havg).trans ?_
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    calc ∫⁻ ω, ENNReal.ofReal (((1 / ((n - k + 1 : ℕ) : ℝ)) * ∑ i ∈ s, a i ω) ^ 2)
          ∂iidSeqMeasure μ p
        ≤ ∫⁻ ω, ENNReal.ofReal (1 / ((n - k + 1 : ℕ) : ℝ)) *
            ∑ i ∈ s, ENNReal.ofReal ((a i ω) ^ 2) ∂iidSeqMeasure μ p :=
          lintegral_mono hpoint
      _ = ENNReal.ofReal (1 / ((n - k + 1 : ℕ) : ℝ)) *
            ∑ i ∈ s, ∫⁻ ω, ENNReal.ofReal ((a i ω) ^ 2) ∂iidSeqMeasure μ p := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_finset_sum_of_measurable _ _ fun i ↦ ((ha_meas i).pow_const 2).ennreal_ofReal]
      _ ≤ ENNReal.ofReal (1 / ((n - k + 1 : ℕ) : ℝ)) *
            ∑ _i ∈ s, ENNReal.ofReal (C₂ / ((n - k : ℕ) : ℝ) ^ β₂) := by
          refine mul_le_mul_right (Finset.sum_le_sum fun i hi ↦ ?_) _
          rw [Finset.mem_Icc] at hi
          rw [(loo_ae_pos_and_sq_moment_eq_window hp hT hk1 hi.1 hi.2 hkn).2]
          exact hmom_w
      _ = ENNReal.ofReal (C₂ / ((n - k : ℕ) : ℝ) ^ β₂) := by
          rw [Finset.sum_const, hs_card, nsmul_eq_mul, ← mul_assoc,
            ← ENNReal.ofReal_natCast (n - k + 1), ← ENNReal.ofReal_mul (by positivity),
            one_div_mul_cancel hm_pos.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal ((max ((2 : ℝ) ^ β₂) 1 * C₂) / ((n - k + 1 : ℕ) : ℝ) ^ β₂) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hw1_real : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast hw1
          have hw_pos : 0 < ((n - k : ℕ) : ℝ) := by exact_mod_cast hw1
          have hle_sum : ((n - k : ℕ) : ℝ) ≤ ((n - k + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_succ (n - k)
          have hle2 : ((n - k + 1 : ℕ) : ℝ) ≤ 2 * ((n - k : ℕ) : ℝ) := by
            have : ((n - k + 1 : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) + 1 := by push_cast; ring
            linarith
          have hrpow : ((n - k + 1 : ℕ) : ℝ) ^ β₂ ≤
              max ((2 : ℝ) ^ β₂) 1 * ((n - k : ℕ) : ℝ) ^ β₂ := by
            rcases le_total 0 β₂ with hβ | hβ
            · calc ((n - k + 1 : ℕ) : ℝ) ^ β₂
                  ≤ (2 * ((n - k : ℕ) : ℝ)) ^ β₂ := Real.rpow_le_rpow hm_pos.le hle2 hβ
                _ = (2 : ℝ) ^ β₂ * ((n - k : ℕ) : ℝ) ^ β₂ := Real.mul_rpow zero_le_two hw_pos.le
                _ ≤ max ((2 : ℝ) ^ β₂) 1 * ((n - k : ℕ) : ℝ) ^ β₂ :=
                    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hw_pos.le _)
            · calc ((n - k + 1 : ℕ) : ℝ) ^ β₂
                  ≤ ((n - k : ℕ) : ℝ) ^ β₂ := Real.rpow_le_rpow_of_nonpos hw_pos hle_sum hβ
                _ = 1 * ((n - k : ℕ) : ℝ) ^ β₂ := (one_mul _).symm
                _ ≤ max ((2 : ℝ) ^ β₂) 1 * ((n - k : ℕ) : ℝ) ^ β₂ :=
                    mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hw_pos.le _)
          have hden_pos : 0 < ((n - k + 1 : ℕ) : ℝ) ^ β₂ := Real.rpow_pos_of_pos hm_pos β₂
          rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hw_pos β₂) hden_pos]
          calc C₂ * ((n - k + 1 : ℕ) : ℝ) ^ β₂
              ≤ C₂ * (max ((2 : ℝ) ^ β₂) 1 * ((n - k : ℕ) : ℝ) ^ β₂) :=
                mul_le_mul_of_nonneg_left hrpow hC₂
            _ = max ((2 : ℝ) ^ β₂) 1 * C₂ * ((n - k : ℕ) : ℝ) ^ β₂ := by ring

/-- Bridge from `SatisfiesWindowMomentTwoBound` to `SatisfiesLOOMomentTwoBound` with constant
`2 ^ β₂ * C₂` when `0 ≤ β₂`. -/
theorem satisfiesLOOMomentTwoBound_of_satisfiesWindowMomentTwoBound {p : ObsSpace d → ℝ}
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hp : IsProbDensity μ p) (hT : IsLOODensityEstimator μ T)
    {C₂ β₂ : ℝ} (hC₂ : 0 ≤ C₂) (hβ₂ : 0 ≤ β₂)
    (hwin : SatisfiesWindowMomentTwoBound μ p T C₂ β₂) :
    SatisfiesLOOMomentTwoBound μ p T ((2 : ℝ) ^ β₂ * C₂) β₂ := by
  have h1 := satisfiesLOOMomentTwoBound_of_satisfiesWindowMomentTwoBound_general hp hT β₂ hC₂ hwin
  have hmax : max ((2 : ℝ) ^ β₂) 1 = (2 : ℝ) ^ β₂ :=
    max_eq_left (Real.one_le_rpow one_le_two hβ₂)
  rwa [hmax] at h1

end SingleEstimateBounds

/-! ### 3. Lemma II.1 and non-vacuity witness -/

section LemmaDest

private lemma window_klLoss_and_momentTwo_le_of_support_bounds [SigmaFinite μ]
    {p : ObsSpace d → ℝ} {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hp : IsProbDensity μ p) (hT : IsLOODensityEstimator μ T)
    {w n : ℕ} (hw1 : 1 ≤ w) (hwn : w < n) {ζ_low ζ_high : ℝ}
    (hlow : 0 < ζ_low) (hlh : ζ_low < ζ_high)
    (h_supp : ∀ᵐ ω ∂iidSeqMeasure μ p,
      (∀ x ∈ Function.support p,
        ζ_low ≤ p x ∧ p x ≤ ζ_high ∧
        ζ_low ≤ windowEstimate T w n ω x ∧ windowEstimate T w n ω x ≤ ζ_high) ∧
      Function.support (windowEstimate T w n ω) ⊆ Function.support p) :
    klLoss μ p T w n ≤ ENNReal.ofReal (1 / ζ_low) * mise μ p T w n ∧
    (∀ᵐ ω ∂iidSeqMeasure μ p, 0 < windowEstimate T w n ω (seqObs d n ω)) ∧
    ∫⁻ ω, ENNReal.ofReal
      ((Real.log (p (seqObs d n ω) / windowEstimate T w n ω (seqObs d n ω))) ^ 2)
      ∂iidSeqMeasure μ p ≤
      ENNReal.ofReal (ζ_high * miseRatioConst ζ_low ζ_high / ζ_low ^ 2) * mise μ p T w n := by
  let P_W := Measure.pi (fun _ : Fin w ↦ densityMeasure μ p)
  let P_X := densityMeasure μ p
  let _ := hp.isProbabilityMeasure_densityMeasure
  let _ := hp.isProbabilityMeasure_iidSeqMeasure
  let W : TrajSpace d → Fin w → ObsSpace d := fun ω j ↦ seqObs d (n - w + j.1) ω
  let X : TrajSpace d → ObsSpace d := seqObs d n
  have hW_meas : Measurable W :=
    Measurable.of_eval fun j : Fin w ↦ measurable_seqObs d (n - w + j.1)
  have hX_meas : Measurable X := measurable_seqObs d n
  have hWX_meas : Measurable (fun ω ↦ (W ω, X ω)) := hW_meas.prodMk hX_meas
  have hmapWX : (iidSeqMeasure μ p).map (fun ω ↦ (W ω, X ω)) = P_W.prod P_X :=
    map_windowTuple_prod_seqObs_iidSeqMeasure hp hwn
  have hmapW : (iidSeqMeasure μ p).map W = P_W := by
    have hf := congrArg (Measure.map Prod.fst) hmapWX
    rwa [Measure.map_map measurable_fst hWX_meas, Measure.map_fst_prod,
      measure_univ, one_smul] at hf
  have hT_meas : Measurable (Function.uncurry (T w)) := hT.measurable_uncurry hw1
  have hkl : klLoss μ p T w n ≤ ENNReal.ofReal (1 / ζ_low) * mise μ p T w n := by
    rw [klLoss_def, mise_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (h_supp.mono fun ω hω ↦ ?_)
    have hq : IsProbDensity μ (windowEstimate T w n ω) := hT.isProbDensity hw1 (W ω)
    exact densityKLDiv_le_ofReal_mul_lintegral_sq hp hq hlow hω.2
      fun x hx ↦ (hω.1 x hx).2.2.1
  have hs_bad : MeasurableSet {z : (Fin w → ObsSpace d) × ObsSpace d | ¬ 0 < T w z.1 z.2} :=
    (measurableSet_lt measurable_const hT_meas).compl
  let hNull : (Fin w → ObsSpace d) → ℝ≥0∞ :=
    fun s ↦ P_X {x : ObsSpace d | ¬ 0 < T w s x}
  have hhNull_eq : hNull = fun s ↦ ∫⁻ x, Set.indicator {z | ¬ 0 < T w z.1 z.2} 1 (s, x) ∂P_X := by
    ext s
    have hpre_meas : MeasurableSet (Prod.mk s ⁻¹' {z | ¬ 0 < T w z.1 z.2}) :=
      (measurable_const.prodMk measurable_id) hs_bad
    exact (lintegral_indicator_one hpre_meas).symm
  have hhNull_meas : Measurable hNull := by
    rw [hhNull_eq]
    exact (measurable_const.indicator hs_bad).lintegral_prod_right'
  have hW_null : ∀ᵐ s ∂P_W, hNull s = 0 := by
    have hae : ∀ᵐ ω ∂iidSeqMeasure μ p, hNull (W ω) = 0 := by
      refine h_supp.mono fun ω hω ↦ ?_
      dsimp [hNull]
      rw [← ae_iff]
      refine (ae_pos_of_isProbDensity hp).mono fun x hpx ↦ ?_
      exact hlow.trans_le (hω.1 x (Function.mem_support.mpr hpx.ne')).2.2.1
    rw [← hmapW,
      ae_map_iff hW_meas.aemeasurable (measurableSet_eq_fun hhNull_meas measurable_const)]
    exact hae
  have hpos_ae : ∀ᵐ ω ∂iidSeqMeasure μ p, 0 < windowEstimate T w n ω (seqObs d n ω) := by
    have hpre : {ω : TrajSpace d | ¬ 0 < windowEstimate T w n ω (seqObs d n ω)} =
        (fun ω ↦ (W ω, X ω)) ⁻¹'
          {z : (Fin w → ObsSpace d) × ObsSpace d | ¬ 0 < T w z.1 z.2} := rfl
    rw [ae_iff, hpre, ← Measure.map_apply hWX_meas hs_bad, hmapWX, Measure.prod_apply hs_bad]
    change ∫⁻ x, hNull x ∂P_W = 0
    rw [lintegral_eq_zero_iff hhNull_meas]
    exact hW_null
  let f : (Fin w → ObsSpace d) → ℝ≥0∞ :=
    fun s ↦ ∫⁻ x, ENNReal.ofReal ((Real.log (p x / T w s x)) ^ 2) ∂P_X
  let g : (Fin w → ObsSpace d) → ℝ≥0∞ :=
    fun s ↦ ENNReal.ofReal (ζ_high * miseRatioConst ζ_low ζ_high / ζ_low ^ 2) *
      ∫⁻ x, ENNReal.ofReal ((T w s x - p x) ^ 2) ∂μ
  have hf_meas : Measurable f :=
    (((Real.measurable_log.comp
      ((hp.measurable.comp measurable_snd).div hT_meas)).pow_const
        2).ennreal_ofReal).lintegral_prod_right'
  have hg_meas : Measurable g :=
    (((hT_meas.sub (hp.measurable.comp measurable_snd)).pow_const
      2).ennreal_ofReal).lintegral_prod_right'.const_mul _
  have hW_fg : ∀ᵐ s ∂P_W, f s ≤ g s := by
    have hae : ∀ᵐ ω ∂iidSeqMeasure μ p, f (W ω) ≤ g (W ω) := by
      refine h_supp.mono fun ω hω ↦ ?_
      exact lintegral_sq_log_div_le_ofReal_mul_lintegral_sq hp (hT.isProbDensity hw1 (W ω))
        hlow hlh hω.1
    rw [← hmapW, ae_map_iff hW_meas.aemeasurable (measurableSet_le hf_meas hg_meas)]
    exact hae
  have hmom : ∫⁻ ω, ENNReal.ofReal
      ((Real.log (p (seqObs d n ω) / windowEstimate T w n ω (seqObs d n ω))) ^ 2)
      ∂iidSeqMeasure μ p ≤
      ENNReal.ofReal (ζ_high * miseRatioConst ζ_low ζ_high / ζ_low ^ 2) * mise μ p T w n := by
    have hint_meas : Measurable (fun z : (Fin w → ObsSpace d) × ObsSpace d ↦
        ENNReal.ofReal ((Real.log (p z.2 / T w z.1 z.2)) ^ 2)) :=
      ((Real.measurable_log.comp
        ((hp.measurable.comp measurable_snd).div hT_meas)).pow_const 2).ennreal_ofReal
    calc ∫⁻ ω, ENNReal.ofReal
          ((Real.log (p (seqObs d n ω) / windowEstimate T w n ω (seqObs d n ω))) ^ 2)
          ∂iidSeqMeasure μ p
        = ∫⁻ z, ENNReal.ofReal ((Real.log (p z.2 / T w z.1 z.2)) ^ 2) ∂(P_W.prod P_X) := by
          rw [← hmapWX, lintegral_map hint_meas hWX_meas]; rfl
      _ = ∫⁻ s, f s ∂P_W := MeasureTheory.lintegral_prod _ hint_meas.aemeasurable
      _ ≤ ∫⁻ s, g s ∂P_W := lintegral_mono_ae hW_fg
      _ = ENNReal.ofReal (ζ_high * miseRatioConst ζ_low ζ_high / ζ_low ^ 2) * mise μ p T w n := by
          rw [← hmapW, lintegral_map hg_meas hW_meas, mise_def,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          rfl
  exact ⟨hkl, hpos_ae, hmom⟩

/-- **Lemma II.1**: uniform support bounds `0 < ζ_low ≤ p, p̂^w_n ≤ ζ_high` on
`Function.support p` together with polynomial MISE decay `MISE(p, p̂^w_n) ≤ C₃ / w^{β₃}` imply
polynomial KL and log-ratio second-moment bounds for both sliding-window and leave-one-out
estimators. -/
theorem satisfiesWindowBounds_of_miseBound [SigmaFinite μ] {p : ObsSpace d → ℝ}
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hp : IsProbDensity μ p) (hT : IsLOODensityEstimator μ T)
    {ζ_low ζ_high C₃ β₃ : ℝ} (hlow : 0 < ζ_low) (hlh : ζ_low < ζ_high)
    (hC₃ : 0 < C₃) (hβ₃ : 0 < β₃)
    (h_supp : ∀ᶠ w in Filter.atTop, ∀ n, w < n →
      ∀ᵐ ω ∂iidSeqMeasure μ p,
        (∀ x ∈ Function.support p,
          ζ_low ≤ p x ∧ p x ≤ ζ_high ∧
          ζ_low ≤ windowEstimate T w n ω x ∧ windowEstimate T w n ω x ≤ ζ_high) ∧
        Function.support (windowEstimate T w n ω) ⊆ Function.support p)
    (h_mise : ∀ᶠ w in Filter.atTop, ∀ n, w < n →
      mise μ p T w n ≤ ENNReal.ofReal (C₃ / (w : ℝ) ^ β₃)) :
    SatisfiesWindowKLBound μ p T (C₃ / ζ_low) β₃ ∧
    SatisfiesWindowMomentTwoBound μ p T
      (ζ_high * miseRatioConst ζ_low ζ_high * C₃ / ζ_low ^ 2) β₃ ∧
    SatisfiesLOOKLBound μ p T (C₃ / ζ_low) β₃ ∧
    SatisfiesLOOMomentTwoBound μ p T
      (ζ_high * miseRatioConst ζ_low ζ_high * C₃ / ζ_low ^ 2) β₃ := by
  have _ := hβ₃
  have hhigh : 0 < ζ_high := hlow.trans hlh
  have hr_nn : 0 ≤ miseRatioConst ζ_low ζ_high := miseRatioConst_nonneg ζ_low ζ_high
  have hwinKL : SatisfiesWindowKLBound μ p T (C₃ / ζ_low) β₃ := by
    rw [satisfiesWindowKLBound_iff]
    filter_upwards [h_supp, h_mise, eventually_ge_atTop 1] with w hsw hmw hw1 n hwn
    have hw_pos : 0 < (w : ℝ) := by exact_mod_cast hw1
    obtain ⟨hkl, _, _⟩ :=
      window_klLoss_and_momentTwo_le_of_support_bounds hp hT hw1 hwn hlow hlh (hsw n hwn)
    refine hkl.trans ((mul_le_mul_right (hmw n hwn) _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 1 / ζ_low * (C₃ / (w : ℝ) ^ β₃) = (C₃ / ζ_low) / (w : ℝ) ^ β₃ := by ring
    rw [this]
  have hwinM2 : SatisfiesWindowMomentTwoBound μ p T
      (ζ_high * miseRatioConst ζ_low ζ_high * C₃ / ζ_low ^ 2) β₃ := by
    rw [satisfiesWindowMomentTwoBound_iff]
    filter_upwards [h_supp, h_mise, eventually_ge_atTop 1] with w hsw hmw hw1 n hwn
    obtain ⟨_, hpos, hmom⟩ :=
      window_klLoss_and_momentTwo_le_of_support_bounds hp hT hw1 hwn hlow hlh (hsw n hwn)
    refine ⟨hpos, hmom.trans ((mul_le_mul_right (hmw n hwn) _).trans ?_)⟩
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (ζ_high * miseRatioConst ζ_low ζ_high / ζ_low ^ 2) * (C₃ / (w : ℝ) ^ β₃) =
        (ζ_high * miseRatioConst ζ_low ζ_high * C₃ / ζ_low ^ 2) / (w : ℝ) ^ β₃ := by ring
    rw [this]
  have hlooKL : SatisfiesLOOKLBound μ p T (C₃ / ζ_low) β₃ :=
    (satisfiesLOOKLBound_iff_satisfiesWindowKLBound hp).mpr hwinKL
  let m_mid : ℝ := (ζ_low + ζ_high) / 2
  let r_const : ℝ := miseRatioConst ζ_low ζ_high
  have hm_pos : 0 < m_mid := by dsimp [m_mid]; linarith
  have hm_lt : m_mid < ζ_high := by dsimp [m_mid]; linarith
  have hlow_lt_m : ζ_low < m_mid := by dsimp [m_mid]; linarith
  have hr_gt1 : 1 < r_const := one_lt_miseRatioConst hlow hlh
  let c : ℝ := max (m_mid / ζ_high) (max (1 / r_const) ((ζ_low / m_mid) ^ 2))
  have hc_pos : 0 < c :=
    lt_max_of_lt_left (div_pos hm_pos hhigh)
  have hc_lt1 : c < 1 := by
    refine max_lt ((div_lt_one hhigh).mpr hm_lt) (max_lt ?_ ?_)
    · rw [one_div]; exact inv_lt_one_of_one_lt₀ hr_gt1
    · have hratio_pos : 0 < ζ_low / m_mid := div_pos hlow hm_pos
      have hratio_lt : ζ_low / m_mid < 1 := (div_lt_one hm_pos).mpr hlow_lt_m
      nlinarith
  have hslack_point {q : ObsSpace d → ℝ} (hq : IsProbDensity μ q)
      (h_bound : ∀ x ∈ Function.support p,
        ζ_low ≤ p x ∧ p x ≤ ζ_high ∧ ζ_low ≤ q x ∧ q x ≤ ζ_high) :
      ∫⁻ x, ENNReal.ofReal ((Real.log (p x / q x)) ^ 2) ∂densityMeasure μ p ≤
        ENNReal.ofReal (c * (ζ_high * r_const / ζ_low ^ 2)) *
          ∫⁻ x, ENNReal.ofReal ((q x - p x) ^ 2) ∂μ := by
    have hmeas : Measurable (fun x ↦ ENNReal.ofReal ((Real.log (p x / q x)) ^ 2)) :=
      ((Real.measurable_log.comp (hp.measurable.div hq.measurable)).pow_const 2).ennreal_ofReal
    rw [lintegral_densityMeasure hp.measurable hmeas,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ Function.support p
    · obtain ⟨hp_lo, hp_hi, hq_lo, hq_hi⟩ := h_bound x hx
      have hqx : 0 < q x := hlow.trans_le hq_lo
      have hpx : 0 < p x := lt_of_le_of_ne (hp.nonneg x) (Ne.symm (Function.mem_support.mp hx))
      have hratio : ζ_low / ζ_high ≤ p x / q x :=
        (div_le_div_of_nonneg_left hlow.le hqx hq_hi).trans
          (div_le_div_of_nonneg_right hp_lo hqx.le)
      have hlog_sq := sq_log_le_miseRatioConst_mul_sq_sub_one hlow hlh hratio
      have hsub : (p x / q x - 1) ^ 2 = (q x - p x) ^ 2 / q x ^ 2 := by
        field_simp [hqx.ne']; ring
      have hden_low : (q x - p x) ^ 2 / q x ^ 2 ≤ (q x - p x) ^ 2 / ζ_low ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hlow)
          (sq_le_sq.mpr (by rw [abs_of_pos hlow, abs_of_pos hqx]; exact hq_lo))
      have hprod : p x * (Real.log (p x / q x)) ^ 2 ≤
          c * (ζ_high * r_const / ζ_low ^ 2) * (q x - p x) ^ 2 := by
        rcases le_or_gt (p x) m_mid with hpm | hpm
        · have hp_le_c : p x ≤ c * ζ_high := by
            have hc1 : m_mid / ζ_high ≤ c := le_max_left _ _
            have hm_le : m_mid ≤ c * ζ_high := (div_le_iff₀ hhigh).mp hc1
            exact hpm.trans hm_le
          have hlog_sq' : (Real.log (p x / q x)) ^ 2 ≤
              r_const * ((q x - p x) ^ 2 / ζ_low ^ 2) := by
            rw [hsub] at hlog_sq
            exact hlog_sq.trans (mul_le_mul_of_nonneg_left hden_low hr_nn)
          have h1 : p x * (Real.log (p x / q x)) ^ 2 ≤
              (c * ζ_high) * (r_const * ((q x - p x) ^ 2 / ζ_low ^ 2)) :=
            mul_le_mul hp_le_c hlog_sq' (sq_nonneg _) (mul_nonneg hc_pos.le hhigh.le)
          exact h1.trans_eq (by ring)
        · rcases le_or_gt 1 (p x / q x) with h1s | hs1
          · have hs_pos : 0 < p x / q x := div_pos hpx hqx
            have hlog_nn : 0 ≤ Real.log (p x / q x) := Real.log_nonneg h1s
            have hlog_le : Real.log (p x / q x) ≤ p x / q x - 1 :=
              Real.log_le_sub_one_of_pos hs_pos
            have hsq1 : (Real.log (p x / q x)) ^ 2 ≤ (p x / q x - 1) ^ 2 := by nlinarith
            have hcr : 1 / r_const ≤ c := (le_max_left _ _).trans (le_max_right _ _)
            have h1_le_cr : 1 ≤ c * r_const := by
              rw [one_div] at hcr; exact (inv_le_iff_one_le_mul₀ (zero_lt_one.trans hr_gt1)).mp hcr
            have hlog_sq' : (Real.log (p x / q x)) ^ 2 ≤
                c * r_const * ((q x - p x) ^ 2 / ζ_low ^ 2) := by
              rw [← hsub] at hden_low
              calc (Real.log (p x / q x)) ^ 2
                  ≤ (p x / q x - 1) ^ 2 := hsq1
                _ ≤ (c * r_const) * (p x / q x - 1) ^ 2 :=
                    le_mul_of_one_le_left (sq_nonneg _) h1_le_cr
                _ ≤ (c * r_const) * ((q x - p x) ^ 2 / ζ_low ^ 2) :=
                    mul_le_mul_of_nonneg_left hden_low (mul_nonneg hc_pos.le hr_nn)
            have h1 : p x * (Real.log (p x / q x)) ^ 2 ≤
                ζ_high * (c * r_const * ((q x - p x) ^ 2 / ζ_low ^ 2)) :=
              mul_le_mul hp_hi hlog_sq' (sq_nonneg _) hhigh.le
            exact h1.trans_eq (by ring)
          · have hmq : m_mid < q x := hpm.trans ((div_lt_one hqx).mp hs1)
            have hden_m : (q x - p x) ^ 2 / q x ^ 2 ≤ (q x - p x) ^ 2 / m_mid ^ 2 :=
              div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hm_pos)
                (sq_le_sq.mpr (by rw [abs_of_pos hm_pos, abs_of_pos hqx]; exact hmq.le))
            have hzm : (ζ_low / m_mid) ^ 2 ≤ c := (le_max_right _ _).trans (le_max_right _ _)
            have hden_c : (q x - p x) ^ 2 / m_mid ^ 2 ≤ c * ((q x - p x) ^ 2 / ζ_low ^ 2) := by
              have heq : (q x - p x) ^ 2 / m_mid ^ 2 =
                  (ζ_low / m_mid) ^ 2 * ((q x - p x) ^ 2 / ζ_low ^ 2) := by
                field_simp [hm_pos.ne', hlow.ne']
              rw [heq]
              exact mul_le_mul_of_nonneg_right hzm (by positivity)
            have hlog_sq' : (Real.log (p x / q x)) ^ 2 ≤
                r_const * (c * ((q x - p x) ^ 2 / ζ_low ^ 2)) := by
              rw [hsub] at hlog_sq
              exact hlog_sq.trans (mul_le_mul_of_nonneg_left (hden_m.trans hden_c) hr_nn)
            have h1 : p x * (Real.log (p x / q x)) ^ 2 ≤
                ζ_high * (r_const * (c * ((q x - p x) ^ 2 / ζ_low ^ 2))) :=
              mul_le_mul hp_hi hlog_sq' (sq_nonneg _) hhigh.le
            exact h1.trans_eq (by ring)
      rw [← ENNReal.ofReal_mul (hp.nonneg x), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hprod
    · have hpx : p x = 0 := Function.notMem_support.mp hx
      simp [hpx]
  have hwinM2_slack : SatisfiesWindowMomentTwoBound μ p T
      (c * (ζ_high * r_const * C₃ / ζ_low ^ 2)) β₃ := by
    rw [satisfiesWindowMomentTwoBound_iff]
    filter_upwards [h_supp, h_mise, eventually_ge_atTop 1] with w hsw hmw hw1 n hwn
    let _ := hp.isProbabilityMeasure_densityMeasure
    let _ := hp.isProbabilityMeasure_iidSeqMeasure
    obtain ⟨_, hpos, _⟩ :=
      window_klLoss_and_momentTwo_le_of_support_bounds hp hT hw1 hwn hlow hlh (hsw n hwn)
    refine ⟨hpos, ?_⟩
    let P_W := Measure.pi (fun _ : Fin w ↦ densityMeasure μ p)
    let P_X := densityMeasure μ p
    let W : TrajSpace d → Fin w → ObsSpace d := fun ω j ↦ seqObs d (n - w + j.1) ω
    let X : TrajSpace d → ObsSpace d := seqObs d n
    have hW_meas : Measurable W :=
      Measurable.of_eval fun j : Fin w ↦ measurable_seqObs d (n - w + j.1)
    have hX_meas : Measurable X := measurable_seqObs d n
    have hWX_meas : Measurable (fun ω ↦ (W ω, X ω)) := hW_meas.prodMk hX_meas
    have hmapWX : (iidSeqMeasure μ p).map (fun ω ↦ (W ω, X ω)) = P_W.prod P_X :=
      map_windowTuple_prod_seqObs_iidSeqMeasure hp hwn
    have hmapW : (iidSeqMeasure μ p).map W = P_W := by
      have hf := congrArg (Measure.map Prod.fst) hmapWX
      rwa [Measure.map_map measurable_fst hWX_meas, Measure.map_fst_prod,
        measure_univ, one_smul] at hf
    have hT_meas : Measurable (Function.uncurry (T w)) := hT.measurable_uncurry hw1
    let f : (Fin w → ObsSpace d) → ℝ≥0∞ :=
      fun s ↦ ∫⁻ x, ENNReal.ofReal ((Real.log (p x / T w s x)) ^ 2) ∂P_X
    let g : (Fin w → ObsSpace d) → ℝ≥0∞ :=
      fun s ↦ ENNReal.ofReal (c * (ζ_high * r_const / ζ_low ^ 2)) *
        ∫⁻ x, ENNReal.ofReal ((T w s x - p x) ^ 2) ∂μ
    have hf_meas : Measurable f :=
      (((Real.measurable_log.comp
        ((hp.measurable.comp measurable_snd).div hT_meas)).pow_const
          2).ennreal_ofReal).lintegral_prod_right'
    have hg_meas : Measurable g :=
      (((hT_meas.sub (hp.measurable.comp measurable_snd)).pow_const
        2).ennreal_ofReal).lintegral_prod_right'.const_mul _
    have hW_fg : ∀ᵐ s ∂P_W, f s ≤ g s := by
      have hae : ∀ᵐ ω ∂iidSeqMeasure μ p, f (W ω) ≤ g (W ω) :=
        (hsw n hwn).mono fun ω hω ↦ hslack_point (hT.isProbDensity hw1 (W ω)) hω.1
      rw [← hmapW, ae_map_iff hW_meas.aemeasurable (measurableSet_le hf_meas hg_meas)]
      exact hae
    have hint_meas : Measurable (fun z : (Fin w → ObsSpace d) × ObsSpace d ↦
        ENNReal.ofReal ((Real.log (p z.2 / T w z.1 z.2)) ^ 2)) :=
      ((Real.measurable_log.comp
        ((hp.measurable.comp measurable_snd).div hT_meas)).pow_const 2).ennreal_ofReal
    have hmom_slack : ∫⁻ ω, ENNReal.ofReal
        ((Real.log (p (seqObs d n ω) / windowEstimate T w n ω (seqObs d n ω))) ^ 2)
        ∂iidSeqMeasure μ p ≤
        ENNReal.ofReal (c * (ζ_high * r_const / ζ_low ^ 2)) * mise μ p T w n := by
      calc ∫⁻ ω, ENNReal.ofReal
            ((Real.log (p (seqObs d n ω) / windowEstimate T w n ω (seqObs d n ω))) ^ 2)
            ∂iidSeqMeasure μ p
          = ∫⁻ z, ENNReal.ofReal ((Real.log (p z.2 / T w z.1 z.2)) ^ 2) ∂(P_W.prod P_X) := by
            rw [← hmapWX, lintegral_map hint_meas hWX_meas]; rfl
        _ = ∫⁻ s, f s ∂P_W := MeasureTheory.lintegral_prod _ hint_meas.aemeasurable
        _ ≤ ∫⁻ s, g s ∂P_W := lintegral_mono_ae hW_fg
        _ = ENNReal.ofReal (c * (ζ_high * r_const / ζ_low ^ 2)) * mise μ p T w n := by
            rw [← hmapW, lintegral_map hg_meas hW_meas, mise_def,
              ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            rfl
    refine hmom_slack.trans ((mul_le_mul_right (hmw n hwn) _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have heq : c * (ζ_high * r_const / ζ_low ^ 2) * (C₃ / (w : ℝ) ^ β₃) =
        c * (ζ_high * r_const * C₃ / ζ_low ^ 2) / (w : ℝ) ^ β₃ := by ring
    rw [heq]
  have hlooM2 : SatisfiesLOOMomentTwoBound μ p T
      (ζ_high * miseRatioConst ζ_low ζ_high * C₃ / ζ_low ^ 2) β₃ := by
    let C₂ : ℝ := ζ_high * miseRatioConst ζ_low ζ_high * C₃ / ζ_low ^ 2
    have hC₂_nn : 0 ≤ C₂ := by positivity
    have h_ratio_lim : Tendsto (fun w : ℕ ↦ c * (1 + 1 / (w : ℝ)) ^ β₃) atTop (𝓝 (c * 1 ^ β₃)) := by
      have h_base : Tendsto (fun w : ℕ ↦ (1 : ℝ) + 1 / (w : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at h_base
      exact tendsto_const_nhds.mul (h_base.rpow_const (Or.inl one_ne_zero))
    have h_ratio_ev : ∀ᶠ w : ℕ in Filter.atTop, c * (1 + 1 / (w : ℝ)) ^ β₃ ≤ 1 := by
      have h_lim1 : Tendsto (fun w : ℕ ↦ c * (1 + 1 / (w : ℝ)) ^ β₃) atTop (𝓝 c) := by
        simpa using h_ratio_lim
      exact (h_lim1.eventually (Iio_mem_nhds hc_lt1)).mono fun _ h ↦ h.le
    have h_win_ev := satisfiesWindowMomentTwoBound_iff.mp hwinM2_slack
    rw [satisfiesLOOMomentTwoBound_iff]
    filter_upwards [h_win_ev, h_ratio_ev, eventually_ge_atTop 1] with w hw hcw hw1 k n hk1 hkn hnk
    subst hnk
    obtain ⟨hpos_w, hmom_w⟩ := hw (n - k + 1) (Nat.lt_succ_self _)
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · rw [Finset.mem_Icc] at hi
      exact (loo_ae_pos_and_sq_moment_eq_window hp hT hk1 hi.1 hi.2 hkn).1 hpos_w
    · let s := Finset.Icc k n
      have hs_ne : s.Nonempty := ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, hkn.le⟩⟩
      have hs_card : s.card = n - k + 1 := (Nat.card_Icc k n).trans (by omega)
      have hm_pos : 0 < ((n - k + 1 : ℕ) : ℝ) := by positivity
      let a : ℕ → TrajSpace d → ℝ := fun i ω ↦
        Real.log (p (seqObs d i ω) / looEstimate T k n i ω (seqObs d i ω))
      have ha_meas : ∀ i, Measurable (a i) := fun i ↦
        Real.measurable_log.comp ((hp.measurable.comp (measurable_seqObs d i)).div
          ((hT.measurable_looEstimate hkn i).comp (measurable_id.prodMk (measurable_seqObs d i))))
      have hpoint : ∀ ω, ENNReal.ofReal (((1 / ((n - k + 1 : ℕ) : ℝ)) * ∑ i ∈ s, a i ω) ^ 2) ≤
          ENNReal.ofReal (1 / ((n - k + 1 : ℕ) : ℝ)) *
            ∑ i ∈ s, ENNReal.ofReal ((a i ω) ^ 2) := by
        intro ω
        have havg := sq_avg_le_avg_sq hs_ne (fun i ↦ a i ω)
        rw [hs_card] at havg
        refine (ENNReal.ofReal_le_ofReal havg).trans ?_
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      calc ∫⁻ ω, ENNReal.ofReal (((1 / ((n - k + 1 : ℕ) : ℝ)) * ∑ i ∈ s, a i ω) ^ 2)
            ∂iidSeqMeasure μ p
          ≤ ∫⁻ ω, ENNReal.ofReal (1 / ((n - k + 1 : ℕ) : ℝ)) *
              ∑ i ∈ s, ENNReal.ofReal ((a i ω) ^ 2) ∂iidSeqMeasure μ p :=
            lintegral_mono hpoint
        _ = ENNReal.ofReal (1 / ((n - k + 1 : ℕ) : ℝ)) *
              ∑ i ∈ s, ∫⁻ ω, ENNReal.ofReal ((a i ω) ^ 2) ∂iidSeqMeasure μ p := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_finset_sum_of_measurable _ _ fun i ↦
                ((ha_meas i).pow_const 2).ennreal_ofReal]
        _ ≤ ENNReal.ofReal (1 / ((n - k + 1 : ℕ) : ℝ)) *
              ∑ _i ∈ s, ENNReal.ofReal (c * C₂ / ((n - k : ℕ) : ℝ) ^ β₃) := by
            refine mul_le_mul_right (Finset.sum_le_sum fun i hi ↦ ?_) _
            rw [Finset.mem_Icc] at hi
            rw [(loo_ae_pos_and_sq_moment_eq_window hp hT hk1 hi.1 hi.2 hkn).2]
            exact hmom_w
        _ = ENNReal.ofReal (c * C₂ / ((n - k : ℕ) : ℝ) ^ β₃) := by
            rw [Finset.sum_const, hs_card, nsmul_eq_mul, ← mul_assoc,
              ← ENNReal.ofReal_natCast (n - k + 1), ← ENNReal.ofReal_mul (by positivity),
              one_div_mul_cancel hm_pos.ne', ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal (C₂ / ((n - k + 1 : ℕ) : ℝ) ^ β₃) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hw_pos : 0 < ((n - k : ℕ) : ℝ) := by exact_mod_cast hw1
            have hadd_eq : ((n - k + 1 : ℕ) : ℝ) =
                (1 + 1 / ((n - k : ℕ) : ℝ)) * ((n - k : ℕ) : ℝ) := by
              push_cast; field_simp [hw_pos.ne']
            have h_rpow : ((n - k + 1 : ℕ) : ℝ) ^ β₃ =
                (1 + 1 / ((n - k : ℕ) : ℝ)) ^ β₃ * ((n - k : ℕ) : ℝ) ^ β₃ := by
              rw [hadd_eq, Real.mul_rpow (by positivity) hw_pos.le]
            have hden1 : 0 < ((n - k + 1 : ℕ) : ℝ) ^ β₃ := Real.rpow_pos_of_pos hm_pos β₃
            have hden2 : 0 < ((n - k : ℕ) : ℝ) ^ β₃ := Real.rpow_pos_of_pos hw_pos β₃
            rw [div_le_div_iff₀ hden2 hden1, h_rpow]
            calc c * C₂ * ((1 + 1 / ((n - k : ℕ) : ℝ)) ^ β₃ * ((n - k : ℕ) : ℝ) ^ β₃)
                = (c * (1 + 1 / ((n - k : ℕ) : ℝ)) ^ β₃) * (C₂ * ((n - k : ℕ) : ℝ) ^ β₃) := by ring
              _ ≤ 1 * (C₂ * ((n - k : ℕ) : ℝ) ^ β₃) :=
                  mul_le_mul_of_nonneg_right hcw (mul_nonneg hC₂_nn hden2.le)
              _ = C₂ * ((n - k : ℕ) : ℝ) ^ β₃ := one_mul _
  exact ⟨hwinKL, hwinM2, hlooKL, hlooM2⟩

/-- **Non-vacuity witness for Lemma II.1**: constructs an explicit non-uniform two-point
probability measure on `ObsSpace 1`, a non-constant density `p`, and a converging estimator family
`T` (`T w s ≠ p` for all `w`) satisfying all hypotheses and conclusions of Lemma II.1 jointly. -/
theorem exists_nontrivial_miseBound_witness :
    ∃ (μ : Measure (ObsSpace 1)) (p : ObsSpace 1 → ℝ)
      (T : (w : ℕ) → (Fin w → ObsSpace 1) → ObsSpace 1 → ℝ)
      (ζ_low ζ_high C₃ β₃ : ℝ),
      IsProbDensity μ p ∧ IsLOODensityEstimator μ T ∧
      0 < ζ_low ∧ ζ_low < ζ_high ∧ 0 < C₃ ∧ 0 < β₃ ∧
      (∃ x y, p x ≠ p y) ∧ (∀ w s, T w s ≠ p) ∧
      (∀ᶠ w in Filter.atTop, ∀ n, w < n →
        ∀ᵐ ω ∂iidSeqMeasure μ p,
          (∀ x ∈ Function.support p,
            ζ_low ≤ p x ∧ p x ≤ ζ_high ∧
            ζ_low ≤ windowEstimate T w n ω x ∧ windowEstimate T w n ω x ≤ ζ_high) ∧
          Function.support (windowEstimate T w n ω) ⊆ Function.support p) ∧
      (∀ᶠ w in Filter.atTop, ∀ n, w < n →
        mise μ p T w n ≤ ENNReal.ofReal (C₃ / (w : ℝ) ^ β₃)) := by
  let x₀ : ObsSpace 1 := 0
  let x₁ : ObsSpace 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have hx₀₁ : x₀ ≠ x₁ := by
    intro h
    have h0 := congrArg (fun v : ObsSpace 1 ↦ v.ofLp 0) h
    simp [x₀, x₁] at h0
  let μ : Measure (ObsSpace 1) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁
  let p : ObsSpace 1 → ℝ := fun x ↦ if x = x₀ then 1 / 2 else if x = x₁ then 3 / 2 else 0
  let T : (w : ℕ) → (Fin w → ObsSpace 1) → ObsSpace 1 → ℝ := fun w _ x ↦
    if x = x₀ then 1 / 2 + 1 / (4 * ((w : ℝ) + 1))
    else if x = x₁ then 3 / 2 - 1 / (4 * ((w : ℝ) + 1))
    else 0
  have hint_twoPoint : ∀ (f : ObsSpace 1 → ℝ), Integrable f μ ∧
      ∫ x, f x ∂μ = (1 / 2) * f x₀ + (1 / 2) * f x₁ := by
    intro f
    have h0 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac x₀) :=
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac x₁) :=
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    refine ⟨h0.add_measure h1, ?_⟩
    rw [integral_add_measure h0 h1, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    norm_num
  have hp_meas : Measurable p :=
    Measurable.ite (measurableSet_singleton x₀) measurable_const
      (Measurable.ite (measurableSet_singleton x₁) measurable_const measurable_const)
  have hp : IsProbDensity μ p := by
    refine ⟨hp_meas, fun x ↦ by dsimp [p]; split_ifs <;> norm_num, (hint_twoPoint p).1, ?_⟩
    rw [(hint_twoPoint p).2]
    dsimp [p]
    simp only [hx₀₁.symm, ↓reduceIte]
    norm_num
  have hT : IsLOODensityEstimator μ T := by
    intro w _
    have hTw_meas : Measurable (T w (fun _ ↦ 0)) :=
      Measurable.ite (measurableSet_singleton x₀) measurable_const
        (Measurable.ite (measurableSet_singleton x₁) measurable_const measurable_const)
    refine ⟨hTw_meas.comp measurable_snd, fun s ↦ ?_⟩
    have hw_pos : 0 < (w : ℝ) + 1 := by positivity
    have hε_pos : 0 < 1 / (4 * ((w : ℝ) + 1)) := by positivity
    have hε_le : 1 / (4 * ((w : ℝ) + 1)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_four]
      linarith
    refine ⟨hTw_meas, fun x ↦ ?_, (hint_twoPoint (T w s)).1, ?_⟩
    · dsimp [T]; split_ifs <;> linarith
    · rw [(hint_twoPoint (T w s)).2]
      dsimp [T]
      simp only [hx₀₁.symm, ↓reduceIte]
      ring
  have hsupp_p : Function.support p = {x₀, x₁} := by
    ext x
    simp only [Function.mem_support, ne_eq, mem_insert_iff, mem_singleton_iff, p]
    split_ifs with h0 h1
    · subst h0; norm_num
    · subst h1; simp [hx₀₁.symm]
    · simp [h0, h1]
  refine ⟨μ, p, T, 1 / 2, 3 / 2, 1, 1, hp, hT, by norm_num, by norm_num, zero_lt_one,
    zero_lt_one, ⟨x₀, x₁, ?_⟩, fun w s hEq ↦ ?_, ?_, ?_⟩
  · dsimp [p]; simp only [hx₀₁.symm, ↓reduceIte]; norm_num
  · have h0 := congrFun hEq x₀
    dsimp [T, p] at h0
    simp only [↓reduceIte] at h0
    have : 0 < 1 / (4 * ((w : ℝ) + 1)) := by positivity
    linarith
  · refine Filter.Eventually.of_forall fun w n _ ↦ Filter.Eventually.of_forall fun ω ↦ ⟨?_, ?_⟩
    · intro x hx
      rw [hsupp_p, mem_insert_iff, mem_singleton_iff] at hx
      have hw_pos : 0 < (w : ℝ) + 1 := by positivity
      have hε_pos : 0 < 1 / (4 * ((w : ℝ) + 1)) := by positivity
      have hε_le : 1 / (4 * ((w : ℝ) + 1)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) zero_lt_four]
        linarith
      rcases hx with rfl | rfl
      · rw [windowEstimate_apply]
        dsimp [p, T]
        simp only [↓reduceIte]
        refine ⟨le_rfl, by norm_num, by linarith, by linarith⟩
      · rw [windowEstimate_apply]
        dsimp [p, T]
        simp only [hx₀₁.symm, ↓reduceIte]
        refine ⟨by norm_num, le_rfl, by linarith, by linarith⟩
    · intro x hx
      rw [hsupp_p, mem_insert_iff, mem_singleton_iff]
      by_contra hnot
      push Not at hnot
      have hzero : windowEstimate T w n ω x = 0 := by
        rw [windowEstimate_apply]
        dsimp [T]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot.1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot.2]
      exact Function.mem_support.mp hx hzero
  · filter_upwards [eventually_ge_atTop 1] with w hw1 n _
    let _ := hp.isProbabilityMeasure_iidSeqMeasure
    have hw_pos : 0 < (w : ℝ) := by exact_mod_cast hw1
    have hw1_pos : 0 < (w : ℝ) + 1 := by positivity
    have hinner : ∀ ω, ∫⁻ x, ENNReal.ofReal ((windowEstimate T w n ω x - p x) ^ 2) ∂μ =
        ENNReal.ofReal ((1 / (4 * ((w : ℝ) + 1))) ^ 2) := by
      intro ω
      dsimp [μ]
      rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac, lintegral_dirac]
      dsimp [T, p]
      simp only [hx₀₁.symm, ↓reduceIte]
      have h0 : (1 / 2 + 1 / (4 * ((w : ℝ) + 1)) - 1 / 2) ^ 2 =
          (1 / (4 * ((w : ℝ) + 1))) ^ 2 := by ring
      have h1 : (3 / 2 - 1 / (4 * ((w : ℝ) + 1)) - 3 / 2) ^ 2 =
          (1 / (4 * ((w : ℝ) + 1))) ^ 2 := by ring
      rw [h0, h1, ← mul_add, ← two_mul, ← mul_assoc, one_div,
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    rw [mise_def]
    simp_rw [hinner]
    rw [lintegral_const, measure_univ, mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_one]
    have h1 : (1 / (4 * ((w : ℝ) + 1))) ^ 2 ≤ 1 / (w : ℝ) := by
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hw_pos]
      nlinarith
    exact h1

end LemmaDest

/-! ### 4. Corollary II.1.1 -/

section CorollaryDest

/-- **Corollary II.1.1**: when support bounds vary polynomially as
`ζ_low w ≥ a * w ^ (-β_low)` and `ζ_high w ≤ A * w ^ β_high` with `β_low < β₃ / 2` and
`β_high < β₃ - 2 * β_low`, the KL and log-ratio second-moment decay bounds hold with exponents
`β₁ = β₃ - β_low` and `β₂ = β₃ - 2 * β_low - β_high - ϱ` for any `ϱ > 0`. -/
theorem satisfiesWindowBounds_of_polySupportBounds [SigmaFinite μ] {p : ObsSpace d → ℝ}
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hp : IsProbDensity μ p) (hT : IsLOODensityEstimator μ T)
    {ζ_low ζ_high : ℕ → ℝ} {a A β_low β_high C₃ β₃ ϱ : ℝ}
    (ha : 0 < a) (hA : 0 < A)
    (hβ_low_nn : 0 ≤ β_low) (hβ_high_nn : 0 ≤ β_high)
    (hβ_low : β_low < β₃ / 2) (hβ_high : β_high < β₃ - 2 * β_low)
    (hC₃ : 0 < C₃) (hϱ : 0 < ϱ)
    (h_pos : ∀ᶠ w in Filter.atTop, 0 < ζ_low w ∧ ζ_low w < ζ_high w)
    (h_low_poly : ∀ᶠ w : ℕ in Filter.atTop, a * (w : ℝ) ^ (-β_low) ≤ ζ_low w)
    (h_high_poly : ∀ᶠ w : ℕ in Filter.atTop, ζ_high w ≤ A * (w : ℝ) ^ β_high)
    (h_supp : ∀ᶠ w in Filter.atTop, ∀ n, w < n →
      ∀ᵐ ω ∂iidSeqMeasure μ p,
        (∀ x ∈ Function.support p,
          ζ_low w ≤ p x ∧ p x ≤ ζ_high w ∧
          ζ_low w ≤ windowEstimate T w n ω x ∧ windowEstimate T w n ω x ≤ ζ_high w) ∧
        Function.support (windowEstimate T w n ω) ⊆ Function.support p)
    (h_mise : ∀ᶠ w in Filter.atTop, ∀ n, w < n →
      mise μ p T w n ≤ ENNReal.ofReal (C₃ / (w : ℝ) ^ β₃)) :
    SatisfiesWindowKLBound μ p T (C₃ / a) (β₃ - β_low) ∧
    SatisfiesLOOKLBound μ p T (C₃ / a) (β₃ - β_low) ∧
    ∃ C₂ > 0,
      SatisfiesWindowMomentTwoBound μ p T C₂ (β₃ - 2 * β_low - β_high - ϱ) ∧
      SatisfiesLOOMomentTwoBound μ p T C₂ (β₃ - 2 * β_low - β_high - ϱ) := by
  have _ := hβ_high
  have hβ₃ : 0 < β₃ := by linarith
  have hwinKL : SatisfiesWindowKLBound μ p T (C₃ / a) (β₃ - β_low) := by
    rw [satisfiesWindowKLBound_iff]
    filter_upwards [h_pos, h_low_poly, h_supp, h_mise, eventually_ge_atTop 1] with
      w ⟨hlow, hlh⟩ hlo hsw hmw hw1 n hwn
    have hw_pos : 0 < (w : ℝ) := by exact_mod_cast hw1
    obtain ⟨hkl, _, _⟩ :=
      window_klLoss_and_momentTwo_le_of_support_bounds hp hT hw1 hwn hlow hlh (hsw n hwn)
    refine hkl.trans ((mul_le_mul_right (hmw n hwn) _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlow_poly_pos : 0 < a * (w : ℝ) ^ (-β_low) :=
      mul_pos ha (Real.rpow_pos_of_pos hw_pos _)
    calc (1 / ζ_low w) * (C₃ / (w : ℝ) ^ β₃)
        ≤ (1 / (a * (w : ℝ) ^ (-β_low))) * (C₃ / (w : ℝ) ^ β₃) := by
          gcongr
      _ = (C₃ / a) / ((w : ℝ) ^ (-β_low) * (w : ℝ) ^ β₃) := by ring
      _ = (C₃ / a) / (w : ℝ) ^ (β₃ - β_low) := by
          rw [← Real.rpow_add hw_pos, neg_add_eq_sub]
  have hlooKL : SatisfiesLOOKLBound μ p T (C₃ / a) (β₃ - β_low) :=
    (satisfiesLOOKLBound_iff_satisfiesWindowKLBound hp).mpr hwinKL
  let M : ℝ := max (A / a) 1
  have hM_ge_one : 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge_one
  let γ : ℝ := β_high + β_low
  have hγ_nn : 0 ≤ γ := add_nonneg hβ_high_nn hβ_low_nn
  let Kr : ℝ := 4 + 8 * (Real.log M) ^ 2 + 8 * γ ^ 2
  have hKr_pos : 0 < Kr := by positivity
  have hlog_littleO : (fun x : ℝ ↦ Real.log x) =o[Filter.atTop] fun x : ℝ ↦ x ^ (ϱ / 2) :=
    isLittleO_log_rpow_atTop (by positivity)
  have hlog_bound_real : ∀ᶠ x : ℝ in Filter.atTop, |Real.log x| ≤ |x ^ (ϱ / 2)| :=
    hlog_littleO.def zero_lt_one |>.mono fun x hx ↦ by simpa using hx
  have hlog_bound_nat : ∀ᶠ w : ℕ in Filter.atTop, (Real.log (w : ℝ)) ^ 2 ≤ (w : ℝ) ^ ϱ := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hlog_bound_real,
      eventually_ge_atTop 1] with w hw hw1
    have hw_pos : 0 < (w : ℝ) := by exact_mod_cast hw1
    have habs : |Real.log (w : ℝ)| ≤ (w : ℝ) ^ (ϱ / 2) := by
      simpa [abs_of_pos (Real.rpow_pos_of_pos hw_pos _)] using hw
    calc (Real.log (w : ℝ)) ^ 2
        = |Real.log (w : ℝ)| ^ 2 := (sq_abs _).symm
      _ ≤ ((w : ℝ) ^ (ϱ / 2)) ^ 2 := by nlinarith [abs_nonneg (Real.log (w : ℝ))]
      _ = (w : ℝ) ^ ϱ := by
          rw [← Real.rpow_natCast ((w : ℝ) ^ (ϱ / 2)) 2, ← Real.rpow_mul hw_pos.le]
          norm_num
  let C₂₀ : ℝ := A * Kr * C₃ / a ^ 2
  have hC₂₀_pos : 0 < C₂₀ := by positivity
  let β₂ : ℝ := β₃ - 2 * β_low - β_high - ϱ
  have hwinM2 : SatisfiesWindowMomentTwoBound μ p T C₂₀ β₂ := by
    rw [satisfiesWindowMomentTwoBound_iff]
    filter_upwards [h_pos, h_low_poly, h_high_poly, h_supp, h_mise, hlog_bound_nat,
      eventually_ge_atTop 1] with w ⟨hlow, hlh⟩ hlo hhi hsw hmw hlogw hw1 n hwn
    have hhigh : 0 < ζ_high w := hlow.trans hlh
    have hw_pos : 0 < (w : ℝ) := by exact_mod_cast hw1
    have hw_ge_one : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw1
    have hr_nn : 0 ≤ miseRatioConst (ζ_low w) (ζ_high w) :=
      miseRatioConst_nonneg (ζ_low w) (ζ_high w)
    obtain ⟨_, hpos, hmom⟩ :=
      window_klLoss_and_momentTwo_le_of_support_bounds hp hT hw1 hwn hlow hlh (hsw n hwn)
    have hconst_nn : 0 ≤ ζ_high w * miseRatioConst (ζ_low w) (ζ_high w) / (ζ_low w) ^ 2 :=
      div_nonneg (mul_nonneg hhigh.le hr_nn) (sq_nonneg _)
    refine ⟨hpos, hmom.trans ((mul_le_mul_right (hmw n hwn) _).trans ?_)⟩
    rw [← ENNReal.ofReal_mul hconst_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlow_poly_pos : 0 < a * (w : ℝ) ^ (-β_low) :=
      mul_pos ha (Real.rpow_pos_of_pos hw_pos _)
    have hratio_le : ζ_high w / ζ_low w ≤ M * (w : ℝ) ^ γ := by
      calc ζ_high w / ζ_low w
          ≤ (A * (w : ℝ) ^ β_high) / (a * (w : ℝ) ^ (-β_low)) :=
            div_le_div₀ (mul_nonneg hA.le (Real.rpow_nonneg hw_pos.le _)) hhi hlow_poly_pos hlo
        _ = (A / a) * ((w : ℝ) ^ β_high * ((w : ℝ) ^ (-β_low))⁻¹) := by ring
        _ = (A / a) * (w : ℝ) ^ γ := by
            rw [← Real.rpow_neg hw_pos.le, neg_neg, ← Real.rpow_add hw_pos]
        _ ≤ M * (w : ℝ) ^ γ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hw_pos.le _)
    have hlog_ratio_nn : 0 ≤ Real.log (ζ_high w / ζ_low w) :=
      Real.log_nonneg ((one_le_div hlow).mpr hlh.le)
    have hlog_ratio_le : Real.log (ζ_high w / ζ_low w) ≤ Real.log M + γ * Real.log (w : ℝ) := by
      calc Real.log (ζ_high w / ζ_low w)
          ≤ Real.log (M * (w : ℝ) ^ γ) :=
            Real.log_le_log (div_pos hhigh hlow) hratio_le
        _ = Real.log M + γ * Real.log (w : ℝ) := by
            rw [Real.log_mul hM_pos.ne' (Real.rpow_pos_of_pos hw_pos _).ne',
              Real.log_rpow hw_pos]
    have hlog_sq_le : (Real.log (ζ_high w / ζ_low w)) ^ 2 ≤
        2 * (Real.log M) ^ 2 + 2 * γ ^ 2 * (Real.log (w : ℝ)) ^ 2 := by
      have h1 : (Real.log (ζ_high w / ζ_low w)) ^ 2 ≤ (Real.log M + γ * Real.log (w : ℝ)) ^ 2 :=
        by nlinarith
      have h2 : (Real.log M + γ * Real.log (w : ℝ)) ^ 2 ≤
          2 * (Real.log M) ^ 2 + 2 * (γ * Real.log (w : ℝ)) ^ 2 := by
        nlinarith [sq_nonneg (Real.log M - γ * Real.log (w : ℝ))]
      linarith [show 2 * (γ * Real.log (w : ℝ)) ^ 2 = 2 * γ ^ 2 * (Real.log (w : ℝ)) ^ 2 by ring]
    have hw_rpow_ge_one : (1 : ℝ) ≤ (w : ℝ) ^ ϱ := Real.one_le_rpow hw_ge_one hϱ.le
    have hr_bound : miseRatioConst (ζ_low w) (ζ_high w) ≤ Kr * (w : ℝ) ^ ϱ := by
      calc miseRatioConst (ζ_low w) (ζ_high w)
          ≤ 4 * (1 + (Real.log (ζ_high w / ζ_low w)) ^ 2) :=
            miseRatioConst_le_four_mul_one_add_sq_log hlow hlh
        _ ≤ 4 * (1 + (2 * (Real.log M) ^ 2 + 2 * γ ^ 2 * (Real.log (w : ℝ)) ^ 2)) := by
            linarith
        _ = 4 + 8 * (Real.log M) ^ 2 + 8 * γ ^ 2 * (Real.log (w : ℝ)) ^ 2 := by ring
        _ ≤ (4 + 8 * (Real.log M) ^ 2) * (w : ℝ) ^ ϱ + 8 * γ ^ 2 * (w : ℝ) ^ ϱ := by
            have h1 : 4 + 8 * (Real.log M) ^ 2 ≤ (4 + 8 * (Real.log M) ^ 2) * (w : ℝ) ^ ϱ := by
              nlinarith [sq_nonneg (Real.log M)]
            have h2 : 8 * γ ^ 2 * (Real.log (w : ℝ)) ^ 2 ≤ 8 * γ ^ 2 * (w : ℝ) ^ ϱ :=
              mul_le_mul_of_nonneg_left hlogw (by positivity)
            linarith
        _ = Kr * (w : ℝ) ^ ϱ := by dsimp [Kr]; ring
    have hlow_sq : (a * (w : ℝ) ^ (-β_low)) ^ 2 ≤ (ζ_low w) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg ha.le (Real.rpow_nonneg hw_pos.le _)) hlo 2
    calc (ζ_high w * miseRatioConst (ζ_low w) (ζ_high w) / (ζ_low w) ^ 2) * (C₃ / (w : ℝ) ^ β₃)
        ≤ ((A * (w : ℝ) ^ β_high) * (Kr * (w : ℝ) ^ ϱ) / (a * (w : ℝ) ^ (-β_low)) ^ 2) *
            (C₃ / (w : ℝ) ^ β₃) := by
          gcongr
      _ = C₂₀ / (((w : ℝ) ^ (-β_low)) ^ 2 * (w : ℝ) ^ β₃ * ((w : ℝ) ^ β_high)⁻¹ *
            ((w : ℝ) ^ ϱ)⁻¹) := by
          dsimp [C₂₀]; field_simp [ha.ne', (Real.rpow_pos_of_pos hw_pos _).ne']
      _ = C₂₀ / (w : ℝ) ^ β₂ := by
          congr 1
          rw [← Real.rpow_natCast ((w : ℝ) ^ (-β_low)) 2, ← Real.rpow_mul hw_pos.le,
            ← Real.rpow_neg hw_pos.le, ← Real.rpow_neg hw_pos.le,
            ← Real.rpow_add hw_pos, ← Real.rpow_add hw_pos, ← Real.rpow_add hw_pos]
          congr 1
          dsimp [β₂]
          ring
  let C₂ : ℝ := max ((2 : ℝ) ^ β₂) 1 * C₂₀
  have hC₂_pos : 0 < C₂ := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hC₂₀_pos
  have hwinM2' : SatisfiesWindowMomentTwoBound μ p T C₂ β₂ := by
    rw [satisfiesWindowMomentTwoBound_iff] at hwinM2 ⊢
    filter_upwards [hwinM2, eventually_ge_atTop 1] with w hw hw1 n hwn
    obtain ⟨hpos, hmom⟩ := hw n hwn
    refine ⟨hpos, hmom.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg w) _)
    exact le_mul_of_one_le_left hC₂₀_pos.le (le_max_right _ _)
  have hlooM2' : SatisfiesLOOMomentTwoBound μ p T C₂ β₂ :=
    satisfiesLOOMomentTwoBound_of_satisfiesWindowMomentTwoBound_general hp hT β₂
      hC₂₀_pos.le hwinM2
  exact ⟨hwinKL, hlooKL, C₂, hC₂_pos, hwinM2', hlooM2'⟩

end CorollaryDest

/-! ### 5. Counterexample when `support (windowEstimate ...)` is not contained in `support p` -/

section SupportCounterexample

/-- **Sharpness counterexample for Lemma II.1 / Corollary II.1.1**: without the support-inclusion
condition `Function.support (windowEstimate T w n ω) ⊆ Function.support p`, a sequence of
probability densities can achieve `mise ≤ ENNReal.ofReal (1 / w^2)` (`β₃ = 2 > 1`) with uniform
bounds `1 ≤ p x ≤ 3` and `1 ≤ p̂^w_n(x) ≤ 3` on `Function.support p`, yet violate
`SatisfiesWindowKLBound μ p T C₁ β₁` at `β₁ = β₃` (and for every `C₁` and every `β₁ > 1`). -/
theorem exists_mise_support_counterexample :
    ∃ (μ : Measure (ObsSpace 1)) (p : ObsSpace 1 → ℝ)
      (T : (w : ℕ) → (Fin w → ObsSpace 1) → ObsSpace 1 → ℝ) (ζ_low ζ_high C₃ β₃ : ℝ),
      SigmaFinite μ ∧ IsProbDensity μ p ∧ IsLOODensityEstimator μ T ∧
      0 < ζ_low ∧ ζ_low < ζ_high ∧ 0 < C₃ ∧ 1 < β₃ ∧
      (∀ w, 1 ≤ w → ∀ n, w < n → ∀ᵐ ω ∂iidSeqMeasure μ p,
        ∀ x ∈ Function.support p,
          ζ_low ≤ p x ∧ p x ≤ ζ_high ∧
          ζ_low ≤ windowEstimate T w n ω x ∧ windowEstimate T w n ω x ≤ ζ_high) ∧
      (∀ᶠ w in Filter.atTop, ∀ n, w < n →
        mise μ p T w n ≤ ENNReal.ofReal (C₃ / (w : ℝ) ^ β₃)) ∧
      (∀ C₁ : ℝ, ¬ SatisfiesWindowKLBound μ p T C₁ β₃) ∧
      (∀ C₁ β₁ : ℝ, 1 < β₁ → ¬ SatisfiesWindowKLBound μ p T C₁ β₁) := by
  let x₀ : ObsSpace 1 := 0
  let x₁ : ObsSpace 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have hx₀₁ : x₀ ≠ x₁ := fun h ↦ by
    have h0 := congrArg (fun v : ObsSpace 1 ↦ v.ofLp 0) h
    simp [x₀, x₁] at h0
  let μ : Measure (ObsSpace 1) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    dsimp [μ]
    simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.add_lt_top.mpr ⟨by norm_num, by norm_num⟩⟩
  let p : ObsSpace 1 → ℝ := fun x ↦ if x = x₀ then 2 else 0
  let ε : ℕ → ℝ := fun w ↦ 1 / (2 * ((w : ℝ) + 1))
  let T : (w : ℕ) → (Fin w → ObsSpace 1) → ObsSpace 1 → ℝ := fun w _ x ↦
    if x = x₀ then 2 - 2 * ε w else if x = x₁ then 2 * ε w else 0
  have hint_twoPoint : ∀ (f : ObsSpace 1 → ℝ), Integrable f μ ∧
      ∫ x, f x ∂μ = (1 / 2) * f x₀ + (1 / 2) * f x₁ := fun f ↦ by
    have h0 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac x₀) :=
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac x₁) :=
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    refine ⟨h0.add_measure h1, ?_⟩
    rw [integral_add_measure h0 h1, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    norm_num
  have hp_meas : Measurable p :=
    Measurable.ite (measurableSet_singleton x₀) measurable_const measurable_const
  have hp : IsProbDensity μ p := by
    refine ⟨hp_meas, fun x ↦ by dsimp [p]; split_ifs <;> norm_num, (hint_twoPoint p).1, ?_⟩
    rw [(hint_twoPoint p).2]; dsimp [p]; simp [hx₀₁.symm]
  have hε_pos : ∀ w : ℕ, 0 < ε w := fun w ↦ by dsimp [ε]; positivity
  have hε_le : ∀ w : ℕ, 1 ≤ w → ε w ≤ 1 / 4 := fun w hw ↦ by
    dsimp [ε]
    rw [div_le_div_iff₀ (by positivity) zero_lt_four]
    have : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
    linarith
  have hT : IsLOODensityEstimator μ T := fun w hw ↦ by
    have hTw_meas : Measurable (T w (fun _ ↦ 0)) :=
      Measurable.ite (measurableSet_singleton x₀) measurable_const
        (Measurable.ite (measurableSet_singleton x₁) measurable_const measurable_const)
    refine ⟨hTw_meas.comp measurable_snd, fun s ↦ ⟨hTw_meas, fun x ↦ ?_,
      (hint_twoPoint (T w s)).1, ?_⟩⟩
    · have h1 := hε_pos w; have h2 := hε_le w hw
      dsimp [T]; split_ifs <;> linarith
    · rw [(hint_twoPoint (T w s)).2]; dsimp [T]; simp only [hx₀₁.symm, ↓reduceIte]; ring
  have hsupp_p : Function.support p = {x₀} := by
    ext x; simp only [Function.mem_support, ne_eq, mem_singleton_iff, p]
    split_ifs with h0 <;> [norm_num [h0]; exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h h0⟩]
  have hcontra : ∀ C₁ β₁ : ℝ, 1 < β₁ → ¬ SatisfiesWindowKLBound μ p T C₁ β₁ := by
    intro C₁ β₁ hβ₁ hbound
    let _ := hp.isProbabilityMeasure_iidSeqMeasure
    rw [satisfiesWindowKLBound_iff] at hbound
    have hkl_ge : ∀ᶠ w : ℕ in Filter.atTop,
        ENNReal.ofReal (ε w) ≤ klLoss μ p T w (w + 1) := by
      filter_upwards [eventually_ge_atTop 1] with w hw1
      have h1 := hε_pos w; have h2 := hε_le w hw1
      let s₀ : Fin w → ObsSpace 1 := fun _ ↦ 0
      have hconst : ∀ ω, densityKLDiv μ p (windowEstimate T w (w + 1) ω) =
          densityKLDiv μ p (T w s₀) := fun _ ↦ rfl
      rw [klLoss_def]; simp_rw [hconst]
      rw [lintegral_const, measure_univ, mul_one]
      by_cases hfin : densityKLDiv μ p (T w s₀) = ⊤
      · rw [hfin]; exact le_top
      · rw [← ENNReal.ofReal_toReal hfin]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [(toReal_densityKLDiv_eq_integral hp (hT.isProbDensity hw1 s₀) hfin).2,
          integral_densityMeasure hp, (hint_twoPoint _).2]
        dsimp [p, T]; simp only [hx₀₁.symm, ↓reduceIte, zero_mul, mul_zero, add_zero]
        have hpos_den : 0 < 1 - ε w := by linarith
        have hdiv : 2 / (2 - 2 * ε w) = (1 - ε w)⁻¹ := by
          field_simp [hpos_den.ne']
        rw [hdiv, Real.log_inv, show (1 / 2 : ℝ) * (2 * (-Real.log (1 - ε w))) =
          -Real.log (1 - ε w) by ring]
        linarith [Real.log_le_sub_one_of_pos hpos_den]
    have h_ev : ∀ᶠ w : ℕ in Filter.atTop, ε w ≤ C₁ / (w : ℝ) ^ β₁ := by
      filter_upwards [hkl_ge, hbound, eventually_ge_atTop 1] with w hlb hub hw1
      have hof := hlb.trans (hub (w + 1) (Nat.lt_succ_self w))
      rcases le_or_gt (C₁ / (w : ℝ) ^ β₁) 0 with h0 | hgt
      · exact absurd (hof.trans_eq (ENNReal.ofReal_eq_zero.mpr h0))
          (ENNReal.ofReal_pos.mpr (hε_pos w)).not_ge
      · exact (ENNReal.ofReal_le_ofReal_iff hgt.le).mp hof
    have h_rpow_ub : ∀ᶠ w : ℕ in Filter.atTop, (w : ℝ) ^ (β₁ - 1) ≤ 4 * max C₁ 1 := by
      filter_upwards [h_ev, eventually_ge_atTop 1] with w hw hw1
      have hw_pos : 0 < (w : ℝ) := by exact_mod_cast hw1
      have hw1_le : (w : ℝ) + 1 ≤ 2 * (w : ℝ) := by
        have : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw1
        linarith
      have hC_pos : 0 < max C₁ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hstep : 1 / (4 * (w : ℝ)) ≤ max C₁ 1 / (w : ℝ) ^ β₁ :=
        calc 1 / (4 * (w : ℝ)) ≤ ε w := by
              dsimp [ε]
              exact one_div_le_one_div_of_le (by positivity) (by linarith)
          _ ≤ C₁ / (w : ℝ) ^ β₁ := hw
          _ ≤ max C₁ 1 / (w : ℝ) ^ β₁ :=
              div_le_div_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hw_pos.le _)
      have hmul := (div_le_div_iff₀ (by positivity : 0 < 4 * (w : ℝ))
        (Real.rpow_pos_of_pos hw_pos β₁)).mp hstep
      have hpow : (w : ℝ) ^ β₁ = (w : ℝ) ^ (β₁ - 1) * (w : ℝ) := by
        conv_lhs => rw [show β₁ = (β₁ - 1) + 1 by ring]
        rw [Real.rpow_add hw_pos, Real.rpow_one]
      rw [one_mul, hpow] at hmul
      nlinarith
    have h_tendsto : Tendsto (fun w : ℕ ↦ (w : ℝ) ^ (β₁ - 1)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hβ₁)).comp tendsto_natCast_atTop_atTop
    obtain ⟨w, hw1, hw2⟩ := (h_rpow_ub.and (h_tendsto.eventually_gt_atTop (4 * max C₁ 1))).exists
    linarith
  refine ⟨μ, p, T, 1, 3, 1, 2, inferInstance, hp, hT, zero_lt_one, by norm_num,
    zero_lt_one, one_lt_two, ?_, ?_, fun C₁ ↦ hcontra C₁ 2 one_lt_two, hcontra⟩
  · intro w hw1 n _
    refine Filter.Eventually.of_forall fun ω x hx ↦ ?_
    rw [hsupp_p, mem_singleton_iff] at hx; subst hx
    have h1 := hε_pos w; have h2 := hε_le w hw1
    rw [windowEstimate_apply]; dsimp [p, T]; simp only [↓reduceIte]
    refine ⟨by norm_num, by norm_num, by linarith, by linarith⟩
  · filter_upwards [eventually_ge_atTop 1] with w hw1 n _
    let _ := hp.isProbabilityMeasure_iidSeqMeasure
    have hw_pos : 0 < (w : ℝ) := by exact_mod_cast hw1
    have hinner : ∀ ω, ∫⁻ x, ENNReal.ofReal ((windowEstimate T w n ω x - p x) ^ 2) ∂μ =
        ENNReal.ofReal (4 * (ε w) ^ 2) := fun ω ↦ by
      dsimp [μ]
      rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac, lintegral_dirac]
      dsimp [T, p]; simp only [hx₀₁.symm, ↓reduceIte]
      have h0 : (2 - 2 * ε w - 2) ^ 2 = 4 * (ε w) ^ 2 := by ring
      have h1 : (2 * ε w - 0) ^ 2 = 4 * (ε w) ^ 2 := by ring
      rw [h0, h1, ← mul_add, ← two_mul, ← mul_assoc, one_div,
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    rw [mise_def]; simp_rw [hinner]
    rw [lintegral_const, measure_univ, mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : 4 * (ε w) ^ 2 = 1 / ((w : ℝ) + 1) ^ 2 := by dsimp [ε]; field_simp; ring
    rw [h4, show (w : ℝ) ^ (2 : ℝ) = (w : ℝ) ^ (2 : ℕ) from Real.rpow_two (w : ℝ)]
    exact one_div_le_one_div_of_le (sq_pos_of_pos hw_pos)
      (pow_le_pow_left₀ hw_pos.le (by linarith) 2)

end SupportCounterexample

end Papers.arxiv_2311_15128

end
