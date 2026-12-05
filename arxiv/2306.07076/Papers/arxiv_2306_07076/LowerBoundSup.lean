module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Maheux, "Upper bounds for the
   blow-up time of the 2-d parabolic-elliptic Patlak-Keller-Segel model of chemotaxis",
   arXiv:2306.07076, https://arxiv.org/abs/2306.07076, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129487. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07076.CriticalTime

import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# Conjugate Exponents, $L^1$–$L^p$ Interpolation, and Supremum Lower Bound $T^*_{c_5}$

Formalizes the Hölder conjugate exponent API, $L^1$–$L^p$ norm interpolation and positivity
lemmas, and Theorem 3.1 (1) (`lowe1`, `\eqref{lowerbd}`) in Section 3 of Patrick Maheux,
*"Upper bounds for the blow-up time of the 2-d parabolic-elliptic Patlak-Keller-Segel model of
chemotaxis"* (`arXiv:2306.07076`, `main.tex`, `lines 2348–2367`,
`2413–2417`, `2494–2582`, `2588`): the supremum $L^q$-interpolation lower bound
$T^*_{c_5}(n_0, p) \le T^*_c(n_0)$.

## Main declarations

* `Papers.arxiv_2306_07076.pksConjExp`, `Papers.arxiv_2306_07076.pksConjExp_def`,
  `Papers.arxiv_2306_07076.pksConjExp_top`, `Papers.arxiv_2306_07076.pksConjExp_one`,
  `Papers.arxiv_2306_07076.pksConjExp_eq_of_holderConjugate`,
  `Papers.arxiv_2306_07076.holderConjugate_ofReal_pksConjExp`,
  `Papers.arxiv_2306_07076.one_le_pksConjExp`, `Papers.arxiv_2306_07076.pksConjExp_pos`,
  `Papers.arxiv_2306_07076.one_lt_pksConjExp`, `Papers.arxiv_2306_07076.inv_pksConjExp_eq`,
  `Papers.arxiv_2306_07076.inv_add_inv_pksConjExp`,
  `Papers.arxiv_2306_07076.pksConjExp_eq_div`,
  `Papers.arxiv_2306_07076.pksConjExp_anti`,
  `Papers.arxiv_2306_07076.pksConjExp_strictAntiOn`,
  `Papers.arxiv_2306_07076.exists_pksConjExp_eq_of_le`:
  Hölder conjugate exponent $q' = (1 - q^{-1})^{-1}$ on $(1, \infty]$.
* `Papers.arxiv_2306_07076.memLp_of_integrable_of_memLp`,
  `Papers.arxiv_2306_07076.eLpNorm_toReal_pos_of_integral_pos`,
  `Papers.arxiv_2306_07076.eLpNormEssSup_toReal_pos_of_integral_pos`,
  `Papers.arxiv_2306_07076.eLpNorm_le_integral_mul_eLpNorm_rpow`:
  $L^1$–$L^p$ exponent membership, strict norm positivity, and log-convex interpolation.
* `Papers.arxiv_2306_07076.pksLowerBoundFive`,
  `Papers.arxiv_2306_07076.pksLowerBoundFive_def`,
  `Papers.arxiv_2306_07076.pksLowerBoundFive_zero_fun`,
  `Papers.arxiv_2306_07076.pksLowerBound_pointwise_le_pksCriticalTime`,
  `Papers.arxiv_2306_07076.bddAbove_pksLowerBoundFive_set`,
  `Papers.arxiv_2306_07076.le_pksLowerBoundFive`,
  `Papers.arxiv_2306_07076.pksLowerBoundFive_le_pksCriticalTime`:
  supremum lower bound $T^*_{c_5}(n_0, p) \le T^*_c(n_0)$.

## Source correspondence

* `main.tex` (`arXiv:2306.07076`):
  * Section 3, Remark (`lines 2413–2417`) & proof line `2588`:
    `memLp_of_integrable_of_memLp`, `eLpNorm_toReal_pos_of_integral_pos`,
    `eLpNormEssSup_toReal_pos_of_integral_pos`, `eLpNorm_le_integral_mul_eLpNorm_rpow`.
  * Section 3, `lowe1` (1), `\eqref{lowerbd}` (`lines 2348–2367`, `2494–2582`):
    `pksConjExp`, `pksLowerBoundFive`, `pksLowerBound_pointwise_le_pksCriticalTime`,
    `bddAbove_pksLowerBoundFive_set`, `le_pksLowerBoundFive`,
    `pksLowerBoundFive_le_pksCriticalTime`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07076

open Filter MeasureTheory Module Real Set Topology TauCeti PatlakKellerSegel
open scoped Convolution ENNReal NNReal

/-! ### 1. Conjugate Exponents and $L^1$–$L^p$ Interpolation Helpers -/

section ConjAndInterpolation

/-- Hölder conjugate exponent $q' := ((1 : ℝ≥0∞) - q⁻¹)⁻¹.\mathrm{toReal}$ on `(1, ∞]`. -/
def pksConjExp (q : ℝ≥0∞) : ℝ := (((1 : ℝ≥0∞) - q⁻¹)⁻¹).toReal

theorem pksConjExp_def (q : ℝ≥0∞) : pksConjExp q = (((1 : ℝ≥0∞) - q⁻¹)⁻¹).toReal := by rfl

@[simp, grind =]
theorem pksConjExp_top : pksConjExp ⊤ = 1 := by simp [pksConjExp_def]

@[simp, grind =]
theorem pksConjExp_one : pksConjExp 1 = 0 := by simp [pksConjExp_def]

private lemma inv_one_sub_inv_ne_top {q : ℝ≥0∞} (hq1 : 1 < q) :
    ((1 : ℝ≥0∞) - q⁻¹)⁻¹ ≠ ⊤ :=
  have := ENNReal.HolderConjugate.inv_one_sub_inv' hq1.le
  ((ENNReal.HolderConjugate.lt_top_iff_one_lt _ q).mpr hq1).ne

/-- When `1 ≤ q` and `q.HolderConjugate q'`, `pksConjExp q = q'.toReal`. -/
theorem pksConjExp_eq_of_holderConjugate {q q' : ℝ≥0∞} (hq : 1 ≤ q)
    [q.HolderConjugate q'] : pksConjExp q = q'.toReal := by
  have := ENNReal.HolderConjugate.inv_one_sub_inv' hq
  rw [pksConjExp_def, ENNReal.HolderConjugate.unique q ((1 : ℝ≥0∞) - q⁻¹)⁻¹ q']

/-- For `1 < q`, `q` and `ENNReal.ofReal (pksConjExp q)` form an
`ENNReal.HolderConjugate` pair. -/
theorem holderConjugate_ofReal_pksConjExp {q : ℝ≥0∞} (hq1 : 1 < q) :
    q.HolderConjugate (ENNReal.ofReal (pksConjExp q)) := by
  have h1 := ENNReal.HolderConjugate.inv_one_sub_inv' hq1.le
  rwa [pksConjExp_def, ENNReal.ofReal_toReal (inv_one_sub_inv_ne_top hq1)]

/-- For `1 < q ≤ ⊤`, the conjugate exponent satisfies `1 ≤ pksConjExp q`. -/
theorem one_le_pksConjExp {q : ℝ≥0∞} (hq1 : 1 < q) : 1 ≤ pksConjExp q := by
  rw [pksConjExp_def]
  exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top (inv_one_sub_inv_ne_top hq1)).mpr
    (ENNReal.one_le_inv.mpr tsub_le_self)

/-- For `1 < q ≤ ⊤`, the conjugate exponent `pksConjExp q` is strictly positive. -/
theorem pksConjExp_pos {q : ℝ≥0∞} (hq1 : 1 < q) : 0 < pksConjExp q :=
  zero_lt_one.trans_le (one_le_pksConjExp hq1)

/-- For finite `1 < q < ⊤`, the conjugate exponent satisfies `1 < pksConjExp q`. -/
theorem one_lt_pksConjExp {q : ℝ≥0∞} (hq1 : 1 < q) (hqtop : q ≠ ⊤) : 1 < pksConjExp q := by
  rw [pksConjExp_def]
  exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top (inv_one_sub_inv_ne_top hq1)).mpr
    (ENNReal.one_lt_inv.mpr
      (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.inv_pos.mpr hqtop).ne'))

/-- Exact reciprocal identity `(pksConjExp q)⁻¹ = 1 - (q⁻¹).toReal` for `1 < q ≤ ⊤`. -/
theorem inv_pksConjExp_eq {q : ℝ≥0∞} (hq1 : 1 < q) :
    (pksConjExp q)⁻¹ = 1 - (q⁻¹).toReal := by
  rw [pksConjExp_def, ← ENNReal.toReal_inv, inv_inv,
    ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.mpr hq1.le) ENNReal.one_ne_top,
    ENNReal.toReal_one]

/-- Reciprocal sum `1 / q.toReal + 1 / pksConjExp q = 1` for finite `1 < q < ⊤`. -/
theorem inv_add_inv_pksConjExp {q : ℝ≥0∞} (hq1 : 1 < q) (hqtop : q ≠ ⊤) :
    1 / q.toReal + 1 / pksConjExp q = 1 := by
  have hq_ne : q.toReal ≠ 0 := (ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hqtop).ne'
  rw [one_div, one_div, inv_pksConjExp_eq hq1, ENNReal.toReal_inv]; field_simp; ring

/-- Explicit formula `pksConjExp q = q.toReal / (q.toReal - 1)` for finite `1 < q < ⊤`. -/
theorem pksConjExp_eq_div {q : ℝ≥0∞} (hq1 : 1 < q) (hqtop : q ≠ ⊤) :
    pksConjExp q = q.toReal / (q.toReal - 1) := by
  have hq_gt1 : 1 < q.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hqtop).mpr hq1
  have hqm1 : q.toReal - 1 ≠ 0 := (sub_pos.mpr hq_gt1).ne'
  have hq0 : q.toReal ≠ 0 := (zero_lt_one.trans hq_gt1).ne'
  rw [← inv_inv (pksConjExp q), inv_pksConjExp_eq hq1, ENNReal.toReal_inv]; field_simp

/-- Antitonicity of `pksConjExp` on `(1, ⊤]`: `1 < q ≤ p` implies
`pksConjExp p ≤ pksConjExp q`. -/
theorem pksConjExp_anti {q p : ℝ≥0∞} (hq1 : 1 < q) (hqp : q ≤ p) :
    pksConjExp p ≤ pksConjExp q := by
  have hp1 : 1 < p := hq1.trans_le hqp
  rw [← inv_le_inv₀ (pksConjExp_pos hq1) (pksConjExp_pos hp1),
    inv_pksConjExp_eq hq1, inv_pksConjExp_eq hp1]
  linarith [ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (zero_lt_one.trans hq1).ne')
    (ENNReal.inv_strictAnti.antitone hqp)]

/-- Strict antitonicity of `pksConjExp` on `(1, ⊤]`. -/
theorem pksConjExp_strictAntiOn : StrictAntiOn pksConjExp (Set.Ioi (1 : ℝ≥0∞)) := by
  intro q hq p hp hqp
  rw [Set.mem_Ioi] at hq hp
  rw [← inv_lt_inv₀ (pksConjExp_pos hq) (pksConjExp_pos hp),
    inv_pksConjExp_eq hq, inv_pksConjExp_eq hp]
  linarith [ENNReal.toReal_strict_mono (ENNReal.inv_ne_top.mpr (zero_lt_one.trans hq).ne')
    (ENNReal.inv_strictAnti hqp)]

/-- Any real exponent `r ≥ pksConjExp p` is realized as `pksConjExp q` for some `1 < q ≤ p`. -/
theorem exists_pksConjExp_eq_of_le {p : ℝ≥0∞} (hp1 : 1 < p) {r : ℝ}
    (hr : pksConjExp p ≤ r) :
    ∃ q : ℝ≥0∞, 1 < q ∧ q ≤ p ∧ pksConjExp q = r := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · exact ⟨p, hp1, le_rfl, rfl⟩
  · have hr_gt1 : 1 < r := (one_le_pksConjExp hp1).trans_lt hlt
    have hrm1 : 0 < r - 1 := sub_pos.mpr hr_gt1
    set qreal : ℝ := r / (r - 1)
    have hqreal_gt1 : 1 < qreal := (one_lt_div hrm1).mpr (by linarith)
    set q : ℝ≥0∞ := ENNReal.ofReal qreal
    have hq1 : 1 < q := by
      simpa [q] using
        (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hqreal_gt1)).mpr hqreal_gt1
    have hqr_eq : pksConjExp q = r := by
      rw [pksConjExp_eq_div hq1 ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (zero_lt_one.trans hqreal_gt1).le]
      dsimp only [qreal]; field_simp; ring
    refine ⟨q, hq1, ?_, hqr_eq⟩
    rcases le_or_gt p q with hpq | hqp
    · rcases eq_or_lt_of_le hpq with rfl | hpq_lt
      · exact le_rfl
      · exact absurd (pksConjExp_strictAntiOn hp1 hq1 hpq_lt) (by linarith)
    · exact hqp.le

/-- **Exponent interpolation membership:** any function in $L^1 \cap L^p$ lies in $L^q$ for
all $1 \le q \le p \le \infty$. -/
theorem memLp_of_integrable_of_memLp {α E : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} [NormedAddCommGroup E] {f : α → E} {p q : ℝ≥0∞}
    (hf_int : Integrable f μ) (hf_p : MemLp f p μ) (hq1 : 1 ≤ q) (hqp : q ≤ p) :
    MemLp f q μ :=
  (memLp_one_iff_integrable.mpr hf_int).of_le_of_le hf_p one_ne_zero hq1 hqp

/-- **Strict positivity of the $L^q$ norm:** if $0 < \int f\,d\mu$, $1 \le q \le \infty$,
and $f \in L^q(\mu)$, then $0 < \|f\|_{L^q(\mu)}$. -/
theorem eLpNorm_toReal_pos_of_integral_pos {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} {f : α → ℝ} (hf_int_pos : 0 < ∫ x, f x ∂μ) {q : ℝ≥0∞} (hq1 : 1 ≤ q)
    (hf_q : MemLp f q μ) :
    0 < (eLpNorm f q μ).toReal := by
  refine ENNReal.toReal_pos (fun h0 ↦ ?_) hf_q.eLpNorm_ne_top
  have hae : f =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff (zero_lt_one.trans_le hq1).ne').mp h0
  have hint0 : ∫ x, f x ∂μ = 0 := by rw [integral_congr_ae hae]; simp
  linarith

/-- **Strict positivity of the $L^\infty$ norm:** if $0 < \int f\,d\mu$ and
$f \in L^\infty(\mu)$, then $0 < \|f\|_{L^\infty(\mu)}$. -/
theorem eLpNormEssSup_toReal_pos_of_integral_pos {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} {f : α → ℝ} (hf_int_pos : 0 < ∫ x, f x ∂μ)
    (hf_top : MemLp f ⊤ μ) :
    0 < (eLpNormEssSup f μ).toReal := by
  rw [← eLpNorm_exponent_top hf_top.aestronglyMeasurable]
  exact eLpNorm_toReal_pos_of_integral_pos hf_int_pos le_top hf_top

/-- **Generalized Hölder / $L^1$–$L^p$ interpolation:** for $1 \le q \le p \le \infty$
and nonnegative $f \in L^1(\mu) \cap L^p(\mu)$,
$\|f\|_{L^q(\mu)} \le (\int f\,d\mu)^{1 - p'/q'} \|f\|_{L^p(\mu)}^{p'/q'}$. -/
theorem eLpNorm_le_integral_mul_eLpNorm_rpow {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} {f : α → ℝ} {p q : ℝ≥0∞} (hf_nn : 0 ≤ᵐ[μ] f) (hf_int : Integrable f μ)
    (hf_p : MemLp f p μ) (hq1 : 1 ≤ q) (hqp : q ≤ p) :
    (eLpNorm f q μ).toReal ≤
      (∫ x, f x ∂μ) ^ (1 - pksConjExp p / pksConjExp q) *
        (eLpNorm f p μ).toReal ^ (pksConjExp p / pksConjExp q) := by
  have hf1_eq : (eLpNorm f 1 μ).toReal = ∫ x, f x ∂μ := by
    rw [eLpNorm_one_eq_lintegral_eNorm hf_int.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hf_int,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact integral_congr_ae (hf_nn.mono fun x hx ↦ Real.norm_of_nonneg hx)
  rcases eq_or_lt_of_le hq1 with rfl | hq_gt1
  · rw [pksConjExp_one, div_zero, sub_zero, Real.rpow_one, Real.rpow_zero, mul_one, hf1_eq]
  · have hp_gt1 : 1 < p := hq_gt1.trans_le hqp
    set θ : ℝ := pksConjExp p / pksConjExp q
    have hθ_nonneg : 0 ≤ θ :=
      div_nonneg (pksConjExp_pos hp_gt1).le (pksConjExp_pos hq_gt1).le
    have hθ_le_one : θ ≤ 1 :=
      (div_le_one (pksConjExp_pos hq_gt1)).mpr (pksConjExp_anti hq_gt1 hqp)
    have h1mθ_nonneg : 0 ≤ 1 - θ := sub_nonneg.mpr hθ_le_one
    have hq_inv : q⁻¹ = ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * p⁻¹ := by
      have hq_inv_ne_top : q⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans hq_gt1).ne'
      have hp_inv_ne_top : p⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans hp_gt1).ne'
      have hreal : (q⁻¹).toReal = (1 - θ) + θ * (p⁻¹).toReal := by
        have hqp' : pksConjExp q ≠ 0 := (pksConjExp_pos hq_gt1).ne'
        have hpp' : pksConjExp p ≠ 0 := (pksConjExp_pos hp_gt1).ne'
        have hp_inv := inv_pksConjExp_eq hp_gt1
        have hq_inv' := inv_pksConjExp_eq hq_gt1
        rw [show (q⁻¹).toReal = 1 - (pksConjExp q)⁻¹ by linarith,
          show (p⁻¹).toReal = 1 - (pksConjExp p)⁻¹ by linarith]
        dsimp only [θ]; field_simp; ring
      have hsum_ne_top :
          ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * p⁻¹ ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp),
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp_inv_ne_top⟩
      rw [← ENNReal.ofReal_toReal hq_inv_ne_top, ← ENNReal.ofReal_toReal hsum_ne_top]
      congr 1
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp_inv_ne_top),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1mθ_nonneg,
        ENNReal.toReal_ofReal hθ_nonneg, inv_one, ENNReal.toReal_one, mul_one]
      exact hreal
    have hf1_ne_top : eLpNorm f 1 μ ≠ ⊤ := (memLp_one_iff_integrable.mpr hf_int).eLpNorm_ne_top
    have hrhs_ne_top : eLpNorm f 1 μ ^ (1 - θ) * eLpNorm f p μ ^ θ ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg h1mθ_nonneg hf1_ne_top)
        (ENNReal.rpow_ne_top_of_nonneg hθ_nonneg hf_p.eLpNorm_ne_top)
    have hreal_le := ENNReal.toReal_mono hrhs_ne_top
      (eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (f := f) (μ := μ)
        ⟨hθ_nonneg, hθ_le_one⟩ hq_inv)
    rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, hf1_eq]
      at hreal_le

end ConjAndInterpolation

/-! ### 2. Supremum Lower Bound `T^*_{c_5}` -/

section LowerBoundFive

/-- Supremum $L^q$-interpolation lower bound
$T^*_{c_5}(n_0, p) := (4\pi)^{-1} \sup_{1 < q \le p} q' (L(M) / \|n_0\|_q)^{q'}$. -/
def pksLowerBoundFive (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (p : ℝ≥0∞) : ℝ :=
  (4 * π)⁻¹ * sSup {t : ℝ | ∃ q : ℝ≥0∞, 1 < q ∧ q ≤ p ∧
    t = pksConjExp q *
      (pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) /
        (eLpNorm n₀ q volume).toReal) ^ pksConjExp q}

theorem pksLowerBoundFive_def (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (p : ℝ≥0∞) :
    pksLowerBoundFive n₀ p = (4 * π)⁻¹ * sSup {t : ℝ | ∃ q : ℝ≥0∞, 1 < q ∧ q ≤ p ∧
      t = pksConjExp q *
        (pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) /
          (eLpNorm n₀ q volume).toReal) ^ pksConjExp q} := by rfl

@[simp, grind =]
theorem pksLowerBoundFive_zero_fun (p : ℝ≥0∞) : pksLowerBoundFive 0 p = 0 := by
  rw [pksLowerBoundFive_def]
  refine mul_eq_zero_of_right _ (le_antisymm (Real.sSup_nonpos ?_) (Real.sSup_nonneg ?_))
  · rintro _ ⟨q, hq1, _, rfl⟩
    simp [Real.zero_rpow (pksConjExp_pos hq1).ne']
  · rintro _ ⟨q, hq1, _, rfl⟩
    simp [Real.zero_rpow (pksConjExp_pos hq1).ne']

/-- **Pointwise $L^q$ critical-time lower bound:** for $1 < q \le \infty$ and nonnegative
$n_0 \in L^1(\mathbb{R}^2) \cap L^q(\mathbb{R}^2)$ with $M = \int n_0 > 8\pi$,
$(4\pi)^{-1} q' (L(M) / \|n_0\|_q)^{q'} \le T^*_c(n_0)$. -/
theorem pksLowerBound_pointwise_le_pksCriticalTime {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {q : ℝ≥0∞} (hq1 : 1 < q) (hn₀_int : Integrable n₀) (hn₀_q : MemLp n₀ q volume)
    (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) :
    (4 * π)⁻¹ * (pksConjExp q *
      (pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) /
        (eLpNorm n₀ q volume).toReal) ^ pksConjExp q) ≤ pksCriticalTime n₀ := by
  set M : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x
  have hM_pos : 0 < M := by linarith [pi_pos]
  have hL_pos : 0 < pksThresholdMass M := pksThresholdMass_pos hM
  have hnorm_pos : 0 < (eLpNorm n₀ q volume).toReal :=
    eLpNorm_toReal_pos_of_integral_pos hM_pos hq1.le hn₀_q
  refine le_pksCriticalTime_of_forall fun z ↦ ?_
  set T : ℝ := pksCriticalTimeAt n₀ z
  have hT_pos : 0 < T := pksCriticalTimeAt_pos hn₀_int hn₀_nn hM z
  have hhw := pksHeatWeight_pksCriticalTimeAt hn₀_int hn₀_nn hM z
  rw [pksHeatWeight_eq_heatKernel_convolution n₀ z hT_pos] at hhw
  have h4πT_pos : 0 < 4 * π * T := by positivity
  have hpi : π ≠ 0 := pi_ne_zero
  rcases eq_or_ne q ⊤ with rfl | hqtop
  · have hconv :=
      norm_heatKernel_convolution_le_top (E := EuclideanSpace ℝ (Fin 2)) hT_pos hn₀_q z
    rw [← eLpNorm_exponent_top hn₀_q.aestronglyMeasurable] at hconv
    have hL_le : pksThresholdMass M ≤ 4 * π * T * (eLpNorm n₀ ⊤ volume).toReal := by
      have h1 : (heatKernel T ⋆ n₀) z ≤ (eLpNorm n₀ ⊤ volume).toReal :=
        (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hconv)
      calc pksThresholdMass M = 4 * π * T * (heatKernel T ⋆ n₀) z := hhw.symm
        _ ≤ 4 * π * T * (eLpNorm n₀ ⊤ volume).toReal :=
            mul_le_mul_of_nonneg_left h1 h4πT_pos.le
    rw [pksConjExp_top, one_mul, Real.rpow_one]
    calc (4 * π)⁻¹ * (pksThresholdMass M / (eLpNorm n₀ ⊤ volume).toReal)
        ≤ (4 * π)⁻¹ * (4 * π * T) :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ hnorm_pos).mpr hL_le) (by positivity)
      _ = T := by field_simp
  · set q' : ℝ := pksConjExp q
    have hq'_pos : 0 < q' := pksConjExp_pos hq1
    have hq'_ne : q' ≠ 0 := hq'_pos.ne'
    have hconj : q.HolderConjugate (ENNReal.ofReal q') := holderConjugate_ofReal_pksConjExp hq1
    have hconv := norm_heatKernel_convolution_le_sharp (E := EuclideanSpace ℝ (Fin 2))
      (q := ENNReal.ofReal q') hT_pos hq1 hqtop hn₀_q z
    have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
    rw [hdim, Nat.cast_ofNat, ENNReal.toReal_ofReal hq'_pos.le,
      show -(2 : ℝ) / (2 * q') = -(1 / q') by field_simp,
      show -(2 : ℝ) / (2 * q.toReal) = -(1 / q.toReal) by field_simp] at hconv
    have h1_sub : 1 - 1 / q.toReal = 1 / q' := by linarith [inv_add_inv_pksConjExp hq1 hqtop]
    have h4πT_mul : 4 * π * T * (4 * π * T) ^ (-(1 / q.toReal)) = (4 * π * T) ^ (1 / q') := by
      nth_rw 1 [← Real.rpow_one (4 * π * T)]
      rw [← Real.rpow_add h4πT_pos, ← h1_sub]; ring_nf
    have hL_le : pksThresholdMass M ≤
        (4 * π * T) ^ (1 / q') * q' ^ (-(1 / q')) * (eLpNorm n₀ q volume).toReal := by
      have h1 : (heatKernel T ⋆ n₀) z ≤
          q' ^ (-(1 / q')) * (4 * π * T) ^ (-(1 / q.toReal)) *
            (eLpNorm n₀ q volume).toReal :=
        (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hconv)
      calc pksThresholdMass M = 4 * π * T * (heatKernel T ⋆ n₀) z := hhw.symm
        _ ≤ 4 * π * T *
            (q' ^ (-(1 / q')) * (4 * π * T) ^ (-(1 / q.toReal)) *
              (eLpNorm n₀ q volume).toReal) :=
            mul_le_mul_of_nonneg_left h1 h4πT_pos.le
        _ = (4 * π * T) ^ (1 / q') * q' ^ (-(1 / q')) * (eLpNorm n₀ q volume).toReal := by
            rw [← h4πT_mul]; ring
    have hrpow_le := Real.rpow_le_rpow (div_nonneg hL_pos.le hnorm_pos.le)
      ((div_le_iff₀ hnorm_pos).mpr hL_le) hq'_pos.le
    rw [Real.mul_rpow (Real.rpow_nonneg h4πT_pos.le _) (Real.rpow_nonneg hq'_pos.le _),
      ← Real.rpow_mul h4πT_pos.le, ← Real.rpow_mul hq'_pos.le, one_div_mul_cancel hq'_ne,
      Real.rpow_one, neg_mul, one_div_mul_cancel hq'_ne, Real.rpow_neg_one] at hrpow_le
    calc (4 * π)⁻¹ * (q' * (pksThresholdMass M / (eLpNorm n₀ q volume).toReal) ^ q')
        ≤ (4 * π)⁻¹ * (q' * (4 * π * T * q'⁻¹)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hrpow_le hq'_pos.le) (by positivity)
      _ = T := by field_simp

private lemma mem_pksLowerBoundFive_set_le {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {p : ℝ≥0∞}
    (hn₀_int : Integrable n₀) (hn₀_p : MemLp n₀ p volume) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) :
    ∀ t ∈ {t : ℝ | ∃ q : ℝ≥0∞, 1 < q ∧ q ≤ p ∧
      t = pksConjExp q * (pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) /
        (eLpNorm n₀ q volume).toReal) ^ pksConjExp q}, t ≤ 4 * π * pksCriticalTime n₀ := by
  rintro t ⟨q, hq1, hqp, rfl⟩
  have hpt := pksLowerBound_pointwise_le_pksCriticalTime hq1 hn₀_int
    (memLp_of_integrable_of_memLp hn₀_int hn₀_p hq1.le hqp) hn₀_nn hM
  have hpi : π ≠ 0 := pi_ne_zero
  calc pksConjExp q *
        (pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) /
          (eLpNorm n₀ q volume).toReal) ^ pksConjExp q
      = 4 * π * ((4 * π)⁻¹ * (pksConjExp q *
          (pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) /
            (eLpNorm n₀ q volume).toReal) ^ pksConjExp q)) := by field_simp
    _ ≤ 4 * π * pksCriticalTime n₀ := mul_le_mul_of_nonneg_left hpt (by positivity)

/-- The supremum set defining `pksLowerBoundFive n₀ p` is bounded above whenever
$n_0 \in L^1(\mathbb{R}^2) \cap L^p(\mathbb{R}^2)$ is a.e. nonnegative and has mass $> 8\pi$. -/
theorem bddAbove_pksLowerBoundFive_set {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {p : ℝ≥0∞}
    (hn₀_int : Integrable n₀) (hn₀_p : MemLp n₀ p volume) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) :
    BddAbove {t : ℝ | ∃ q : ℝ≥0∞, 1 < q ∧ q ≤ p ∧
      t = pksConjExp q *
        (pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) /
          (eLpNorm n₀ q volume).toReal) ^ pksConjExp q} :=
  ⟨4 * π * pksCriticalTime n₀, mem_pksLowerBoundFive_set_le hn₀_int hn₀_p hn₀_nn hM⟩

/-- Any $q \in (1, p]$ contributes its term below `pksLowerBoundFive n₀ p`. -/
theorem le_pksLowerBoundFive {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {p q : ℝ≥0∞}
    (hq1 : 1 < q) (hqp : q ≤ p) (hn₀_int : Integrable n₀) (hn₀_p : MemLp n₀ p volume)
    (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) :
    (4 * π)⁻¹ * (pksConjExp q *
      (pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) /
        (eLpNorm n₀ q volume).toReal) ^ pksConjExp q) ≤ pksLowerBoundFive n₀ p := by
  rw [pksLowerBoundFive_def]
  exact mul_le_mul_of_nonneg_left
    (le_csSup (bddAbove_pksLowerBoundFive_set hn₀_int hn₀_p hn₀_nn hM) ⟨q, hq1, hqp, rfl⟩)
    (by positivity)

/-- **Supremum $L^q$-interpolation critical-time lower bound:** for $1 < p \le \infty$,
a.e. nonnegative $n_0 \in L^1(\mathbb{R}^2) \cap L^p(\mathbb{R}^2)$ with $\int n_0 > 8\pi$,
`pksLowerBoundFive n₀ p ≤ pksCriticalTime n₀`. -/
theorem pksLowerBoundFive_le_pksCriticalTime {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {p : ℝ≥0∞}
    (hp1 : 1 < p) (hn₀_int : Integrable n₀) (hn₀_p : MemLp n₀ p volume)
    (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) :
    pksLowerBoundFive n₀ p ≤ pksCriticalTime n₀ := by
  have hsup_le := csSup_le (⟨_, p, hp1, le_rfl, rfl⟩ : {t : ℝ | ∃ q : ℝ≥0∞, 1 < q ∧ q ≤ p ∧
      t = pksConjExp q * (pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) /
        (eLpNorm n₀ q volume).toReal) ^ pksConjExp q}.Nonempty)
    (mem_pksLowerBoundFive_set_le hn₀_int hn₀_p hn₀_nn hM)
  have hpi : π ≠ 0 := pi_ne_zero
  rw [pksLowerBoundFive_def]
  calc (4 * π)⁻¹ * sSup _ ≤ (4 * π)⁻¹ * (4 * π * pksCriticalTime n₀) :=
        mul_le_mul_of_nonneg_left hsup_le (by positivity)
    _ = pksCriticalTime n₀ := by field_simp

end LowerBoundFive

end Papers.arxiv_2306_07076

end
