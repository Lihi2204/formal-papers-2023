module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Pandis, "Some results of topological
   genericity", arXiv:2309.15042v2, https://arxiv.org/abs/2309.15042v2, DOI:
   https://doi.org/10.1007/s00025-024-02200-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.HarmonicConjugate

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Duren's Explicit Harmonic-Conjugate Witness in $\bigcap_{p < 1} h^p(\mathbb{D})$

This module constructs Duren's explicit power-series counterexample (cited in C. Pandis,
*Some results of topological genericity*, `main.tex`,
lines 658–663, `arXiv:2309.15042v2`) showing that for every $q > 0$ there exists a real-valued
harmonic function $u \in \bigcap_{p < 1} h^p(\mathbb{D})$ whose harmonic conjugate fails
$\widetilde{u} \in h^q(\mathbb{D})$:
$$f(z) = u(z) + i v(z) = \sum_{n=1}^{\infty} \varepsilon_n \frac{z^{2^n}}{1 - z^{2^{n+1}}},
  \qquad \varepsilon_n \in \{+1, -1\}.$$

1. **Duren series & harmonic conjugate**: `durenTerm`, `durenSeriesFun`, `durenReFun`, `durenImFun`,
   holomorphicity on `Metric.ball (0 : ℂ) 1` (`differentiableOn_durenSeriesFun`),
   `durenSeriesFun_zero`, `harmonicOnNhd_durenReFun`, and `harmonicConjugate_durenReFun_eq`.
2. **Universal $h^p$ membership (`0 < p < 1`)**: `durenReFun_satisfiesBound` and `durenHardy`,
   proved via polar identities, measure-preservation of `2 ^ n • ·`, single-term integral estimates
   for `1 / 2 < p < 1`, geometric tail summation, and Jensen monotonicity for `0 < p ≤ 1 / 2`.
3. **Explicit sign choice with $\widetilde{u} \notin \bigcup_{q > 0} h^q(\mathbb{D})$**:
   `exists_durenSignSeq`, `durenWitnessSeq`, `durenWitnessRe`, `durenWitness`,
   `durenWitnessRe_satisfiesBound`, `not_satisfiesBound_harmonicConjugate_durenWitnessRe`, and
   `not_satisfiesBound_conj_durenWitness`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2309_15042`:
- `durenTerm`, `durenTerm_def`, `durenSeriesFun`, `durenSeriesFun_def`, `durenReFun`, `durenImFun`,
  `durenSeriesFun_zero`, `differentiableOn_durenSeriesFun`, `harmonicOnNhd_durenReFun`,
  `harmonicConjugate_durenReFun_eq`
- `durenReFun_satisfiesBound`, `durenHardy`, `durenHardy_apply_of_mem`,
  `durenHardy_apply_of_notMem`, `durenHardy_apply`
- `exists_durenSignSeq`, `durenWitnessSeq`, `durenWitnessSeq_eq_one_or_neg_one`,
  `abs_durenWitnessSeq_le_one`, `durenWitnessRe`, `durenWitnessRe_def`, `durenWitness`,
  `durenWitnessRe_satisfiesBound`, `not_satisfiesBound_harmonicConjugate_durenWitnessRe`,
  `not_satisfiesBound_conj_durenWitness`

## Source correspondence

In `main.tex` (`arXiv:2309.15042v2`), lines 658–663 (proof of
Proposition 3.1, Duren's explicit counterexample): `durenTerm`, `durenSeriesFun`, `durenReFun`,
`durenReFun_satisfiesBound`, `durenHardy`, `exists_durenSignSeq`, `durenWitnessSeq`,
`durenWitnessRe`, `durenWitness`, `durenWitnessRe_satisfiesBound`,
`not_satisfiesBound_conj_durenWitness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_15042

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### Section 1: Duren Term, Series, Holomorphicity, and Harmonic Conjugate -/

section SeriesCore

/-- The $n$-th summand $z^{2^n} / (1 - z^{2^{n+1}})$ of Duren's harmonic-conjugate series. -/
noncomputable def durenTerm (n : ℕ) (z : ℂ) : ℂ := z ^ (2 ^ n) / (1 - z ^ (2 ^ (n + 1)))

/-- Definitional formula for `durenTerm`. -/
theorem durenTerm_def (n : ℕ) (z : ℂ) :
    durenTerm n z = z ^ (2 ^ n) / (1 - z ^ (2 ^ (n + 1))) := by rfl

/-- Duren's series $\sum_{n=0}^{\infty} \varepsilon_{n+1} \, z^{2^{n+1}} / (1 - z^{2^{n+2}})$. -/
noncomputable def durenSeriesFun (ε : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (ε (n + 1) : ℂ) * durenTerm (n + 1) z

/-- Definitional formula for `durenSeriesFun`. -/
theorem durenSeriesFun_def (ε : ℕ → ℝ) (z : ℂ) :
    durenSeriesFun ε z = ∑' n : ℕ, (ε (n + 1) : ℂ) * durenTerm (n + 1) z := by rfl

/-- Real part of `durenSeriesFun ε` on `Metric.ball (0 : ℂ) 1`, cut off to `0` outside. -/
noncomputable def durenReFun (ε : ℕ → ℝ) (z : ℂ) : ℝ :=
  by classical exact if z ∈ Metric.ball (0 : ℂ) 1 then (durenSeriesFun ε z).re else 0

/-- Imaginary part of `durenSeriesFun ε` on `Metric.ball (0 : ℂ) 1`, cut off to `0` outside. -/
noncomputable def durenImFun (ε : ℕ → ℝ) (z : ℂ) : ℝ :=
  by classical exact if z ∈ Metric.ball (0 : ℂ) 1 then (durenSeriesFun ε z).im else 0

@[simp] theorem durenReFun_apply_of_mem (ε : ℕ → ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    durenReFun ε z = (durenSeriesFun ε z).re := by classical simp [durenReFun, hz]

@[simp] theorem durenReFun_apply_of_notMem (ε : ℕ → ℝ) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    durenReFun ε z = 0 := by classical simp [durenReFun, hz]

@[simp] theorem durenImFun_apply_of_mem (ε : ℕ → ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    durenImFun ε z = (durenSeriesFun ε z).im := by classical simp [durenImFun, hz]

@[simp] theorem durenImFun_apply_of_notMem (ε : ℕ → ℝ) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    durenImFun ε z = 0 := by classical simp [durenImFun, hz]

/-- `durenSeriesFun ε` vanishes at the origin for every coefficient sequence `ε`. -/
@[simp] theorem durenSeriesFun_zero (ε : ℕ → ℝ) : durenSeriesFun ε 0 = 0 := by
  simp [durenSeriesFun_def, durenTerm_def]

private lemma norm_radial {r : ℝ} (hr0 : 0 ≤ r) (θ : AddCircle (1 : ℝ)) :
    ‖(r : ℂ) * PolydiscHardyCore.circleChar θ‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    PolydiscHardyCore.norm_circleChar, mul_one]

private lemma radial_mem_ball {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (θ : AddCircle (1 : ℝ)) :
    (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_radial hr.1 θ]; exact hr.2

private lemma one_sub_pow_ne_zero_of_mem_ball (k : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 - z ^ (2 ^ k) ≠ 0 := by
  refine sub_ne_zero.mpr fun h ↦ ?_
  have h1 : ‖z ^ (2 ^ k)‖ = 1 := by rw [← h, norm_one]
  rw [norm_pow] at h1
  have hlt : ‖z‖ ^ (2 ^ k) < 1 :=
    pow_lt_one₀ (_root_.norm_nonneg z) (mem_ball_zero_iff.mp hz) (pow_ne_zero k two_ne_zero)
  linarith

private lemma continuous_durenTerm_radial (n : ℕ) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Continuous fun θ : AddCircle (1 : ℝ) ↦
      durenTerm n ((r : ℂ) * PolydiscHardyCore.circleChar θ) := by
  have hbase : Continuous fun θ : AddCircle (1 : ℝ) ↦ (r : ℂ) * PolydiscHardyCore.circleChar θ :=
    (continuous_const (y := (r : ℂ))).mul PolydiscHardyCore.continuous_circleChar
  simp_rw [durenTerm_def]
  exact (hbase.pow _).div ((continuous_const (y := (1 : ℂ))).sub (hbase.pow _))
    fun θ ↦ one_sub_pow_ne_zero_of_mem_ball (n + 1) (radial_mem_ball hr θ)

private lemma norm_durenTerm_le_of_norm_le {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) {z : ℂ}
    (hz : ‖z‖ ≤ R) (n : ℕ) : ‖durenTerm (n + 1) z‖ ≤ R ^ (n + 1) / (1 - R) := by
  rw [durenTerm_def, norm_div, norm_pow]
  have hnum : ‖z‖ ^ (2 ^ (n + 1)) ≤ R ^ (n + 1) :=
    (pow_le_pow_left₀ (_root_.norm_nonneg z) hz _).trans
      (pow_le_pow_of_le_one hR0 hR1.le (Nat.lt_pow_self (a := 2) one_lt_two).le)
  have hden_pow : ‖z ^ (2 ^ (n + 2))‖ ≤ R := by
    rw [norm_pow, ← pow_one R]
    exact (pow_le_pow_left₀ (_root_.norm_nonneg z) hz _).trans
      (pow_le_pow_of_le_one hR0 hR1.le (Nat.one_le_pow _ _ two_pos))
  have hden_ge : 1 - R ≤ ‖(1 : ℂ) - z ^ (2 ^ (n + 2))‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (z ^ (2 ^ (n + 2))); rw [norm_one] at htri; linarith
  exact div_le_div₀ (by positivity) hnum (sub_pos.mpr hR1) hden_ge

private lemma norm_mul_durenTerm_le_of_norm_le {ε : ℕ → ℝ} (hε : ∀ n, |ε n| ≤ 1)
    {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) {z : ℂ} (hz : ‖z‖ ≤ R) (n : ℕ) :
    ‖(ε (n + 1) : ℂ) * durenTerm (n + 1) z‖ ≤ R ^ (n + 1) / (1 - R) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (_root_.norm_nonneg _) (hε _)).trans
    (norm_durenTerm_le_of_norm_le hR0 hR1 hz n)

private lemma summable_geom_div {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    Summable (fun n : ℕ ↦ R ^ (n + 1) / (1 - R)) := by
  simpa only [pow_succ', div_eq_mul_inv, mul_assoc] using
    ((summable_geometric_of_lt_one hR0 hR1).mul_left R).mul_right (1 - R)⁻¹

private lemma summable_durenSeriesTerm {ε : ℕ → ℝ} (hε : ∀ n, |ε n| ≤ 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable (fun n : ℕ ↦ (ε (n + 1) : ℂ) * durenTerm (n + 1) z) :=
  Summable.of_norm_bounded (summable_geom_div (_root_.norm_nonneg z) (mem_ball_zero_iff.mp hz))
    fun n ↦ norm_mul_durenTerm_le_of_norm_le hε (_root_.norm_nonneg z)
      (mem_ball_zero_iff.mp hz) le_rfl n

/-- Whenever `∀ n, |ε n| ≤ 1`, `durenSeriesFun ε` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_durenSeriesFun (ε : ℕ → ℝ) (hε : ∀ n, |ε n| ≤ 1) :
    DifferentiableOn ℂ (durenSeriesFun ε) (Metric.ball (0 : ℂ) 1) := by
  have hloc : TendstoLocallyUniformlyOn
      (fun s : Finset ℕ ↦ fun z : ℂ ↦ ∑ n ∈ s, (ε (n + 1) : ℂ) * durenTerm (n + 1) z)
      (durenSeriesFun ε) atTop (Metric.ball (0 : ℂ) 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball]
    intro K hK_sub hK_comp
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact tendstoUniformlyOn_empty
    obtain ⟨z₀, hz₀, hmax⟩ := hK_comp.exists_isMaxOn hKne continuous_norm.continuousOn
    exact (tendstoUniformlyOn_tsum (s := K)
      (f := fun n z ↦ (ε (n + 1) : ℂ) * durenTerm (n + 1) z)
      (summable_geom_div (_root_.norm_nonneg z₀) (mem_ball_zero_iff.mp (hK_sub hz₀)))
      fun n z hz ↦ norm_mul_durenTerm_le_of_norm_le hε (_root_.norm_nonneg z₀)
        (mem_ball_zero_iff.mp (hK_sub hz₀)) (hmax hz) n).congr_right
      fun z _ ↦ (durenSeriesFun_def ε z).symm
  exact hloc.differentiableOn (Eventually.of_forall fun s ↦ DifferentiableOn.fun_sum fun n _ ↦
    (differentiableOn_const _).mul ((differentiable_pow _).differentiableOn.div
      ((differentiableOn_const 1).sub (differentiable_pow _).differentiableOn)
      fun z hz ↦ one_sub_pow_ne_zero_of_mem_ball (n + 2) hz)) Metric.isOpen_ball

/-- Whenever `∀ n, |ε n| ≤ 1`, `durenReFun ε` is harmonic on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicOnNhd_durenReFun (ε : ℕ → ℝ) (hε : ∀ n, |ε n| ≤ 1) :
    InnerProductSpace.HarmonicOnNhd (durenReFun ε) (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
  have hre : InnerProductSpace.HarmonicAt (fun w ↦ (durenSeriesFun ε w).re) z :=
    ((differentiableOn_durenSeriesFun ε hε).analyticAt
      (Metric.isOpen_ball.mem_nhds hz)).harmonicAt_re
  exact (InnerProductSpace.harmonicAt_congr_nhds (Filter.eventually_of_mem
    (Metric.isOpen_ball.mem_nhds hz) fun _ hw ↦ durenReFun_apply_of_mem ε hw)).mpr hre

/-- Whenever `∀ n, |ε n| ≤ 1`, the normalized harmonic conjugate of `durenReFun ε` equals
`durenImFun ε` on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicConjugate_durenReFun_eq (ε : ℕ → ℝ) (hε : ∀ n, |ε n| ≤ 1) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, harmonicConjugate (durenReFun ε) z = durenImFun ε z := by
  intro z hz
  rw [harmonicConjugate_eq_of_eqOn (fun _ hw ↦ durenReFun_apply_of_mem ε hw) z,
    harmonicConjugate_eq_im_of_differentiableOn (differentiableOn_durenSeriesFun ε hε)
      (by simp [durenSeriesFun_zero]) z hz, durenImFun_apply_of_mem ε hz]

end SeriesCore

/-! ### Section 2: Polar Formulas, Doubling Invariance, and Single-Term $h^p$ Bounds -/

section PolarAndSingleTerm

private lemma measurePreserving_nsmul_unitCircleMeasure {m : ℕ} (hm : 0 < m) :
    MeasurePreserving (fun θ : AddCircle (1 : ℝ) ↦ m • θ)
      PolydiscHardyCore.unitCircleMeasure PolydiscHardyCore.unitCircleMeasure := by
  let hfact1 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [PolydiscHardyCore.unitCircleMeasure_def]
  refine (nsmulAddMonoidHom m : AddCircle (1 : ℝ) →+ AddCircle (1 : ℝ)).measurePreserving
    (continuous_nsmul m) (fun θ ↦ ?_) rfl
  induction θ using QuotientAddGroup.induction_on with
  | H x =>
    refine ⟨((x / (m : ℝ) : ℝ) : AddCircle (1 : ℝ)), ?_⟩
    change ((m : ℕ) • (x / (m : ℝ)) : ℝ) = (x : AddCircle (1 : ℝ))
    rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')]

private lemma integral_nsmul_unitCircleMeasure {m : ℕ} (hm : 0 < m)
    {f : AddCircle (1 : ℝ) → ℝ} (hf : Continuous f) :
    ∫ θ, f (m • θ) ∂PolydiscHardyCore.unitCircleMeasure =
      ∫ θ, f θ ∂PolydiscHardyCore.unitCircleMeasure := by
  have hmp := measurePreserving_nsmul_unitCircleMeasure hm
  have h := MeasureTheory.integral_map hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact hf.aestronglyMeasurable)
  rw [hmp.map_eq] at h; exact h.symm

private lemma circleChar_nsmul (m : ℕ) (θ : AddCircle (1 : ℝ)) :
    PolydiscHardyCore.circleChar (m • θ) = PolydiscHardyCore.circleChar θ ^ m := by
  induction θ using QuotientAddGroup.induction_on with
  | H x =>
    change PolydiscHardyCore.circleChar ((m • x : ℝ) : AddCircle (1 : ℝ)) = _
    rw [PolydiscHardyCore.circleChar_coe_real, PolydiscHardyCore.circleChar_coe_real,
      ← Complex.exp_nat_mul, nsmul_eq_mul]
    congr 1; push_cast; ring

private lemma durenTerm_radial_eq (n : ℕ) {r : ℝ} (θ : AddCircle (1 : ℝ)) :
    durenTerm n ((r : ℂ) * PolydiscHardyCore.circleChar θ) =
      ((r ^ (2 ^ n) : ℝ) : ℂ) * PolydiscHardyCore.circleChar (2 ^ n • θ) /
        (1 - ((r ^ (2 ^ n) : ℝ) : ℂ) ^ 2 * PolydiscHardyCore.circleChar (2 ^ n • θ) ^ 2) := by
  rw [durenTerm_def, show 2 ^ (n + 1) = 2 ^ n * 2 by ring,
    pow_mul ((r : ℂ) * PolydiscHardyCore.circleChar θ), mul_pow, ← Complex.ofReal_pow,
    ← circleChar_nsmul, mul_pow]

private lemma one_sub_sq_mul_sq_ne_zero {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {w : ℂ} (hw : ‖w‖ = 1) : (1 : ℂ) - (ρ : ℂ) ^ 2 * w ^ 2 ≠ 0 := by
  refine sub_ne_zero.mpr fun h ↦ ?_
  have hnorm := congrArg norm h
  simp only [norm_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0, hw, one_pow,
    mul_one] at hnorm
  nlinarith

private lemma mul_div_one_sub_sq_eq {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {w : ℂ} (hw : ‖w‖ = 1) :
    ((ρ : ℂ) * w) / (1 - (ρ : ℂ) ^ 2 * w ^ 2) =
      (((ρ * (1 - ρ ^ 2) * w.re : ℝ) : ℂ) + ((ρ * (1 + ρ ^ 2) * w.im : ℝ) : ℂ) * Complex.I) /
        (((1 - ρ ^ 2) ^ 2 + 4 * ρ ^ 2 * w.im ^ 2 : ℝ) : ℂ) := by
  have hden_pos : 0 < (1 - ρ ^ 2) ^ 2 + 4 * ρ ^ 2 * w.im ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (by nlinarith)) (by positivity)
  have hns := Complex.normSq_eq_norm_sq w
  rw [hw, one_pow, Complex.normSq_apply] at hns
  have hw2 : w.re * w.re + w.im * w.im = 1 := hns
  rw [div_eq_div_iff (one_sub_sq_mul_sq_ne_zero hρ0 hρ1 hw)
    (Complex.ofReal_ne_zero.mpr hden_pos.ne')]
  apply Complex.ext
  · simp [sq, Complex.mul_re, Complex.mul_im]
    linear_combination ρ ^ 3 * (1 - ρ ^ 2) * w.re * hw2
  · simp [sq, Complex.mul_re, Complex.mul_im]
    linear_combination ρ ^ 3 * (3 - ρ ^ 2) * w.im * hw2

private lemma re_mul_div_one_sub_sq_eq {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {w : ℂ} (hw : ‖w‖ = 1) :
    (((ρ : ℂ) * w) / (1 - (ρ : ℂ) ^ 2 * w ^ 2)).re =
      ρ * (1 - ρ ^ 2) * w.re / ((1 - ρ ^ 2) ^ 2 + 4 * ρ ^ 2 * w.im ^ 2) := by
  rw [mul_div_one_sub_sq_eq hρ0 hρ1 hw, div_eq_mul_inv, ← Complex.ofReal_inv]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, div_eq_mul_inv]

private lemma im_mul_div_one_sub_sq_eq {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {w : ℂ} (hw : ‖w‖ = 1) :
    (((ρ : ℂ) * w) / (1 - (ρ : ℂ) ^ 2 * w ^ 2)).im =
      ρ * (1 + ρ ^ 2) * w.im / ((1 - ρ ^ 2) ^ 2 + 4 * ρ ^ 2 * w.im ^ 2) := by
  rw [mul_div_one_sub_sq_eq hρ0 hρ1 hw, div_eq_mul_inv, ← Complex.ofReal_inv]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one, zero_add, div_eq_mul_inv]

private lemma continuous_re_div_rpow {p : ℝ} (hp : 0 < p) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Continuous fun θ : AddCircle (1 : ℝ) ↦
      |(((ρ : ℂ) * PolydiscHardyCore.circleChar θ) /
        (1 - (ρ : ℂ) ^ 2 * PolydiscHardyCore.circleChar θ ^ 2)).re| ^ p := by
  have hdiv := ((continuous_const (y := (ρ : ℂ))).mul PolydiscHardyCore.continuous_circleChar).div
    ((continuous_const (y := (1 : ℂ))).sub
      ((continuous_const (y := (ρ : ℂ) ^ 2)).mul (PolydiscHardyCore.continuous_circleChar.pow 2)))
    fun θ ↦ one_sub_sq_mul_sq_ne_zero hρ0 hρ1 (PolydiscHardyCore.norm_circleChar θ)
  exact ((Complex.continuous_re.comp hdiv).norm).rpow_const fun _ ↦ Or.inr hp.le

private lemma abs_re_mul_div_le_of_lt_half {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρh : ρ < 1 / 2)
    {w : ℂ} (hw : ‖w‖ = 1) :
    |(((ρ : ℂ) * w) / (1 - (ρ : ℂ) ^ 2 * w ^ 2)).re| ≤ (4 / 3 : ℝ) * ρ := by
  have h1ρ : 3 / 4 ≤ 1 - ρ ^ 2 := by nlinarith
  have h1ρ_pos : 0 < 1 - ρ ^ 2 := by linarith
  rw [re_mul_div_one_sub_sq_eq hρ0 (by linarith) hw, abs_div]
  have hden_ge : (1 - ρ ^ 2) ^ 2 ≤ |(1 - ρ ^ 2) ^ 2 + 4 * ρ ^ 2 * w.im ^ 2| := by
    rw [abs_of_nonneg (by positivity)]; linarith [show (0 : ℝ) ≤ 4 * ρ ^ 2 * w.im ^ 2 by positivity]
  have hnum : |ρ * (1 - ρ ^ 2) * w.re| ≤ ρ * (1 - ρ ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hρ0, abs_of_nonneg h1ρ_pos.le]
    exact mul_le_of_le_one_right (mul_nonneg hρ0 h1ρ_pos.le)
      ((Complex.abs_re_le_norm w).trans_eq hw)
  calc |ρ * (1 - ρ ^ 2) * w.re| / |(1 - ρ ^ 2) ^ 2 + 4 * ρ ^ 2 * w.im ^ 2|
      ≤ (ρ * (1 - ρ ^ 2)) / (1 - ρ ^ 2) ^ 2 :=
        div_le_div₀ (by positivity) hnum (sq_pos_of_pos h1ρ_pos) hden_ge
    _ = ρ / (1 - ρ ^ 2) := by rw [sq (1 - ρ ^ 2), mul_div_mul_right _ _ h1ρ_pos.ne']
    _ ≤ (4 / 3 : ℝ) * ρ := (div_le_div_of_nonneg_left hρ0 (by norm_num) h1ρ).trans_eq (by ring)

private lemma integral_re_mul_circleChar_div_le_of_lt_half {p : ℝ} (hp : 0 < p) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρh : ρ < 1 / 2) :
    ∫ θ : AddCircle (1 : ℝ),
        |(((ρ : ℂ) * PolydiscHardyCore.circleChar θ) /
          (1 - (ρ : ℂ) ^ 2 * PolydiscHardyCore.circleChar θ ^ 2)).re| ^ p
        ∂PolydiscHardyCore.unitCircleMeasure ≤ (4 / 3 : ℝ) ^ p * ρ ^ p :=
  (integral_mono ((continuous_re_div_rpow hp hρ0 (by linarith)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (integrable_const ((4 / 3 : ℝ) ^ p * ρ ^ p)) fun θ ↦ by
      rw [← Real.mul_rpow (by norm_num) hρ0]
      exact Real.rpow_le_rpow (abs_nonneg _)
        (abs_re_mul_div_le_of_lt_half hρ0 hρh (PolydiscHardyCore.norm_circleChar θ)) hp.le).trans_eq
    (by simp [MeasureTheory.probReal_univ])

private noncomputable def durenLargeTermConst (p : ℝ) : ℝ :=
  (2 / Real.pi) * (1 + (Real.pi / 2) ^ (2 * p) / (2 * p - 1))

private lemma durenLargeTermConst_nonneg {p : ℝ} (hp : 1 / 2 < p) :
    0 ≤ durenLargeTermConst p := by
  have hp2 : 0 < 2 * p - 1 := by linarith
  dsimp [durenLargeTermConst]
  positivity

private lemma intervalIntegral_sin_denom_rpow_le {p δ : ℝ} (hp : 1 / 2 < p) (hδ : 0 < δ) :
    ∫ α in (0 : ℝ)..(Real.pi / 2), (δ / (δ ^ 2 + Real.sin α ^ 2)) ^ p ≤
      (1 + (Real.pi / 2) ^ (2 * p) / (2 * p - 1)) * δ ^ (1 - p) := by
  have hp0 : 0 < p := by linarith
  have hpi2 : 0 < Real.pi / 2 := Real.pi_div_two_pos
  set m : ℝ := min δ (Real.pi / 2)
  let g : ℝ → ℝ := fun α ↦ (δ / (δ ^ 2 + Real.sin α ^ 2)) ^ p
  have hg_cont : Continuous g :=
    (continuous_const.div (continuous_const.add (Real.continuous_sin.pow 2)) fun α ↦
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (sq_nonneg (Real.sin α))).ne').rpow_const
      fun _ ↦ Or.inr hp0.le
  have h1 : ∫ α in (0 : ℝ)..m, g α ≤ δ ^ (1 - p) := by
    have hinv : δ / δ ^ 2 = δ⁻¹ := by rw [sq]; field_simp [hδ.ne']
    have hpt : ∀ α ∈ Set.Icc (0 : ℝ) m, g α ≤ δ ^ (-p) := fun α _ ↦
      (Real.rpow_le_rpow (by positivity) ((div_le_div_of_nonneg_left hδ.le (sq_pos_of_pos hδ)
        (le_add_of_nonneg_right (sq_nonneg _))).trans_eq hinv) hp0.le).trans_eq
        (by rw [Real.inv_rpow hδ.le, Real.rpow_neg hδ.le])
    have hm_le : ∫ _ in (0 : ℝ)..m, δ ^ (-p) ≤ δ * δ ^ (-p) := by
      simpa [intervalIntegral.integral_const] using
        mul_le_mul_of_nonneg_right (min_le_left δ (Real.pi / 2)) (Real.rpow_nonneg hδ.le _)
    refine (intervalIntegral.integral_mono_on (lt_min hδ hpi2).le (hg_cont.intervalIntegrable 0 m)
      intervalIntegrable_const hpt).trans (hm_le.trans_eq ?_)
    conv_lhs => lhs; rw [← Real.rpow_one δ]
    rw [← Real.rpow_add hδ, sub_eq_add_neg]
  have h2 : ∫ α in m..(Real.pi / 2), g α ≤
      ((Real.pi / 2) ^ (2 * p) / (2 * p - 1)) * δ ^ (1 - p) := by
    rcases le_or_gt (Real.pi / 2) δ with hpi_le | hδ_lt
    · dsimp [m]; rw [min_eq_right hpi_le, intervalIntegral.integral_same]
      have hp2 : 0 < 2 * p - 1 := by linarith
      positivity
    · dsimp [m]; rw [min_eq_left hδ_lt.le]
      set C : ℝ := (Real.pi / 2) ^ (2 * p) * δ ^ p
      have hpow_cont : ContinuousOn (fun α : ℝ ↦ C * α ^ (-2 * p)) (Set.Icc δ (Real.pi / 2)) :=
        continuousOn_const.mul (continuousOn_id.rpow_const fun α hα ↦
          Or.inl (hδ.trans_le hα.1).ne')
      have hpt : ∀ α ∈ Set.Icc δ (Real.pi / 2), g α ≤ C * α ^ (-2 * p) := fun α hα ↦ by
        have hα_pos : 0 < α := hδ.trans_le hα.1
        have hden_ge : (2 / Real.pi) ^ 2 * α ^ 2 ≤ δ ^ 2 + Real.sin α ^ 2 := by
          nlinarith [sq_nonneg δ, pow_le_pow_left₀ (by positivity)
            (Real.mul_le_sin hα_pos.le hα.2) 2]
        have hdiv : δ / (δ ^ 2 + Real.sin α ^ 2) ≤ (Real.pi / 2) ^ 2 * δ * α ^ (-2 : ℝ) :=
          (div_le_div_of_nonneg_left hδ.le (by positivity) hden_ge).trans_eq (by
            rw [Real.rpow_neg hα_pos.le, Real.rpow_two]; field_simp [Real.pi_ne_zero, hα_pos.ne'])
        exact (Real.rpow_le_rpow (by positivity) hdiv hp0.le).trans_eq (by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hα_pos.le _),
            Real.mul_rpow (by positivity) hδ.le, ← Real.rpow_mul hα_pos.le,
            ← Real.rpow_natCast (Real.pi / 2) 2, ← Real.rpow_mul hpi2.le, Nat.cast_ofNat])
      have hnot0 : (0 : ℝ) ∉ Set.uIcc δ (Real.pi / 2) := by
        rw [Set.uIcc_of_le hδ_lt.le]; rintro ⟨h0, _⟩; linarith
      have hp2_pos : 0 < 2 * p - 1 := by linarith
      calc ∫ α in δ..(Real.pi / 2), g α ≤ ∫ α in δ..(Real.pi / 2), C * α ^ (-2 * p) :=
            intervalIntegral.integral_mono_on hδ_lt.le (hg_cont.intervalIntegrable δ (Real.pi / 2))
              (hpow_cont.intervalIntegrable_of_Icc hδ_lt.le) hpt
        _ = C * ((δ ^ (1 - 2 * p) - (Real.pi / 2) ^ (1 - 2 * p)) / (2 * p - 1)) := by
            rw [intervalIntegral.integral_const_mul, integral_rpow (a := δ) (b := Real.pi / 2)
              (r := -2 * p) (Or.inr ⟨by linarith, hnot0⟩),
              show -2 * p + 1 = -(2 * p - 1) by ring, div_neg]; ring_nf
        _ ≤ C * (δ ^ (1 - 2 * p) / (2 * p - 1)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              (by linarith [Real.rpow_nonneg hpi2.le (1 - 2 * p)]) hp2_pos.le) (by positivity)
        _ = ((Real.pi / 2) ^ (2 * p) / (2 * p - 1)) * δ ^ (1 - p) := by
            dsimp [C]
            calc (Real.pi / 2) ^ (2 * p) * δ ^ p * (δ ^ (1 - 2 * p) / (2 * p - 1))
                = ((Real.pi / 2) ^ (2 * p) / (2 * p - 1)) * (δ ^ p * δ ^ (1 - 2 * p)) := by ring
              _ = ((Real.pi / 2) ^ (2 * p) / (2 * p - 1)) * δ ^ (1 - p) := by
                  rw [← Real.rpow_add hδ, show p + (1 - 2 * p) = 1 - p by ring]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable 0 m) (hg_cont.intervalIntegrable m (Real.pi / 2))]
  linarith [add_le_add h1 h2]

private lemma integral_re_mul_circleChar_div_le_of_half_le {p : ℝ} (hp : 1 / 2 < p)
    {ρ : ℝ} (hρh : 1 / 2 ≤ ρ) (hρ1 : ρ < 1) :
    ∫ θ : AddCircle (1 : ℝ),
        |(((ρ : ℂ) * PolydiscHardyCore.circleChar θ) /
          (1 - (ρ : ℂ) ^ 2 * PolydiscHardyCore.circleChar θ ^ 2)).re| ^ p
        ∂PolydiscHardyCore.unitCircleMeasure ≤
      durenLargeTermConst p * (1 - ρ ^ 2) ^ (1 - p) := by
  have hp0 : 0 < p := by linarith
  have hρ0 : 0 ≤ ρ := by linarith
  set δ : ℝ := 1 - ρ ^ 2
  have hδ : 0 < δ := by nlinarith
  let f : ℂ → ℝ := fun z ↦ (((ρ : ℂ) * z) / (1 - (ρ : ℂ) ^ 2 * z ^ 2)).re
  have hmean : ∫ θ : AddCircle (1 : ℝ),
        |(((ρ : ℂ) * PolydiscHardyCore.circleChar θ) /
          (1 - (ρ : ℂ) ^ 2 * PolydiscHardyCore.circleChar θ ^ 2)).re| ^ p
        ∂PolydiscHardyCore.unitCircleMeasure =
      (2 * Real.pi)⁻¹ *
        ∫ α in (-Real.pi)..Real.pi, |f (Complex.exp (Complex.I * (α : ℂ)))| ^ p := by
    simpa only [harmonicRadialMean_def, f, Complex.ofReal_one, one_mul] using
      harmonicRadialMean_eq_intervalIntegral p f 1
  let g : ℝ → ℝ := fun α ↦ (δ / (δ ^ 2 + Real.sin α ^ 2)) ^ p
  have hg_cont : Continuous g :=
    (continuous_const.div (continuous_const.add (Real.continuous_sin.pow 2)) fun α ↦
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (sq_nonneg (Real.sin α))).ne').rpow_const
      fun _ ↦ Or.inr hp0.le
  have hpt : ∀ α : ℝ, |f (Complex.exp (Complex.I * (α : ℂ)))| ^ p ≤ g α := fun α ↦ by
    set w : ℂ := Complex.exp ((α : ℂ) * Complex.I)
    have hw_eq : Complex.exp (Complex.I * (α : ℂ)) = w := by dsimp [w]; rw [mul_comm]
    dsimp [f]; rw [hw_eq, re_mul_div_one_sub_sq_eq hρ0 hρ1 (Complex.norm_exp_ofReal_mul_I α),
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, abs_div]
    have h4ρ : 1 ≤ 4 * ρ ^ 2 := by nlinarith
    have hden_ge : δ ^ 2 + Real.sin α ^ 2 ≤ |(1 - ρ ^ 2) ^ 2 + 4 * ρ ^ 2 * Real.sin α ^ 2| := by
      rw [abs_of_nonneg (by positivity)]; dsimp [δ]; nlinarith [sq_nonneg (Real.sin α)]
    have hnum_le : |ρ * (1 - ρ ^ 2) * Real.cos α| ≤ δ := by
      have h1ρ : 0 ≤ 1 - ρ ^ 2 := hδ.le
      rw [abs_mul, abs_mul, abs_of_nonneg hρ0, abs_of_nonneg h1ρ]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hρ1.le h1ρ) (Real.abs_cos_le_one α)
        (abs_nonneg _) (by linarith)).trans_eq (by dsimp [δ]; ring)
    exact Real.rpow_le_rpow (by positivity) (div_le_div₀ (by positivity) hnum_le
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (sq_nonneg _)) hden_ge) hp0.le
  have hf_cont : Continuous fun α : ℝ ↦ |f (Complex.exp (Complex.I * (α : ℂ)))| ^ p := by
    have hexp : Continuous fun α : ℝ ↦ Complex.exp (Complex.I * (α : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hdiv := ((continuous_const (y := (ρ : ℂ))).mul hexp).div
      ((continuous_const (y := (1 : ℂ))).sub
        ((continuous_const (y := (ρ : ℂ) ^ 2)).mul (hexp.pow 2))) fun α ↦
      one_sub_sq_mul_sq_ne_zero hρ0 hρ1 (by
        dsimp only; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I α)
    exact ((Complex.continuous_re.comp hdiv).norm).rpow_const fun _ ↦ Or.inr hp0.le
  have hint_symm : ∫ α in (-Real.pi)..Real.pi, g α = 4 * ∫ α in (0 : ℝ)..(Real.pi / 2), g α := by
    have hneg : ∫ α in (-Real.pi)..0, g α = ∫ α in (0 : ℝ)..Real.pi, g α := by
      have hc := intervalIntegral.integral_comp_neg g (a := 0) (b := Real.pi)
      rw [neg_zero] at hc; rw [← hc]
      exact intervalIntegral.integral_congr fun α _ ↦ by simp [g, Real.sin_neg]
    have hpi_sub : ∫ α in (Real.pi / 2)..Real.pi, g α = ∫ α in (0 : ℝ)..(Real.pi / 2), g α := by
      have hc := intervalIntegral.integral_comp_sub_left g Real.pi (a := 0) (b := Real.pi / 2)
      rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hc; rw [← hc]
      exact intervalIntegral.integral_congr fun α _ ↦ by simp [g, Real.sin_pi_sub]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (-Real.pi) 0) (hg_cont.intervalIntegrable 0 Real.pi), hneg,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 (Real.pi / 2))
        (hg_cont.intervalIntegrable (Real.pi / 2) Real.pi), hpi_sub]
    ring
  calc ∫ θ : AddCircle (1 : ℝ),
          |(((ρ : ℂ) * PolydiscHardyCore.circleChar θ) /
            (1 - (ρ : ℂ) ^ 2 * PolydiscHardyCore.circleChar θ ^ 2)).re| ^ p
          ∂PolydiscHardyCore.unitCircleMeasure
      ≤ (2 * Real.pi)⁻¹ * ∫ α in (-Real.pi)..Real.pi, g α := by
        rw [hmean]
        exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on
          (by linarith [Real.pi_pos]) (hf_cont.intervalIntegrable _ _)
          (hg_cont.intervalIntegrable _ _) fun α _ ↦ hpt α) (by positivity)
    _ = (2 / Real.pi) * ∫ α in (0 : ℝ)..(Real.pi / 2), g α := by rw [hint_symm]; ring
    _ ≤ durenLargeTermConst p * δ ^ (1 - p) := by
        dsimp [durenLargeTermConst]; rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (intervalIntegral_sin_denom_rpow_le hp hδ) (by positivity)

private lemma harmonicRadialMean_durenTerm_eq {p : ℝ} (hp : 0 < p) (n : ℕ) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    harmonicRadialMean p (fun z ↦ (durenTerm n z).re) r =
      ∫ θ : AddCircle (1 : ℝ),
        |(((r ^ (2 ^ n) : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ /
          (1 - ((r ^ (2 ^ n) : ℝ) : ℂ) ^ 2 * PolydiscHardyCore.circleChar θ ^ 2)).re| ^ p
        ∂PolydiscHardyCore.unitCircleMeasure := by
  rw [harmonicRadialMean_def]; simp_rw [durenTerm_radial_eq n]
  exact integral_nsmul_unitCircleMeasure (pow_pos two_pos n)
    (continuous_re_div_rpow hp (pow_nonneg hr.1 _)
      (pow_lt_one₀ hr.1 hr.2 (pow_ne_zero n two_ne_zero)))

end PolarAndSingleTerm

/-! ### Section 3: Universal Membership $u \in \bigcap_{p < 1} h^p(\mathbb{D})$ -/

section UniversalMembership

private lemma rpow_sum_le_sum_rpow {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction with
  | empty => simp [Real.zero_rpow hp0.ne']
  | insert a s ha ih =>
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Real.rpow_add_le_add_rpow (hf a (Finset.mem_insert_self a s))
      (Finset.sum_nonneg hfs) hp0.le hp1).trans (add_le_add le_rfl (ih hfs))

private lemma rpow_abs_tsum_le {a : ℕ → ℝ} (ha : Summable a) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hap : Summable fun n : ℕ ↦ |a n| ^ p) : |∑' n : ℕ, a n| ^ p ≤ ∑' n : ℕ, |a n| ^ p := by
  refine le_of_tendsto (ha.hasSum.tendsto_sum_nat.abs.rpow_const (Or.inr hp0.le))
    (Eventually.of_forall fun N ↦ ?_)
  calc |∑ n ∈ Finset.range N, a n| ^ p ≤ (∑ n ∈ Finset.range N, |a n|) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) hp0.le
    _ ≤ ∑ n ∈ Finset.range N, |a n| ^ p := rpow_sum_le_sum_rpow _ (fun _ _ ↦ abs_nonneg _) hp0 hp1
    _ ≤ ∑' n : ℕ, |a n| ^ p := hap.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity

private noncomputable def durenUniversalConst (p : ℝ) : ℝ :=
  durenLargeTermConst p * (1 - (2 / 3 : ℝ) ^ (1 - p))⁻¹ +
    (4 / 3 : ℝ) ^ p * (1 - (1 / 2 : ℝ) ^ p)⁻¹

private lemma harmonicRadialMean_durenReFun_le_tsum {ε : ℕ → ℝ} (hε : ∀ n, |ε n| ≤ 1)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    harmonicRadialMean p (durenReFun ε) r ≤
      ∑' n : ℕ, harmonicRadialMean p (fun z ↦ (durenTerm (n + 1) z).re) r := by
  set μ := PolydiscHardyCore.unitCircleMeasure
  let F : ℕ → AddCircle (1 : ℝ) → ℝ := fun n θ ↦
    |(durenTerm (n + 1) ((r : ℂ) * PolydiscHardyCore.circleChar θ)).re| ^ p
  set M : ℕ → ℝ := fun n ↦ (1 - r) ^ (-p) * (r ^ p) ^ (n + 1)
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have hM_sum : Summable M :=
    (((summable_geometric_of_lt_one (Real.rpow_nonneg hr.1 p)
      (Real.rpow_lt_one hr.1 hr.2 hp)).mul_left (r ^ p)).mul_left ((1 - r) ^ (-p))).congr
      fun n ↦ by dsimp [M]; rw [pow_succ', mul_left_comm]
  have hF_cont : ∀ n : ℕ, Continuous (F n) := fun n ↦
    ((Complex.continuous_re.comp (continuous_durenTerm_radial (n + 1) hr)).norm).rpow_const
      fun _ ↦ Or.inr hp.le
  have hF_le : ∀ n θ, F n θ ≤ M n := fun n θ ↦
    (Real.rpow_le_rpow (abs_nonneg _) ((Complex.abs_re_le_norm _).trans
      (norm_durenTerm_le_of_norm_le hr.1 hr.2 (norm_radial hr.1 θ).le n)) hp.le).trans_eq <| by
      dsimp [M]
      rw [div_eq_inv_mul, Real.mul_rpow (inv_nonneg.mpr h1r.le) (pow_nonneg hr.1 _),
        Real.inv_rpow h1r.le, Real.rpow_neg h1r.le, ← Real.rpow_natCast r (n + 1),
        ← Real.rpow_mul hr.1, mul_comm ((n + 1 : ℕ) : ℝ) p, Real.rpow_mul hr.1, Real.rpow_natCast]
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := fun n ↦
    (hF_cont n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF_sum_int : Summable fun n : ℕ ↦ ∫ θ, ‖F n θ‖ ∂μ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ _root_.norm_nonneg _) (fun n ↦
      (integral_congr_ae (Eventually.of_forall fun θ ↦
        Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p))).trans_le <|
        (integral_mono (hF_int n) (integrable_const _) (hF_le n)).trans_eq
          (by simp [M, MeasureTheory.probReal_univ])) hM_sum
  have hsum_cont : Continuous fun θ : AddCircle (1 : ℝ) ↦ ∑' n : ℕ, F n θ :=
    (tendstoUniformly_tsum (f := F) hM_sum fun n θ ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]; exact hF_le n θ).continuous
      (Eventually.of_forall fun s ↦ continuous_finsetSum s fun n _ ↦ hF_cont n).frequently
  have hre_cont : Continuous fun θ : AddCircle (1 : ℝ) ↦
      |durenReFun ε ((r : ℂ) * PolydiscHardyCore.circleChar θ)| ^ p :=
    (((harmonicOnNhd_durenReFun ε hε).continuousOn.comp_continuous
      ((continuous_const (y := (r : ℂ))).mul PolydiscHardyCore.continuous_circleChar)
      (radial_mem_ball hr)).norm).rpow_const fun _ ↦ Or.inr hp.le
  have hpt : ∀ θ : AddCircle (1 : ℝ),
      |durenReFun ε ((r : ℂ) * PolydiscHardyCore.circleChar θ)| ^ p ≤ ∑' n : ℕ, F n θ := fun θ ↦ by
    set z : ℂ := (r : ℂ) * PolydiscHardyCore.circleChar θ
    have hz : z ∈ Metric.ball (0 : ℂ) 1 := radial_mem_ball hr θ
    have hsum_z := summable_durenSeriesTerm hε hz
    have hre_sum : durenReFun ε z = ∑' n : ℕ, ε (n + 1) * (durenTerm (n + 1) z).re := by
      rw [durenReFun_apply_of_mem ε hz, durenSeriesFun_def, Complex.re_tsum hsum_z]
      congr 1; funext n; simp
    have hre_summable : Summable fun n : ℕ ↦ ε (n + 1) * (durenTerm (n + 1) z).re := by
      simpa using Complex.reCLM.summable hsum_z
    have hFp_sum := Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
      (fun n ↦ hF_le n θ) hM_sum
    have hterm_le : ∀ n : ℕ, |ε (n + 1) * (durenTerm (n + 1) z).re| ^ p ≤ F n θ := fun n ↦ by
      rw [abs_mul]
      exact Real.rpow_le_rpow (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_le_of_le_one_left (abs_nonneg _) (hε _)) hp.le
    have hap_sum := Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
      hterm_le hFp_sum
    rw [hre_sum]
    exact (rpow_abs_tsum_le hre_summable hp hp1.le hap_sum).trans
      (hap_sum.tsum_le_tsum hterm_le hFp_sum)
  exact (integral_mono (hre_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (hsum_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) hpt).trans_eq
    (integral_tsum_of_summable_integral_norm hF_int hF_sum_int).symm

private lemma nat_add_one_le_two_pow (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, mul_two]; omega

private lemma durenReFun_satisfiesBound_of_half_lt (ε : ℕ → ℝ) (hε : ∀ n, |ε n| ≤ 1)
    {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    HarmonicHardySpace.SatisfiesBound p (durenReFun ε) := by
  have hp0 : 0 < p := by linarith
  refine ⟨durenUniversalConst p, fun r hr ↦
    (harmonicRadialMean_durenReFun_le_tsum hε hp0 hp1 hr).trans ?_⟩
  let a : ℕ → ℝ := fun n ↦ r ^ (2 ^ (n + 1))
  let T : ℕ → ℝ := fun n ↦ harmonicRadialMean p (fun z ↦ (durenTerm (n + 1) z).re) r
  have ha_nn : ∀ n, 0 ≤ a n := fun n ↦ pow_nonneg hr.1 _
  have ha_lt1 : ∀ n, a n < 1 := fun n ↦ pow_lt_one₀ hr.1 hr.2 (pow_ne_zero _ two_ne_zero)
  have ha_step : ∀ n, a (n + 1) = (a n) ^ 2 := fun n ↦ by
    dsimp [a]; rw [pow_succ 2 (n + 1), pow_mul]
  have ha_anti : Antitone a := antitone_nat_of_succ_le fun n ↦ by
    rw [ha_step n, sq]; exact mul_le_of_le_one_right (ha_nn n) (ha_lt1 n).le
  have htail_bound : ∀ k₀ : ℕ, (∀ m : ℕ, a (m + k₀) < 1 / 2) → Summable (fun m ↦ T (m + k₀)) ∧
      ∑' m : ℕ, T (m + k₀) ≤ (4 / 3 : ℝ) ^ p * (1 - (1 / 2 : ℝ) ^ p)⁻¹ := fun k₀ hk₀ ↦ by
    have hT_le : ∀ m : ℕ, T (m + k₀) ≤ (4 / 3 : ℝ) ^ p * ((1 / 2 : ℝ) ^ p) ^ m := fun m ↦ by
      have ha_pow : a (m + k₀) = (a k₀) ^ (2 ^ m) := by
        induction m with
        | zero => simp
        | succ m ih => rw [add_right_comm, ha_step (m + k₀), ih, pow_succ 2 m, pow_mul]
      have hpow_le : a (m + k₀) ≤ (1 / 2 : ℝ) ^ (m + 1) := by
        rw [ha_pow]
        have h0 : a k₀ < 1 / 2 := by simpa only [zero_add] using hk₀ 0
        exact (pow_le_pow_left₀ (ha_nn k₀) h0.le _).trans
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (nat_add_one_le_two_pow m))
      have hT_bd : T (m + k₀) ≤ (4 / 3 : ℝ) ^ p * (a (m + k₀)) ^ p := by
        simpa only [T, a] using (harmonicRadialMean_durenTerm_eq hp0 (m + k₀ + 1) hr).le.trans
          (integral_re_mul_circleChar_div_le_of_lt_half hp0 (ha_nn (m + k₀)) (hk₀ m))
      have hap_le : (a (m + k₀)) ^ p ≤ ((1 / 2 : ℝ) ^ p) ^ m :=
        (Real.rpow_le_rpow (ha_nn _) hpow_le hp0.le).trans
          ((Real.rpow_le_rpow (by positivity)
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m)) hp0.le).trans_eq
            (by rw [← Real.rpow_natCast (1 / 2 : ℝ) m, ← Real.rpow_mul (by norm_num),
              mul_comm (m : ℝ) p, Real.rpow_mul (by norm_num), Real.rpow_natCast]))
      exact hT_bd.trans (mul_le_mul_of_nonneg_left hap_le (by positivity))
    have hq1 : (1 / 2 : ℝ) ^ p < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hp0
    have hgeom := (summable_geometric_of_lt_one (by positivity) hq1).mul_left ((4 / 3 : ℝ) ^ p)
    have hsum := Summable.of_nonneg_of_le (fun _ ↦ harmonicRadialMean_nonneg p _ r) hT_le hgeom
    exact ⟨hsum, (hsum.tsum_le_tsum hT_le hgeom).trans_eq
      (by rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hq1])⟩
  by_cases ha0 : a 0 < 1 / 2
  · have htail' : ∑' m : ℕ, T m ≤ (4 / 3 : ℝ) ^ p * (1 - (1 / 2 : ℝ) ^ p)⁻¹ := by
      simpa only [add_zero] using (htail_bound 0 fun m ↦ (ha_anti (Nat.zero_le _)).trans_lt ha0).2
    exact htail'.trans (le_add_of_nonneg_left (mul_nonneg (durenLargeTermConst_nonneg hp)
      (inv_nonneg.mpr (sub_nonneg.mpr
        (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hp1)).le))))
  · push Not at ha0
    have hex : ∃ n : ℕ, a n < 1 / 2 := ((tendsto_order.mp (squeeze_zero ha_nn
      (fun n ↦ pow_le_pow_of_le_one hr.1 hr.2.le (Nat.lt_pow_self (a := 2) one_lt_two).le)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.1 hr.2).comp
        (tendsto_add_atTop_nat 1)))).2 (1 / 2) (by norm_num)).exists
    set k₀ : ℕ := Nat.find hex
    have hk₀_lt : a k₀ < 1 / 2 := Nat.find_spec hex
    have hk₀_pos : 0 < k₀ := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [show k₀ = 0 from h0] at hk₀_lt; linarith
    set K : ℕ := k₀ - 1
    have hk₀_eq : k₀ = K + 1 := (Nat.sub_add_cancel hk₀_pos).symm
    have hK_ge : ∀ k : ℕ, k ≤ K → 1 / 2 ≤ a k := fun k hk ↦
      not_lt.mp (Nat.find_min hex (lt_of_lt_of_eq (Nat.lt_succ_of_le hk) hk₀_eq.symm))
    obtain ⟨htail_sum, htail_le⟩ :=
      htail_bound k₀ fun m ↦ (ha_anti (Nat.le_add_left k₀ m)).trans_lt hk₀_lt
    have hsplit := (Summable.sum_add_tsum_nat_add k₀ ((summable_nat_add_iff k₀).mp htail_sum)).symm
    have hdecay : ∀ j : ℕ, j ≤ K → 1 - (a (K - j)) ^ 2 ≤ (2 / 3 : ℝ) ^ j := fun j hj ↦ by
      induction j with
      | zero => simp; linarith [sq_nonneg (a K)]
      | succ j ih =>
        have hjm : K - (j + 1) < K := Nat.sub_lt (by omega) (Nat.succ_pos j)
        have hge : 1 / 2 ≤ (a (K - (j + 1))) ^ 2 := by rw [← ha_step]; exact hK_ge _ (by omega)
        have hprod : 1 - (a (K - j)) ^ 2 =
            (1 - (a (K - (j + 1))) ^ 2) * (1 + (a (K - (j + 1))) ^ 2) := by
          rw [show K - j = K - (j + 1) + 1 by omega, ha_step]; ring
        have h2 : 0 ≤ 1 - (a (K - (j + 1))) ^ 2 := by
          nlinarith [ha_nn (K - (j + 1)), ha_lt1 (K - (j + 1))]
        rw [pow_succ' (2 / 3 : ℝ) j]
        exact (by nlinarith : 1 - (a (K - (j + 1))) ^ 2 ≤ (2 / 3 : ℝ) * (1 - (a (K - j)) ^ 2)).trans
          (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hj)) (by norm_num))
    have hq1 : (2 / 3 : ℝ) ^ (1 - p) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hp1)
    have hterm_le : ∀ k ∈ Finset.range k₀,
        T k ≤ durenLargeTermConst p * ((2 / 3 : ℝ) ^ (1 - p)) ^ (K - k) := fun k hk ↦ by
      have hk_le : k ≤ K := Nat.lt_succ_iff.mp (lt_of_lt_of_eq (Finset.mem_range.mp hk) hk₀_eq)
      have hT_bd : T k ≤ durenLargeTermConst p * (1 - (a k) ^ 2) ^ (1 - p) := by
        simpa only [T, a] using (harmonicRadialMean_durenTerm_eq hp0 (k + 1) hr).le.trans
          (integral_re_mul_circleChar_div_le_of_half_le hp (hK_ge k hk_le) (ha_lt1 k))
      have hdec : 1 - (a k) ^ 2 ≤ (2 / 3 : ℝ) ^ (K - k) := by
        simpa only [Nat.sub_sub_self hk_le] using hdecay (K - k) (Nat.sub_le K k)
      have hrpow : (1 - (a k) ^ 2) ^ (1 - p) ≤ ((2 / 3 : ℝ) ^ (1 - p)) ^ (K - k) :=
        (Real.rpow_le_rpow (by nlinarith [ha_nn k, ha_lt1 k]) hdec (sub_pos.mpr hp1).le).trans_eq
          (by rw [← Real.rpow_natCast (2 / 3 : ℝ) (K - k), ← Real.rpow_mul (by norm_num),
            mul_comm ((K - k : ℕ) : ℝ) (1 - p), Real.rpow_mul (by norm_num), Real.rpow_natCast])
      exact hT_bd.trans (mul_le_mul_of_nonneg_left hrpow (durenLargeTermConst_nonneg hp))
    have hreflect : ∑ k ∈ Finset.range (K + 1), ((2 / 3 : ℝ) ^ (1 - p)) ^ (K - k) =
        ∑ j ∈ Finset.range (K + 1), ((2 / 3 : ℝ) ^ (1 - p)) ^ j := by
      simpa only [Nat.add_sub_cancel] using
        Finset.sum_range_reflect (fun j ↦ ((2 / 3 : ℝ) ^ (1 - p)) ^ j) (K + 1)
    have hgeom_le : ∑ j ∈ Finset.range (K + 1), ((2 / 3 : ℝ) ^ (1 - p)) ^ j ≤
        (1 - (2 / 3 : ℝ) ^ (1 - p))⁻¹ := by
      have hs := (summable_geometric_of_lt_one (by positivity) hq1).sum_le_tsum
        (Finset.range (K + 1)) (fun _ _ ↦ by positivity)
      rwa [tsum_geometric_of_lt_one (by positivity) hq1] at hs
    have hhead_le : ∑ k ∈ Finset.range k₀, T k ≤
        durenLargeTermConst p * (1 - (2 / 3 : ℝ) ^ (1 - p))⁻¹ :=
      ((Finset.sum_le_sum hterm_le).trans_eq (by rw [hk₀_eq, ← Finset.mul_sum, hreflect])).trans
        (mul_le_mul_of_nonneg_left hgeom_le (durenLargeTermConst_nonneg hp))
    change ∑' n : ℕ, T n ≤ _
    rw [hsplit]; exact add_le_add hhead_le htail_le

/-- **Universal $h^p$ membership of Duren's series**: for every coefficient sequence `ε` with
`∀ n, |ε n| ≤ 1` and every `0 < p < 1`, `durenReFun ε` satisfies
`HarmonicHardySpace.SatisfiesBound p`. -/
theorem durenReFun_satisfiesBound (ε : ℕ → ℝ) (hε : ∀ n, |ε n| ≤ 1) {p : ℝ} (hp : 0 < p)
    (hp1 : p < 1) : HarmonicHardySpace.SatisfiesBound p (durenReFun ε) := by
  rcases lt_or_ge (1 / 2 : ℝ) p with hp_half | hp_half
  · exact durenReFun_satisfiesBound_of_half_lt ε hε hp_half hp1
  · obtain ⟨M, hM⟩ :=
      durenReFun_satisfiesBound_of_half_lt ε hε (p := 3 / 4) (by norm_num) (by norm_num)
    refine ⟨(M ^ (4 / 3 : ℝ)) ^ p, fun r hr ↦ ?_⟩
    have hj := HarmonicHardySpace.harmonicRadialMean_rpow_le_of_le hp (by linarith : p ≤ 3 / 4)
      (harmonicOnNhd_durenReFun ε hε).continuousOn hr
    have hrhs :
        (harmonicRadialMean (3 / 4) (durenReFun ε) r) ^ (1 / (3 / 4 : ℝ)) ≤ M ^ (4 / 3 : ℝ) := by
      rw [show (1 / (3 / 4 : ℝ)) = (4 / 3 : ℝ) by norm_num] at hj ⊢
      exact Real.rpow_le_rpow (harmonicRadialMean_nonneg _ _ _) (hM r hr) (by norm_num)
    exact (by rw [← Real.rpow_mul (harmonicRadialMean_nonneg p _ r), one_div_mul_cancel hp.ne',
        Real.rpow_one] : harmonicRadialMean p (durenReFun ε) r =
        ((harmonicRadialMean p (durenReFun ε) r) ^ (1 / p)) ^ p) ▸
      Real.rpow_le_rpow (Real.rpow_nonneg (harmonicRadialMean_nonneg p _ r) _)
        (hj.trans hrhs) hp.le

/-- Duren's harmonic function `durenReFun ε` bundled as an element of `HarmonicHardySpace p`
for any bounded sequence `∀ n, |ε n| ≤ 1` and any `0 < p < 1`. -/
noncomputable def durenHardy (ε : ℕ → ℝ) (hε : ∀ n, |ε n| ≤ 1) (p : ℝ) [Fact (0 < p)]
    (hp1 : p < 1) : HarmonicHardySpace p :=
  HarmonicHardySpace.mkOfHarmonicOnNhd (durenReFun ε) (harmonicOnNhd_durenReFun ε hε)
    (durenReFun_satisfiesBound ε hε Fact.out hp1)

@[simp] theorem durenHardy_apply_of_mem (ε : ℕ → ℝ) (hε : ∀ n, |ε n| ≤ 1) (p : ℝ) [Fact (0 < p)]
    (hp1 : p < 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    durenHardy ε hε p hp1 z = (durenSeriesFun ε z).re := by
  dsimp only [durenHardy]
  rw [HarmonicHardySpace.mkOfHarmonicOnNhd_apply_of_mem _ _ hz, durenReFun_apply_of_mem ε hz]

@[simp] theorem durenHardy_apply_of_notMem (ε : ℕ → ℝ) (hε : ∀ n, |ε n| ≤ 1) (p : ℝ)
    [Fact (0 < p)] (hp1 : p < 1) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    durenHardy ε hε p hp1 z = 0 := (durenHardy ε hε p hp1).eq_zero_of_notMem hz

/-- Pointwise evaluation of `durenHardy ε hε p hp1` coincides with `durenReFun ε` everywhere. -/
theorem durenHardy_apply (ε : ℕ → ℝ) (hε : ∀ n, |ε n| ≤ 1) (p : ℝ) [Fact (0 < p)]
    (hp1 : p < 1) (z : ℂ) : durenHardy ε hε p hp1 z = durenReFun ε z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · rw [durenHardy_apply_of_mem ε hε p hp1 hz, durenReFun_apply_of_mem ε hz]
  · rw [durenHardy_apply_of_notMem ε hε p hp1 hz, durenReFun_apply_of_notMem ε hz]

end UniversalMembership

/-! ### Section 4: Block Sign Selection and Unbounded Harmonic Conjugate -/

section SignChoiceAndCounterexample

private lemma unitCircleMeasure_eq_volume_Ioc_preimage {s : Set (AddCircle (1 : ℝ))}
    (hs : MeasurableSet s) :
    PolydiscHardyCore.unitCircleMeasure s =
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' s) := by
  let hfact1 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hvol : (volume : Measure (AddCircle (1 : ℝ))) = PolydiscHardyCore.unitCircleMeasure := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul,
      ← PolydiscHardyCore.unitCircleMeasure_def]
  have hmp := AddCircle.measurePreserving_mk (1 : ℝ) 0
  rw [zero_add] at hmp; rw [← hvol, ← hmp.measure_preimage hs.nullMeasurableSet]

private lemma im_circleChar_coe_real (t : ℝ) :
    (PolydiscHardyCore.circleChar (t : AddCircle (1 : ℝ))).im = Real.sin (2 * Real.pi * t) := by
  rw [PolydiscHardyCore.circleChar_coe_real,
    show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
      by push_cast; ring, Complex.exp_ofReal_mul_I_im]

private lemma four_mul_le_sin_two_pi {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    4 * u ≤ Real.sin (2 * Real.pi * u) := by
  have hm := Real.mul_le_sin (mul_nonneg Real.two_pi_pos.le hu0) (by nlinarith [Real.pi_pos])
  have h4 : 2 / Real.pi * (2 * Real.pi * u) = 4 * u := by field_simp [Real.pi_ne_zero]; ring
  rwa [h4] at hm

private lemma unitCircleMeasure_abs_im_circleChar_lt_le {δ : ℝ} (hδ : 0 < δ) :
    PolydiscHardyCore.unitCircleMeasure
        {θ : AddCircle (1 : ℝ) | |(PolydiscHardyCore.circleChar θ).im| < δ} ≤ ENNReal.ofReal δ := by
  set S : Set (AddCircle (1 : ℝ)) :=
    {θ : AddCircle (1 : ℝ) | |(PolydiscHardyCore.circleChar θ).im| < δ}
  have hS_meas : MeasurableSet S := measurableSet_lt
    ((Complex.continuous_im.comp PolydiscHardyCore.continuous_circleChar).abs.measurable)
    measurable_const
  rw [unitCircleMeasure_eq_volume_Ioc_preimage hS_meas, Measure.restrict_apply' measurableSet_Ioc,
    Set.inter_comm]
  let B : Set ℝ :=
    Set.Ioc 0 (δ / 4) ∪ Set.Ioo (1 / 2 - δ / 4) (1 / 2 + δ / 4) ∪ Set.Ioc (1 - δ / 4) 1
  have hcover : Set.Ioc (0 : ℝ) 1 ∩ (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' S) ⊆ B := by
    rintro t ⟨ht, hSt⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, im_circleChar_coe_real, S] at hSt
    rcases le_or_gt t (1 / 4 : ℝ) with ht1 | ht1
    · have := (four_mul_le_sin_two_pi ht.1.le ht1).trans (le_abs_self _)
      exact Or.inl (Or.inl ⟨ht.1, by linarith⟩)
    · rcases le_or_gt t (1 / 2 : ℝ) with ht2 | ht2
      · have hs := four_mul_le_sin_two_pi (by linarith : 0 ≤ 1 / 2 - t) (by linarith)
        rw [show 2 * Real.pi * (1 / 2 - t) = Real.pi - 2 * Real.pi * t by ring,
          Real.sin_pi_sub] at hs
        have := hs.trans (le_abs_self _); exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
      · rcases le_or_gt t (3 / 4 : ℝ) with ht3 | ht3
        · have hs := four_mul_le_sin_two_pi (by linarith : 0 ≤ t - 1 / 2) (by linarith)
          rw [show 2 * Real.pi * (t - 1 / 2) = 2 * Real.pi * t - Real.pi by ring,
            Real.sin_sub_pi] at hs
          have := hs.trans (neg_le_abs _); exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
        · have hs := four_mul_le_sin_two_pi (by linarith [ht.2] : 0 ≤ 1 - t) (by linarith)
          rw [show 2 * Real.pi * (1 - t) = 2 * Real.pi - 2 * Real.pi * t by ring,
            Real.sin_two_pi_sub] at hs
          have := hs.trans (neg_le_abs _); exact Or.inr ⟨by linarith, ht.2⟩
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans
    ((add_le_add (measure_union_le _ _) le_rfl).trans_eq ?_))
  rw [Real.volume_Ioc, Real.volume_Ioo, Real.volume_Ioc, show δ / 4 - 0 = δ / 4 by ring,
    show (1 / 2 + δ / 4) - (1 / 2 - δ / 4) = δ / 2 by ring, show 1 - (1 - δ / 4) = δ / 4 by ring,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  ring_nf

private lemma two_thirds_le_unitCircleMeasure_half_le_abs_im_circleChar :
    (2 / 3 : ℝ) ≤ PolydiscHardyCore.unitCircleMeasure.real
        {θ : AddCircle (1 : ℝ) | 1 / 2 ≤ |(PolydiscHardyCore.circleChar θ).im|} := by
  let T : Set (AddCircle (1 : ℝ)) :=
    {θ : AddCircle (1 : ℝ) | 1 / 2 ≤ |(PolydiscHardyCore.circleChar θ).im|}
  have hT_meas : MeasurableSet T := measurableSet_le measurable_const
    ((Complex.continuous_im.comp PolydiscHardyCore.continuous_circleChar).abs.measurable)
  have hsin_first : ∀ t ∈ Set.Icc (1 / 12 : ℝ) (5 / 12),
      (1 / 2 : ℝ) ≤ |Real.sin (2 * Real.pi * t)| := fun t ht ↦ by
    have h12 : (1 / 2 : ℝ) = Real.sin (Real.pi / 6) := Real.sin_pi_div_six.symm
    rcases le_or_gt t (1 / 4 : ℝ) with hle | hgt
    · have hmono := Real.strictMonoOn_sin.monotoneOn
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        ⟨by nlinarith [Real.pi_pos, ht.1], by nlinarith [Real.pi_pos]⟩
        (by nlinarith [Real.pi_pos, ht.1] : Real.pi / 6 ≤ 2 * Real.pi * t)
      rw [← h12] at hmono; exact hmono.trans (le_abs_self _)
    · have hmono := Real.strictMonoOn_sin.monotoneOn
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        ⟨by nlinarith [Real.pi_pos, ht.2], by nlinarith [Real.pi_pos]⟩
        (by nlinarith [Real.pi_pos, ht.2] : Real.pi / 6 ≤ Real.pi - 2 * Real.pi * t)
      rw [← h12, Real.sin_pi_sub] at hmono; exact hmono.trans (le_abs_self _)
  let J₁ : Set ℝ := Set.Icc (1 / 12 : ℝ) (5 / 12)
  let J₂ : Set ℝ := Set.Icc (7 / 12 : ℝ) (11 / 12)
  have hJ_sub : J₁ ∪ J₂ ⊆ Set.Ioc (0 : ℝ) 1 ∩ (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' T) := by
    rintro t (ht | ht)
    · exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by
        change 1 / 2 ≤ |(PolydiscHardyCore.circleChar (t : AddCircle (1 : ℝ))).im|
        rw [im_circleChar_coe_real]; exact hsin_first t ht⟩
    · exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by
        change 1 / 2 ≤ |(PolydiscHardyCore.circleChar (t : AddCircle (1 : ℝ))).im|
        rw [im_circleChar_coe_real,
          show 2 * Real.pi * t = 2 * Real.pi * (t - 1 / 2) + Real.pi by ring,
          Real.sin_add_pi, abs_neg]
        exact hsin_first (t - 1 / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  have hmeas_ge : ENNReal.ofReal (2 / 3 : ℝ) ≤ PolydiscHardyCore.unitCircleMeasure T := by
    rw [unitCircleMeasure_eq_volume_Ioc_preimage hT_meas, Measure.restrict_apply' measurableSet_Ioc,
      Set.inter_comm]
    calc ENNReal.ofReal (2 / 3 : ℝ) = volume J₁ + volume J₂ := by
          rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
      _ = volume (J₁ ∪ J₂) :=
          (measure_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1])
            measurableSet_Icc).symm
      _ ≤ volume (Set.Ioc (0 : ℝ) 1 ∩ (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' T)) :=
          measure_mono hJ_sub
  rw [measureReal_def]
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hmeas_ge

private lemma abs_im_mul_div_le_inv_delta {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hδ : 0 < δ) {w : ℂ} (hw : ‖w‖ = 1) (hs : δ ≤ |w.im|) :
    |(((ρ : ℂ) * w) / (1 - (ρ : ℂ) ^ 2 * w ^ 2)).im| ≤ 1 / δ := by
  rw [im_mul_div_one_sub_sq_eq hρ0 hρ1 hw, abs_div]
  have hw_im2 : w.im ^ 2 ≤ 1 := by nlinarith [(Complex.abs_im_le_norm w).trans_eq hw, sq_abs w.im]
  have hden_pos : 0 < (1 - ρ ^ 2) ^ 2 + 4 * ρ ^ 2 * w.im ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (by nlinarith)) (by positivity)
  have hkey : ρ * (1 + ρ ^ 2) * w.im ^ 2 ≤ (1 - ρ ^ 2) ^ 2 + 4 * ρ ^ 2 * w.im ^ 2 := by
    rcases le_or_gt (ρ * (1 + ρ ^ 2)) (4 * ρ ^ 2) with hle | hgt
    · nlinarith [sq_nonneg (1 - ρ ^ 2), sq_nonneg w.im]
    · have : 0 ≤ 1 - ρ := by linarith
      have hquad : 0 ≤ (1 - ρ) + ρ ^ 2 * ((1 - ρ) + 1 + ρ ^ 2) := by positivity
      have heq : (1 - ρ ^ 2) ^ 2 + 4 * ρ ^ 2 - ρ * (1 + ρ ^ 2) =
          (1 - ρ) + ρ ^ 2 * ((1 - ρ) + 1 + ρ ^ 2) := by ring
      have hstep : (4 * ρ ^ 2 - ρ * (1 + ρ ^ 2)) * 1 ≤
          (4 * ρ ^ 2 - ρ * (1 + ρ ^ 2)) * w.im ^ 2 := by nlinarith [hw_im2]
      linarith
  have h1 : |w.im| * δ ≤ w.im ^ 2 := by
    rw [← sq_abs w.im, sq]; exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
  have hmul : ρ * (1 + ρ ^ 2) * |w.im| * δ ≤ (1 - ρ ^ 2) ^ 2 + 4 * ρ ^ 2 * w.im ^ 2 :=
    (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans hkey)
  rw [abs_mul, abs_mul, abs_of_nonneg hρ0, abs_of_nonneg (by positivity),
    abs_of_nonneg hden_pos.le, div_le_div_iff₀ hden_pos hδ, one_mul]
  exact hmul

private lemma eighth_le_abs_im_mul_div {ρ : ℝ} (hρ : 3 / 4 ≤ ρ) (hρ1 : ρ < 1)
    {w : ℂ} (hw : ‖w‖ = 1) (hs : 1 / 2 ≤ |w.im|) :
    (1 / 8 : ℝ) ≤ |(((ρ : ℂ) * w) / (1 - (ρ : ℂ) ^ 2 * w ^ 2)).im| := by
  have hρ0 : 0 ≤ ρ := by linarith
  rw [im_mul_div_one_sub_sq_eq hρ0 hρ1 hw, abs_div]
  have hw_im2 : w.im ^ 2 ≤ 1 := by nlinarith [(Complex.abs_im_le_norm w).trans_eq hw, sq_abs w.im]
  have hden_pos : 0 < (1 - ρ ^ 2) ^ 2 + 4 * ρ ^ 2 * w.im ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (by nlinarith)) (by positivity)
  have hden_le : (1 - ρ ^ 2) ^ 2 + 4 * ρ ^ 2 * w.im ^ 2 ≤ 4 := by
    calc (1 - ρ ^ 2) ^ 2 + 4 * ρ ^ 2 * w.im ^ 2 ≤ (1 - ρ ^ 2) ^ 2 + 4 * ρ ^ 2 * 1 := by gcongr
      _ = (1 + ρ ^ 2) ^ 2 := by ring
      _ ≤ (1 + 1 ^ 2) ^ 2 := by gcongr
      _ = 4 := by norm_num
  have hnum_ge : (75 / 128 : ℝ) ≤ |ρ * (1 + ρ ^ 2) * w.im| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hρ0, abs_of_nonneg (by positivity)]
    have h1 : (25 / 16 : ℝ) ≤ 1 + ρ ^ 2 := by nlinarith
    have h2 : (75 / 64 : ℝ) ≤ ρ * (1 + ρ ^ 2) := by nlinarith
    nlinarith
  rw [abs_of_nonneg hden_pos.le]
  exact le_trans (by norm_num) (div_le_div₀ (abs_nonneg _) hnum_ge hden_pos hden_le)

private noncomputable def durenTestRadius (M : ℕ) : ℝ :=
  (3 / 4 : ℝ) ^ ((2 : ℝ) ^ (-(M : ℤ)))

private lemma durenTestRadius_mem_Ioo (M : ℕ) : durenTestRadius M ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.rpow_pos_of_pos (by norm_num) _,
    Real.rpow_lt_one (by norm_num) (by norm_num) (zpow_pos two_pos _)⟩

private lemma durenTestRadius_pow_two_pow (M : ℕ) : durenTestRadius M ^ (2 ^ M) = 3 / 4 := by
  dsimp [durenTestRadius]
  rw [← Real.rpow_natCast ((3 / 4 : ℝ) ^ ((2 : ℝ) ^ (-(M : ℤ)))) (2 ^ M),
    ← Real.rpow_mul (by norm_num)]
  have hexp : (2 : ℝ) ^ (-(M : ℤ)) * ((2 ^ M : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_intCast (2 : ℝ) (-(M : ℤ)),
      ← Real.rpow_natCast (2 : ℝ) M, ← Real.rpow_add two_pos]; simp
  rw [hexp, Real.rpow_one]

private lemma three_fourths_le_durenTestRadius_pow {n M : ℕ} (hn : n ≤ M) :
    3 / 4 ≤ durenTestRadius M ^ (2 ^ n) ∧ durenTestRadius M ^ (2 ^ n) < 1 := by
  have hr := durenTestRadius_mem_Ioo M
  refine ⟨?_, pow_lt_one₀ hr.1.le hr.2 (pow_ne_zero n two_ne_zero)⟩
  rw [← durenTestRadius_pow_two_pow M]
  exact pow_le_pow_of_le_one hr.1.le hr.2.le (Nat.pow_le_pow_right two_pos hn)

private lemma durenTestRadius_tail_bound (M j : ℕ) (θ : AddCircle (1 : ℝ)) :
    ‖durenTerm (M + j + 1) ((durenTestRadius M : ℂ) * PolydiscHardyCore.circleChar θ)‖ ≤
      2 * (9 / 16 : ℝ) ^ (j + 1) := by
  have hr := durenTestRadius_mem_Ioo M
  set r : ℝ := durenTestRadius M
  set z : ℂ := (r : ℂ) * PolydiscHardyCore.circleChar θ
  have hz_norm : ‖z‖ = r := norm_radial hr.1.le θ
  have h2m : 2 * (j + 1) ≤ 2 ^ (j + 1) := by
    induction j with
    | zero => norm_num
    | succ j ih => rw [pow_succ 2 (j + 1), mul_two]; omega
  have hr_le : r ^ (2 ^ (M + j + 1)) ≤ (9 / 16 : ℝ) ^ (j + 1) := by
    rw [show M + j + 1 = M + (j + 1) by omega, pow_add, pow_mul, durenTestRadius_pow_two_pow]
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) h2m).trans_eq
      (by rw [pow_mul]; norm_num)
  have hden_pow : ‖z ^ (2 ^ (M + j + 2))‖ ≤ 81 / 256 := by
    rw [norm_pow, hz_norm, show M + j + 2 = (M + j + 1) + 1 by omega, pow_succ, pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg hr.1.le _) hr_le 2).trans <|
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (by omega : 1 ≤ j + 1)) 2).trans_eq (by norm_num)
  have hden_ge : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - z ^ (2 ^ (M + j + 2))‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (z ^ (2 ^ (M + j + 2))); rw [norm_one] at htri; linarith
  rw [durenTerm_def, norm_div, norm_pow, hz_norm]
  exact (div_le_div₀ (by positivity) hr_le (by norm_num) hden_ge).trans_eq (by ring)

private def piFinSuccBoolEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) where
  toFun σ := (σ 0, fun i ↦ σ i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv σ := Fin.cons_self_tail σ
  right_inv | (_, _) => by simp

private def rademacherSign (b : Bool) : ℝ := if b then 1 else -1

private lemma rademacherSign_eq_one_or_neg_one (b : Bool) :
    rademacherSign b = 1 ∨ rademacherSign b = -1 := by
  cases b <;> simp [rademacherSign]

private lemma sum_piFin_succ_bool {L : ℕ} (f : (Fin (L + 1) → Bool) → ℝ) :
    ∑ σ : Fin (L + 1) → Bool, f σ =
      ∑ τ : Fin L → Bool, (f (Fin.cons true τ) + f (Fin.cons false τ)) := by
  rw [← Equiv.sum_comp (piFinSuccBoolEquiv L).symm, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun τ _ ↦ by rw [Fintype.sum_bool]; rfl

private lemma sum_rademacher_sq {L : ℕ} (x : Fin L → ℝ) :
    ∑ σ : Fin L → Bool, (∑ i : Fin L, rademacherSign (σ i) * x i) ^ 2 =
      (2 : ℝ) ^ L * ∑ i : Fin L, x i ^ 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_piFin_succ_bool]
    have hsplit : ∀ τ : Fin L → Bool,
        (∑ i : Fin (L + 1), rademacherSign (Fin.cons (α := fun _ ↦ Bool) true τ i) * x i) ^ 2 +
          (∑ i : Fin (L + 1), rademacherSign (Fin.cons (α := fun _ ↦ Bool) false τ i) * x i) ^ 2 =
        2 * x 0 ^ 2 + 2 * (∑ i : Fin L, rademacherSign (τ i) * x i.succ) ^ 2 := fun τ ↦ by
      simp [Fin.sum_univ_succ, rademacherSign]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, ih (fun i ↦ x i.succ)]
    push_cast; rw [Fin.sum_univ_succ, pow_succ']; ring

private lemma sum_rademacher_pow_four {L : ℕ} (x : Fin L → ℝ) :
    ∑ σ : Fin L → Bool, (∑ i : Fin L, rademacherSign (σ i) * x i) ^ 4 =
      (2 : ℝ) ^ L * (3 * (∑ i : Fin L, x i ^ 2) ^ 2 - 2 * ∑ i : Fin L, x i ^ 4) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_piFin_succ_bool]
    have hsplit : ∀ τ : Fin L → Bool,
        (∑ i : Fin (L + 1), rademacherSign (Fin.cons (α := fun _ ↦ Bool) true τ i) * x i) ^ 4 +
          (∑ i : Fin (L + 1), rademacherSign (Fin.cons (α := fun _ ↦ Bool) false τ i) * x i) ^ 4 =
        2 * x 0 ^ 4 + 12 * x 0 ^ 2 * (∑ i : Fin L, rademacherSign (τ i) * x i.succ) ^ 2 +
          2 * (∑ i : Fin L, rademacherSign (τ i) * x i.succ) ^ 4 := fun τ ↦ by
      simp [Fin.sum_univ_succ, rademacherSign]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, sum_rademacher_sq (fun i ↦ x i.succ), ih (fun i ↦ x i.succ)]
    push_cast; rw [Fin.sum_univ_succ, Fin.sum_univ_succ, pow_succ']; ring

private lemma card_rademacher_paley_zygmund {L : ℕ} {x : Fin L → ℝ}
    (hE : 0 < ∑ i : Fin L, x i ^ 2) :
    (2 : ℝ) ^ L / 12 ≤ (((Finset.univ : Finset (Fin L → Bool)).filter fun σ ↦
        (∑ i : Fin L, x i ^ 2) / 2 ≤ (∑ i : Fin L, rademacherSign (σ i) * x i) ^ 2).card : ℝ) := by
  set E₂ : ℝ := ∑ i : Fin L, x i ^ 2
  let Z : (Fin L → Bool) → ℝ := fun σ ↦ (∑ i : Fin L, rademacherSign (σ i) * x i) ^ 2
  let T : Finset (Fin L → Bool) := Finset.univ.filter fun σ ↦ E₂ / 2 ≤ Z σ
  have hsum2 : ∑ σ : Fin L → Bool, Z σ = (2 : ℝ) ^ L * E₂ := sum_rademacher_sq x
  have hsum4 : ∑ σ : Fin L → Bool, (Z σ) ^ 2 ≤ 3 * (2 : ℝ) ^ L * E₂ ^ 2 := by
    have hrew : (fun σ : Fin L → Bool ↦ (Z σ) ^ 2) =
        fun σ ↦ (∑ i : Fin L, rademacherSign (σ i) * x i) ^ 4 := funext fun σ ↦ by dsimp [Z]; ring
    rw [hrew, sum_rademacher_pow_four]
    have hx4 : 0 ≤ ∑ i : Fin L, x i ^ 4 := Finset.sum_nonneg fun i _ ↦ by positivity
    nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) L]
  have hnotT_le : ∑ σ ∈ Finset.univ \ T, Z σ ≤ (2 : ℝ) ^ L * (E₂ / 2) := by
    have hcard_le : ((Finset.univ \ T).card : ℝ) ≤ (2 : ℝ) ^ L :=
      (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans_eq (by
        simp [Finset.card_univ, Fintype.card_pi, Fintype.card_bool])
    exact (Finset.sum_le_sum fun σ hσ ↦ (not_le.mp fun hmem ↦ (Finset.mem_sdiff.mp hσ).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)).le).trans <| by
      rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
  have hT_ge : (2 : ℝ) ^ L * (E₂ / 2) ≤ ∑ σ ∈ T, Z σ := by
    linarith [Finset.sum_sdiff (s₁ := T) (s₂ := Finset.univ) (Finset.filter_subset _ _) (f := Z)]
  have hCS : (∑ σ ∈ T, Z σ) ^ 2 ≤ (T.card : ℝ) * ∑ σ ∈ T, (Z σ) ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq T (fun _ ↦ (1 : ℝ)) Z
  have hT_sq : ((2 : ℝ) ^ L * (E₂ / 2)) ^ 2 ≤ (T.card : ℝ) * (3 * (2 : ℝ) ^ L * E₂ ^ 2) :=
    (pow_le_pow_left₀ (by positivity) hT_ge 2).trans <| hCS.trans <| mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ sq_nonneg _).trans hsum4) (Nat.cast_nonneg _)
  exact (show (2 : ℝ) ^ L / 12 = ((2 : ℝ) ^ L * (E₂ / 2)) ^ 2 / (3 * (2 : ℝ) ^ L * E₂ ^ 2) by
    field_simp [hE.ne']; ring).trans_le ((div_le_iff₀ (by positivity)).mpr hT_sq)

private lemma measurable_finset_sum_real {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp [measurable_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private noncomputable def durenBlockLen (k M_prev : ℕ) : ℕ :=
  Nat.ceil (256 * ((M_prev : ℝ) * (100 * max 1 (M_prev : ℝ)) + 3 + (k + 1 : ℝ)) ^ 2) + 1

private lemma exists_durenBlockSign (k M_prev : ℕ) :
    ∃ (σ : Fin (durenBlockLen k M_prev) → Bool) (E : Set (AddCircle (1 : ℝ))),
      MeasurableSet E ∧ (1 / 48 : ℝ) ≤ PolydiscHardyCore.unitCircleMeasure.real E ∧
      ∀ θ ∈ E,
        (∀ n < M_prev, (1 : ℝ) / (100 * max 1 (M_prev : ℝ)) ≤
          |(PolydiscHardyCore.circleChar (2 ^ (n + 1) • θ)).im|) ∧
        ((M_prev : ℝ) * (100 * max 1 (M_prev : ℝ)) + 3 + (k + 1 : ℝ)) ≤
          |∑ i : Fin (durenBlockLen k M_prev), rademacherSign (σ i) *
            (durenTerm (M_prev + i.1 + 1)
              ((durenTestRadius (M_prev + durenBlockLen k M_prev) : ℂ) *
                PolydiscHardyCore.circleChar θ)).im| := by
  classical
  set L : ℕ := durenBlockLen k M_prev
  have hL_pos : 0 < L := Nat.succ_pos _
  set M_next : ℕ := M_prev + L
  set r : ℝ := durenTestRadius M_next
  set μ := PolydiscHardyCore.unitCircleMeasure
  set δ : ℝ := (1 : ℝ) / (100 * max 1 (M_prev : ℝ))
  have hδ_pos : 0 < δ := by positivity
  let S_lt : Set (AddCircle (1 : ℝ)) :=
    {φ : AddCircle (1 : ℝ) | |(PolydiscHardyCore.circleChar φ).im| < δ}
  have hS_lt_meas : MeasurableSet S_lt := measurableSet_lt
    ((Complex.continuous_im.comp PolydiscHardyCore.continuous_circleChar).abs.measurable)
    measurable_const
  let E_head : ℕ → Set (AddCircle (1 : ℝ)) := fun n ↦
    (fun θ : AddCircle (1 : ℝ) ↦ 2 ^ (n + 1) • θ) ⁻¹' S_lt
  let B : Set (AddCircle (1 : ℝ)) := ⋃ n ∈ Finset.range M_prev, E_head n
  have hB_meas : MeasurableSet B := Finset.measurableSet_biUnion (Finset.range M_prev) fun n _ ↦
    hS_lt_meas.preimage (continuous_nsmul (2 ^ (n + 1))).measurable
  have hB_le : μ.real B ≤ 1 / 100 := by
    have hE_mu : ∀ n, μ (E_head n) ≤ ENNReal.ofReal δ := fun n ↦ by
      rw [show E_head n = (fun θ : AddCircle (1 : ℝ) ↦ 2 ^ (n + 1) • θ) ⁻¹' S_lt from rfl,
        (measurePreserving_nsmul_unitCircleMeasure (pow_pos two_pos (n + 1))).measure_preimage
          hS_lt_meas.nullMeasurableSet]
      exact unitCircleMeasure_abs_im_circleChar_lt_le hδ_pos
    have hμB : μ B ≤ ENNReal.ofReal (1 / 100 : ℝ) :=
      (measure_biUnion_finset_le _ _).trans <| (Finset.sum_le_sum fun n _ ↦ hE_mu n).trans <| by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        have hmax_pos : (0 : ℝ) < max 1 (M_prev : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        calc (M_prev : ℝ) * δ ≤ max 1 (M_prev : ℝ) * (1 / (100 * max 1 (M_prev : ℝ))) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hδ_pos.le
          _ = 1 / 100 := by field_simp [hmax_pos.ne']
    rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hμB
  let S_ge : Set (AddCircle (1 : ℝ)) :=
    {φ : AddCircle (1 : ℝ) | 1 / 2 ≤ |(PolydiscHardyCore.circleChar φ).im|}
  have hS_ge_meas : MeasurableSet S_ge := measurableSet_le measurable_const
    ((Complex.continuous_im.comp PolydiscHardyCore.continuous_circleChar).abs.measurable)
  let T_blk : Fin L → Set (AddCircle (1 : ℝ)) := fun i ↦
    (fun θ : AddCircle (1 : ℝ) ↦ 2 ^ (M_prev + i.1 + 1) • θ) ⁻¹' S_ge
  have hT_blk_meas : ∀ i, MeasurableSet (T_blk i) := fun i ↦
    hS_ge_meas.preimage (continuous_nsmul (2 ^ (M_prev + i.1 + 1))).measurable
  let Nhits : AddCircle (1 : ℝ) → ℝ :=
    fun θ ↦ ∑ i : Fin L, (T_blk i).indicator (fun _ ↦ (1 : ℝ)) θ
  have hNhits_int : ∀ i : Fin L, Integrable ((T_blk i).indicator (fun _ ↦ (1 : ℝ))) μ :=
    fun i ↦ (integrable_const (1 : ℝ)).indicator (hT_blk_meas i)
  have hNhits_mean : (L : ℝ) * (2 / 3 : ℝ) ≤ ∫ θ, Nhits θ ∂μ := by
    rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hNhits_int i]
    calc (L : ℝ) * (2 / 3 : ℝ) = ∑ _ : Fin L, (2 / 3 : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : Fin L, μ.real (T_blk i) := Finset.sum_le_sum fun i _ ↦ by
          have hμeq : μ (T_blk i) = μ S_ge := (measurePreserving_nsmul_unitCircleMeasure
            (pow_pos two_pos (M_prev + i.1 + 1))).measure_preimage hS_ge_meas.nullMeasurableSet
          rw [measureReal_def, hμeq, ← measureReal_def]
          exact two_thirds_le_unitCircleMeasure_half_le_abs_im_circleChar
      _ = ∑ i : Fin L, ∫ θ, (T_blk i).indicator (fun _ ↦ (1 : ℝ)) θ ∂μ :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [MeasureTheory.integral_indicator (hT_blk_meas i), setIntegral_const, smul_eq_mul,
              mul_one]
  let A : Set (AddCircle (1 : ℝ)) := {θ : AddCircle (1 : ℝ) | (L : ℝ) / 2 ≤ Nhits θ}
  have hA_meas : MeasurableSet A := measurableSet_le measurable_const <|
    measurable_finset_sum_real Finset.univ (fun i θ ↦ (T_blk i).indicator (fun _ ↦ (1 : ℝ)) θ)
      fun i _ ↦ measurable_const.indicator (hT_blk_meas i)
  have hA_ge : (1 / 3 : ℝ) ≤ μ.real A := by
    have hsum_int : Integrable Nhits μ := integrable_finsetSum Finset.univ fun i _ ↦ hNhits_int i
    have hNhits_ub : ∀ θ, Nhits θ ≤ (L : ℝ) := fun θ ↦
      (Finset.sum_le_sum fun i _ ↦ by by_cases h : θ ∈ T_blk i <;> simp [h] :
        Nhits θ ≤ ∑ _ : Fin L, (1 : ℝ)).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
    have h1 := (setIntegral_mono_on hsum_int.integrableOn (integrable_const (L : ℝ)).integrableOn
      hA_meas fun θ _ ↦ hNhits_ub θ).trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_comm])
    have h2 := (setIntegral_mono_on hsum_int.integrableOn
      (integrable_const ((L : ℝ) / 2)).integrableOn hA_meas.compl fun θ hθ ↦
        (not_le.mp hθ).le).trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_comm])
    have hsplit : ∫ θ, Nhits θ ∂μ ≤ (L : ℝ) * μ.real A + ((L : ℝ) / 2) * (1 - μ.real A) := by
      rw [← MeasureTheory.integral_add_compl hA_meas hsum_int,
        ← show μ.real Aᶜ = 1 - μ.real A by
          rw [measureReal_compl (μ := μ) hA_meas, MeasureTheory.probReal_univ]]
      exact add_le_add h1 h2
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    nlinarith
  let G : Set (AddCircle (1 : ℝ)) := A \ B
  have hG_meas : MeasurableSet G := hA_meas.diff hB_meas
  have hG_ge : (1 / 4 : ℝ) ≤ μ.real G := by
    have hsub : A ⊆ G ∪ B := fun θ hθ ↦ by
      by_cases hB : θ ∈ B <;> [exact Or.inr hB; exact Or.inl ⟨hθ, hB⟩]
    linarith [(measureReal_mono (μ := μ) hsub (measure_ne_top μ _)).trans
      (measureReal_union_le G B)]
  let a : AddCircle (1 : ℝ) → Fin L → ℝ := fun θ i ↦
    (durenTerm (M_prev + i.1 + 1) ((r : ℂ) * PolydiscHardyCore.circleChar θ)).im
  let S : (Fin L → Bool) → AddCircle (1 : ℝ) → ℝ := fun σ θ ↦
    ∑ i : Fin L, rademacherSign (σ i) * a θ i
  let E_σ : (Fin L → Bool) → Set (AddCircle (1 : ℝ)) := fun σ ↦
    {θ ∈ G | (L : ℝ) / 256 ≤ (S σ θ) ^ 2}
  have hr_ico : r ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨(durenTestRadius_mem_Ioo M_next).1.le, (durenTestRadius_mem_Ioo M_next).2⟩
  have hEσ_meas : ∀ σ : Fin L → Bool, MeasurableSet (E_σ σ) := fun σ ↦
    hG_meas.inter (measurableSet_le measurable_const
      (((continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (Complex.continuous_im.comp
        (continuous_durenTerm_radial (M_prev + i.1 + 1) hr_ico))).pow 2).measurable))
  have hE₂_ge : ∀ θ ∈ G, (L : ℝ) / 128 ≤ ∑ i : Fin L, a θ i ^ 2 := fun θ hθ ↦ by
    have hterm_sq : ∀ i : Fin L,
        (1 / 64 : ℝ) * (T_blk i).indicator (fun _ ↦ (1 : ℝ)) θ ≤ a θ i ^ 2 := fun i ↦ by
      by_cases hi : θ ∈ T_blk i
      · rw [Set.indicator_of_mem hi, mul_one]
        have hr_pow := three_fourths_le_durenTestRadius_pow (by omega : M_prev + i.1 + 1 ≤ M_next)
        have ha_ge : (1 / 8 : ℝ) ≤ |a θ i| := by
          dsimp [a]; rw [durenTerm_radial_eq (M_prev + i.1 + 1) θ]
          exact eighth_le_abs_im_mul_div hr_pow.1 hr_pow.2 (PolydiscHardyCore.norm_circleChar _) hi
        exact (by norm_num : (1 / 64 : ℝ) = (1 / 8 : ℝ) ^ 2).trans_le
          ((pow_le_pow_left₀ (by norm_num) ha_ge 2).trans_eq (sq_abs _))
      · rw [Set.indicator_of_notMem hi, mul_zero]; exact sq_nonneg _
    exact (by ring : (L : ℝ) / 128 = (1 / 64 : ℝ) * ((L : ℝ) / 2)).trans_le <|
      (mul_le_mul_of_nonneg_left hθ.1 (by norm_num)).trans <|
        (Finset.mul_sum Finset.univ _ _).trans_le (Finset.sum_le_sum fun i _ ↦ hterm_sq i)
  have hcount_pz : ∀ θ ∈ G, (2 : ℝ) ^ L / 12 ≤
      ∑ σ : Fin L → Bool, (E_σ σ).indicator (fun _ ↦ (1 : ℝ)) θ := fun θ hθ ↦ by
    have hL_pos_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    have hpz := card_rademacher_paley_zygmund
      (by linarith [hE₂_ge θ hθ] : 0 < ∑ i : Fin L, a θ i ^ 2)
    have hfilt : (Finset.univ.filter fun σ : Fin L → Bool ↦
          (∑ i : Fin L, a θ i ^ 2) / 2 ≤ (S σ θ) ^ 2) ⊆
        (Finset.univ.filter fun σ : Fin L → Bool ↦ θ ∈ E_σ σ) := fun σ hσ ↦ by
      rw [Finset.mem_filter] at hσ ⊢; exact ⟨Finset.mem_univ _, hθ, by linarith [hE₂_ge θ hθ, hσ.2]⟩
    refine (hpz.trans (Nat.cast_le.mpr (Finset.card_le_card hfilt))).trans_eq ?_
    rw [← Finset.sum_boole]
    exact Finset.sum_congr rfl fun σ _ ↦ by by_cases hm : θ ∈ E_σ σ <;> simp [hm]
  have hsum_meas : (2 : ℝ) ^ L / 48 ≤ ∑ σ : Fin L → Bool, μ.real (E_σ σ) := by
    have hint_σ : ∀ σ : Fin L → Bool, Integrable ((E_σ σ).indicator (fun _ ↦ (1 : ℝ))) μ :=
      fun σ ↦ (integrable_const (1 : ℝ)).indicator (hEσ_meas σ)
    have hstep1 : (2 : ℝ) ^ L / 48 ≤ ∫ θ in G, (∑ σ : Fin L → Bool,
        (E_σ σ).indicator (fun _ ↦ (1 : ℝ)) θ) ∂μ :=
      (((show (2 : ℝ) ^ L / 48 = ((2 : ℝ) ^ L / 12) * (1 / 4 : ℝ) by ring).trans_le
        (mul_le_mul_of_nonneg_left hG_ge (by positivity))).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, mul_comm])).trans
        (setIntegral_mono_on (integrable_const ((2 : ℝ) ^ L / 12)).integrableOn
          (integrable_finsetSum Finset.univ fun σ _ ↦ hint_σ σ).integrableOn hG_meas hcount_pz)
    refine hstep1.trans <| (setIntegral_le_integral
      (integrable_finsetSum Finset.univ fun σ _ ↦ hint_σ σ) (Eventually.of_forall fun _ ↦
        Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)).trans_eq ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun σ _ ↦ hint_σ σ]
    exact Finset.sum_congr rfl fun σ _ ↦ by
      rw [MeasureTheory.integral_indicator (hEσ_meas σ), setIntegral_const, smul_eq_mul, mul_one]
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin L → Bool, (1 / 48 : ℝ) ≤ μ.real (E_σ σ) := by
    by_contra! hlt
    have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun σ _ ↦ hlt σ
    have hrhs : ∑ _ : Fin L → Bool, (1 / 48 : ℝ) = (2 : ℝ) ^ L / 48 := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
        nsmul_eq_mul, div_eq_mul_inv]
    linarith
  refine ⟨σ, E_σ σ, hEσ_meas σ, hσ, fun θ hθ ↦ ⟨fun n hn ↦
    not_lt.mp fun hmem ↦ hθ.1.2 (Set.mem_biUnion (Finset.mem_range.mpr hn) hmem), ?_⟩⟩
  set T_bd : ℝ := (M_prev : ℝ) * (100 * max 1 (M_prev : ℝ)) + 3 + (k + 1 : ℝ)
  have hL_ge : 256 * T_bd ^ 2 ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hsq_ge : T_bd ^ 2 ≤ |S σ θ| ^ 2 := by
    rw [sq_abs]; exact (by linarith : T_bd ^ 2 ≤ (L : ℝ) / 256).trans hθ.2
  have hsqrt := Real.sqrt_le_sqrt hsq_ge
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (abs_nonneg _)] at hsqrt

private noncomputable def durenBlockEnd : ℕ → ℕ
  | 0 => 0
  | k + 1 => durenBlockEnd k + durenBlockLen k (durenBlockEnd k)

private lemma durenBlockEnd_strictMono : StrictMono durenBlockEnd :=
  strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_add_of_pos_right (Nat.succ_pos _)

private lemma exists_durenBlockEnd_gt (n : ℕ) : ∃ k : ℕ, n < durenBlockEnd (k + 1) :=
  ⟨n, (Nat.lt_succ_self n).trans_le (durenBlockEnd_strictMono.id_le (n + 1))⟩

private noncomputable def durenBlockIndex (n : ℕ) : ℕ := by
  classical exact Nat.find (exists_durenBlockEnd_gt n)

private lemma durenBlockIndex_spec {k n : ℕ} (hk1 : durenBlockEnd k ≤ n)
    (hk2 : n < durenBlockEnd (k + 1)) : durenBlockIndex n = k := by
  classical
  have hlt : n < durenBlockEnd (durenBlockIndex n + 1) := by
    simpa only [durenBlockIndex] using Nat.find_spec (exists_durenBlockEnd_gt n)
  have hle : durenBlockIndex n ≤ k := by
    change Nat.find _ ≤ k; exact Nat.find_le (p := fun j ↦ n < durenBlockEnd (j + 1)) hk2
  by_contra hne
  have hmon : durenBlockEnd (durenBlockIndex n + 1) ≤ durenBlockEnd k :=
    durenBlockEnd_strictMono.monotone (Nat.lt_of_le_of_ne hle hne)
  omega

private noncomputable def durenWitnessStep (k n : ℕ) : ℝ :=
  if h : n - durenBlockEnd k < durenBlockLen k (durenBlockEnd k) then
    rademacherSign ((exists_durenBlockSign k (durenBlockEnd k)).choose ⟨n - durenBlockEnd k, h⟩)
  else 1

private noncomputable def durenWitnessSeqAux : ℕ → ℝ
  | 0 => 1
  | n + 1 => durenWitnessStep (durenBlockIndex n) n

private lemma durenWitnessSeqAux_sign (n : ℕ) :
    durenWitnessSeqAux n = 1 ∨ durenWitnessSeqAux n = -1 := by
  cases n with
  | zero => left; rfl
  | succ n =>
    dsimp only [durenWitnessSeqAux, durenWitnessStep]
    split_ifs <;> [exact rademacherSign_eq_one_or_neg_one _; exact Or.inl rfl]

private lemma abs_durenWitnessSeqAux_le_one (n : ℕ) : |durenWitnessSeqAux n| ≤ 1 := by
  rcases durenWitnessSeqAux_sign n with h | h <;> rw [h] <;> norm_num

private lemma durenWitnessSeqAux_block_eq (k : ℕ)
    (i : Fin (durenBlockLen k (durenBlockEnd k))) :
    durenWitnessSeqAux (durenBlockEnd k + i.1 + 1) =
      rademacherSign ((exists_durenBlockSign k (durenBlockEnd k)).choose i) := by
  rcases i with ⟨val, isLt⟩
  have hk2 : durenBlockEnd k + val < durenBlockEnd (k + 1) := by
    rw [durenBlockEnd]; exact Nat.add_lt_add_left isLt _
  dsimp only [durenWitnessSeqAux]; rw [durenBlockIndex_spec (Nat.le_add_right _ _) hk2]
  simp only [durenWitnessStep, Nat.add_sub_cancel_left, isLt, ↓reduceDIte]

/-- Existence of a genuine $\pm 1$ sign sequence `ε` whose Duren harmonic function belongs to
$\bigcap_{p < 1} h^p(\mathbb{D})$ while its harmonic conjugate fails `SatisfiesBound q` for every
`q > 0`. -/
theorem exists_durenSignSeq :
    ∃ ε : ℕ → ℝ, (∀ n, ε n = 1 ∨ ε n = -1) ∧ ∀ {q : ℝ}, 0 < q →
      ¬ HarmonicHardySpace.SatisfiesBound q (harmonicConjugate (durenReFun ε)) := by
  refine ⟨durenWitnessSeqAux, durenWitnessSeqAux_sign, fun {q} hq ⟨M, hM⟩ ↦ ?_⟩
  obtain ⟨k, hk⟩ := (tendsto_atTop_atTop.mp (Tendsto.const_mul_atTop
    (by norm_num : (0 : ℝ) < 1 / 48) ((tendsto_rpow_atTop hq).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))))) (M + 1)
  have hk_self : M + 1 ≤ (1 / 48 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ q := hk k le_rfl
  set M_prev : ℕ := durenBlockEnd k; set L : ℕ := durenBlockLen k M_prev
  set M_next : ℕ := durenBlockEnd (k + 1); set r : ℝ := durenTestRadius M_next
  have hr_mem : r ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨(durenTestRadius_mem_Ioo M_next).1.le, (durenTestRadius_mem_Ioo M_next).2⟩
  obtain ⟨E, hE_meas, hE_size, hE_prop⟩ := (exists_durenBlockSign k M_prev).choose_spec
  set σ := (exists_durenBlockSign k M_prev).choose
  have him_ge : ∀ θ ∈ E, (k + 1 : ℝ) ≤ |harmonicConjugate (durenReFun durenWitnessSeqAux)
      ((r : ℂ) * PolydiscHardyCore.circleChar θ)| := fun θ hθ ↦ by
    set z : ℂ := (r : ℂ) * PolydiscHardyCore.circleChar θ
    have hz : z ∈ Metric.ball (0 : ℂ) 1 := radial_mem_ball hr_mem θ
    rw [harmonicConjugate_durenReFun_eq durenWitnessSeqAux abs_durenWitnessSeqAux_le_one z hz,
      durenImFun_apply_of_mem durenWitnessSeqAux hz]
    have hsum_z := summable_durenSeriesTerm abs_durenWitnessSeqAux_le_one hz
    have him_sum : (durenSeriesFun durenWitnessSeqAux z).im =
        ∑' n : ℕ, durenWitnessSeqAux (n + 1) * (durenTerm (n + 1) z).im := by
      rw [durenSeriesFun_def, Complex.im_tsum hsum_z]; congr 1; funext n; simp
    have him_summable : Summable fun n : ℕ ↦
        durenWitnessSeqAux (n + 1) * (durenTerm (n + 1) z).im := by
      simpa using Complex.imCLM.summable hsum_z
    rw [him_sum, ← him_summable.sum_add_tsum_nat_add M_next, show M_next = M_prev + L from rfl,
      ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right M_prev L),
      ← show M_next = M_prev + L from rfl]
    set head := ∑ n ∈ Finset.range M_prev, durenWitnessSeqAux (n + 1) * (durenTerm (n + 1) z).im
    set blk := ∑ n ∈ Finset.Ico M_prev M_next,
      durenWitnessSeqAux (n + 1) * (durenTerm (n + 1) z).im
    set tail := ∑' j : ℕ, durenWitnessSeqAux (j + M_next + 1) * (durenTerm (j + M_next + 1) z).im
    have hhead_le : |head| ≤ (M_prev : ℝ) * (100 * max 1 (M_prev : ℝ)) := by
      set δ : ℝ := (1 : ℝ) / (100 * max 1 (M_prev : ℝ))
      have hterm_le : ∀ n ∈ Finset.range M_prev,
          |durenWitnessSeqAux (n + 1) * (durenTerm (n + 1) z).im| ≤ 1 / δ := fun n hn ↦ by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (abs_durenWitnessSeqAux_le_one _)).trans <| by
          dsimp [z]; rw [durenTerm_radial_eq (n + 1) θ]
          exact abs_im_mul_div_le_inv_delta (pow_nonneg hr_mem.1 _)
            (pow_lt_one₀ hr_mem.1 hr_mem.2 (pow_ne_zero _ two_ne_zero)) (by positivity)
            (PolydiscHardyCore.norm_circleChar _) ((hE_prop θ hθ).1 n (Finset.mem_range.mp hn))
      exact (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum hterm_le).trans_eq <| by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, δ, one_div_one_div]
    have hblk_eq : blk = ∑ i : Fin L, rademacherSign (σ i) *
        (durenTerm (M_prev + i.1 + 1) z).im := by
      dsimp [blk]
      rw [show M_next = M_prev + L from rfl, Finset.sum_Ico_eq_sum_range, add_comm M_prev L,
        Nat.add_sub_cancel, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [durenWitnessSeqAux_block_eq k i]
    have hblk_ge : (M_prev : ℝ) * (100 * max 1 (M_prev : ℝ)) + 3 + (k + 1 : ℝ) ≤ |blk| :=
      hblk_eq ▸ (hE_prop θ hθ).2
    have htail_le : |tail| ≤ 3 := by
      have hgeom : Summable fun j : ℕ ↦ 2 * (9 / 16 : ℝ) ^ (j + 1) :=
        ((summable_geometric_of_lt_one (r := (9 / 16 : ℝ)) (by norm_num) (by norm_num)).mul_left
          (2 * (9 / 16 : ℝ))).congr fun j ↦ by rw [pow_succ']; ring
      have hterm_bd : ∀ j : ℕ,
          ‖durenWitnessSeqAux (j + M_next + 1) * (durenTerm (j + M_next + 1) z).im‖ ≤
            2 * (9 / 16 : ℝ) ^ (j + 1) := fun j ↦ by
        rw [Real.norm_eq_abs, abs_mul, add_comm j M_next]
        exact (mul_le_of_le_one_left (abs_nonneg _) (abs_durenWitnessSeqAux_le_one _)).trans
          ((Complex.abs_im_le_norm _).trans (durenTestRadius_tail_bound M_next j θ))
      have hnorm_sum := ((summable_nat_add_iff M_next).mpr him_summable).norm
      have hgeom_sum : ∑' j : ℕ, 2 * (9 / 16 : ℝ) ^ (j + 1) = 18 / 7 := by
        have hrew : (fun j : ℕ ↦ 2 * (9 / 16 : ℝ) ^ (j + 1)) =
            fun j ↦ (2 * (9 / 16 : ℝ)) * (9 / 16 : ℝ) ^ j := funext fun j ↦ by rw [pow_succ']; ring
        rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      have hbd1 := (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hterm_bd hgeom)
      rw [Real.norm_eq_abs] at hbd1; change |tail| ≤ _ at hbd1; linarith
    have h1 := abs_sub_abs_le_abs_sub blk (-(head + tail))
    rw [show blk - (-(head + tail)) = head + blk + tail by ring] at h1
    linarith [show |-(head + tail)| ≤ |head| + |tail| by rw [abs_neg]; exact abs_add_le head tail]
  have hmean_ge : (1 / 48 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ q ≤
      harmonicRadialMean q (harmonicConjugate (durenReFun durenWitnessSeqAux)) r := by
    rw [harmonicRadialMean_def]
    have hharm := harmonicOnNhd_harmonicConjugate
      (harmonicOnNhd_durenReFun durenWitnessSeqAux abs_durenWitnessSeqAux_le_one)
    have hint : Integrable (fun θ : AddCircle (1 : ℝ) ↦
        |harmonicConjugate (durenReFun durenWitnessSeqAux)
          ((r : ℂ) * PolydiscHardyCore.circleChar θ)| ^ q) PolydiscHardyCore.unitCircleMeasure :=
      (((hharm.continuousOn.comp_continuous ((continuous_const (y := (r : ℂ))).mul
        PolydiscHardyCore.continuous_circleChar) (radial_mem_ball hr_mem)).norm).rpow_const
        fun _ ↦ Or.inr hq.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact ((mul_le_mul_of_nonneg_right hE_size (by positivity)).trans_eq
      (by rw [setIntegral_const, smul_eq_mul])).trans <|
      (setIntegral_mono_on (integrable_const (((k + 1 : ℕ) : ℝ) ^ q)).integrableOn
        hint.integrableOn hE_meas fun θ hθ ↦
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast him_ge θ hθ) hq.le).trans
        (setIntegral_le_integral hint
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q))
  linarith [hM r hr_mem]

/-- Canonical $\pm 1$ sign sequence for Duren's harmonic-conjugate counterexample. -/
noncomputable def durenWitnessSeq : ℕ → ℝ := exists_durenSignSeq.choose

/-- Every entry of `durenWitnessSeq` is `1` or `-1`. -/
theorem durenWitnessSeq_eq_one_or_neg_one (n : ℕ) :
    durenWitnessSeq n = 1 ∨ durenWitnessSeq n = -1 := exists_durenSignSeq.choose_spec.1 n

/-- Every entry of `durenWitnessSeq` satisfies `|durenWitnessSeq n| ≤ 1`. -/
theorem abs_durenWitnessSeq_le_one (n : ℕ) : |durenWitnessSeq n| ≤ 1 := by
  rcases durenWitnessSeq_eq_one_or_neg_one n with h | h <;> rw [h] <;> norm_num

/-- Real part `durenReFun durenWitnessSeq` of Duren's explicit counterexample. -/
noncomputable def durenWitnessRe : ℂ → ℝ := durenReFun durenWitnessSeq

/-- Definitional expansion of `durenWitnessRe`. -/
theorem durenWitnessRe_def : durenWitnessRe = durenReFun durenWitnessSeq := by rfl

/-- `durenWitnessRe` satisfies `HarmonicHardySpace.SatisfiesBound p` for every `0 < p < 1`. -/
theorem durenWitnessRe_satisfiesBound {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    HarmonicHardySpace.SatisfiesBound p durenWitnessRe :=
  durenReFun_satisfiesBound durenWitnessSeq abs_durenWitnessSeq_le_one hp hp1

/-- Duren's explicit counterexample `durenWitnessRe` bundled in `HarmonicHardySpace p` for
every `0 < p < 1`. -/
noncomputable def durenWitness (p : ℝ) [Fact (0 < p)] (hp1 : p < 1) : HarmonicHardySpace p :=
  durenHardy durenWitnessSeq abs_durenWitnessSeq_le_one p hp1

@[simp] theorem durenWitness_apply_of_mem (p : ℝ) [Fact (0 < p)] (hp1 : p < 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    durenWitness p hp1 z = (durenSeriesFun durenWitnessSeq z).re :=
  durenHardy_apply_of_mem durenWitnessSeq abs_durenWitnessSeq_le_one p hp1 hz

@[simp] theorem durenWitness_apply_of_notMem (p : ℝ) [Fact (0 < p)] (hp1 : p < 1) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) : durenWitness p hp1 z = 0 :=
  durenHardy_apply_of_notMem durenWitnessSeq abs_durenWitnessSeq_le_one p hp1 hz

/-- Pointwise evaluation of `durenWitness p hp1` coincides with `durenWitnessRe` everywhere. -/
theorem durenWitness_apply (p : ℝ) [Fact (0 < p)] (hp1 : p < 1) (z : ℂ) :
    durenWitness p hp1 z = durenWitnessRe z :=
  durenHardy_apply durenWitnessSeq abs_durenWitnessSeq_le_one p hp1 z

/-- The normalized harmonic conjugate `(durenWitness p hp1).conj` agrees everywhere with
`harmonicConjugate durenWitnessRe`. -/
theorem durenWitness_conj_eq (p : ℝ) [Fact (0 < p)] (hp1 : p < 1) :
    (durenWitness p hp1).conj = harmonicConjugate durenWitnessRe := by
  ext z; rw [HarmonicHardySpace.conj_def]
  exact harmonicConjugate_eq_of_eqOn (fun w _ ↦ durenWitness_apply p hp1 w) z

/-- The normalized harmonic conjugate of `durenWitnessRe` fails
`HarmonicHardySpace.SatisfiesBound q` for every `q > 0`. -/
theorem not_satisfiesBound_harmonicConjugate_durenWitnessRe {q : ℝ} (hq : 0 < q) :
    ¬ HarmonicHardySpace.SatisfiesBound q (harmonicConjugate durenWitnessRe) :=
  exists_durenSignSeq.choose_spec.2 hq

/-- For every `0 < p < 1` and every `q > 0`, the normalized harmonic conjugate
`(durenWitness p hp1).conj` fails `HarmonicHardySpace.SatisfiesBound q`. -/
theorem not_satisfiesBound_conj_durenWitness (p : ℝ) [Fact (0 < p)] (hp1 : p < 1) {q : ℝ}
    (hq : 0 < q) : ¬ HarmonicHardySpace.SatisfiesBound q (durenWitness p hp1).conj := by
  rw [durenWitness_conj_eq p hp1]; exact not_satisfiesBound_harmonicConjugate_durenWitnessRe hq

end SignChoiceAndCounterexample

end Papers.arxiv_2309_15042
