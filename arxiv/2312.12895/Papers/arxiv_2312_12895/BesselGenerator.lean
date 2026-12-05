module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Junker, "On the Path Integral
   Formulation of Wigner-Dunkl Quantum Mechanics", arXiv:2312.12895,
   https://arxiv.org/abs/2312.12895, DOI: https://doi.org/10.1088/1751-8121/ad213d. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BesselHankel.Measure
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Bessel Speed Measure, Generator, Integration by Parts, and Gauge Conjugation

Formalization of the Bessel speed measure, differential generator (`\eqref{BesselGen}`),
Sturm–Liouville integration by parts, and gauge conjugation (`\eqref{DunklGen+-}`) from Section 5
and Appendix A of Georg Junker, *"On the Path Integral Formulation of Wigner-Dunkl Quantum
Mechanics"* (`arXiv:2312.12895v1`), under standard Lean axioms.

## Main declarations

* `besselSpeedMeasure`: speed measure `2 x^{2α + 1} dx` on `(0, ∞)`.
* `besselDiffOp`, `besselDiffOpC`: real and complex Bessel differential generators.
* `besselDiffOp_eq_sturmLiouville`, `integral_besselDiffOp_mul_eq_dirichlet`,
  `integral_besselDiffOp_mul_eq_integral_mul_besselDiffOp`: divergence form and symmetry.
* `besselDiffOp_gauge_conjugation`, `besselDiffOpC_gauge_conjugation`: gauge conjugation linking
  index `ν - 1/2` with potential `ν / x^2` to index `ν + 1/2`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Interval Real

namespace Papers.arxiv_2312_12895

/-! ### 1. Bessel Speed Measure (`Appendix A`) -/

/-- Speed measure `m_{B^{(α)}}(x) dx = 2 x^{2α + 1} dx` on `ℝ`, supported on `(0, ∞)`. -/
def besselSpeedMeasure (α : ℝ) : Measure ℝ :=
  (2 : ℝ≥0∞) • MeasureTheory.besselMeasure1D (2 * α + 1)

/-- Definitional unfolding of `besselSpeedMeasure`. -/
theorem besselSpeedMeasure_def (α : ℝ) :
    besselSpeedMeasure α = (2 : ℝ≥0∞) • MeasureTheory.besselMeasure1D (2 * α + 1) := by rfl

/-- Evaluation of `besselSpeedMeasure α` on a set `s`. -/
@[simp]
theorem besselSpeedMeasure_apply (α : ℝ) (s : Set ℝ) :
    besselSpeedMeasure α s = 2 * MeasureTheory.besselMeasure1D (2 * α + 1) s := by rfl

/-- `besselSpeedMeasure α` assigns zero measure to `(-∞, 0]`. -/
theorem besselSpeedMeasure_Iic_zero (α : ℝ) : besselSpeedMeasure α (Set.Iic 0) = 0 := by simp

/-- Bochner integral against `besselSpeedMeasure α` as a set integral on `(0, ∞)`. -/
theorem integral_besselSpeedMeasure_eq_setIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (α : ℝ) (f : ℝ → E) :
    ∫ x, f x ∂(besselSpeedMeasure α) =
      ∫ x in Set.Ioi (0 : ℝ), (2 * x ^ (2 * α + 1)) • f x := by
  rw [besselSpeedMeasure_def, integral_smul_measure,
    MeasureTheory.integral_besselMeasure1D_eq_setIntegral, ENNReal.toReal_ofNat, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [smul_smul]

/-- `besselSpeedMeasure α` is locally finite for `-1 < α`. -/
theorem isLocallyFiniteMeasure_besselSpeedMeasure {α : ℝ} (hα : -1 < α) :
    IsLocallyFiniteMeasure (besselSpeedMeasure α) := by
  have := MeasureTheory.isLocallyFiniteMeasure_besselMeasure1D (by linarith : -1 < 2 * α + 1)
  rw [besselSpeedMeasure_def]
  exact (MeasureTheory.besselMeasure1D (2 * α + 1)).isLocallyFiniteMeasure_smul (by simp)

/-- `besselSpeedMeasure α` is `σ`-finite for `-1 < α`. -/
theorem sigmaFinite_besselSpeedMeasure {α : ℝ} (hα : -1 < α) :
    SigmaFinite (besselSpeedMeasure α) :=
  have := isLocallyFiniteMeasure_besselSpeedMeasure hα; inferInstance

/-! ### 2. Bessel Generator, Symmetry, and Gauge Conjugation (`\eqref{BesselGen}`,
`\eqref{DunklGen+-}`) -/

/-- Bessel generator `(1 / 2) * (f''(x) + ((2α + 1) / x) f'(x))` (`\eqref{BesselGen}`). -/
def besselDiffOp (α : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2) * (deriv (deriv f) x + (2 * α + 1) / x * deriv f x)

/-- Definitional unfolding of `besselDiffOp`. -/
theorem besselDiffOp_def (α : ℝ) :
    besselDiffOp α =
      fun f x ↦ (1 / 2) * (deriv (deriv f) x + (2 * α + 1) / x * deriv f x) := by rfl

/-- Pointwise formula for `besselDiffOp`. -/
@[simp]
theorem besselDiffOp_apply (α : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    besselDiffOp α f x = (1 / 2) * (deriv (deriv f) x + (2 * α + 1) / x * deriv f x) := by rfl

/-- Complex-valued Bessel differential generator (`\eqref{BesselGen}`). -/
def besselDiffOpC (α : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (deriv (deriv f) x + (((2 * α + 1) / x : ℝ) : ℂ) * deriv f x)

/-- Definitional unfolding of `besselDiffOpC`. -/
theorem besselDiffOpC_def (α : ℝ) :
    besselDiffOpC α = fun f x ↦
      (1 / 2 : ℂ) * (deriv (deriv f) x + (((2 * α + 1) / x : ℝ) : ℂ) * deriv f x) := by rfl

/-- Pointwise formula for `besselDiffOpC`. -/
@[simp]
theorem besselDiffOpC_apply (α : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    besselDiffOpC α f x =
      (1 / 2 : ℂ) * (deriv (deriv f) x + (((2 * α + 1) / x : ℝ) : ℂ) * deriv f x) := by rfl

private lemma hasDerivAt_rpow_mul_deriv {α : ℝ} {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt (fun y ↦ y ^ (2 * α + 1) * deriv f y)
      ((2 * α + 1) * x ^ (2 * α) * deriv f x + x ^ (2 * α + 1) * deriv (deriv f) x) x := by
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (2 * α + 1)) ((2 * α + 1) * x ^ (2 * α)) x := by
    simpa [add_sub_cancel_right] using
      (Real.hasDerivAt_rpow_const (p := 2 * α + 1) (Or.inl hx.ne'))
  have hdf : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
    ((hf.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero).hasDerivAt
  exact (hpow.mul hdf).congr_deriv (by ring)

/-- Sturm–Liouville divergence form of `besselDiffOp` on `(0, ∞)`. -/
theorem besselDiffOp_eq_sturmLiouville {α : ℝ} {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf : ContDiffAt ℝ 2 f x) :
    besselDiffOp α f x =
      (2 * x ^ (2 * α + 1))⁻¹ * deriv (fun y ↦ y ^ (2 * α + 1) * deriv f y) x := by
  rw [(hasDerivAt_rpow_mul_deriv hx hf).deriv, besselDiffOp_apply]
  have hxp : x ^ (2 * α + 1) = x ^ (2 * α) * x := Real.rpow_add_one hx.ne' (2 * α)
  have hne : x ^ (2 * α + 1) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  rw [hxp] at hne ⊢; field_simp [hx.ne', hne]; ring

private lemma besselDiffOp_eq_zero_of_notMem_tsupport {α : ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hx : x ∉ tsupport f) : f x = 0 ∧ deriv f x = 0 ∧ besselDiffOp α f x = 0 := by
  have hev : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  have hdev : deriv f =ᶠ[𝓝 x] 0 := by simpa [deriv_const'] using hev.deriv
  have hd2 : deriv (deriv f) x = 0 := by simpa [deriv_const'] using hdev.deriv.eq_of_nhds
  exact ⟨hev.eq_of_nhds, hdev.eq_of_nhds, by simp [hdev.eq_of_nhds, hd2]⟩

/-- Integration-by-parts identity for `besselDiffOp` against `besselSpeedMeasure` on
`C_c^2((0, ∞))`. -/
theorem integral_besselDiffOp_mul_eq_dirichlet (α : ℝ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hf_supp : HasCompactSupport f) (hg_supp : HasCompactSupport g)
    (hf_pos : tsupport f ⊆ Set.Ioi 0) (hg_pos : tsupport g ⊆ Set.Ioi 0) :
    ∫ x, besselDiffOp α f x * g x ∂(besselSpeedMeasure α) =
      -(1 / 2) * ∫ x, deriv f x * deriv g x ∂(besselSpeedMeasure α) := by
  let K : Set ℝ := tsupport f ∪ tsupport g
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · have htf : tsupport f = ∅ := Set.eq_empty_of_subset Set.subset_union_left hK_empty
    have h0 : ∀ x, deriv f x = 0 ∧ besselDiffOp α f x = 0 := fun x ↦
      let h := besselDiffOp_eq_zero_of_notMem_tsupport (α := α) (x := x) (by rw [htf]; simp)
      ⟨h.2.1, h.2.2⟩
    simp_rw [fun x ↦ (h0 x).2, fun x ↦ (h0 x).1, zero_mul, integral_zero, mul_zero]
  have hK_comp : IsCompact K := hf_supp.isCompact.union hg_supp.isCompact
  have hK_sub : K ⊆ Set.Ioi 0 := Set.union_subset hf_pos hg_pos
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := hK_comp.exists_isMinOn hK_ne continuousOn_id
  obtain ⟨xmax, hxmax_mem, hxmax⟩ := hK_comp.exists_isMaxOn hK_ne continuousOn_id
  let a : ℝ := xmin / 2; let b : ℝ := xmax + 1
  have hxmin0 : 0 < xmin := hK_sub hxmin_mem
  have ha_pos : 0 < a := half_pos hxmin0
  have hab : a < b := by
    have h := hxmin hxmax_mem; change xmin ≤ xmax at h; dsimp [a, b]; linarith
  have hK_sub_Ioo : K ⊆ Set.Ioo a b := fun x hx ↦ by
    have h1 := hxmin hx; have h2 := hxmax hx; change xmin ≤ x at h1; change x ≤ xmax at h2
    exact ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hIoc_sub : Set.Ioc a b ⊆ Set.Ioi 0 := fun _ hx ↦ ha_pos.trans hx.1
  let u : ℝ → ℝ := fun y ↦ y ^ (2 * α + 1) * deriv f y
  let u' : ℝ → ℝ := fun y ↦ (2 * α + 1) * y ^ (2 * α) * deriv f y +
    y ^ (2 * α + 1) * deriv (deriv f) y
  have hu'_cont : ContinuousOn u' [[a, b]] := by
    rw [Set.uIcc_of_le hab.le]
    have hr : ∀ p : ℝ, ContinuousOn (fun y : ℝ ↦ y ^ p) (Set.Icc a b) := fun p ↦
      continuousOn_id.rpow_const fun y hy ↦ Or.inl (ha_pos.trans_le hy.1).ne'
    have hdf := (hf.continuous_deriv (by norm_num)).continuousOn (s := Set.Icc a b)
    have hd2f : ContinuousOn (deriv (deriv f)) (Set.Icc a b) :=
      ((hf.deriv' (n := 1)).continuous_deriv (by norm_num)).continuousOn (s := Set.Icc a b)
    exact ((continuousOn_const.mul (hr _)).mul hdf).add ((hr _).mul hd2f)
  have hdg : IntervalIntegrable (deriv g) volume a b :=
    (hg.continuous_deriv (by norm_num)).continuousOn.intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun y hy ↦ by
      rw [Set.uIcc_of_le hab.le] at hy
      exact hasDerivAt_rpow_mul_deriv (ha_pos.trans_le hy.1) hf.contDiffAt)
    (fun y _ ↦ (hg.differentiable (by norm_num)).differentiableAt.hasDerivAt)
    hu'_cont.intervalIntegrable hdg
  have hdf_zero : ∀ x ∉ Set.Ioc a b, deriv f x = 0 ∧ besselDiffOp α f x = 0 := fun x hx ↦
    let h := besselDiffOp_eq_zero_of_notMem_tsupport (α := α) fun hmem ↦
      hx (Ioo_subset_Ioc_self (hK_sub_Ioo (Set.mem_union_left _ hmem)))
    ⟨h.2.1, h.2.2⟩
  have hua : u a * g a = 0 := by simp [u, (hdf_zero a fun h ↦ by linarith [h.1]).1]
  have hub : u b * g b = 0 := by
    have hb_f : b ∉ tsupport f := fun h ↦ by linarith [(hK_sub_Ioo (Set.mem_union_left _ h)).2]
    simp [u, (besselDiffOp_eq_zero_of_notMem_tsupport (α := α) hb_f).2.1]
  rw [hub, hua, sub_zero] at hibp
  have hcut : ∀ (F G : ℝ → ℝ), (∀ x ∈ Set.Ioc a b, 2 * x ^ (2 * α + 1) * F x = G x) →
      (∀ x ∈ Set.Ioi 0, x ∉ Set.Ioc a b → F x = 0) →
      ∫ x, F x ∂(besselSpeedMeasure α) = ∫ x in a..b, G x := by
    intro F G hFG hF0
    rw [integral_besselSpeedMeasure_eq_setIntegral, ← integral_indicator measurableSet_Ioi,
      intervalIntegral.integral_of_le hab.le, ← integral_indicator measurableSet_Ioc]
    congr 1; ext x; simp only [Set.indicator_apply, smul_eq_mul]
    split_ifs with hx0 hx_ioc hx_ioc
    · exact hFG x hx_ioc
    · simp [hF0 x hx0 hx_ioc]
    · exact absurd (hIoc_sub hx_ioc) hx0
    · rfl
  have hlhs_eq : ∫ x, besselDiffOp α f x * g x ∂(besselSpeedMeasure α) =
      ∫ x in a..b, u' x * g x := by
    refine hcut _ _ (fun x hx ↦ ?_) fun x _ hx ↦ by rw [(hdf_zero x hx).2, zero_mul]
    have hx0 := hIoc_sub hx
    have hne : x ^ (2 * α + 1) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
    rw [besselDiffOp_eq_sturmLiouville (α := α) hx0 hf.contDiffAt,
      (hasDerivAt_rpow_mul_deriv hx0 hf.contDiffAt).deriv]
    change 2 * x ^ (2 * α + 1) * ((2 * x ^ (2 * α + 1))⁻¹ * u' x * g x) = u' x * g x
    field_simp [hne]
  have hrhs_eq : -(1 / 2) * ∫ x, deriv f x * deriv g x ∂(besselSpeedMeasure α) =
      -∫ x in a..b, u x * deriv g x := by
    rw [neg_mul, hcut _ (fun x ↦ 2 * (u x * deriv g x))
        (fun x _ ↦ by dsimp [u]; ring) fun x _ hx ↦ by rw [(hdf_zero x hx).1, zero_mul],
      ← intervalIntegral.integral_const_mul]
    congr 1; exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hlhs_eq, hrhs_eq]; linarith

/-- Symmetry of `besselDiffOp α` with respect to `besselSpeedMeasure α` on `C_c^2((0, ∞))`. -/
theorem integral_besselDiffOp_mul_eq_integral_mul_besselDiffOp (α : ℝ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hf_supp : HasCompactSupport f) (hg_supp : HasCompactSupport g)
    (hf_pos : tsupport f ⊆ Set.Ioi 0) (hg_pos : tsupport g ⊆ Set.Ioi 0) :
    ∫ x, besselDiffOp α f x * g x ∂(besselSpeedMeasure α) =
      ∫ x, f x * besselDiffOp α g x ∂(besselSpeedMeasure α) := by
  have h1 := integral_besselDiffOp_mul_eq_dirichlet α hf hg hf_supp hg_supp hf_pos hg_pos
  have h2 := integral_besselDiffOp_mul_eq_dirichlet α hg hf hg_supp hf_supp hg_pos hf_pos
  have hc1 : ∫ x, deriv g x * deriv f x ∂(besselSpeedMeasure α) =
      ∫ x, deriv f x * deriv g x ∂(besselSpeedMeasure α) :=
    integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  have hc2 : ∫ x, besselDiffOp α g x * f x ∂(besselSpeedMeasure α) =
      ∫ x, f x * besselDiffOp α g x ∂(besselSpeedMeasure α) :=
    integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  linarith

/-- **Gauge conjugation (`\eqref{DunklGen+-}`)**: conjugating `L_B^{(ν - 1/2)} - ν / x^2` by `x`
yields `L_B^{(ν + 1/2)}` (`x ≠ 0`). -/
theorem besselDiffOp_gauge_conjugation (ν : ℝ) {f : ℝ → ℝ} {x : ℝ} (hx : x ≠ 0)
    (hf : ContDiffAt ℝ 2 f x) :
    besselDiffOp (ν - 1 / 2) (fun y ↦ y * f y) x - (ν / x ^ 2) * (x * f x) =
      x * besselDiffOp (ν + 1 / 2) f x := by
  have hd_ev : (fun y ↦ deriv (fun z ↦ z * f z) y) =ᶠ[𝓝 x] fun y ↦ f y + y * deriv f y := by
    filter_upwards [hf.eventually (by decide : (2 : ℕ∞ω) ≠ (∞ : ℕ∞ω))] with y hy
    simpa [Pi.mul_def, one_mul] using
      ((hasDerivAt_id' y).mul (hy.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hdf1 : HasDerivAt f (deriv f x) x := (hf.differentiableAt (by norm_num)).hasDerivAt
  have hdf2 : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
    ((hf.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero).hasDerivAt
  have hsum : HasDerivAt (fun y ↦ f y + y * deriv f y)
      (deriv f x + (1 * deriv f x + x * deriv (deriv f) x)) x :=
    hdf1.add ((hasDerivAt_id' x).mul hdf2)
  have hd2 : deriv (deriv (fun z ↦ z * f z)) x = 2 * deriv f x + x * deriv (deriv f) x := by
    rw [hd_ev.deriv_eq, hsum.deriv]; ring
  rw [besselDiffOp_apply, besselDiffOp_apply, hd_ev.eq_of_nhds, hd2]
  field_simp [hx]; ring

/-- Complex-valued gauge conjugation (`\eqref{DunklGen+-}`). -/
theorem besselDiffOpC_gauge_conjugation (ν : ℝ) {f : ℝ → ℂ} {x : ℝ} (hx : x ≠ 0)
    (hf : ContDiffAt ℝ 2 f x) :
    besselDiffOpC (ν - 1 / 2) (fun y ↦ (y : ℂ) * f y) x -
        ((ν / x ^ 2 : ℝ) : ℂ) * ((x : ℂ) * f x) =
      (x : ℂ) * besselDiffOpC (ν + 1 / 2) f x := by
  have hd_ev : (fun y : ℝ ↦ deriv (fun z : ℝ ↦ (z : ℂ) * f z) y) =ᶠ[𝓝 x]
      fun y ↦ f y + (y : ℂ) * deriv f y := by
    filter_upwards [hf.eventually (by decide : (2 : ℕ∞ω) ≠ (∞ : ℕ∞ω))] with y hy
    simpa [Pi.mul_def, one_mul] using
      (Complex.ofRealCLM.hasDerivAt.mul (hy.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hdf1 : HasDerivAt f (deriv f x) x := (hf.differentiableAt (by norm_num)).hasDerivAt
  have hdf2 : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
    ((hf.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero).hasDerivAt
  have hsum : HasDerivAt (fun y ↦ f y + (y : ℂ) * deriv f y)
      (deriv f x + ((1 : ℂ) * deriv f x + (x : ℂ) * deriv (deriv f) x)) x :=
    hdf1.add (Complex.ofRealCLM.hasDerivAt.mul hdf2)
  have hd2 : deriv (deriv (fun z : ℝ ↦ (z : ℂ) * f z)) x =
      2 * deriv f x + (x : ℂ) * deriv (deriv f) x := by
    rw [hd_ev.deriv_eq, hsum.deriv]; ring
  rw [besselDiffOpC_apply, besselDiffOpC_apply, hd_ev.eq_of_nhds, hd2]
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  push_cast; field_simp [hxC]; ring

end Papers.arxiv_2312_12895

end
