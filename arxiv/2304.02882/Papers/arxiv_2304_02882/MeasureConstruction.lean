module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin B. Bruce, Malabika Pramanik,
   "Two-point patterns determined by curves", arXiv:2304.02882 (2025-08-20),
   https://arxiv.org/abs/2304.02882, DOI: https://doi.org/10.1007/s00208-025-03254-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.SpectralMeasure.Basic
public import PaperLib.MeasureTheory.Geometric.RieszEnergy
public import Papers.arxiv_2304_02882.AnisotropicBoxes
public import Papers.arxiv_2304_02882.AnisotropicFrostman
public import Papers.arxiv_2304_02882.SpectralGap

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Construction of a Measure with Finite Riesz Energy and a Spectral Gap

Formalizes Section 2.2.3 and Section 8.2 of Bruce–Pramanik (`arXiv:2304.02882`, `2025-08-20`):
a smooth product bump function on `[0, 1)^d` with rapid Fourier decay, the sharp anisotropic
Frostman corollary for `anisoSum n - 1 < s`, the high-density anisotropic box selection lemma,
moderate density on all `T`-th generation descendants, and the main measure construction
theorem producing a blow-up probability measure with bounded `sigmaIndex d N`-Riesz energy and
a spectral gap on `[A, B]`.

## Main declarations

- `Papers.arxiv_2304_02882.unitCubeBumpRaw1D`, `unitCubeBump1D`, `unitCubeBump`,
  `unitCubeBump_def`, `unitCubeBump_nonneg`, `unitCubeBump_le_two`,
  `unitCubeBump_eq_zero_of_notMem`, `continuous_unitCubeBump`, `integrable_unitCubeBump`,
  `integral_unitCubeBump`: smooth product bump function on `[0, 1)^d`.
- `Papers.arxiv_2304_02882.unitCubeBumpMeasure`, `unitCubeBumpMeasure_def`,
  `isProbabilityMeasure_unitCubeBumpMeasure`, `unitCubeBumpMeasure_compl_halfOpenUnitCube`,
  `unitCubeBumpMeasure_le_two_mul_volume`, `exists_unitCubeBumpMeasure_fourier_tail_le`:
  associated probability measure and rapid Fourier tail decay.
- `Papers.arxiv_2304_02882.exists_aniso_frostman_measure_exact_of_isCompact`: sharp anisotropic
  Frostman measure with constant `1` on all anisotropic boxes when `anisoSum n - 1 < s`.
- `Papers.arxiv_2304_02882.exists_anisoBox_high_density`: existence of a high-density box at
  scale `≥ J` for any compact set of positive anisotropic content.
- `Papers.arxiv_2304_02882.anisoContent_inter_descendant_ge_half`: uniform lower density bound
  on all `T`-th generation descendants of a sufficiently dense anisotropic box.
- `Papers.arxiv_2304_02882.exists_measure_spectral_gap_and_energy`: existence of admissible
  constants `(A, B, C, ε)` and, for every Borel set of Hausdorff dimension exceeding `d - ε`,
  an anisotropic dyadic box `Q` and finite Borel measure `ν` whose blow-up satisfies both the
  Riesz energy bound and the spectral gap estimate.
- `Papers.arxiv_2304_02882.unitCubeBump_two_witness`,
  `Papers.arxiv_2304_02882.exists_measure_spectral_gap_and_energy_closedUnitCube_two_witness`:
  concrete non-vacuity witnesses in `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

All anchors refer to `main.tex` (`2025-08-20`, Section 2.2.3,
lines 480–515; Section 8.2, lines 1062–1274):
- `\label{choice of C}`, `\label{choice of epsilon}`
  (Section 8.2.1, lines 1065–1085): `unitCubeBump`, `unitCubeBumpMeasure`,
  `exists_unitCubeBumpMeasure_fourier_tail_le`, and constant selection in
  `exists_measure_spectral_gap_and_energy`.
- `\label{choice of s}`, `\label{high density bound D^*}`
  (Section 8.2.2, lines 1088–1121): `exists_anisoBox_high_density`.
- `\label{moderate density bound}`,
  `\label{zero on boundary}` (Section 8.2.2, lines 1124–1189):
  `anisoContent_inter_descendant_ge_half`, `exists_aniso_frostman_measure_exact_of_isCompact`.
- `\label{dyadic Frostman condition}`, `\label{existence of measure}` (Section 2.2.3, lines 507–514;
  Section 8.2.3–8.2.4, lines 1192–1274): `exists_measure_spectral_gap_and_energy`.

## Formalization Notes

None beyond the scale-sign remark documented in `Papers.arxiv_2304_02882.AnisotropicBoxes`
for Section 8.2.3 (lines 1232–1236): in verifying the Frostman condition on the probability
blow-up `μ = anisoBlowUp n Q ν`, boxes with `0 ≤ Q'.level` use `AnisoBox.rescale_preimage_toSet`,
while boxes with `Q'.level < 0` satisfy `1 ≤ Q'.length ^ s` and hence
`μ (Q'.toSet n) ≤ 1 ≤ 4 * Q'.length ^ s` directly.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ContDiff InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2304_02882

/-! ### 1. Smooth product bump function on `[0, 1)^d` -/

section UnitCubeBump

private lemma bernoulli_one_add_mul_le_pow :
    ∀ (n : ℕ) {x : ℝ}, -1 ≤ x → 1 + (n : ℝ) * x ≤ (1 + x) ^ n
  | 0, _, _ => by simp
  | n + 1, x, hx => by
    have hmul := mul_le_mul_of_nonneg_right (bernoulli_one_add_mul_le_pow n hx)
      (by linarith : 0 ≤ 1 + x)
    have hsq : 0 ≤ (n : ℝ) * x ^ 2 := by positivity
    calc 1 + ((n + 1 : ℕ) : ℝ) * x ≤ (1 + (n : ℝ) * x) * (1 + x) := by push_cast; nlinarith
      _ ≤ (1 + x) ^ (n + 1) := by simpa only [pow_succ] using hmul

/-- Unnormalized 1D smooth bump supported inside `(0, 1)` with transition width `1 / (4(d+1))`. -/
noncomputable def unitCubeBumpRaw1D (d : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (4 * ((d : ℝ) + 1) * t) *
    Real.smoothTransition (4 * ((d : ℝ) + 1) * (1 - t))

/-- Normalized 1D smooth bump on `(0, 1)` integrating to `1`. -/
noncomputable def unitCubeBump1D (d : ℕ) (t : ℝ) : ℝ :=
  unitCubeBumpRaw1D d t / ∫ u : ℝ, unitCubeBumpRaw1D d u

private lemma raw1D_nonneg (d : ℕ) (t : ℝ) : 0 ≤ unitCubeBumpRaw1D d t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
private lemma raw1D_le_one (d : ℕ) (t : ℝ) : unitCubeBumpRaw1D d t ≤ 1 := by
  unfold unitCubeBumpRaw1D
  simpa only [mul_one] using mul_le_mul (Real.smoothTransition.le_one _)
    (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) zero_le_one
private lemma raw1D_eq_zero_of_nonpos (d : ℕ) {t : ℝ} (ht : t ≤ 0) : unitCubeBumpRaw1D d t = 0 := by
  have h : 4 * ((d : ℝ) + 1) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) ht
  unfold unitCubeBumpRaw1D; rw [Real.smoothTransition.zero_of_nonpos h, zero_mul]
private lemma raw1D_eq_zero_of_one_le (d : ℕ) {t : ℝ} (ht : 1 ≤ t) : unitCubeBumpRaw1D d t = 0 := by
  have h : 4 * ((d : ℝ) + 1) * (1 - t) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  unfold unitCubeBumpRaw1D; rw [Real.smoothTransition.zero_of_nonpos h, mul_zero]
private lemma contDiff_raw1D (d : ℕ) : ContDiff ℝ ∞ (unitCubeBumpRaw1D d) := by
  unfold unitCubeBumpRaw1D
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
private lemma integrable_raw1D (d : ℕ) : Integrable (unitCubeBumpRaw1D d) volume := by
  refine (contDiff_raw1D d).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      fun t ht ↦ ?_)
  by_contra hnot; rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
  exact hnot.elim (fun h ↦ ht (raw1D_eq_zero_of_nonpos d h.le))
    (fun h ↦ ht (raw1D_eq_zero_of_one_le d h.le))
private lemma one_sub_margin_le_integral_raw1D (d : ℕ) :
    1 - 1 / (2 * ((d : ℝ) + 1)) ≤ ∫ t : ℝ, unitCubeBumpRaw1D d t := by
  let δ : ℝ := 1 / (4 * ((d : ℝ) + 1)); have hc_pos : (0 : ℝ) < 4 * ((d : ℝ) + 1) := by positivity
  have hδ_le : δ ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hcδ : 4 * ((d : ℝ) + 1) * δ = 1 := by dsimp only [δ]; field_simp [hc_pos.ne']
  have hon : ∀ t ∈ Set.Icc δ (1 - δ), unitCubeBumpRaw1D d t = 1 := fun t ht ↦ by
    have h1 : 1 ≤ 4 * ((d : ℝ) + 1) * t :=
      hcδ.symm.le.trans (mul_le_mul_of_nonneg_left ht.1 hc_pos.le)
    have h2 : 1 ≤ 4 * ((d : ℝ) + 1) * (1 - t) :=
      hcδ.symm.le.trans (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hc_pos.le)
    unfold unitCubeBumpRaw1D
    rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]
  have hIcc : ∫ t in Set.Icc δ (1 - δ), unitCubeBumpRaw1D d t = 1 - 1 / (2 * ((d : ℝ) + 1)) := by
    rw [setIntegral_congr_fun measurableSet_Icc hon, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    dsimp only [δ]; field_simp [hc_pos.ne']; ring
  exact hIcc ▸ setIntegral_le_integral (integrable_raw1D d) (ae_of_all _ (raw1D_nonneg d))
private lemma integral_raw1D_pos (d : ℕ) : 0 < ∫ t : ℝ, unitCubeBumpRaw1D d t := by
  have hle : 1 / (2 * ((d : ℝ) + 1)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) d])
  linarith [one_sub_margin_le_integral_raw1D d]
private lemma bump1D_nonneg (d : ℕ) (t : ℝ) : 0 ≤ unitCubeBump1D d t :=
  div_nonneg (raw1D_nonneg d t) (integral_raw1D_pos d).le
private lemma bump1D_le_inv_margin (d : ℕ) (t : ℝ) :
    unitCubeBump1D d t ≤ (1 - 1 / (2 * ((d : ℝ) + 1)))⁻¹ := by
  have hpos : 0 < 1 - 1 / (2 * ((d : ℝ) + 1)) := by
    have : 1 / (2 * ((d : ℝ) + 1)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) d])
    linarith
  unfold unitCubeBump1D
  exact ((div_le_div_of_nonneg_right (raw1D_le_one d t) (integral_raw1D_pos d).le).trans
    (one_div_le_one_div_of_le hpos (one_sub_margin_le_integral_raw1D d))).trans_eq (one_div _)
private lemma bump1D_eq_zero_of_nonpos (d : ℕ) {t : ℝ} (ht : t ≤ 0) : unitCubeBump1D d t = 0 := by
  simp [unitCubeBump1D, raw1D_eq_zero_of_nonpos d ht]
private lemma bump1D_eq_zero_of_one_le (d : ℕ) {t : ℝ} (ht : 1 ≤ t) : unitCubeBump1D d t = 0 := by
  simp [unitCubeBump1D, raw1D_eq_zero_of_one_le d ht]
private lemma contDiff_bump1D (d : ℕ) : ContDiff ℝ ∞ (unitCubeBump1D d) :=
  (contDiff_raw1D d).div_const _
private lemma integrable_bump1D (d : ℕ) : Integrable (unitCubeBump1D d) volume :=
  (integrable_raw1D d).div_const _
private lemma integral_bump1D (d : ℕ) : ∫ t : ℝ, unitCubeBump1D d t = 1 := by
  unfold unitCubeBump1D; rw [integral_div, div_self (integral_raw1D_pos d).ne']
private lemma iteratedDeriv_bump1D_zero (d k : ℕ) : iteratedDeriv k (unitCubeBump1D d) 0 = 0 := by
  have hcont := (contDiff_bump1D d).continuous_iteratedDeriv k (WithTop.coe_le_coe.mpr le_top)
  exact tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ by
      have hev : unitCubeBump1D d =ᶠ[𝓝 t] (0 : ℝ → ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ bump1D_eq_zero_of_nonpos d hs.le
      rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_zero]) :
      Tendsto (iteratedDeriv k (unitCubeBump1D d)) (𝓝[<] (0 : ℝ)) (𝓝 0))
private lemma iteratedDeriv_bump1D_one (d k : ℕ) : iteratedDeriv k (unitCubeBump1D d) 1 = 0 := by
  have hcont := (contDiff_bump1D d).continuous_iteratedDeriv k (WithTop.coe_le_coe.mpr le_top)
  exact tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ by
      have hev : unitCubeBump1D d =ᶠ[𝓝 t] (0 : ℝ → ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ bump1D_eq_zero_of_one_le d hs.le
      rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_zero]) :
      Tendsto (iteratedDeriv k (unitCubeBump1D d)) (𝓝[>] (1 : ℝ)) (𝓝 0))
private noncomputable def bump1DFourier (d : ℕ) (u : ℝ) : ℂ :=
  ∫ t : ℝ, (unitCubeBump1D d t : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * ((u * t : ℝ) : ℂ))
private lemma ibp_bump1DFourier (d : ℕ) (u : ℝ) :
    ∀ k : ℕ,
      (-(2 * (Real.pi : ℂ) * Complex.I * (u : ℂ))) ^ k * bump1DFourier d u =
        (-1 : ℂ) ^ k * ∫ t in (0 : ℝ)..1,
          ((iteratedDeriv k (unitCubeBump1D d) t : ℝ) : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I) * ((u * t : ℝ) : ℂ)) := by
  let α : ℂ := -(2 * (Real.pi : ℂ) * Complex.I * (u : ℂ))
  let e : ℝ → ℂ := fun t ↦ Complex.exp (-(2 * Real.pi * Complex.I) * ((u * t : ℝ) : ℂ))
  have he_eq : ∀ t : ℝ, e t = Complex.exp (α * (t : ℂ)) := fun t ↦ by
    dsimp only [e, α]; congr 1; push_cast; ring
  have he_deriv : ∀ t : ℝ, HasDerivAt e (α * e t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ α * (s : ℂ)) (α * 1) t :=
      Complex.ofRealCLM.hasDerivAt.const_mul α
    simpa only [mul_one, mul_comm (e t) α, ← he_eq] using
      h1.cexp.congr_of_eventuallyEq (Eventually.of_forall he_eq)
  intro k
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, iteratedDeriv_zero, intervalIntegral.integral_of_le zero_le_one,
      bump1DFourier]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with hle | hgt
    · rw [bump1D_eq_zero_of_nonpos d hle]; simp
    · rw [bump1D_eq_zero_of_one_le d hgt.le]; simp
  | succ k ih =>
    let g : ℝ → ℝ := iteratedDeriv k (unitCubeBump1D d)
    have hdg : deriv g = iteratedDeriv (k + 1) (unitCubeBump1D d) := iteratedDeriv_succ.symm
    have hg_diff : Differentiable ℝ g := (contDiff_bump1D d).differentiable_iteratedDeriv k
      (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k))
    have hg'_cont : Continuous (fun s : ℝ ↦ ((deriv g s : ℝ) : ℂ)) := by
      rw [hdg]
      exact Complex.continuous_ofReal.comp
        ((contDiff_bump1D d).continuous_iteratedDeriv (k + 1) (WithTop.coe_le_coe.mpr le_top))
    have he'_cont : Continuous (fun s : ℝ ↦ α * e s) := by dsimp only [e]; fun_prop
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
      (u := fun s : ℝ ↦ (g s : ℂ)) (u' := fun s : ℝ ↦ ((deriv g s : ℝ) : ℂ))
      (v := e) (v' := fun s : ℝ ↦ α * e s)
      (fun t _ ↦ (hg_diff t).hasDerivAt.ofReal_comp) (fun t _ ↦ he_deriv t)
      (hg'_cont.intervalIntegrable 0 1) (he'_cont.intervalIntegrable 0 1)
    have hstep : α * ∫ t in (0 : ℝ)..1, (g t : ℂ) * e t =
        -(∫ t in (0 : ℝ)..1, ((deriv g t : ℝ) : ℂ) * e t) := by
      have hlhs : ∫ t in (0 : ℝ)..1, (g t : ℂ) * (α * e t) =
          α * ∫ t in (0 : ℝ)..1, (g t : ℂ) * e t := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [← hlhs, hibp, show g 1 = 0 from iteratedDeriv_bump1D_one d k,
        show g 0 = 0 from iteratedDeriv_bump1D_zero d k]; simp
    calc α ^ (k + 1) * bump1DFourier d u
        = (-1 : ℂ) ^ k * (α * ∫ t in (0 : ℝ)..1, (g t : ℂ) * e t) := by
          rw [pow_succ', mul_assoc, ih]; ring
      _ = (-1 : ℂ) ^ (k + 1) * ∫ t in (0 : ℝ)..1,
            ((iteratedDeriv (k + 1) (unitCubeBump1D d) t : ℝ) : ℂ) * e t := by
          rw [hstep, hdg, pow_succ]; ring
private lemma norm_bump1DFourier_le_one (d : ℕ) (u : ℝ) : ‖bump1DFourier d u‖ ≤ 1 := by
  dsimp only [bump1DFourier]
  calc ‖∫ t : ℝ, (unitCubeBump1D d t : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I) * ((u * t : ℝ) : ℂ))‖
      ≤ ∫ t : ℝ, ‖(unitCubeBump1D d t : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I) * ((u * t : ℝ) : ℂ))‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ t : ℝ, unitCubeBump1D d t := by
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (bump1D_nonneg d t),
          show -(2 * (Real.pi : ℂ) * Complex.I) * ((u * t : ℝ) : ℂ) =
            ((-(2 * Real.pi * (u * t)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
    _ = 1 := integral_bump1D d
private lemma exists_bump1DFourier_decay (d m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u : ℝ, ‖bump1DFourier d u‖ ≤ C * ((1 + |u|) ^ m)⁻¹ := by
  have hcont := (contDiff_bump1D d).continuous_iteratedDeriv m (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  let M : ℝ := max M₀ 0; have hM_nn : 0 ≤ M := le_max_right _ _
  have hM_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv m (unitCubeBump1D d) t| ≤ M :=
    fun t ht ↦ le_trans (by simpa [Real.norm_eq_abs] using hM₀ t ht) (le_max_left _ _)
  let C : ℝ := (2 : ℝ) ^ m * (1 + M / (2 * Real.pi) ^ m)
  have h2pi_pos : 0 < (2 * Real.pi) ^ m := pow_pos (by positivity) m
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hC_ge1 : 1 ≤ C := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
    have h2 : (1 : ℝ) ≤ 1 + M / (2 * Real.pi) ^ m := by linarith [div_nonneg hM_nn h2pi_pos.le]
    dsimp only [C]; nlinarith
  refine ⟨C, hC_ge1, fun u ↦ ?_⟩
  rw [le_mul_inv_iff₀ (pow_pos (by positivity) m)]
  by_cases hu : |u| ≤ 1
  · have hpow : (1 + |u|) ^ m ≤ (2 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
    calc ‖bump1DFourier d u‖ * (1 + |u|) ^ m
        ≤ 1 * (2 : ℝ) ^ m :=
          mul_le_mul (norm_bump1DFourier_le_one d u) hpow (pow_nonneg (by positivity) m) zero_le_one
      _ ≤ C := by dsimp only [C]; nlinarith [div_nonneg hM_nn h2pi_pos.le]
  · push Not at hu
    have hnorm_ibp : (2 * Real.pi * |u|) ^ m * ‖bump1DFourier d u‖ ≤ M := by
      have h1 := congrArg norm (ibp_bump1DFourier d u m)
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
        Real.norm_eq_abs] at h1
      rw [h1]
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := M) fun t ht ↦ by
        rw [Set.uIoc_of_le zero_le_one] at ht
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show -(2 * (Real.pi : ℂ) * Complex.I * ((u : ℂ) * (t : ℂ))) =
            ((-(2 * Real.pi * (u * t)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hM_bound t ⟨ht.1.le, ht.2⟩
    have hu_pow : |u| ^ m * ‖bump1DFourier d u‖ ≤ M / (2 * Real.pi) ^ m := by
      rw [le_div_iff₀ h2pi_pos]
      exact (by rw [mul_pow]; ring : |u| ^ m * ‖bump1DFourier d u‖ * (2 * Real.pi) ^ m =
        (2 * Real.pi * |u|) ^ m * ‖bump1DFourier d u‖).trans_le hnorm_ibp
    have hpow2 : (1 + |u|) ^ m ≤ (2 * |u|) ^ m :=
      pow_le_pow_left₀ (by positivity) (by linarith) m
    calc ‖bump1DFourier d u‖ * (1 + |u|) ^ m
        ≤ ‖bump1DFourier d u‖ * (2 * |u|) ^ m := mul_le_mul_of_nonneg_left hpow2 (norm_nonneg _)
      _ = (2 : ℝ) ^ m * (|u| ^ m * ‖bump1DFourier d u‖) := by rw [mul_pow]; ring
      _ ≤ (2 : ℝ) ^ m * (M / (2 * Real.pi) ^ m) := mul_le_mul_of_nonneg_left hu_pow h2m_pos.le
      _ ≤ C := by dsimp only [C]; nlinarith

/-- Smooth nonnegative product bump function `φ(x) = ∏ i, unitCubeBump1D d (x i)` supported
inside `[0, 1)^d` with `∫ φ = 1` and `‖φ‖_∞ ≤ 2`. -/
noncomputable def unitCubeBump (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, unitCubeBump1D d (x i)

/-- Definitional expansion of `unitCubeBump`. -/
lemma unitCubeBump_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    unitCubeBump d x = ∏ i : Fin d, unitCubeBump1D d (x i) := rfl

/-- `unitCubeBump d` is pointwise nonnegative. -/
theorem unitCubeBump_nonneg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ unitCubeBump d x :=
  Finset.prod_nonneg fun i _ ↦ bump1D_nonneg d (x i)

/-- `unitCubeBump d` is uniformly bounded above by `2`. -/
theorem unitCubeBump_le_two (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : unitCubeBump d x ≤ 2 := by
  let r : ℝ := 1 / (2 * ((d : ℝ) + 1))
  have hr_le : r ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hprod : unitCubeBump d x ≤ ((1 - r)⁻¹) ^ d := by
    rw [unitCubeBump_def]
    calc ∏ i : Fin d, unitCubeBump1D d (x i)
        ≤ ∏ _i : Fin d, (1 - r)⁻¹ :=
          Finset.prod_le_prod₀ (fun i _ ↦ bump1D_nonneg d (x i)) fun i _ ↦ bump1D_le_inv_margin d _
      _ = ((1 - r)⁻¹) ^ d := by simp
  have hbern : (1 / 2 : ℝ) ≤ (1 - r) ^ d := by
    have h1 := bernoulli_one_add_mul_le_pow d (x := -r) (by linarith)
    have hdr : (d : ℝ) * r ≤ 1 / 2 := by
      dsimp only [r]; rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    have h3 : (1 + -r) ^ d = (1 - r) ^ d := by ring
    linarith
  calc unitCubeBump d x
      ≤ ((1 - r) ^ d)⁻¹ := by rwa [inv_pow] at hprod
    _ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hbern
    _ = 2 := by norm_num

/-- `unitCubeBump d` vanishes outside `halfOpenUnitCube d`. -/
theorem unitCubeBump_eq_zero_of_notMem (d : ℕ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ halfOpenUnitCube d) : unitCubeBump d x = 0 := by
  rw [mem_halfOpenUnitCube_iff] at hx; push Not at hx
  obtain ⟨i, hi⟩ := hx; rw [Set.mem_Ico, not_and_or, not_le, not_lt] at hi
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  exact hi.elim (fun h ↦ bump1D_eq_zero_of_nonpos d h.le) (fun h ↦ bump1D_eq_zero_of_one_le d h)

/-- `unitCubeBump d` is continuous. -/
@[fun_prop]
theorem continuous_unitCubeBump (d : ℕ) : Continuous (unitCubeBump d) := by
  have hc : Continuous (unitCubeBump1D d) := (contDiff_bump1D d).continuous
  unfold unitCubeBump; fun_prop

private lemma integrable_euclidean_prod {d : ℕ} {f : ℝ → ℝ} (hf : Integrable f volume) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, f (x i)) volume := by
  change Integrable ((fun y : Fin d → ℝ ↦ ∏ i : Fin d, f (y i)) ∘
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm) volume
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin d)).integrable_comp_of_integrable (Integrable.fintype_prod fun _ : Fin d ↦ hf)

private lemma integral_euclidean_prod {d : ℕ} (f : ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin d), (∏ i : Fin d, f (x i)) = (∫ t : ℝ, f t) ^ d := by
  have heq : (∫ x : EuclideanSpace ℝ (Fin d), ∏ i : Fin d, f (x i)) =
      ∫ y : Fin d → ℝ, ∏ i : Fin d, f (y i) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp'
      (g := fun y : Fin d → ℝ ↦ ∏ i : Fin d, f (y i))
  rw [heq, integral_fintype_prod_volume_eq_pow f, Fintype.card_fin]

/-- `unitCubeBump d` is integrable on `EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_unitCubeBump (d : ℕ) : Integrable (unitCubeBump d) volume :=
  integrable_euclidean_prod (integrable_bump1D d)

/-- `unitCubeBump d` has total Lebesgue integral `1`. -/
theorem integral_unitCubeBump (d : ℕ) : ∫ x : EuclideanSpace ℝ (Fin d), unitCubeBump d x = 1 := by
  change ∫ x : EuclideanSpace ℝ (Fin d), (∏ i : Fin d, unitCubeBump1D d (x i)) = 1
  rw [integral_euclidean_prod, integral_bump1D, one_pow]

/-- The smooth probability measure `unitCubeBumpMeasure d` with density `unitCubeBump d`. -/
noncomputable def unitCubeBumpMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (unitCubeBump d x)

/-- Definitional expansion of `unitCubeBumpMeasure`. -/
lemma unitCubeBumpMeasure_def (d : ℕ) :
    unitCubeBumpMeasure d = volume.withDensity fun x ↦ ENNReal.ofReal (unitCubeBump d x) := rfl

/-- `unitCubeBumpMeasure d` is a probability measure on `EuclideanSpace ℝ (Fin d)`. -/
instance isProbabilityMeasure_unitCubeBumpMeasure (d : ℕ) :
    IsProbabilityMeasure (unitCubeBumpMeasure d) := ⟨by
  rw [unitCubeBumpMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_unitCubeBump d)
      (ae_of_all _ (unitCubeBump_nonneg d)), integral_unitCubeBump d, ENNReal.ofReal_one]⟩

/-- `unitCubeBumpMeasure d` assigns zero mass to `(halfOpenUnitCube d)ᶜ`. -/
theorem unitCubeBumpMeasure_compl_halfOpenUnitCube (d : ℕ) :
    unitCubeBumpMeasure d (halfOpenUnitCube d)ᶜ = 0 := by
  rw [unitCubeBumpMeasure_def, withDensity_apply _ (measurableSet_halfOpenUnitCube d).compl]
  refine setLIntegral_eq_zero (measurableSet_halfOpenUnitCube d).compl fun x hx ↦ ?_
  rw [unitCubeBump_eq_zero_of_notMem d hx, ENNReal.ofReal_zero]; rfl

/-- On every measurable set `E`, `unitCubeBumpMeasure d E ≤ 2 * volume E`. -/
theorem unitCubeBumpMeasure_le_two_mul_volume (d : ℕ) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : MeasurableSet E) : unitCubeBumpMeasure d E ≤ 2 * volume E := by
  rw [unitCubeBumpMeasure_def, withDensity_apply _ hE]
  calc ∫⁻ x in E, ENNReal.ofReal (unitCubeBump d x) ∂volume
      ≤ ∫⁻ _x in E, (2 : ℝ≥0∞) ∂volume := setLIntegral_mono' hE fun x _ ↦
        (ENNReal.ofReal_le_ofReal (unitCubeBump_le_two d x)).trans_eq (ENNReal.ofReal_ofNat 2)
    _ = 2 * volume E := setLIntegral_const (s := E) (2 : ℝ≥0∞)

private lemma fourierMeasure_unitCubeBumpMeasure_eq_prod (d : ℕ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierMeasure (unitCubeBumpMeasure d) ξ = ∏ i : Fin d, bump1DFourier d (ξ i) := by
  rw [fourierMeasure_def, unitCubeBumpMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      (continuous_unitCubeBump d).measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hpoint : (fun x : EuclideanSpace ℝ (Fin d) ↦
      (ENNReal.ofReal (unitCubeBump d x)).toReal • expChar ξ x) =
      fun x ↦ ∏ i : Fin d,
        ((unitCubeBump1D d ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm x i) : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I) *
            ((ξ i * (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm x i : ℝ) : ℂ))) := by
    ext x
    rw [ENNReal.toReal_ofReal (unitCubeBump_nonneg d x), Complex.real_smul, unitCubeBump_def,
      expChar_def, PiLp.inner_apply, Complex.ofReal_prod, Finset.prod_mul_distrib]
    congr 1; rw [← Complex.exp_sum, ← Finset.mul_sum, Complex.ofReal_sum]
    congr 2; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [RCLike.inner_apply, conj_trivial]; simp [MeasurableEquiv.toLp_symm_apply]; ring
  rw [hpoint,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp'
      (g := fun y : Fin d → ℝ ↦ ∏ i : Fin d,
        ((unitCubeBump1D d (y i) : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ i * y i : ℝ) : ℂ))))]
  exact integral_fintype_prod_volume_eq_prod (E := fun _ : Fin d ↦ ℝ) fun i t ↦
    (unitCubeBump1D d t : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ i * t : ℝ) : ℂ))

private lemma integrable_prod_inv_one_add_sq (d : ℕ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, (1 + (ξ i) ^ 2)⁻¹) volume :=
  integrable_euclidean_prod integrable_inv_one_add_sq

private lemma integral_prod_inv_one_add_sq (d : ℕ) :
    ∫ ξ : EuclideanSpace ℝ (Fin d), (∏ i : Fin d, (1 + (ξ i) ^ 2)⁻¹) = Real.pi ^ d := by
  rw [integral_euclidean_prod (fun x : ℝ ↦ (1 + x ^ 2)⁻¹), integral_univ_inv_one_add_sq]

/-- Rapid Fourier tail decay of `unitCubeBumpMeasure d`: there exists `A₀ ≥ 1` such that for all
`A ≥ A₀`, `∫_{‖ξ‖ ≥ A} ‖fourierMeasure (unitCubeBumpMeasure d) ξ‖ ≤ (1 / 2) * (A ^ (4 * d))⁻¹`. -/
theorem exists_unitCubeBumpMeasure_fourier_tail_le (d : ℕ) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧
      ∀ A : ℝ, A₀ ≤ A →
        ∫ ξ : EuclideanSpace ℝ (Fin d) in {ξ | A ≤ ‖ξ‖},
          ‖fourierMeasure (unitCubeBumpMeasure d) ξ‖ ≤ (1 / 2 : ℝ) * (A ^ (4 * d))⁻¹ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, le_rfl, fun A hA ↦ ?_⟩
    have hemp : {ξ : EuclideanSpace ℝ (Fin 0) | A ≤ ‖ξ‖} = ∅ := by
      ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [Subsingleton.elim ξ 0, norm_zero]; linarith
    rw [hemp, setIntegral_empty]; norm_num
  obtain ⟨C, hC_ge1, hC_decay⟩ := exists_bump1DFourier_decay d (5 * d + 2)
  have hC_pos : 0 < C := by linarith
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  let A₀ : ℝ := max 1 (2 * (C ^ d * (Real.sqrt d) ^ (5 * d) * Real.pi ^ d))
  refine ⟨A₀, le_max_left _ _, fun A hA ↦ ?_⟩
  have hA_ge1 : 1 ≤ A := (le_max_left _ _).trans hA
  have hA_pos : 0 < A := by linarith
  let K : ℝ := C ^ d * (Real.sqrt d) ^ (5 * d) * (A ^ (5 * d))⁻¹
  have hK_nn : 0 ≤ K := by positivity
  have hpoint : ∀ ξ ∈ {ξ : EuclideanSpace ℝ (Fin d) | A ≤ ‖ξ‖},
      ‖fourierMeasure (unitCubeBumpMeasure d) ξ‖ ≤ K * ∏ i : Fin d, (1 + (ξ i) ^ 2)⁻¹ :=
    fun ξ hξ ↦ by
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin d ↦ |ξ i|)
      ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    have hnorm_le : ‖ξ‖ ≤ Real.sqrt d * |ξ i₀| := by
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin d, ‖ξ i‖ ^ 2 ≤ (d : ℝ) * |ξ i₀| ^ 2 := by
        calc ∑ i : Fin d, ‖ξ i‖ ^ 2
            ≤ ∑ _i : Fin d, |ξ i₀| ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hi₀_max i (Finset.mem_univ i)) 2
          _ = (d : ℝ) * |ξ i₀| ^ 2 := by simp
      exact (Real.sqrt_le_sqrt hsum).trans_eq
        (by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (abs_nonneg _)])
    have hcoord_ge : A / Real.sqrt d ≤ 1 + |ξ i₀| := by
      have : A / Real.sqrt d ≤ |ξ i₀| :=
        (div_le_iff₀' hsqrt_pos).mpr ((hξ : A ≤ ‖ξ‖).trans hnorm_le)
      linarith
    have hprod_split :
        ∏ i : Fin d, ((1 + |ξ i|) ^ (5 * d + 2))⁻¹ ≤
          ((1 + |ξ i₀|) ^ (5 * d))⁻¹ * ∏ i : Fin d, (1 + (ξ i) ^ 2)⁻¹ := by
      have hfac : ∀ i : Fin d, ((1 + |ξ i|) ^ (5 * d + 2))⁻¹ ≤
          ((1 + |ξ i|) ^ (5 * d))⁻¹ * (1 + (ξ i) ^ 2)⁻¹ := fun i ↦ by
        rw [pow_add, mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
          (by nlinarith [sq_abs (ξ i), abs_nonneg (ξ i)]))
          (inv_nonneg.mpr (pow_nonneg (by positivity) _))
      calc ∏ i : Fin d, ((1 + |ξ i|) ^ (5 * d + 2))⁻¹
          ≤ ∏ i : Fin d, (((1 + |ξ i|) ^ (5 * d))⁻¹ * (1 + (ξ i) ^ 2)⁻¹) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ inv_nonneg.mpr (pow_nonneg (by positivity) _))
              fun i _ ↦ hfac i
        _ = (∏ i : Fin d, ((1 + |ξ i|) ^ (5 * d))⁻¹) * ∏ i : Fin d, (1 + (ξ i) ^ 2)⁻¹ :=
            Finset.prod_mul_distrib
        _ ≤ ((1 + |ξ i₀|) ^ (5 * d))⁻¹ * ∏ i : Fin d, (1 + (ξ i) ^ 2)⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_
              (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (by positivity))
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
            exact mul_le_of_le_one_right (inv_nonneg.mpr (pow_nonneg (by positivity) _))
              (Finset.prod_le_one₀ (fun _ _ ↦ inv_nonneg.mpr (pow_nonneg (by positivity) _))
                fun i _ ↦ inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [abs_nonneg (ξ i)])))
    have hi₀_bound : ((1 + |ξ i₀|) ^ (5 * d))⁻¹ ≤ (Real.sqrt d) ^ (5 * d) * (A ^ (5 * d))⁻¹ := by
      have h1 := inv_anti₀ (pow_pos (div_pos hA_pos hsqrt_pos) (5 * d))
        (pow_le_pow_left₀ (div_nonneg hA_pos.le hsqrt_pos.le) hcoord_ge (5 * d))
      rwa [div_pow, inv_div, div_eq_mul_inv] at h1
    rw [fourierMeasure_unitCubeBumpMeasure_eq_prod, norm_prod]
    calc ∏ i : Fin d, ‖bump1DFourier d (ξ i)‖
        ≤ ∏ i : Fin d, (C * ((1 + |ξ i|) ^ (5 * d + 2))⁻¹) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hC_decay (ξ i)
      _ = C ^ d * ∏ i : Fin d, ((1 + |ξ i|) ^ (5 * d + 2))⁻¹ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ K * ∏ i : Fin d, (1 + (ξ i) ^ 2)⁻¹ := (mul_le_mul_of_nonneg_left
          (hprod_split.trans (mul_le_mul_of_nonneg_right hi₀_bound
            (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (by positivity))))
          (pow_nonneg hC_pos.le d)).trans_eq (by dsimp only [K]; ring)
  have hmeas_S : MeasurableSet {ξ : EuclideanSpace ℝ (Fin d) | A ≤ ‖ξ‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  have hint_dom := (integrable_prod_inv_one_add_sq d).const_mul K
  have hint_lhs : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ‖fourierMeasure (unitCubeBumpMeasure d) ξ‖) {ξ | A ≤ ‖ξ‖} volume :=
    hint_dom.integrableOn.mono'
      (continuous_fourierMeasure (unitCubeBumpMeasure d)).norm.aestronglyMeasurable
      ((ae_restrict_iff' hmeas_S).mpr (ae_of_all _ fun ξ hξ ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpoint ξ hξ))
  calc ∫ ξ in {ξ : EuclideanSpace ℝ (Fin d) | A ≤ ‖ξ‖},
          ‖fourierMeasure (unitCubeBumpMeasure d) ξ‖
      ≤ ∫ ξ : EuclideanSpace ℝ (Fin d), K * ∏ i : Fin d, (1 + (ξ i) ^ 2)⁻¹ :=
        (setIntegral_mono_on hint_lhs hint_dom.integrableOn hmeas_S hpoint).trans
          (setIntegral_le_integral hint_dom (ae_of_all _ fun ξ ↦
            mul_nonneg hK_nn (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (by positivity))))
    _ = K * Real.pi ^ d := by rw [integral_const_mul, integral_prod_inv_one_add_sq d]
    _ ≤ (1 / 2 : ℝ) * (A ^ (4 * d))⁻¹ := by
        have hnum : 2 * (C ^ d * (Real.sqrt d) ^ (5 * d) * Real.pi ^ d) ≤ A ^ d :=
          ((le_max_right _ _).trans hA).trans
            (by simpa only [pow_one] using pow_le_pow_right₀ hA_ge1 hd)
        have hsplit : (A ^ (5 * d))⁻¹ = (A ^ d)⁻¹ * (A ^ (4 * d))⁻¹ := by
          rw [show 5 * d = d + 4 * d by omega, pow_add, mul_inv]
        have hfrac : C ^ d * (Real.sqrt d) ^ (5 * d) * Real.pi ^ d * (A ^ d)⁻¹ ≤ 1 / 2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hA_pos d)]; linarith
        have hKeq : K * Real.pi ^ d =
            (C ^ d * (Real.sqrt d) ^ (5 * d) * Real.pi ^ d * (A ^ d)⁻¹) * (A ^ (4 * d))⁻¹ := by
          dsimp only [K]; rw [hsplit]; ring
        rw [hKeq]
        exact mul_le_mul_of_nonneg_right hfrac (inv_nonneg.mpr (pow_nonneg hA_pos.le _))

end UnitCubeBump

/-! ### 2. Sharp anisotropic Frostman corollary for `anisoSum n - 1 < s` -/

section ExactFrostman

/-- **Sharp anisotropic Frostman measure**: when `1 ≤ d`, `∀ i, 1 ≤ n i`, and
`anisoSum n - 1 < s`, every compact set `E` carries a finite Borel measure `ϑ` supported on `E`
with `anisoContent n s E ≤ ϑ Set.univ`, vanishing on every box frontier, and obeying the exact
unit-constant Frostman bound `ϑ (Q.toSet n) ≤ ENNReal.ofReal (Q.length ^ s)` for every
anisotropic dyadic box `Q`. -/
theorem exists_aniso_frostman_measure_exact_of_isCompact {d : ℕ} (hd : 1 ≤ d) {n : Fin d → ℕ}
    (hn : ∀ i, 1 ≤ n i) {s : ℝ} (hs : (anisoSum n : ℝ) - 1 < s)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E) :
    ∃ ϑ : Measure (EuclideanSpace ℝ (Fin d)),
      IsFiniteMeasure ϑ ∧
      ϑ Eᶜ = 0 ∧
      ϑ.support ⊆ E ∧
      anisoContent n s E ≤ ϑ Set.univ ∧
      (∀ q : AnisoBox d, ϑ (frontier (q.toSet n)) = 0) ∧
      (∀ Q : AnisoBox d, ϑ (Q.toSet n) ≤ ENNReal.ofReal (Q.length ^ s)) := by
  have hS1 : (1 : ℝ) ≤ (anisoSum n : ℝ) := by exact_mod_cast hd.trans (dim_le_anisoSum hn)
  obtain ⟨ϑ, hfin, hcompl, hsupp, hmass, hint, hbox3⟩ :=
    exists_aniso_frostman_measure_of_isCompact hd hn (by linarith) hE
  have hboxL : ∀ Q : AnisoBox d,
      ϑ (Q.toSet n) ≤ ENNReal.ofReal (((3 : ℝ) ^ d) * Q.length ^ s) := fun Q ↦
    (hbox3 Q).trans_eq (by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat 3])
  have hfront := anisoBox_frontier_null_of_frostman hd hn hs (by positivity) ϑ hboxL
  refine ⟨ϑ, hfin, hcompl, hsupp, hmass, hfront, fun Q ↦ ?_⟩
  have hsub : Q.toSet n ⊆ interior (Q.toSet n) ∪ frontier (Q.toSet n) := fun x hx ↦ by
    by_cases h : x ∈ interior (Q.toSet n)
    · exact Or.inl h
    · exact Or.inr ⟨subset_closure hx, h⟩
  exact ((measure_mono hsub).trans ((measure_union_le _ _).trans_eq
    (by rw [hfront Q, add_zero]))).trans (hint Q)

end ExactFrostman

/-! ### 3. High-density box and moderate-density descendants -/

section DensitySelection

private lemma biUnion_countable_le_tsum {α ι : Type*} (μ : Set α → ℝ≥0∞)
    (hmono : ∀ {A B}, A ⊆ B → μ A ≤ μ B) (hempty : μ ∅ = 0)
    (hiUnion : ∀ E : ℕ → Set α, μ (⋃ k, E k) ≤ ∑' k, μ (E k))
    (C : Set ι) [Countable C] (F : ι → Set α) :
    μ (⋃ i ∈ C, F i) ≤ ∑' i : C, μ (F i.1) := by
  classical
  obtain ⟨emb, hemb⟩ := Countable.exists_injective_nat C
  let E : ℕ → Set α := fun k ↦ if h : ∃ i : C, emb i = k then F (Classical.choose h).1 else ∅
  have hsub : (⋃ i ∈ C, F i) ⊆ ⋃ k : ℕ, E k := fun x hx ↦ by
    obtain ⟨i, hiC, hxi⟩ := mem_iUnion₂.mp hx; let p : C := ⟨i, hiC⟩
    refine mem_iUnion.mpr ⟨emb p, ?_⟩
    have hex : ∃ q : C, emb q = emb p := ⟨p, rfl⟩
    dsimp only [E]; rw [dite_eq_left hex, hemb (Classical.choose_spec hex)]; exact hxi
  have htsum : (∑' k : ℕ, μ (E k)) = ∑' i : C, μ (F i.1) := by
    have hsupp : Function.support (fun k ↦ μ (E k)) ⊆ range emb := fun k hk ↦ by
      rw [Function.mem_support] at hk; by_contra hnot
      have hEk : E k = ∅ := by dsimp only [E]; exact dite_eq_right fun h ↦ hnot h
      exact hk (by rw [hEk, hempty])
    rw [← Function.Injective.tsum_eq hemb hsupp]
    refine tsum_congr fun p ↦ ?_
    have hex : ∃ q : C, emb q = emb p := ⟨p, rfl⟩
    dsimp only [E]; rw [dite_eq_left hex, hemb (Classical.choose_spec hex)]
  exact (hmono hsub).trans ((hiUnion E).trans_eq htsum)

/-- **High-density anisotropic box lemma**: for `J : ℤ`, `0 ≤ s`, compact `K'` with
`0 < anisoContent n s K'`, and `δ ∈ (0, 1)`, there exists an anisotropic box `Q` of level
`J ≤ Q.level` such that
`ENNReal.ofReal ((1 - δ) * Q.length ^ s) ≤ anisoContent n s (K' ∩ Q.toSet n)`. -/
theorem exists_anisoBox_high_density {d : ℕ} (n : Fin d → ℕ) (J : ℤ) {s : ℝ} (hs : 0 ≤ s)
    {K' : Set (EuclideanSpace ℝ (Fin d))} (hK' : IsCompact K') (hpos : 0 < anisoContent n s K')
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ Q : AnisoBox d, J ≤ Q.level ∧
      ENNReal.ofReal ((1 - δ) * Q.length ^ s) ≤ anisoContent n s (K' ∩ Q.toSet n) := by
  by_contra hno; push Not at hno
  set H : ℝ≥0∞ := anisoContentFrom n J s K'
  have hH_pos : 0 < H := hpos.trans_le (anisoContent_le_anisoContentFrom n J s K')
  have hH_lt_top : H < ⊤ := anisoContentFrom_lt_top_of_isBounded n J s hK'.isBounded
  have hHr_pos : 0 < H.toReal := ENNReal.toReal_pos hH_pos.ne' hH_lt_top.ne
  let c : ℝ := (δ / 2) * H.toReal
  have hc_pos : 0 < c := by dsimp only [c]; nlinarith [hδ.1]
  have hlt : H < H + ENNReal.ofReal c :=
    ENNReal.lt_add_right hH_lt_top.ne (ENNReal.ofReal_pos.mpr hc_pos).ne'
  rw [show H = ⨅ (C : Set (AnisoBox d)) (_ : ∀ Q ∈ C, J ≤ Q.level)
      (_ : K' ⊆ ⋃ Q ∈ C, Q.toSet n), ∑' Q : C, ENNReal.ofReal (Q.1.length ^ s) from rfl,
    iInf_lt_iff] at hlt
  obtain ⟨C, hlt⟩ := hlt
  rw [iInf_lt_iff] at hlt; obtain ⟨hClev, hlt⟩ := hlt
  rw [iInf_lt_iff] at hlt; obtain ⟨hCcov, hCsum⟩ := hlt
  have hK'_sub : K' ⊆ ⋃ Q ∈ C, (K' ∩ Q.toSet n) := fun x hx ↦ by
    obtain ⟨Q, hQC, hxQ⟩ := mem_iUnion₂.mp (hCcov hx); exact mem_iUnion₂.mpr ⟨Q, hQC, hx, hxQ⟩
  have h1d_nn : 0 ≤ 1 - δ := by linarith [hδ.2]
  have hcontra : H < H := by
    calc H ≤ anisoContentFrom n J s (⋃ Q ∈ C, (K' ∩ Q.toSet n)) := anisoContentFrom_mono hK'_sub
      _ ≤ ∑' Q : C, anisoContentFrom n J s (K' ∩ Q.1.toSet n) :=
          biUnion_countable_le_tsum (anisoContentFrom n J s) anisoContentFrom_mono
            (anisoContentFrom_empty n J s) (anisoContentFrom_iUnion_le n J s) C
            fun Q ↦ K' ∩ Q.toSet n
      _ ≤ ∑' Q : C, ENNReal.ofReal (1 - δ) * ENNReal.ofReal (Q.1.length ^ s) := by
          refine tsum_le_tsum fun Q ↦ ?_
          rw [← anisoContent_eq_anisoContentFrom_of_subset_box hs (hClev Q.1 Q.2)
            inter_subset_right, ← ENNReal.ofReal_mul h1d_nn]
          exact (hno Q.1 (hClev Q.1 Q.2)).le
      _ = ENNReal.ofReal (1 - δ) * ∑' Q : C, ENNReal.ofReal (Q.1.length ^ s) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (1 - δ) * (H + ENNReal.ofReal c) := mul_le_mul_right hCsum.le _
      _ = ENNReal.ofReal ((1 - δ) * (H.toReal + c)) := by
          conv_lhs => rw [← ENNReal.ofReal_toReal hH_lt_top.ne]
          rw [← ENNReal.ofReal_add hHr_pos.le hc_pos.le, ← ENNReal.ofReal_mul h1d_nn]
      _ < ENNReal.ofReal H.toReal := (ENNReal.ofReal_lt_ofReal_iff hHr_pos).mpr (by
          have hδH : 0 < δ * H.toReal := mul_pos hδ.1 hHr_pos
          dsimp only [c]; nlinarith [hδ.1, hδ.2])
      _ = H := ENNReal.ofReal_toReal hH_lt_top.ne
  exact lt_irrefl H hcontra

private lemma descendant_length_rpow {d : ℕ} {n : Fin d → ℕ} {Q q : AnisoBox d} {T : ℕ}
    (hq : q ∈ Q.descendants n T) (s : ℝ) :
    q.length ^ s = (2 : ℝ) ^ (-(T : ℝ) * s) * Q.length ^ s := by
  have hl : q.level = Q.level + (T : ℤ) := (AnisoBox.mem_descendants_iff.mp hq).1
  rw [AnisoBox.length_def, AnisoBox.length_def, hl, ← Real.rpow_intCast, ← Real.rpow_intCast,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
  congr 1; push_cast; ring

/-- **Moderate density on all `T`-th generation descendants**: if `Q` satisfies the high-density
bound with margin `δ = 2 ^ (-anisoSum n * T - 2)`, `1 ≤ T`, `anisoSum n ≤ d * N`,
`anisoSum n - N * ε < s ≤ anisoSum n`, and `2 ^ (ε * N * T) ≤ 1 + 2 ^ (-d * N * T - 2)`, then
every `q ∈ Q.descendants n T` satisfies
`ENNReal.ofReal ((1 / 2) * q.length ^ s) ≤ anisoContent n s (K' ∩ q.toSet n)`. -/
theorem anisoContent_inter_descendant_ge_half {d N T : ℕ} {n : Fin d → ℕ} {Q : AnisoBox d}
    {s ε : ℝ} {K' : Set (EuclideanSpace ℝ (Fin d))}
    (hT : 1 ≤ T) (hS_le : anisoSum n ≤ d * N)
    (hs_lo : (anisoSum n : ℝ) - (N : ℝ) * ε < s) (hs_hi : s ≤ (anisoSum n : ℝ))
    (hε : (2 : ℝ) ^ (ε * (N : ℝ) * (T : ℝ)) ≤
      1 + (2 : ℝ) ^ (-((d * N : ℕ) : ℝ) * (T : ℝ) - 2))
    (hQ : ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(anisoSum n : ℝ) * (T : ℝ) - 2)) * Q.length ^ s) ≤
      anisoContent n s (K' ∩ Q.toSet n))
    {q : AnisoBox d} (hq : q ∈ Q.descendants n T) :
    ENNReal.ofReal ((1 / 2 : ℝ) * q.length ^ s) ≤ anisoContent n s (K' ∩ q.toSet n) := by
  by_contra hlt; push Not at hlt
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  let L : ℝ := (2 : ℝ) ^ (-(T : ℝ) * s) * Q.length ^ s
  have hL_nn : 0 ≤ L := mul_nonneg (Real.rpow_nonneg zero_le_two _)
    (Real.rpow_nonneg Q.length_pos.le _)
  have hsum_le : anisoContent n s (K' ∩ Q.toSet n) ≤
      anisoContent n s (K' ∩ q.toSet n) +
        ∑ r ∈ (Q.descendants n T).erase q, anisoContent n s (K' ∩ r.toSet n) := by
    rw [Finset.add_sum_erase (Q.descendants n T) (fun r ↦ anisoContent n s (K' ∩ r.toSet n)) hq,
      show K' ∩ Q.toSet n = ⋃ r ∈ (Q.descendants n T : Set (AnisoBox d)), (K' ∩ r.toSet n) by
        rw [← AnisoBox.biUnion_descendants n Q T, Set.inter_iUnion₂]; rfl]
    refine (biUnion_countable_le_tsum (anisoContent n s) anisoContent_mono
      (anisoContent_empty n s) (anisoContent_iUnion_le n s) (Q.descendants n T : Set (AnisoBox d))
      fun r ↦ K' ∩ r.toSet n).trans_eq ?_
    rw [tsum_fintype]
    exact Finset.sum_coe_sort (Q.descendants n T) (fun r ↦ anisoContent n s (K' ∩ r.toSet n))
  have hrest_le :
      (∑ r ∈ (Q.descendants n T).erase q, anisoContent n s (K' ∩ r.toSet n)) ≤
        (((Q.descendants n T).card - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal L := by
    calc ∑ r ∈ (Q.descendants n T).erase q, anisoContent n s (K' ∩ r.toSet n)
        ≤ ∑ _r ∈ (Q.descendants n T).erase q, ENNReal.ofReal L := Finset.sum_le_sum fun r hr ↦
          (anisoContent_le_of_subset_toSet inter_subset_right).trans_eq
            (by rw [descendant_length_rpow (Finset.mem_of_mem_erase hr) s])
      _ = (((Q.descendants n T).card - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal L := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hq, nsmul_eq_mul]
  have hrest_ne_top :
      (∑ r ∈ (Q.descendants n T).erase q, anisoContent n s (K' ∩ r.toSet n)) ≠ ⊤ :=
    (hrest_le.trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top)).ne
  have hstrict :
      anisoContent n s (K' ∩ Q.toSet n) <
        ENNReal.ofReal ((1 / 2 : ℝ) * L) +
          (((Q.descendants n T).card - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal L := by
    rw [descendant_length_rpow hq s] at hlt
    exact hsum_le.trans_lt (ENNReal.add_lt_add_of_lt_of_le hrest_ne_top hlt hrest_le)
  have hrhs_eq :
      ENNReal.ofReal ((1 / 2 : ℝ) * L) +
          (((Q.descendants n T).card - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal L =
        ENNReal.ofReal ((((2 : ℝ) ^ ((anisoSum n : ℝ) * (T : ℝ)) - 1 / 2) *
          (2 : ℝ) ^ (-(T : ℝ) * s)) * Q.length ^ s) := by
    rw [AnisoBox.card_descendants, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) hL_nn) (mul_nonneg (Nat.cast_nonneg _) hL_nn)]
    congr 1; rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have h2pow : (2 : ℝ) ^ (T * anisoSum n) = (2 : ℝ) ^ ((anisoSum n : ℝ) * (T : ℝ)) := by
      rw [← Real.rpow_natCast, Nat.cast_mul, mul_comm]
    rw [h2pow]; dsimp only [L]; ring
  have hterm1 : (2 : ℝ) ^ ((anisoSum n : ℝ) * (T : ℝ)) * (2 : ℝ) ^ (-(T : ℝ) * s) <
      1 + (2 : ℝ) ^ (-(anisoSum n : ℝ) * (T : ℝ) - 2) := by
    rw [← Real.rpow_add two_pos,
      show (anisoSum n : ℝ) * (T : ℝ) + -(T : ℝ) * s = ((anisoSum n : ℝ) - s) * (T : ℝ) by ring]
    have hlt1 := (Real.rpow_lt_rpow_of_exponent_lt one_lt_two
      (mul_lt_mul_of_pos_right (by linarith : (anisoSum n : ℝ) - s < ε * (N : ℝ))
        hT_pos)).trans_le hε
    have hS_real : (anisoSum n : ℝ) ≤ ((d * N : ℕ) : ℝ) := by exact_mod_cast hS_le
    linarith [Real.rpow_le_rpow_of_exponent_le one_le_two
      (by nlinarith : -((d * N : ℕ) : ℝ) * (T : ℝ) - 2 ≤ -(anisoSum n : ℝ) * (T : ℝ) - 2)]
  have hterm2 : 2 * (2 : ℝ) ^ (-(anisoSum n : ℝ) * (T : ℝ) - 2) ≤
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-(T : ℝ) * s) := by
    have h1 := Real.rpow_le_rpow_of_exponent_le one_le_two
      (by nlinarith : -(anisoSum n : ℝ) * (T : ℝ) ≤ -(T : ℝ) * s)
    have h2 : 2 * (2 : ℝ) ^ (-(anisoSum n : ℝ) * (T : ℝ) - 2) =
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-(anisoSum n : ℝ) * (T : ℝ)) := by
      rw [show -(anisoSum n : ℝ) * (T : ℝ) - 2 = -(anisoSum n : ℝ) * (T : ℝ) + (-2 : ℝ) by ring,
        Real.rpow_add two_pos, show (2 : ℝ) ^ (-2 : ℝ) = (1 / 4 : ℝ) by norm_num]; ring
    linarith
  refine not_le_of_gt (hQ.trans_lt (hrhs_eq ▸ hstrict)) (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg Q.length_pos.le s)))
  linarith [sub_mul ((2 : ℝ) ^ ((anisoSum n : ℝ) * (T : ℝ))) (1 / 2 : ℝ) ((2 : ℝ) ^ (-(T : ℝ) * s))]

end DensitySelection

/-! ### 4. Main measure construction (Proposition 2.4) -/

section MeasureConstruction

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]
private lemma mem_descendants_of_toSet_subset {d : ℕ} (n : Fin d → ℕ) {Q R : AnisoBox d} {T : ℕ}
    (hlev : R.level = Q.level + (T : ℤ)) (hsub : R.toSet n ⊆ Q.toSet n) :
    R ∈ Q.descendants n T := by
  obtain ⟨x, hxR⟩ := R.nonempty_toSet n
  have hanc : R.ancestor n Q.level = Q :=
    AnisoBox.eq_of_level_eq_of_mem rfl (R.toSet_subset_ancestor n (by omega) hxR) (hsub hxR)
  refine AnisoBox.mem_descendants_iff.mpr ⟨hlev, fun i ↦ ?_⟩
  have hi := congrArg (fun B : AnisoBox d ↦ B.coord i) hanc
  simp only [AnisoBox.ancestor_def, hlev, add_sub_cancel_left, Int.toNat_natCast] at hi
  have h2pos : (0 : ℤ) < (2 : ℤ) ^ (n i * T) := by positivity
  have hrem := Int.emod_add_mul_ediv (R.coord i) ((2 : ℤ) ^ (n i * T))
  rw [hi] at hrem
  exact ⟨by nlinarith [Int.emod_nonneg (R.coord i) h2pos.ne'],
    by nlinarith [Int.emod_lt_of_pos (R.coord i) h2pos]⟩
private lemma norm_exp_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Complex.I)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (Complex.I * f t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I t := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
        (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    have h2 : HasDerivAt f (f t * Complex.I) t := h1.cexp
    simpa only [mul_comm] using h2
  simpa only [one_mul, Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (s := Set.univ) (f := f) (C := 1) (fun t _ ↦ (hf_deriv t).differentiableAt)
    (fun t _ ↦ by
      rw [(hf_deriv t).deriv, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I])
    convex_univ (mem_univ b) (mem_univ a)
private lemma norm_expChar_sub_le {d : ℕ} (ξ x y : EuclideanSpace ℝ (Fin d)) :
    ‖expChar ξ x - expChar ξ y‖ ≤ 2 * Real.pi * ‖ξ‖ * ‖x - y‖ := by
  have heq : ∀ z : EuclideanSpace ℝ (Fin d),
      expChar ξ z = Complex.exp (((-(2 * Real.pi * ⟪ξ, z⟫_ℝ) : ℝ) : ℂ) * Complex.I) := fun z ↦ by
    rw [expChar_def]; congr 1; push_cast; ring
  rw [heq x, heq y]
  calc ‖Complex.exp (((-(2 * Real.pi * ⟪ξ, x⟫_ℝ) : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((-(2 * Real.pi * ⟪ξ, y⟫_ℝ) : ℝ) : ℂ) * Complex.I)‖
      ≤ |-(2 * Real.pi * ⟪ξ, x⟫_ℝ) - -(2 * Real.pi * ⟪ξ, y⟫_ℝ)| := norm_exp_I_sub_le _ _
    _ = 2 * Real.pi * |⟪ξ, x - y⟫_ℝ| := by
        rw [show -(2 * Real.pi * ⟪ξ, x⟫_ℝ) - -(2 * Real.pi * ⟪ξ, y⟫_ℝ) =
            -(2 * Real.pi) * ⟪ξ, x - y⟫_ℝ by rw [inner_sub_right]; ring,
          abs_mul, abs_neg, abs_of_pos (by positivity)]
    _ ≤ 2 * Real.pi * ‖ξ‖ * ‖x - y‖ :=
        (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ξ (x - y)) (by positivity)).trans_eq
          (by ring)
private lemma norm_sub_center_le_of_mem_descendant {d T : ℕ} {n : Fin d → ℕ}
    (hn : ∀ i, 1 ≤ n i) {R : AnisoBox d} (hR_lev : R.level = (T : ℤ))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ R.toSet n) :
    ‖x - R.center n‖ ≤ Real.sqrt d * (2 : ℝ) ^ (-(T : ℤ)) := by
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (-(T : ℤ)) := by positivity
  have h2_le1 : (2 : ℝ) ^ (-(T : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin d, ‖(x - R.center n) i‖ ^ 2 ≤ (d : ℝ) * ((2 : ℝ) ^ (-(T : ℤ))) ^ 2 := by
    calc ∑ i : Fin d, ‖(x - R.center n) i‖ ^ 2
        ≤ ∑ _i : Fin d, ((2 : ℝ) ^ (-(T : ℤ))) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hxi := hx i
          have hs_le : R.sideLen n i ≤ (2 : ℝ) ^ (-(T : ℤ)) := by
            rw [R.sideLen_eq_length_pow n, AnisoBox.length_def, hR_lev]
            simpa only [pow_one] using pow_le_pow_of_le_one h2_pos.le h2_le1 (hn i)
          rw [PiLp.sub_apply, AnisoBox.center_apply, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
            ⟨by linarith [hxi.1, R.sideLen_pos n i], by linarith [hxi.2, R.sideLen_pos n i]⟩) 2
      _ = (d : ℝ) * ((2 : ℝ) ^ (-(T : ℤ))) ^ 2 := by simp
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq h2_pos.le])
private lemma exists_compact_subset_dimH_gt {d : ℕ} {ε : ℝ} (hε_lt : ε < (d : ℝ))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_meas : MeasurableSet K)
    (hdim : ENNReal.ofReal ((d : ℝ) - ε) < dimH K) :
    ∃ K' : Set (EuclideanSpace ℝ (Fin d)), IsCompact K' ∧ K' ⊆ K ∧
      (d : ℝ) - ε < (dimH K').toReal := by
  have hlt_toReal : (d : ℝ) - ε < (dimH K).toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) (Real.dimH_ne_top K)).mp hdim
  let α : ℝ := ((d : ℝ) - ε + (dimH K).toReal) / 2
  have hα_nn : 0 ≤ α := by dsimp only [α]; linarith
  let αNN : ℝ≥0 := ⟨α, hα_nn⟩
  have hα_lt_dim : (αNN : ℝ≥0∞) < dimH K := by
    have h := (ENNReal.ofReal_lt_iff_lt_toReal hα_nn (Real.dimH_ne_top K)).mpr
      (by dsimp only [α]; linarith)
    rwa [ENNReal.ofReal_eq_coe_nnreal hα_nn] at h
  have hH_pos : (0 : ℝ≥0∞) < μH[α] K := by
    change (0 : ℝ≥0∞) < μH[(αNN : ℝ)] K
    rw [hausdorffMeasure_of_lt_dimH hα_lt_dim]; exact ENNReal.zero_lt_top
  obtain ⟨K', hK'_comp, hK'_sub, hK'_pos⟩ :=
    exists_isCompact_subset_hausdorffMeasure_pos_of_analyticSet hα_nn hK_meas.analyticSet hH_pos
  have hα_le_dim' : (αNN : ℝ≥0∞) ≤ dimH K' := by
    by_contra hlt; push Not at hlt
    change (0 : ℝ≥0∞) < μH[(αNN : ℝ)] K' at hK'_pos
    exact hK'_pos.ne' (hausdorffMeasure_of_dimH_lt hlt)
  have hα_le_toReal : α ≤ (dimH K').toReal := by
    have h := ENNReal.toReal_mono (Real.dimH_ne_top K') hα_le_dim'
    rw [ENNReal.coe_toReal] at h; exact h
  have hα_gt : (d : ℝ) - ε < α := by dsimp only [α]; linarith
  exact ⟨K', hK'_comp, hK'_sub, hα_gt.trans_le hα_le_toReal⟩
private lemma zeroBox_toSet_eq_halfOpenUnitCube {d : ℕ} (n : Fin d → ℕ) :
    (AnisoBox.mk (d := d) 0 0).toSet n = halfOpenUnitCube d := by
  ext x; simp [AnisoBox.mem_toSet_iff, mem_halfOpenUnitCube_iff, AnisoBox.origin_apply,
    AnisoBox.sideLen_def]
private lemma unrescaleBox_mem_descendants {d T : ℕ} (n : Fin d → ℕ) (Q : AnisoBox d)
    {R : AnisoBox d} (hR : R ∈ (AnisoBox.mk (d := d) 0 0).descendants n T) :
    Q.unrescaleBox n R ∈ Q.descendants n T := by
  rw [AnisoBox.mem_descendants_iff] at hR ⊢
  refine ⟨by simp [AnisoBox.unrescaleBox_level, hR.1], fun i ↦ ?_⟩
  have hRi := hR.2 i; simp only [Pi.zero_apply, zero_mul, zero_add, one_mul] at hRi
  simp only [AnisoBox.unrescaleBox_def, hR.1, zero_add, Int.toNat_natCast]
  exact ⟨by linarith [hRi.1], by nlinarith [hRi.2]⟩
private lemma exists_weighted_measure_on_high_density_box {d T : ℕ} (hd : 1 ≤ d)
    {n : Fin d → ℕ} (hn : ∀ i, 1 ≤ n i) {s : ℝ}
    (hs_gt : (anisoSum n : ℝ) - 1 < s) (hs_hi : s ≤ (anisoSum n : ℝ))
    {K' : Set (EuclideanSpace ℝ (Fin d))} (hK'_comp : IsCompact K') {Q : AnisoBox d}
    (hdesc : ∀ q ∈ Q.descendants n T,
      ENNReal.ofReal ((1 / 2 : ℝ) * q.length ^ s) ≤ anisoContent n s (K' ∩ q.toSet n)) :
    ∃ ν : Measure (EuclideanSpace ℝ (Fin d)),
      IsFiniteMeasure ν ∧
      ν.support ⊆ K' ∩ closure (Q.toSet n) ∧
      ν (Q.toSet n) = ENNReal.ofReal (Q.length ^ s) ∧
      (∀ R : AnisoBox d, ν (R.toSet n) ≤ ENNReal.ofReal (4 * R.length ^ s)) ∧
      (∀ R ∈ (AnisoBox.mk (d := d) 0 0).descendants n T,
        anisoBlowUp n Q ν (R.toSet n) = unitCubeBumpMeasure d (R.toSet n)) := by
  classical
  have hS1 : (1 : ℝ) ≤ (anisoSum n : ℝ) := by exact_mod_cast hd.trans (dim_le_anisoSum hn)
  have hs0 : 0 ≤ s := by linarith
  choose ϑ hϑ_fin hϑ_compl _ hϑ_mass hϑ_front hϑ_box using fun q : AnisoBox d ↦
    exists_aniso_frostman_measure_exact_of_isCompact hd hn hs_gt
      (hK'_comp.inter_right (isClosed_closure (s := q.toSet n)))
  have hϑ_q_compl : ∀ q : AnisoBox d, ϑ q (q.toSet n)ᶜ = 0 := fun q ↦ by
    have hsub : (q.toSet n)ᶜ ⊆ (K' ∩ closure (q.toSet n))ᶜ ∪ frontier (q.toSet n) := fun x hx ↦
      if hm : x ∈ K' ∩ closure (q.toSet n) then Or.inr ⟨hm.2, fun h ↦ hx (interior_subset h)⟩
      else Or.inl hm
    exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans
      ((measure_union_le _ _).trans_eq (by rw [hϑ_compl q, hϑ_front q q, add_zero])))
  have hϑ_q_eq_univ : ∀ q : AnisoBox d, ϑ q (q.toSet n) = ϑ q Set.univ := fun q ↦ by
    have hadd := measure_add_measure_compl (μ := ϑ q) (q.measurableSet_toSet n)
    rwa [hϑ_q_compl q, add_zero] at hadd
  have hϑ_mass_ge : ∀ q ∈ Q.descendants n T,
      ENNReal.ofReal ((1 / 2 : ℝ) * q.length ^ s) ≤ ϑ q Set.univ := fun q hq ↦
    (hdesc q hq).trans ((anisoContent_mono (inter_subset_inter_right K' subset_closure)).trans
      (hϑ_mass q))
  have hϑ_pos : ∀ q ∈ Q.descendants n T, 0 < ϑ q Set.univ := fun q hq ↦
    (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) (Real.rpow_pos_of_pos q.length_pos s))).trans_le
      (hϑ_mass_ge q hq)
  let w : AnisoBox d → ℝ≥0∞ := fun q ↦ unitCubeBumpMeasure d (Q.rescale n '' q.toSet n)
  let scale : AnisoBox d → ℝ≥0∞ := fun q ↦ w q * ENNReal.ofReal (Q.length ^ s) / ϑ q Set.univ
  let νq : AnisoBox d → Measure (EuclideanSpace ℝ (Fin d)) := fun q ↦ scale q • ϑ q
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := ∑ q ∈ Q.descendants n T, νq q
  have hw_le : ∀ q ∈ Q.descendants n T,
      w q ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ (-(anisoSum n : ℝ) * (T : ℝ))) := fun q hq ↦ by
    have hql : Q.level ≤ q.level := by rw [(AnisoBox.mem_descendants_iff.mp hq).1]; omega
    have hlev : (Q.rescaleBox n q).level = (T : ℤ) := by
      rw [AnisoBox.rescaleBox_level, (AnisoBox.mem_descendants_iff.mp hq).1]; omega
    dsimp only [w]; rw [Q.rescale_image_toSet_box n hql]
    have h2v := unitCubeBumpMeasure_le_two_mul_volume d ((Q.rescaleBox n q).measurableSet_toSet n)
    refine h2v.trans (le_of_eq ?_)
    rw [AnisoBox.volume_toSet, hlev, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul zero_le_two, ← Real.rpow_intCast]
    congr 1; congr 1; congr 1; push_cast; ring
  have hw_mul_le : ∀ q ∈ Q.descendants n T,
      w q * ENNReal.ofReal (Q.length ^ s) ≤
        ENNReal.ofReal (2 * (2 : ℝ) ^ (-(anisoSum n : ℝ) * (T : ℝ)) * Q.length ^ s) := fun q hq ↦
    (mul_le_mul_left (hw_le q hq) _).trans_eq (by rw [← ENNReal.ofReal_mul (by positivity)])
  have hscale_le : ∀ q ∈ Q.descendants n T, scale q ≤ 4 := fun q hq ↦ by
    refine ENNReal.div_le_of_le_mul ((hw_mul_le q hq).trans ?_)
    calc ENNReal.ofReal (2 * (2 : ℝ) ^ (-(anisoSum n : ℝ) * (T : ℝ)) * Q.length ^ s)
        ≤ ENNReal.ofReal (4 * ((1 / 2 : ℝ) * q.length ^ s)) := ENNReal.ofReal_le_ofReal (by
          rw [descendant_length_rpow hq s]
          have hpow := Real.rpow_le_rpow_of_exponent_le one_le_two
            (by nlinarith : -(anisoSum n : ℝ) * (T : ℝ) ≤ -(T : ℝ) * s)
          nlinarith [Real.rpow_pos_of_pos Q.length_pos s])
      _ = 4 * ENNReal.ofReal ((1 / 2 : ℝ) * q.length ^ s) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat 4]
      _ ≤ 4 * ϑ q Set.univ := mul_le_mul_right (hϑ_mass_ge q hq) 4
  have hνq_univ : ∀ q ∈ Q.descendants n T,
      νq q Set.univ = w q * ENNReal.ofReal (Q.length ^ s) := fun q hq ↦ by
    dsimp only [νq, scale]; rw [smul_apply, smul_eq_mul]
    have := hϑ_fin q
    exact ENNReal.div_mul_cancel (hϑ_pos q hq).ne' (measure_ne_top (ϑ q) Set.univ)
  have hνq_compl : ∀ q : AnisoBox d, νq q (q.toSet n)ᶜ = 0 := fun q ↦ by
    dsimp only [νq]; rw [smul_apply, smul_eq_mul, hϑ_q_compl q, mul_zero]
  have hsum_w : ∑ q ∈ Q.descendants n T, w q = 1 := by
    have hdisj : (Q.descendants n T : Set (AnisoBox d)).PairwiseDisjoint
        (fun q ↦ Q.rescale n '' q.toSet n) := fun q₁ hq₁ q₂ hq₂ hne ↦
      Set.disjoint_left.mpr fun _ ⟨x, hx₁, hxr⟩ ⟨y, hx₂, hyr⟩ ↦ Set.disjoint_left.mp
        (AnisoBox.pairwiseDisjoint_descendants n Q T hq₁ hq₂ hne) hx₁
        ((Q.rescale n).injective (hxr.trans hyr.symm) ▸ hx₂)
    have hmeas : ∀ q ∈ Q.descendants n T, MeasurableSet (Q.rescale n '' q.toSet n) := fun q hq ↦ by
      have hql : Q.level ≤ q.level := by rw [(AnisoBox.mem_descendants_iff.mp hq).1]; omega
      rw [Q.rescale_image_toSet_box n hql]; exact (Q.rescaleBox n q).measurableSet_toSet n
    rw [← measure_biUnion_finset hdisj hmeas, ← Set.image_iUnion₂, AnisoBox.biUnion_descendants,
      Q.rescale_image_toSet n]
    have hadd := measure_add_measure_compl (μ := unitCubeBumpMeasure d)
      (measurableSet_halfOpenUnitCube d)
    rwa [unitCubeBumpMeasure_compl_halfOpenUnitCube d, add_zero, measure_univ] at hadd
  have hν_univ : ν Set.univ = ENNReal.ofReal (Q.length ^ s) := by
    dsimp only [ν]; rw [finset_sum_measure_apply, Finset.sum_congr rfl hνq_univ,
      ← Finset.sum_mul, hsum_w, one_mul]
  have hν_fin : IsFiniteMeasure ν := ⟨by rw [hν_univ]; exact ENNReal.ofReal_lt_top⟩
  have hν_Q : ν (Q.toSet n) = ENNReal.ofReal (Q.length ^ s) := by
    have hcompl : ν (Q.toSet n)ᶜ = 0 := by
      dsimp only [ν]; rw [finset_sum_measure_apply]
      exact Finset.sum_eq_zero fun q hq ↦ measure_mono_null
        (Set.compl_subset_compl.mpr (AnisoBox.toSet_subset_of_mem_descendants hq)) (hνq_compl q)
    have hadd := measure_add_measure_compl (μ := ν) (Q.measurableSet_toSet n)
    rwa [hcompl, add_zero, hν_univ] at hadd
  have hν_supp : ν.support ⊆ K' ∩ closure (Q.toSet n) := by
    refine Measure.support_subset_of_isClosed (hK'_comp.isClosed.inter isClosed_closure) ?_
    rw [mem_ae_iff]; dsimp only [ν]; rw [finset_sum_measure_apply]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hsub : (K' ∩ closure (Q.toSet n))ᶜ ⊆ (K' ∩ closure (q.toSet n))ᶜ :=
      Set.compl_subset_compl.mpr (inter_subset_inter_right K'
        (closure_mono (AnisoBox.toSet_subset_of_mem_descendants hq)))
    dsimp only [νq]; rw [smul_apply, smul_eq_mul, measure_mono_null hsub (hϑ_compl q), mul_zero]
  have hν_frost : ∀ R : AnisoBox d, ν (R.toSet n) ≤ ENNReal.ofReal (4 * R.length ^ s) := fun R ↦ by
    by_cases hcase1 : Q.level + (T : ℤ) ≤ R.level
    · let A : Finset (AnisoBox d) :=
        (Q.descendants n T).filter fun q ↦ (q.toSet n ∩ R.toSet n).Nonempty
      have hA_card : A.card ≤ 1 := Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ ↦ by
        obtain ⟨hq₁D, hne₁⟩ := Finset.mem_filter.mp hq₁
        obtain ⟨hq₂D, hne₂⟩ := Finset.mem_filter.mp hq₂
        have hl₁ := (AnisoBox.mem_descendants_iff.mp hq₁D).1
        have hl₂ := (AnisoBox.mem_descendants_iff.mp hq₂D).1
        have hsub₁ := (AnisoBox.disjoint_or_subset n (hl₁.symm ▸ hcase1)).resolve_left fun hd' ↦
          Set.not_nonempty_iff_eq_empty.mpr (Set.disjoint_iff_inter_eq_empty.mp hd') hne₁
        have hsub₂ := (AnisoBox.disjoint_or_subset n (hl₂.symm ▸ hcase1)).resolve_left fun hd' ↦
          Set.not_nonempty_iff_eq_empty.mpr (Set.disjoint_iff_inter_eq_empty.mp hd') hne₂
        obtain ⟨x, hxR⟩ := R.nonempty_toSet n
        exact AnisoBox.eq_of_level_eq_of_mem (hl₁.trans hl₂.symm) (hsub₁ hxR) (hsub₂ hxR)
      dsimp only [ν]; rw [finset_sum_measure_apply]
      have hA_sub : A ⊆ Q.descendants n T := Finset.filter_subset _ _
      rw [← Finset.sum_subset hA_sub fun q hqD hqnot ↦ measure_mono_null
        (show R.toSet n ⊆ (q.toSet n)ᶜ from
          fun x hxR hxq ↦ hqnot (Finset.mem_filter.mpr ⟨hqD, ⟨x, hxq, hxR⟩⟩)) (hνq_compl q)]
      calc ∑ q ∈ A, νq q (R.toSet n)
          ≤ ∑ _q ∈ A, ENNReal.ofReal (4 * R.length ^ s) := Finset.sum_le_sum fun q hqA ↦ by
            dsimp only [νq]; rw [smul_apply, smul_eq_mul]
            exact (mul_le_mul' (hscale_le q (Finset.mem_filter.mp hqA).1) (hϑ_box q R)).trans_eq
              (by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat 4])
        _ ≤ 1 * ENNReal.ofReal (4 * R.length ^ s) := by
            rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_left (by exact_mod_cast hA_card) _
        _ = ENNReal.ofReal (4 * R.length ^ s) := one_mul _
    · by_cases hcase2 : R.level ≤ Q.level
      · have hlen : Q.length ≤ R.length := by
          simp only [AnisoBox.length_def]; exact zpow_le_zpow_right₀ one_le_two (by omega)
        exact ((measure_mono (subset_univ _)).trans_eq hν_univ).trans (ENNReal.ofReal_le_ofReal
          (by linarith [Real.rpow_le_rpow Q.length_pos.le hlen hs0,
            Real.rpow_pos_of_pos R.length_pos s]))
      · push Not at hcase1 hcase2
        let k : ℕ := (Q.level + (T : ℤ) - R.level).toNat
        have hk_eq : R.level + (k : ℤ) = Q.level + (T : ℤ) := by
          dsimp only [k]; rw [Int.toNat_of_nonneg (by omega)]; ring
        let A : Finset (AnisoBox d) := (Q.descendants n T).filter fun q ↦ q ∈ R.descendants n k
        dsimp only [ν]; rw [finset_sum_measure_apply]
        rw [← Finset.sum_subset (Finset.filter_subset _ _) fun q hqD hqnot ↦ by
          have hql : q.level = R.level + (k : ℤ) := by
            rw [(AnisoBox.mem_descendants_iff.mp hqD).1, hk_eq]
          have hdisj := (AnisoBox.disjoint_or_subset n (by omega : R.level ≤ q.level)).resolve_right
            fun hsub ↦ hqnot (Finset.mem_filter.mpr
              ⟨hqD, mem_descendants_of_toSet_subset n hql hsub⟩)
          exact measure_mono_null hdisj.subset_compl_right (hνq_compl q)]
        have hA_card : A.card ≤ 2 ^ (k * anisoSum n) := by
          rw [← AnisoBox.card_descendants n R k]
          exact Finset.card_le_card fun _ h ↦ (Finset.mem_filter.mp h).2
        calc ∑ q ∈ A, νq q (R.toSet n)
            ≤ ∑ _q ∈ A, ENNReal.ofReal
                (2 * (2 : ℝ) ^ (-(anisoSum n : ℝ) * (T : ℝ)) * Q.length ^ s) :=
              Finset.sum_le_sum fun q hqA ↦ (measure_mono (subset_univ _)).trans
                ((hνq_univ q (Finset.mem_filter.mp hqA).1).le.trans
                  (hw_mul_le q (Finset.mem_filter.mp hqA).1))
          _ ≤ ENNReal.ofReal ((2 ^ (k * anisoSum n) : ℕ) : ℝ) *
                ENNReal.ofReal (2 * (2 : ℝ) ^ (-(anisoSum n : ℝ) * (T : ℝ)) * Q.length ^ s) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_left (by rw [ENNReal.ofReal_natCast]; exact_mod_cast hA_card) _
          _ ≤ ENNReal.ofReal (4 * R.length ^ s) := by
              rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hk_r : (k : ℝ) = (Q.level : ℝ) + (T : ℝ) - (R.level : ℝ) := by
                have h1 := congrArg (Int.cast (R := ℝ)) hk_eq; push_cast at h1; linarith
              have hprod : ((2 ^ (k * anisoSum n) : ℕ) : ℝ) *
                    (2 * (2 : ℝ) ^ (-(anisoSum n : ℝ) * (T : ℝ)) * Q.length ^ s) =
                  2 * (2 : ℝ) ^ (((Q.level - R.level : ℤ) : ℝ) * ((anisoSum n : ℝ) - s)) *
                    R.length ^ s := by
                rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, AnisoBox.length_def,
                  AnisoBox.length_def, ← Real.rpow_intCast, ← Real.rpow_intCast,
                  ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
                rw [show (2 : ℝ) ^ ((k * anisoSum n : ℕ) : ℝ) *
                      (2 * (2 : ℝ) ^ (-(anisoSum n : ℝ) * (T : ℝ)) *
                        (2 : ℝ) ^ ((-Q.level : ℤ) * s)) =
                    2 * ((2 : ℝ) ^ ((k * anisoSum n : ℕ) : ℝ) *
                      (2 : ℝ) ^ (-(anisoSum n : ℝ) * (T : ℝ)) *
                      (2 : ℝ) ^ ((-Q.level : ℤ) * s)) by ring,
                  mul_assoc 2, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
                  ← Real.rpow_add two_pos]
                congr 2; push_cast; rw [hk_r]; ring
              rw [hprod]
              have hQR : ((Q.level - R.level : ℤ) : ℝ) ≤ 0 := by
                exact_mod_cast (by omega : Q.level - R.level ≤ 0)
              have hexp : ((Q.level - R.level : ℤ) : ℝ) * ((anisoSum n : ℝ) - s) ≤ 0 := by nlinarith
              have hle1 : (2 : ℝ) ^ (((Q.level - R.level : ℤ) : ℝ) * ((anisoSum n : ℝ) - s)) ≤ 1 :=
                (Real.rpow_le_rpow_of_exponent_le one_le_two hexp).trans_eq (Real.rpow_zero 2)
              nlinarith [Real.rpow_pos_of_pos R.length_pos s]
  refine ⟨ν, hν_fin, hν_supp, hν_Q, hν_frost, fun R hR ↦ ?_⟩
  have hR_lev : R.level = (T : ℤ) := by simpa using (AnisoBox.mem_descendants_iff.mp hR).1
  let q : AnisoBox d := Q.unrescaleBox n R
  have hqD : q ∈ Q.descendants n T := unrescaleBox_mem_descendants n Q hR
  have hpre : Q.rescale n ⁻¹' R.toSet n = q.toSet n := Q.rescale_preimage_toSet n (by omega)
  have himg : Q.rescale n '' q.toSet n = R.toSet n := by
    rw [← hpre, Set.image_preimage_eq _ (Q.rescale n).surjective]
  have hν_q : ν (q.toSet n) = w q * ENNReal.ofReal (Q.length ^ s) := by
    dsimp only [ν]; rw [finset_sum_measure_apply, Finset.sum_eq_single q]
    · dsimp only [νq]; rw [smul_apply, smul_eq_mul, hϑ_q_eq_univ q]
      simpa only [νq, smul_apply, smul_eq_mul] using hνq_univ q hqD
    · exact fun q' hq'D hne ↦ measure_mono_null
        (AnisoBox.pairwiseDisjoint_descendants n Q T hq'D hqD hne).subset_compl_left (hνq_compl q')
    · exact fun hnot ↦ absurd hqD hnot
  rw [anisoBlowUp_apply n Q ν (R.measurableSet_toSet n), hpre,
    Set.inter_eq_left.mpr (AnisoBox.toSet_subset_of_mem_descendants hqD), hν_q, hν_Q,
    ENNReal.mul_div_cancel_right
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos Q.length_pos s)).ne' ENNReal.ofReal_ne_top]
  dsimp only [w]; rw [himg]

private lemma spectral_gap_of_eq_on_descendants {d T : ℕ} {n : Fin d → ℕ}
    (hn : ∀ i, 1 ≤ n i) {A B : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ_compl : μ (halfOpenUnitCube d)ᶜ = 0)
    (hμ_eq : ∀ R ∈ (AnisoBox.mk (d := d) 0 0).descendants n T,
      μ (R.toSet n) = unitCubeBumpMeasure d (R.toSet n))
    (hT_bound : 4 * Real.pi * Real.sqrt d * B *
      (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) B)).toReal *
        (2 : ℝ) ^ (-(T : ℤ)) ≤ (1 / 2 : ℝ) * (A ^ (4 * d))⁻¹)
    (hφ_tail : ∫ ξ : EuclideanSpace ℝ (Fin d) in {ξ | A ≤ ‖ξ‖},
      ‖fourierMeasure (unitCubeBumpMeasure d) ξ‖ ≤ (1 / 2 : ℝ) * (A ^ (4 * d))⁻¹)
    (hφ_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ‖fourierMeasure (unitCubeBumpMeasure d) ξ‖) {ξ | A ≤ ‖ξ‖} volume) :
    (∫ ξ : EuclideanSpace ℝ (Fin d) in {ξ | ‖ξ‖ ∈ Set.Icc A B},
      ‖fourierMeasure μ ξ‖ ^ 2) ≤ (A ^ (4 * d))⁻¹ := by
  let D0 : Finset (AnisoBox d) := (AnisoBox.mk (d := d) 0 0).descendants n T
  let φ_μ : Measure (EuclideanSpace ℝ (Fin d)) := unitCubeBumpMeasure d
  have hU_eq : (⋃ R ∈ D0, R.toSet n) = halfOpenUnitCube d := by
    rw [AnisoBox.biUnion_descendants, zeroBox_toSet_eq_halfOpenUnitCube]
  have hdisj : (D0 : Set (AnisoBox d)).PairwiseDisjoint (fun R ↦ R.toSet n) :=
    AnisoBox.pairwiseDisjoint_descendants n (AnisoBox.mk 0 0) T
  have hmeasR : ∀ R ∈ D0, MeasurableSet (R.toSet n) := fun R _ ↦ R.measurableSet_toSet n
  have hsum_real_μ : ∑ R ∈ D0, μ.real (R.toSet n) = 1 := by
    have h1 : ∑ R ∈ D0, μ (R.toSet n) = 1 := by
      rw [← measure_biUnion_finset hdisj hmeasR, hU_eq]
      have hadd := measure_add_measure_compl (μ := μ) (measurableSet_halfOpenUnitCube d)
      rwa [hμ_compl, add_zero, measure_univ] at hadd
    have h2 := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_sum fun R _ ↦ measure_ne_top μ (R.toSet n), ENNReal.toReal_one] at h2
  have hsum_real_φ : ∑ R ∈ D0, φ_μ.real (R.toSet n) = 1 := by
    rw [← hsum_real_μ]; exact Finset.sum_congr rfl fun R hR ↦ by
      simp only [Measure.real, hμ_eq R hR, φ_μ]
  have hdiff : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖fourierMeasure μ ξ - fourierMeasure φ_μ ξ‖ ≤
        4 * Real.pi * Real.sqrt d * ‖ξ‖ * (2 : ℝ) ^ (-(T : ℤ)) := fun ξ ↦ by
    have hsplit_μ : fourierMeasure μ ξ = ∑ R ∈ D0, ∫ x in R.toSet n, expChar ξ x ∂μ := by
      rw [fourierMeasure_def, ← setIntegral_univ,
        ← setIntegral_congr_set (s := ⋃ R ∈ D0, R.toSet n) (ae_eq_univ.mpr (hU_eq ▸ hμ_compl)),
        integral_biUnion_finset D0 hmeasR hdisj fun R _ ↦ (integrable_expChar ξ).integrableOn]
    have hsplit_φ : fourierMeasure φ_μ ξ = ∑ R ∈ D0, ∫ x in R.toSet n, expChar ξ x ∂φ_μ := by
      rw [fourierMeasure_def, ← setIntegral_univ,
        ← setIntegral_congr_set (s := ⋃ R ∈ D0, R.toSet n) (ae_eq_univ.mpr
          (hU_eq ▸ unitCubeBumpMeasure_compl_halfOpenUnitCube d)),
        integral_biUnion_finset D0 hmeasR hdisj fun R _ ↦ (integrable_expChar ξ).integrableOn]
    rw [hsplit_μ, hsplit_φ, ← Finset.sum_sub_distrib]
    let c₀ : ℝ := 2 * Real.pi * ‖ξ‖ * Real.sqrt d * (2 : ℝ) ^ (-(T : ℤ))
    refine (norm_sum_le _ _).trans ?_
    calc ∑ R ∈ D0, ‖(∫ x in R.toSet n, expChar ξ x ∂μ) - (∫ x in R.toSet n, expChar ξ x ∂φ_μ)‖
        ≤ ∑ R ∈ D0, c₀ * (μ.real (R.toSet n) + φ_μ.real (R.toSet n)) :=
          Finset.sum_le_sum fun R hR ↦ by
            have hR_lev : R.level = (T : ℤ) := by simpa using (AnisoBox.mem_descendants_iff.mp hR).1
            let cR := R.center n
            have hconst_eq : (∫ _x in R.toSet n, expChar ξ cR ∂μ) =
                ∫ _x in R.toSet n, expChar ξ cR ∂φ_μ := by
              simp only [setIntegral_const, Measure.real, hμ_eq R hR, φ_μ]
            have hsub_eq : (∫ x in R.toSet n, expChar ξ x ∂μ) -
                (∫ x in R.toSet n, expChar ξ x ∂φ_μ) =
                (∫ x in R.toSet n, (expChar ξ x - expChar ξ cR) ∂μ) -
                (∫ x in R.toSet n, (expChar ξ x - expChar ξ cR) ∂φ_μ) := by
              rw [integral_sub (integrable_expChar ξ).integrableOn
                  (integrable_const _).integrableOn,
                integral_sub (integrable_expChar ξ).integrableOn
                  (integrable_const _).integrableOn,
                hconst_eq]; ring
            have hlip : ∀ x ∈ R.toSet n, ‖expChar ξ x - expChar ξ cR‖ ≤ c₀ := fun x hx ↦
              (norm_expChar_sub_le ξ x cR).trans ((mul_le_mul_of_nonneg_left
                (norm_sub_center_le_of_mem_descendant hn hR_lev hx) (by positivity)).trans_eq
                (by dsimp only [c₀]; ring))
            rw [hsub_eq]
            linarith [norm_sub_le (∫ x in R.toSet n, (expChar ξ x - expChar ξ cR) ∂μ)
                (∫ x in R.toSet n, (expChar ξ x - expChar ξ cR) ∂φ_μ),
              norm_setIntegral_le_of_norm_le_const (measure_lt_top μ (R.toSet n)) hlip,
              norm_setIntegral_le_of_norm_le_const (measure_lt_top φ_μ (R.toSet n)) hlip]
      _ = 4 * Real.pi * Real.sqrt d * ‖ξ‖ * (2 : ℝ) ^ (-(T : ℤ)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum_real_μ, hsum_real_φ]
          dsimp only [c₀]; ring
  let S : Set (EuclideanSpace ℝ (Fin d)) := {ξ | ‖ξ‖ ∈ Set.Icc A B}
  have hS_meas : MeasurableSet S := measurableSet_Icc.preimage continuous_norm.measurable
  have hS_sub_ball : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) B := fun ξ hξ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hξ.2
  have hS_sub_tail : S ⊆ {ξ | A ≤ ‖ξ‖} := fun _ hξ ↦ hξ.1
  have hS_fin : volume S < ⊤ :=
    (measure_mono hS_sub_ball).trans_lt (isCompact_closedBall 0 B).measure_lt_top
  let cB : ℝ := 4 * Real.pi * Real.sqrt d * B * (2 : ℝ) ^ (-(T : ℤ))
  have hint_lhs : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ‖fourierMeasure μ ξ‖ ^ 2) S volume :=
    (integrableOn_const hS_fin.ne (C := (1 : ℝ))).mono'
      ((continuous_fourierMeasure μ).norm.pow 2).aestronglyMeasurable (ae_of_all _ fun ξ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [norm_fourierMeasure_le_one μ ξ, norm_nonneg (fourierMeasure μ ξ)])
  have hpoint : ∀ ξ ∈ S, ‖fourierMeasure μ ξ‖ ^ 2 ≤ cB + ‖fourierMeasure φ_μ ξ‖ := fun ξ hξ ↦ by
    have hsq : ‖fourierMeasure μ ξ‖ ^ 2 ≤ ‖fourierMeasure μ ξ‖ := by
      nlinarith [norm_fourierMeasure_le_one μ ξ, norm_nonneg (fourierMeasure μ ξ)]
    have htri := norm_add_le (fourierMeasure μ ξ - fourierMeasure φ_μ ξ) (fourierMeasure φ_μ ξ)
    rw [sub_add_cancel] at htri
    have hξB : 4 * Real.pi * Real.sqrt d * ‖ξ‖ * (2 : ℝ) ^ (-(T : ℤ)) ≤ cB :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ.2 (by positivity)) (by positivity)
    linarith [hdiff ξ]
  calc ∫ ξ in S, ‖fourierMeasure μ ξ‖ ^ 2
      ≤ ∫ ξ in S, (cB + ‖fourierMeasure φ_μ ξ‖) := setIntegral_mono_on hint_lhs
        ((integrableOn_const hS_fin.ne).add (hφ_int.mono_set hS_sub_tail)) hS_meas hpoint
    _ = cB * (volume S).toReal + ∫ ξ in S, ‖fourierMeasure φ_μ ξ‖ := by
        rw [integral_add (integrableOn_const hS_fin.ne) (hφ_int.mono_set hS_sub_tail),
          setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
    _ ≤ cB * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) B)).toReal +
          ∫ ξ in {ξ | A ≤ ‖ξ‖}, ‖fourierMeasure φ_μ ξ‖ := by
        refine add_le_add ?_ (setIntegral_mono_set hφ_int (ae_of_all _ fun _ ↦ norm_nonneg _)
          (Eventually.of_forall hS_sub_tail))
        by_cases hSne : S.Nonempty
        · obtain ⟨ξ, hξ⟩ := hSne
          have : 0 ≤ B := (norm_nonneg ξ).trans hξ.2
          exact mul_le_mul_of_nonneg_left
            (ENNReal.toReal_mono (isCompact_closedBall 0 B).measure_lt_top.ne
              (measure_mono hS_sub_ball)) (by dsimp only [cB]; positivity)
        · rw [Set.not_nonempty_iff_eq_empty.mp hSne, measure_empty, ENNReal.toReal_zero, mul_zero]
          by_cases hB0 : 0 ≤ B
          · have : 0 ≤ (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) B)).toReal :=
              ENNReal.toReal_nonneg
            dsimp only [cB]; positivity
          · push Not at hB0
            rw [Metric.closedBall_eq_empty.mpr hB0, measure_empty, ENNReal.toReal_zero, mul_zero]
    _ ≤ (1 / 2 : ℝ) * (A ^ (4 * d))⁻¹ + (1 / 2 : ℝ) * (A ^ (4 * d))⁻¹ := by
        have hcB_eq : cB * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) B)).toReal =
            4 * Real.pi * Real.sqrt d * B *
              (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) B)).toReal *
                (2 : ℝ) ^ (-(T : ℤ)) := by dsimp only [cB]; ring
        rw [hcB_eq]; exact add_le_add hT_bound hφ_tail
    _ = (A ^ (4 * d))⁻¹ := by ring

/-- **Existence of a measure with finite Riesz energy and a spectral gap**: for every `1 ≤ d ≤ N`
and `1 ≤ L_N`, there exist admissible constants `A, B, C, ε` such that for every exponent tuple
`n : Fin d → ℕ` with `1 ≤ n i ≤ N`, every scale lower bound `J : ℤ`, and every Borel set
`K ⊆ EuclideanSpace ℝ (Fin d)` of Hausdorff dimension strictly exceeding `d - ε`, there exist an
anisotropic dyadic box `Q` of level `J ≤ Q.level` and a finite Borel measure `ν` supported on
`K ∩ closure (Q.toSet n)` with `0 < ν (Q.toSet n)` whose blow-up `μ = anisoBlowUp n Q ν` is a
probability measure supported on `closedUnitCube d ∩ (Q.rescale n '' (K ∩ closure (Q.toSet n)))`
obeying both the Riesz `sigmaIndex d N`-energy bound `≤ C` and the spectral gap estimate on
`[A, B]`. -/
theorem exists_measure_spectral_gap_and_energy {d N : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    {L_N : ℝ} (hL : 1 ≤ L_N) :
    ∃ (A B C ε : ℝ),
      4 * L_N ^ 2 ≤ A ^ d ∧
      (L_N * A ^ (4 * d) * C) ^ (2 * N) ≤ B ∧
      1 ≤ C ∧
      0 < A ∧
      0 < ε ∧
      ∀ {n : Fin d → ℕ}, (∀ i, 1 ≤ n i) → (∀ i, n i ≤ N) →
        ∀ (J : ℤ) {K : Set (EuclideanSpace ℝ (Fin d))},
          MeasurableSet K → ENNReal.ofReal ((d : ℝ) - ε) < dimH K →
          ∃ (Q : AnisoBox d) (ν : Measure (EuclideanSpace ℝ (Fin d))),
            J ≤ Q.level ∧
            IsFiniteMeasure ν ∧
            ν.support ⊆ K ∩ closure (Q.toSet n) ∧
            0 < ν (Q.toSet n) ∧
            let μ := anisoBlowUp n Q ν
            IsProbabilityMeasure μ ∧
            μ.support ⊆ closedUnitCube d ∧
            μ.support ⊆ Q.rescale n '' (K ∩ closure (Q.toSet n)) ∧
            rieszEnergy (sigmaIndex d N) μ ≤ ENNReal.ofReal C ∧
            (∫ ξ : EuclideanSpace ℝ (Fin d) in {ξ | ‖ξ‖ ∈ Set.Icc A B},
              ‖fourierMeasure μ ξ‖ ^ 2) ≤ (A ^ (4 * d))⁻¹ := by
  have hN : 1 ≤ N := hd.trans hdN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  let t₀ : ℝ := 1 / (4 * (N : ℝ))
  have ht₀_pos : 0 < t₀ := by dsimp only [t₀]; positivity
  let C : ℝ := 4 * anisoEnergyConst d t₀
  have hC_ge1 : 1 ≤ C := by
    have hE_ge1 : 1 ≤ anisoEnergyConst d t₀ := by
      rw [anisoEnergyConst_def]
      have hden_pos : 0 < 1 - (2 : ℝ) ^ (-t₀) := sub_pos.mpr (by
        simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_zero.mpr ht₀_pos))
      exact (one_le_div hden_pos).mpr ((by linarith [Real.rpow_pos_of_pos two_pos (-t₀)] :
        1 - (2 : ℝ) ^ (-t₀) ≤ 1).trans (one_le_pow₀ (by norm_num)))
    dsimp only [C]; linarith
  obtain ⟨A₀, hA₀_ge1, hφ_tail_all⟩ := exists_unitCubeBumpMeasure_fourier_tail_le d
  let A : ℝ := max A₀ (4 * L_N ^ 2)
  have hA_ge1 : 1 ≤ A := hA₀_ge1.trans (le_max_left _ _)
  have hA_pos : 0 < A := by linarith
  have hA_cond : 4 * L_N ^ 2 ≤ A ^ d :=
    (le_max_right _ _).trans (by simpa only [pow_one] using pow_le_pow_right₀ hA_ge1 hd)
  have hφ_tail := hφ_tail_all A (le_max_left _ _)
  let B : ℝ := (L_N * A ^ (4 * d) * C) ^ (2 * N)
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  let V_B : ℝ := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) B)).toReal
  let M_T : ℝ := 4 * Real.pi * Real.sqrt d * B * V_B + 1
  have hMT_pos : 0 < M_T := by have : 0 ≤ V_B := ENNReal.toReal_nonneg; dsimp only [M_T]; positivity
  obtain ⟨T₀, hT₀⟩ := exists_pow_lt_of_lt_one (div_pos
    (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (inv_pos.mpr (pow_pos hA_pos (4 * d)))) hMT_pos)
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  let T : ℕ := max 1 T₀
  have hT_ge1 : 1 ≤ T := le_max_left _ _
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_bound : 4 * Real.pi * Real.sqrt d * B * V_B * (2 : ℝ) ^ (-(T : ℤ)) ≤
      (1 / 2 : ℝ) * (A ^ (4 * d))⁻¹ := by
    have h2T : (2 : ℝ) ^ (-(T : ℤ)) ≤ ((2 : ℝ)⁻¹) ^ T₀ := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right 1 T₀)
    have hmul := mul_le_mul_of_nonneg_left (h2T.trans hT₀.le) hMT_pos.le
    rw [mul_div_cancel₀ _ hMT_pos.ne'] at hmul
    exact (mul_le_mul_of_nonneg_right (by dsimp only [M_T]; linarith) (by positivity)).trans hmul
  let α_T : ℝ := (2 : ℝ) ^ (-((d * N : ℕ) : ℝ) * (T : ℝ) - 2)
  have hαT_pos : 0 < α_T := Real.rpow_pos_of_pos two_pos _
  let ε₁ : ℝ := Real.log (1 + α_T) / (Real.log 2 * ((N : ℝ) * (T : ℝ)))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let ε : ℝ := min ε₁ (1 / (4 * (N : ℝ) ^ 2))
  have hε_pos : 0 < ε := lt_min
    (div_pos (Real.log_pos (by linarith)) (mul_pos hlog2_pos (mul_pos hN_pos hT_pos)))
    (by positivity)
  have hε_exp : (2 : ℝ) ^ (ε * (N : ℝ) * (T : ℝ)) ≤ 1 + α_T := by
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hN_pos.le) hT_pos.le)).trans_eq ?_
    have harg : ε₁ * (N : ℝ) * (T : ℝ) = Real.log (1 + α_T) / Real.log 2 := by
      dsimp only [ε₁]; field_simp [hlog2_pos.ne', hN_pos.ne', hT_pos.ne']
    rw [harg, Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ hlog2_pos.ne',
      Real.exp_log (by linarith)]
  have hNε_le : (N : ℝ) * ε ≤ 1 / (4 * (N : ℝ)) :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hN_pos.le).trans_eq (by field_simp [hN_pos.ne'])
  have hε_lt_d : ε < (d : ℝ) := by
    have h1 : 1 / (4 * (N : ℝ) ^ 2) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith [min_le_right ε₁ (1 / (4 * (N : ℝ) ^ 2))]
  have hφ_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ‖fourierMeasure (unitCubeBumpMeasure d) ξ‖) {ξ | A ≤ ‖ξ‖} volume := by
    obtain ⟨C₁, hC₁_ge1, hC₁⟩ := exists_bump1DFourier_decay d 2
    refine ((integrable_prod_inv_one_add_sq d).const_mul (C₁ ^ d)).integrableOn.mono'
      (continuous_fourierMeasure (unitCubeBumpMeasure d)).norm.aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), fourierMeasure_unitCubeBumpMeasure_eq_prod, norm_prod]
    calc ∏ i : Fin d, ‖bump1DFourier d (ξ i)‖
        ≤ ∏ i : Fin d, (C₁ * (1 + (ξ i) ^ 2)⁻¹) := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          fun i _ ↦ (hC₁ (ξ i)).trans (mul_le_mul_of_nonneg_left
            (inv_anti₀ (by positivity) (by nlinarith [sq_abs (ξ i), abs_nonneg (ξ i)]))
            (by linarith))
      _ = C₁ ^ d * ∏ i : Fin d, (1 + (ξ i) ^ 2)⁻¹ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine ⟨A, B, C, ε, hA_cond, le_rfl, hC_ge1, hA_pos, hε_pos, ?_⟩
  intro n hn1 hnN J K hK_meas hK_dim
  obtain ⟨K', hK'_comp, hK'_sub, hK'_dim⟩ := exists_compact_subset_dimH_gt hε_lt_d hK_meas hK_dim
  have hNn_ge1 : 1 ≤ anisoMax n := one_le_anisoMax hd hn1
  have hNn_le_N : anisoMax n ≤ N := Finset.sup_le fun i _ ↦ hnN i
  have hS_le_dN : anisoSum n ≤ d * N :=
    (anisoSum_le_mul_anisoMax n).trans (Nat.mul_le_mul_left d hNn_le_N)
  have hNn_pos : (0 : ℝ) < (anisoMax n : ℝ) := Nat.cast_pos.mpr (by omega)
  let s_hi : ℝ := min (anisoSum n : ℝ)
    ((anisoSum n : ℝ) - ((d : ℝ) - (dimH K').toReal) * (anisoMax n : ℝ))
  have hs_lo_lt_hi : (anisoSum n : ℝ) - (N : ℝ) * ε < s_hi := by
    refine lt_min (by linarith [mul_pos hN_pos hε_pos]) ?_
    have hdiff_lt : (d : ℝ) - (dimH K').toReal < ε := by linarith
    have hprod_lt : ((d : ℝ) - (dimH K').toReal) * (anisoMax n : ℝ) < (N : ℝ) * ε := by
      by_cases hnn : 0 ≤ (d : ℝ) - (dimH K').toReal
      · have hNn_leR : (anisoMax n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hNn_le_N
        nlinarith [mul_lt_mul_of_pos_right hdiff_lt hNn_pos]
      · push Not at hnn; nlinarith [mul_pos hN_pos hε_pos]
    linarith
  let s : ℝ := (((anisoSum n : ℝ) - (N : ℝ) * ε) + s_hi) / 2
  have hs_lo : (anisoSum n : ℝ) - (N : ℝ) * ε < s := by dsimp only [s]; linarith
  have hs_lt_hi : s < s_hi := by dsimp only [s]; linarith
  have hs_hi : s ≤ (anisoSum n : ℝ) := (hs_lt_hi.trans_le (min_le_left _ _)).le
  have hs_gt_S1 : (anisoSum n : ℝ) - 1 < s := by
    have : 1 / (4 * (N : ℝ)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have hs0 : 0 ≤ s := by
    have : (1 : ℝ) ≤ (anisoSum n : ℝ) := by exact_mod_cast hd.trans (dim_le_anisoSum hn1)
    linarith
  have hK'_cont_pos := anisoContent_pos_of_lt_dimH hd hn1 hs0 (hs_lt_hi.trans_le (min_le_right _ _))
  let δ : ℝ := (2 : ℝ) ^ (-(anisoSum n : ℝ) * (T : ℝ) - 2)
  have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨Real.rpow_pos_of_pos two_pos _, by
    have hnn : 0 ≤ (anisoSum n : ℝ) * (T : ℝ) := by positivity
    have hneg : -(anisoSum n : ℝ) * (T : ℝ) - 2 < 0 := by linarith
    exact (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hneg).trans_eq (Real.rpow_zero 2)⟩
  obtain ⟨Q, hJQ, hQ_dense⟩ := exists_anisoBox_high_density n J hs0 hK'_comp hK'_cont_pos hδ_mem
  obtain ⟨ν, hν_fin, hν_supp_K', hν_Q, hν_frost, hμ_eq_desc⟩ :=
    exists_weighted_measure_on_high_density_box hd hn1 hs_gt_S1 hs_hi hK'_comp fun q hq ↦
      anisoContent_inter_descendant_ge_half hT_ge1 hS_le_dN hs_lo hs_hi hε_exp hQ_dense hq
  have hν_Q_pos : 0 < ν (Q.toSet n) :=
    hν_Q ▸ ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos Q.length_pos s)
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := anisoBlowUp n Q ν
  have hμ_prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_anisoBlowUp n Q hν_Q_pos (hν_Q ▸ ENNReal.ofReal_ne_top)
  have hμ_supp_cube : μ.support ⊆ closedUnitCube d :=
    support_anisoBlowUp_subset_closedUnitCube n Q ν
  have hμ_supp_img : μ.support ⊆ Q.rescale n '' (K ∩ closure (Q.toSet n)) := by
    have hcomp_img : IsCompact (Q.rescale n '' (K' ∩ closure (Q.toSet n))) :=
      (hK'_comp.inter_right isClosed_closure).image (Q.rescale n).continuous
    calc μ.support ⊆ closure (Q.rescale n '' (ν.support ∩ Q.toSet n)) :=
          support_anisoBlowUp_subset_rescale_image n Q ν
      _ ⊆ closure (Q.rescale n '' (K' ∩ closure (Q.toSet n))) :=
          closure_mono (image_mono (inter_subset_left.trans hν_supp_K'))
      _ = Q.rescale n '' (K' ∩ closure (Q.toSet n)) := hcomp_img.isClosed.closure_eq
      _ ⊆ Q.rescale n '' (K ∩ closure (Q.toSet n)) :=
          image_mono (inter_subset_inter_left _ hK'_sub)
  have hμ_frost : ∀ Q' : AnisoBox d,
      μ (Q'.toSet n) ≤ ENNReal.ofReal (4 * Q'.length ^ s) := fun Q' ↦ by
    by_cases hQ' : 0 ≤ Q'.level
    · rw [anisoBlowUp_apply n Q ν (Q'.measurableSet_toSet n), Q.rescale_preimage_toSet n hQ', hν_Q]
      refine ((ENNReal.div_le_div_right (measure_mono inter_subset_left) _).trans
        (ENNReal.div_le_div_right (hν_frost (Q.unrescaleBox n Q')) _)).trans_eq ?_
      rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos Q.length_pos s),
        Q.unrescaleBox_length n Q', Real.mul_rpow Q.length_pos.le Q'.length_pos.le]
      congr 1; field_simp [(Real.rpow_pos_of_pos Q.length_pos s).ne']
    · push Not at hQ'
      have hlen_ge1 : 1 ≤ Q'.length := by
        rw [AnisoBox.length_def]; exact one_le_zpow₀ one_le_two (by omega)
      have h1 : μ (Q'.toSet n) ≤ ENNReal.ofReal 1 :=
        (measure_mono (subset_univ _)).trans_eq (by rw [measure_univ, ENNReal.ofReal_one])
      exact h1.trans (ENNReal.ofReal_le_ofReal (by linarith [Real.one_le_rpow hlen_ge1 hs0]))
  have hgap_ge : t₀ ≤ s - sigmaIndex d N - (anisoSum n : ℝ) + (d : ℝ) := by
    rw [sigmaIndex_def]; dsimp only [t₀]
    have : 1 / (2 * (N : ℝ)) = 2 * (1 / (4 * (N : ℝ))) := by field_simp [hN_pos.ne']; ring
    linarith
  have hμ_energy : rieszEnergy (sigmaIndex d N) μ ≤ ENNReal.ofReal C := by
    have hμ_compl_cube : μ (closedUnitCube d)ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr hμ_supp_cube) Measure.measure_compl_support
    exact (rieszEnergy_le_of_aniso_frostman hn1 (by norm_num : (0 : ℝ) ≤ 4)
      (sigmaIndex_pos hd hN) (by linarith) μ hμ_compl_cube (by rw [measure_univ]) hμ_frost).trans
      (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (anisoEnergyConst_anti d ht₀_pos hgap_ge) (by norm_num)))
  have hμ_compl_half : μ (halfOpenUnitCube d)ᶜ = 0 := by
    rw [anisoBlowUp_apply n Q ν (measurableSet_halfOpenUnitCube d).compl]
    have hemp : Q.rescale n ⁻¹' (halfOpenUnitCube d)ᶜ ∩ Q.toSet n = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨hnot, hxQ⟩ ↦
        hnot (Q.rescale_image_toSet n ▸ Set.mem_image_of_mem _ hxQ)
    rw [hemp, measure_empty, ENNReal.zero_div]
  exact ⟨Q, ν, hJQ, hν_fin, hν_supp_K'.trans (inter_subset_inter_left _ hK'_sub), hν_Q_pos,
    hμ_prob, hμ_supp_cube, hμ_supp_img, hμ_energy,
    spectral_gap_of_eq_on_descendants hn1 hμ_compl_half hμ_eq_desc hT_bound hφ_tail hφ_int⟩

end MeasureConstruction

/-! ### 5. Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- Concrete witness for the smooth product bump function on `[0, 1)^2`: unit integral, uniform
bounds `0 ≤ unitCubeBump 2 x ≤ 2`, and vanishing outside `[0, 1)^2`. -/
theorem unitCubeBump_two_witness :
    (∫ x : EuclideanSpace ℝ (Fin 2), unitCubeBump 2 x) = 1 ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ unitCubeBump 2 x ∧ unitCubeBump 2 x ≤ 2) ∧
      unitCubeBump 2 (WithLp.toLp 2 ![(-1 : ℝ), 0]) = 0 := by
  refine ⟨integral_unitCubeBump 2, fun x ↦ ⟨unitCubeBump_nonneg 2 x, unitCubeBump_le_two 2 x⟩,
    unitCubeBump_eq_zero_of_notMem 2 ?_⟩
  rw [mem_halfOpenUnitCube_iff]; intro h; have h0 := (h 0).1; norm_num at h0

/-- Concrete non-vacuity instantiation of `exists_measure_spectral_gap_and_energy` in
`EuclideanSpace ℝ (Fin 2)` with `d = 2`, `N = 2`, `L_N = 1`, `n = ![1, 2]`, `J = 0`, and
`K = closedUnitCube 2`. -/
theorem exists_measure_spectral_gap_and_energy_closedUnitCube_two_witness :
    ∃ (A B C : ℝ) (Q : AnisoBox 2) (ν : Measure (EuclideanSpace ℝ (Fin 2))),
      0 < A ∧ 1 ≤ C ∧ 4 ≤ A ^ 2 ∧ (A ^ 8 * C) ^ 4 ≤ B ∧
      0 ≤ Q.level ∧
      IsFiniteMeasure ν ∧
      ν.support ⊆ closedUnitCube 2 ∩ closure (Q.toSet ![1, 2]) ∧
      0 < ν (Q.toSet ![1, 2]) ∧
      let μ := anisoBlowUp ![1, 2] Q ν
      IsProbabilityMeasure μ ∧
      μ.support ⊆ closedUnitCube 2 ∧
      rieszEnergy (sigmaIndex 2 2) μ ≤ ENNReal.ofReal C ∧
      (∫ ξ : EuclideanSpace ℝ (Fin 2) in {ξ | ‖ξ‖ ∈ Set.Icc A B},
        ‖fourierMeasure μ ξ‖ ^ 2) ≤ (A ^ 8)⁻¹ := by
  obtain ⟨A, B, C, ε, hA2, hB, hC, hA_pos, hε_pos, hmain⟩ :=
    exists_measure_spectral_gap_and_energy (d := 2) (N := 2) (by omega) (by omega) (L_N := 1) le_rfl
  have hn1 : ∀ i : Fin 2, 1 ≤ (![1, 2] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have hnN : ∀ i : Fin 2, (![1, 2] : Fin 2 → ℕ) i ≤ 2 := fun i ↦ by fin_cases i <;> decide
  have hint : (interior (closedUnitCube 2)).Nonempty := by
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
    refine ⟨p, mem_interior.mpr ⟨Metric.ball p (1 / 4), fun x hx i ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩⟩
    have hxi : |x i - p i| < 1 / 4 := (by
      rw [dist_eq_norm]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - p) i :
      |x i - p i| ≤ dist x p).trans_lt (Metric.mem_ball.mp hx)
    have hpi : p i = 1 / 2 := rfl; rw [hpi, abs_lt] at hxi; exact ⟨by linarith, by linarith⟩
  have hdim : ENNReal.ofReal ((2 : ℝ) - ε) < dimH (closedUnitCube 2) := by
    rw [Real.dimH_of_nonempty_interior hint, finrank_euclideanSpace_fin,
      show ((2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff two_pos).mpr (by linarith)
  obtain ⟨Q, ν, hJQ, hν_fin, hν_supp, hν_pos, hμ_prob, hμ_cube, _, hμ_energy, hμ_gap⟩ :=
    hmain hn1 hnN 0 (isClosed_closedUnitCube 2).measurableSet hdim
  exact ⟨A, B, C, Q, ν, hA_pos, hC, by simpa using hA2, by simpa using hB, hJQ, hν_fin, hν_supp,
    hν_pos, hμ_prob, hμ_cube, hμ_energy, by simpa using hμ_gap⟩

end Witnesses

end Papers.arxiv_2304_02882
