module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Qi Chen, Zhao-Feng Ge, "A Regularized
   $(XP)^2$ Model", arXiv:2308.11648 (v2), https://arxiv.org/abs/2308.11648, DOI:
   https://doi.org/10.1088/1402-4896/ad25d4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2308_11648.CanonicalTransform
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Semiclassical Action, State-Counting Function, and Level Spacing

Formalization of Section 3 (`article2-v5.tex:203-276`) of Yu-Qi Chen and Zhao-Feng Ge,
*A Regularized $(XP)^2$ Model* (`arXiv:2308.11648v2`), using standard Lean axioms only.

## Main declarations

* `classicalAction`, `classicalAction_eq_volume_div`, `uvPhaseSpaceRegion`,
  `classicalAction_eq_uv_integral`, `volume_uvPhaseSpaceRegion`, `volume_uvPhaseSpaceRegion_eq`:
  the classical action variable $S(a) = I(E) = \frac{1}{2\pi}\oint p\,dq$ (`I`,
  `article2-v5.tex:223`) and its canonical invariance under $(x, p) \leftrightarrow (u, v)$.
* `semiclassicalStateCount`, `semiclassicalStateCount_eq_four_div_two_pi_hbar`,
  `classicalAction_div_two_pi_hbar_ne_semiclassicalStateCount`,
  `four_div_hbar_ne_semiclassicalStateCount`: the Bohr–Sommerfeld state count
  $N(E) = \mathrm{vol}(\Omega_{a,E})/(2\pi\hbar) = S(a)/\hbar$ matching `article2-v5.tex:239`
  (with $h = 2\pi\hbar$) and `article2-v5.tex:252`, together with refutations of the literal
  $S(a)/(2\pi\hbar)$ ambiguity (`article2-v5.tex:232`) and the $\hbar$-substituted
  $(4/\hbar)\int$ formula.
* `incompleteEllipticEImag`, `integral_phaseSpaceUpperBound_eq_incompleteEllipticEImag`,
  `semiclassicalStateCount_eq_incompleteEllipticEImag`,
  `incompleteEllipticEImag_paper_param_strictly_gt`, `incompleteEllipticEImag_paper_param_ne`,
  `semiclassicalStateCount_ne_v2_incompleteEllipticEImag`: exact imaginary-axis incomplete elliptic
  representation (`article2-v5.tex:246`, with $h = 2\pi\hbar$) at the repaired parameter
  $-a^4/E^2$ and strict refutations against the compiled positive parameter $+a^4/E^2$.
* `integral_phaseSpaceUpperBound_eq_elliptic`, `classicalAction_eq_elliptic`,
  `semiclassicalStateCount_eq_elliptic`, `ellipticEParam_ne_classicalPeriod_at_zero`,
  `classicalPeriod_lt_ellipticEParam_of_two_le_sq`,
  `ellipticEParam_ne_classicalPeriod_of_two_le_sq`,
  `ellipticEParam_ne_classicalPeriod_eventually`: complete elliptic integral identity
  (`article2-v5.tex:252`, fixed $\frac{4}{2\pi\hbar}$ prefactor) and refutations of v2's false
  identity `CE-2` (`article2-v5.tex:255-258`) equating $\mathcal{E}(-E^2/a^4)$ with
  $T_E = \frac{2}{a^2}\mathcal{K}(-E^2/a^4)$.
* `hasDerivAt_classicalAction`, `strictMonoOn_classicalAction`, `circularFrequency`,
  `semiclassicalEnergyGap`, `semiclassicalEnergyGap_eq_inv_deriv`,
  `semiclassicalEnergyGap_eq_circularFrequency`, `tendsto_semiclassicalEnergyGap_mul_two_log`,
  `tendsto_semiclassicalEnergyGap_div_asymptotic`, `tendsto_semiclassicalEnergyGap_mul_log`,
  `tendsto_semiclassicalEnergyGap_div_log_asymptotic`, `tendsto_semiclassicalEnergyGap_zero`,
  `tendsto_rpow_mul_semiclassicalEnergyGap_atTop`, `semiclassicalSpectrum_witness_one`:
  the derivative $dI/dE = E\,T_E / \pi$, Bohr–Sommerfeld gap $\Delta E = \pi\hbar/(T_E E)$
  (`E-s`, `article2-v5.tex:264`), high-energy logarithmic asymptotic (`E-s-lim`,
  `article2-v5.tex:270`), verification of inverse-$\ln E$ scaling (`article2-v5.tex:275`) and
  slower-than-polynomial decay, and non-vacuity witness at $(a, E, \hbar) = (1, 3, 1)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_11648

open Real Filter Set intervalIntegral MeasureTheory
open scoped Topology

/-! ### Classical action variable and canonical invariance (`I`, `article2-v5.tex:223`) -/

/-- Classical action variable
$S(a) = I(E) = \frac{1}{2\pi}\oint p\,dq = \frac{2}{\pi}\int_0^{E/|a|} g(x)\,dx$
(`I`, `article2-v5.tex:223`). -/
def classicalAction (a E : ℝ) : ℝ :=
  (2 / Real.pi) * ∫ x in (0 : ℝ)..(E / |a|), phaseSpaceUpperBound a E x

theorem classicalAction_def (a : ℝ) :
    classicalAction a =
      fun E ↦ (2 / Real.pi) * ∫ x in (0 : ℝ)..(E / |a|), phaseSpaceUpperBound a E x := (rfl)

@[simp] theorem classicalAction_apply (a E : ℝ) :
    classicalAction a E =
      (2 / Real.pi) * ∫ x in (0 : ℝ)..(E / |a|), phaseSpaceUpperBound a E x := (rfl)

/-- Positive-$a$ form of `classicalAction a E` with upper integration limit `E / a`. -/
theorem classicalAction_eq_of_pos {a : ℝ} (ha : 0 < a) (E : ℝ) :
    classicalAction a E = (2 / Real.pi) * ∫ x in (0 : ℝ)..(E / a), phaseSpaceUpperBound a E x := by
  simp [classicalAction_apply, abs_of_pos ha]

theorem classicalAction_zero_right (a : ℝ) : classicalAction a 0 = 0 := by
  simp [classicalAction_apply]

theorem classicalAction_nonneg {E : ℝ} (hE : 0 ≤ E) (a : ℝ) : 0 ≤ classicalAction a E := by
  rw [classicalAction_apply]
  refine mul_nonneg (by positivity) ?_
  refine intervalIntegral.integral_nonneg (div_nonneg hE (abs_nonneg a)) fun _ _ ↦ ?_
  rw [phaseSpaceUpperBound_apply]
  exact Real.sqrt_nonneg _

theorem classicalAction_pos_of_pos {a E : ℝ} (ha : a ≠ 0) (hE : 0 < E) :
    0 < classicalAction a E := by
  rw [classicalAction_apply]
  refine mul_pos (div_pos two_pos Real.pi_pos) ?_
  refine intervalIntegral.integral_pos (div_pos hE (abs_pos.2 ha))
    (continuous_phaseSpaceUpperBound ha E).continuousOn
    (fun _ _ ↦ by rw [phaseSpaceUpperBound_apply]; exact Real.sqrt_nonneg _)
    ⟨0, left_mem_Icc.2 (div_nonneg hE.le (abs_nonneg a)), ?_⟩
  rw [phaseSpaceUpperBound_apply, zero_pow two_ne_zero, mul_zero, sub_zero, zero_add]
  exact Real.sqrt_pos.2 (div_pos (sq_pos_of_ne_zero hE.ne') (sq_pos_of_ne_zero ha))

/-- The action variable equals the phase-space area over $2\pi$:
$S(a) = I(E) = \mathrm{vol}(\Omega_{a,E}) / (2\pi)$ (`article2-v5.tex:223, 226`). -/
theorem classicalAction_eq_volume_div {a E : ℝ} (ha : a ≠ 0) (hE : 0 ≤ E) :
    classicalAction a E = (MeasureTheory.volume (phaseSpaceRegion a E)).toReal / (2 * Real.pi) := by
  rw [volume_real_phaseSpaceRegion ha hE, classicalAction_apply]
  field_simp
  ring

/-- Allowed phase-space region in the canonical $(u, v)$ coordinates:
$\{(u, v) \in \mathbb{R}^2 \mid H_{\mathrm{uv}}(u, v) \le E^2 + a^4\}$. -/
def uvPhaseSpaceRegion (a E : ℝ) : Set (ℝ × ℝ) :=
  {w | uvHamiltonian a w ≤ E ^ 2 + a ^ 4}

theorem uvPhaseSpaceRegion_def (a E : ℝ) :
    uvPhaseSpaceRegion a E = {w | uvHamiltonian a w ≤ E ^ 2 + a ^ 4} := (rfl)

@[simp] theorem mem_uvPhaseSpaceRegion_iff (a E : ℝ) (w : ℝ × ℝ) :
    w ∈ uvPhaseSpaceRegion a E ↔ uvHamiltonian a w ≤ E ^ 2 + a ^ 4 := Iff.rfl

theorem uvPhaseSpaceRegion_eq_preimage {a : ℝ} (ha : a ≠ 0) (E : ℝ) :
    uvPhaseSpaceRegion a E = canonicalUVMap a ⁻¹' phaseSpaceRegion a E := by
  ext w
  rw [mem_preimage, mem_uvPhaseSpaceRegion_iff, mem_phaseSpaceRegion_iff,
    classicalHamiltonian_canonicalUVMap ha]

theorem measurableSet_uvPhaseSpaceRegion (a E : ℝ) :
    MeasurableSet (uvPhaseSpaceRegion a E) := by
  rw [uvPhaseSpaceRegion_def]
  have hcont : Continuous (uvHamiltonian a) := by rw [uvHamiltonian_def]; fun_prop
  exact (isClosed_le hcont continuous_const).measurableSet

/-- Canonical transformation $x = |a|\sinh u$ (`x-u`, `article2-v5.tex:186, 236-239`) in the
action integral:
$\int_0^{E/|a|} \sqrt{\frac{E^2 - a^2 x^2}{x^2 + a^2}}\,dx =
\int_0^{\mathrm{arsinh}(E/a^2)} \sqrt{E^2 - a^4 \sinh^2 u}\,du$. -/
theorem classicalAction_eq_uv_integral {a E : ℝ} (ha : a ≠ 0) :
    ∫ x in (0 : ℝ)..(E / |a|), phaseSpaceUpperBound a E x =
      ∫ u in (0 : ℝ)..Real.arsinh (E / a ^ 2), √(E ^ 2 - a ^ 4 * Real.sinh u ^ 2) := by
  set α : ℝ := Real.arsinh (E / a ^ 2)
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := α)
    (f := fun u ↦ |a| * Real.sinh u) (f' := fun u ↦ |a| * Real.cosh u)
    (g := phaseSpaceUpperBound a E)
    (fun u _ ↦ (Real.hasDerivAt_sinh u).const_mul |a|)
    (by fun_prop) (continuous_phaseSpaceUpperBound ha E).continuousOn
  have hf0 : |a| * Real.sinh 0 = 0 := by simp
  have hfα : |a| * Real.sinh α = E / |a| := by
    rw [Real.sinh_arsinh]
    have ha_abs : |a| ≠ 0 := abs_ne_zero.2 ha
    have ha2 : a ^ 2 = |a| ^ 2 := (sq_abs a).symm
    rw [ha2]
    field_simp
  rw [hf0, hfα] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  dsimp only [Function.comp_apply]
  have hc_pos : 0 < |a| * Real.cosh u := mul_pos (abs_pos.2 ha) (Real.cosh_pos u)
  have hden : (|a| * Real.sinh u) ^ 2 + a ^ 2 = (|a| * Real.cosh u) ^ 2 := by
    calc (|a| * Real.sinh u) ^ 2 + a ^ 2
        = |a| ^ 2 * (Real.sinh u ^ 2 + 1) := by rw [mul_pow, sq_abs]; ring
      _ = (|a| * Real.cosh u) ^ 2 := by
            rw [show Real.sinh u ^ 2 + 1 = Real.cosh u ^ 2 by
              linear_combination -Real.cosh_sq_sub_sinh_sq u, mul_pow]
  have hnum : E ^ 2 - a ^ 2 * (|a| * Real.sinh u) ^ 2 = E ^ 2 - a ^ 4 * Real.sinh u ^ 2 := by
    rw [mul_pow, sq_abs]; ring
  rw [phaseSpaceUpperBound_apply, hnum, hden, Real.sqrt_div' _ (sq_nonneg _),
    Real.sqrt_sq hc_pos.le, div_mul_cancel₀ _ hc_pos.ne']

private lemma abs_sinh_eq_sinh_abs (x : ℝ) : |Real.sinh x| = Real.sinh |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (Real.sinh_nonneg_iff.2 hx)]
  · rw [abs_of_nonpos hx, abs_of_nonpos (Real.sinh_nonpos_iff.2 hx), Real.sinh_neg]

private lemma abs_sinh_le_iff_abs_le {x α : ℝ} : |Real.sinh x| ≤ Real.sinh α ↔ |x| ≤ α := by
  rw [abs_sinh_eq_sinh_abs, Real.sinh_le_sinh]

private lemma mem_uvPhaseSpaceRegion_iff_mem_Icc {a E u v : ℝ} (ha : a ≠ 0)
    (hu : u ∈ Icc (-Real.arsinh (E / a ^ 2)) (Real.arsinh (E / a ^ 2))) :
    (u, v) ∈ uvPhaseSpaceRegion a E ↔
      v ∈ Icc (-√(E ^ 2 - a ^ 4 * Real.sinh u ^ 2)) √(E ^ 2 - a ^ 4 * Real.sinh u ^ 2) := by
  have hsinh : |Real.sinh u| ≤ E / a ^ 2 := by
    have h1 := abs_sinh_le_iff_abs_le.2 (abs_le.2 hu)
    rwa [Real.sinh_arsinh] at h1
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hsq : a ^ 4 * Real.sinh u ^ 2 ≤ E ^ 2 := by
    have h1 : Real.sinh u ^ 2 ≤ (E / a ^ 2) ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (abs_le.1 hsinh).1 (abs_le.1 hsinh).2
    have h2 : a ^ 4 * (E / a ^ 2) ^ 2 = E ^ 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ a ^ 4)]
  rw [mem_uvPhaseSpaceRegion_iff, uvHamiltonian_eq_sinh]
  have hiff : v ^ 2 + a ^ 4 * Real.sinh u ^ 2 + a ^ 4 ≤ E ^ 2 + a ^ 4 ↔
      v ^ 2 ≤ √(E ^ 2 - a ^ 4 * Real.sinh u ^ 2) ^ 2 := by
    rw [Real.sq_sqrt (sub_nonneg.2 hsq)]
    constructor <;> intro h <;> linarith
  rw [hiff, sq_le_sq, abs_of_nonneg (Real.sqrt_nonneg _), mem_Icc, abs_le]

/-- Exact 2D Lebesgue volume of the transformed phase-space region in $(u, v)$ coordinates. -/
theorem volume_uvPhaseSpaceRegion {a E : ℝ} (ha : a ≠ 0) (hE : 0 ≤ E) :
    MeasureTheory.volume (uvPhaseSpaceRegion a E) =
      ENNReal.ofReal
        (4 * ∫ u in (0 : ℝ)..Real.arsinh (E / a ^ 2), √(E ^ 2 - a ^ 4 * Real.sinh u ^ 2)) := by
  set α : ℝ := Real.arsinh (E / a ^ 2)
  have hα : 0 ≤ α := Real.arsinh_nonneg_iff.2 (div_nonneg hE (sq_nonneg a))
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply (measurableSet_uvPhaseSpaceRegion a E)]
  set gv : ℝ → ℝ := fun u ↦ √(E ^ 2 - a ^ 4 * Real.sinh u ^ 2)
  have hslice : (fun u : ℝ ↦ (volume : Measure ℝ) (Prod.mk u ⁻¹' uvPhaseSpaceRegion a E)) =
      (Icc (-α) α).indicator fun u ↦ ENNReal.ofReal (2 * gv u) := by
    ext u
    rw [indicator_apply]
    split_ifs with hu
    · have hpre : Prod.mk u ⁻¹' uvPhaseSpaceRegion a E = Icc (-gv u) (gv u) := by
        ext v; exact mem_uvPhaseSpaceRegion_iff_mem_Icc ha hu
      rw [hpre, Real.volume_Icc]; congr 1; ring
    · have hpre : Prod.mk u ⁻¹' uvPhaseSpaceRegion a E = ∅ := by
        ext v
        simp only [mem_preimage, mem_uvPhaseSpaceRegion_iff, uvHamiltonian_eq_sinh,
          mem_empty_iff_false, iff_false]
        intro hH; apply hu
        rw [mem_Icc, ← abs_le, ← abs_sinh_le_iff_abs_le, Real.sinh_arsinh]
        have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
        have hsq : (|Real.sinh u| * a ^ 2) ^ 2 ≤ E ^ 2 := by
          have hle : a ^ 4 * Real.sinh u ^ 2 ≤ E ^ 2 := by linarith [sq_nonneg v]
          simpa [mul_pow, sq_abs, mul_comm, show (a ^ 2) ^ 2 = a ^ 4 by ring] using hle
        exact (le_div_iff₀ ha2).2 (abs_le_of_sq_le_sq' hsq hE).2
      rw [hpre, measure_empty]
  rw [hslice, lintegral_indicator measurableSet_Icc]
  have hcont : Continuous fun u : ℝ ↦ 2 * gv u :=
    continuous_const.mul (Continuous.sqrt (by fun_prop))
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hcont.continuousOn.integrableOn_Icc
    (ae_of_all _ fun _ ↦ mul_nonneg (by norm_num) (Real.sqrt_nonneg _))]
  congr 1
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-α) 0) (hcont.intervalIntegrable (μ := volume) 0 α)
  have hneg : (∫ u in (-α)..0, 2 * gv u) = ∫ u in (0 : ℝ)..α, 2 * gv u := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := α) (fun u ↦ 2 * gv u)
    simp only [neg_zero] at hcomp
    have heven : ∀ u, gv (-u) = gv u := fun u ↦ by simp [gv, Real.sinh_neg]
    simpa [heven] using hcomp.symm
  rw [← hsplit, hneg, intervalIntegral.integral_const_mul]; ring

theorem volume_real_uvPhaseSpaceRegion {a E : ℝ} (ha : a ≠ 0) (hE : 0 ≤ E) :
    (MeasureTheory.volume (uvPhaseSpaceRegion a E)).toReal =
      4 * ∫ u in (0 : ℝ)..Real.arsinh (E / a ^ 2), √(E ^ 2 - a ^ 4 * Real.sinh u ^ 2) := by
  rw [volume_uvPhaseSpaceRegion ha hE, ENNReal.toReal_ofReal]
  refine mul_nonneg (by norm_num) ?_
  refine intervalIntegral.integral_nonneg
    (Real.arsinh_nonneg_iff.2 (div_nonneg hE (sq_nonneg a))) fun _ _ ↦ Real.sqrt_nonneg _

/-- Canonical invariance of phase-space area: the allowed region in $(u, v)$ coordinates has the
exact same 2D Lebesgue measure as `phaseSpaceRegion a E`. -/
theorem volume_uvPhaseSpaceRegion_eq {a E : ℝ} (ha : a ≠ 0) (hE : 0 ≤ E) :
    MeasureTheory.volume (uvPhaseSpaceRegion a E) =
      MeasureTheory.volume (phaseSpaceRegion a E) := by
  rw [volume_uvPhaseSpaceRegion ha hE, volume_phaseSpaceRegion ha hE,
    classicalAction_eq_uv_integral ha]

/-! ### Semiclassical state-counting function `N(E)` and `h` vs. `ħ` convention
(`article2-v5.tex:223, 232, 239, 252`) -/

/-- Semiclassical state-counting function
$N(E) = I(E) / \hbar = \mathrm{vol}(\Omega_{a,E}) / (2\pi\hbar)$, matching `article2-v5.tex:239`
(with $h = 2\pi\hbar$) and `article2-v5.tex:252`. -/
def semiclassicalStateCount (a E ħ : ℝ) : ℝ := classicalAction a E / ħ

theorem semiclassicalStateCount_def (a E : ℝ) :
    semiclassicalStateCount a E = fun ħ ↦ classicalAction a E / ħ := (rfl)

@[simp] theorem semiclassicalStateCount_apply (a E ħ : ℝ) :
    semiclassicalStateCount a E ħ = classicalAction a E / ħ := (rfl)

theorem semiclassicalStateCount_eq_integral (a E ħ : ℝ) :
    semiclassicalStateCount a E ħ =
      (2 / (Real.pi * ħ)) * ∫ x in (0 : ℝ)..(E / |a|), phaseSpaceUpperBound a E x := by
  rw [semiclassicalStateCount_apply, classicalAction_apply]
  ring

theorem semiclassicalStateCount_eq_integral_of_pos {a : ℝ} (ha : 0 < a) (E ħ : ℝ) :
    semiclassicalStateCount a E ħ =
      (2 / (Real.pi * ħ)) * ∫ x in (0 : ℝ)..(E / a), phaseSpaceUpperBound a E x := by
  simpa [abs_of_pos ha] using semiclassicalStateCount_eq_integral a E ħ

theorem semiclassicalStateCount_eq_volume_div {a E : ℝ} (ha : a ≠ 0) (hE : 0 ≤ E) (ħ : ℝ) :
    semiclassicalStateCount a E ħ =
      (MeasureTheory.volume (phaseSpaceRegion a E)).toReal / (2 * Real.pi * ħ) := by
  rw [semiclassicalStateCount_apply, classicalAction_eq_volume_div ha hE, div_div]

theorem semiclassicalStateCount_pos_of_pos {a E ħ : ℝ} (ha : a ≠ 0) (hE : 0 < E) (hħ : 0 < ħ) :
    0 < semiclassicalStateCount a E ħ :=
  div_pos (classicalAction_pos_of_pos ha hE) hħ

/-- Exact v2 integral representation (`article2-v5.tex:239`) with Planck's constant $h = 2\pi\hbar$
and the fixed $\frac{4}{2\pi\hbar}$ prefactor in `article2-v5.tex:252`. -/
theorem semiclassicalStateCount_eq_four_div_two_pi_hbar (a E ħ : ℝ) :
    semiclassicalStateCount a E ħ =
      (4 / (2 * Real.pi * ħ)) * ∫ x in (0 : ℝ)..(E / |a|), phaseSpaceUpperBound a E x := by
  rw [semiclassicalStateCount_eq_integral]
  have h4 : (4 : ℝ) / (2 * Real.pi * ħ) = 2 / (Real.pi * ħ) := by
    rw [mul_assoc, div_mul_eq_div_div, show (4 : ℝ) / 2 = 2 by norm_num]
  rw [h4]

/-- Erratum (`article2-v5.tex:223, 232`): since $S(a) = \frac{1}{2\pi}\oint p\,dq$ (`I`,
`article2-v5.tex:223`) already divides by $2\pi$, reading `N(E) ≡ S(a) / h`
(`article2-v5.tex:232`) with $h = 2\pi\hbar$ introduces an extraneous $1/(2\pi)$ factor relative to
`article2-v5.tex:239, 252`. -/
theorem classicalAction_div_two_pi_hbar_ne_semiclassicalStateCount {a E ħ : ℝ} (ha : a ≠ 0)
    (hE : 0 < E) (hħ : ħ ≠ 0) :
    classicalAction a E / (2 * Real.pi * ħ) ≠ semiclassicalStateCount a E ħ := by
  have hdiv : classicalAction a E / (2 * Real.pi * ħ) =
      semiclassicalStateCount a E ħ / (2 * Real.pi) := by
    rw [semiclassicalStateCount_apply, mul_comm (2 * Real.pi) ħ, ← div_div]
  rw [hdiv]
  intro heq
  have hN : semiclassicalStateCount a E ħ ≠ 0 :=
    div_ne_zero (classicalAction_pos_of_pos ha hE).ne' hħ
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have h1 : semiclassicalStateCount a E ħ = semiclassicalStateCount a E ħ * (2 * Real.pi) :=
    (div_eq_iff hpi).1 heq
  have h2 : 1 = 2 * Real.pi := mul_left_cancel₀ hN (by simpa using h1)
  linarith [Real.two_le_pi]

/-- Erratum (`article2-v5.tex:232, 239`): if `h` in `article2-v5.tex:232` is read as $\hbar$,
then $(4/\hbar)\int_0^{E/|a|} g(x)\,dx$ (`article2-v5.tex:239`) exceeds `semiclassicalStateCount`
(`article2-v5.tex:252`) by $2\pi$. -/
theorem four_div_hbar_ne_semiclassicalStateCount {a E ħ : ℝ} (ha : a ≠ 0) (hE : 0 < E)
    (hħ : ħ ≠ 0) :
    (4 / ħ) * ∫ x in (0 : ℝ)..(E / |a|), phaseSpaceUpperBound a E x ≠
      semiclassicalStateCount a E ħ := by
  have hmul : (4 / ħ) * ∫ x in (0 : ℝ)..(E / |a|), phaseSpaceUpperBound a E x =
      2 * Real.pi * semiclassicalStateCount a E ħ := by
    rw [semiclassicalStateCount_eq_integral]
    field_simp
    ring
  rw [hmul]
  intro heq
  have hN : semiclassicalStateCount a E ħ ≠ 0 :=
    div_ne_zero (classicalAction_pos_of_pos ha hE).ne' hħ
  have hpi : 2 * Real.pi = 1 := mul_right_cancel₀ hN (by simpa using heq)
  linarith [Real.two_le_pi]

/-! ### Incomplete elliptic integral representation and sign erratum (`article2-v5.tex:246`) -/

/-- Imaginary-axis incomplete elliptic integral of the second kind:
$\mathcal{E}(i\alpha \mid m) = i \int_0^\alpha (1 - m \sin^2(i u))^{1/2}\,du$. -/
def incompleteEllipticEImag (α : ℝ) (m : ℂ) : ℂ :=
  Complex.I * ∫ u in (0 : ℝ)..α, (1 - m * Complex.sin (Complex.I * u) ^ 2) ^ (1 / 2 : ℂ)

theorem incompleteEllipticEImag_def (α : ℝ) :
    incompleteEllipticEImag α =
      fun m ↦ Complex.I * ∫ u in (0 : ℝ)..α,
        (1 - m * Complex.sin (Complex.I * u) ^ 2) ^ (1 / 2 : ℂ) := (rfl)

@[simp] theorem incompleteEllipticEImag_apply (α : ℝ) (m : ℂ) :
    incompleteEllipticEImag α m =
      Complex.I * ∫ u in (0 : ℝ)..α,
        (1 - m * Complex.sin (Complex.I * u) ^ 2) ^ (1 / 2 : ℂ) := (rfl)

private lemma complex_integrand_imag_eq_of_nonneg (r u : ℝ)
    (hnonneg : 0 ≤ 1 + r * Real.sinh u ^ 2) :
    (1 - (r : ℂ) * Complex.sin (Complex.I * u) ^ 2) ^ (1 / 2 : ℂ) =
      ((√(1 + r * Real.sinh u ^ 2) : ℝ) : ℂ) := by
  have hsin : Complex.sin (Complex.I * (u : ℂ)) ^ 2 = -((Real.sinh u : ℝ) : ℂ) ^ 2 := by
    rw [mul_comm Complex.I (u : ℂ), Complex.sin_mul_I, mul_pow, Complex.I_sq,
      ← Complex.ofReal_sinh]
    ring
  have hrad : 1 - (r : ℂ) * Complex.sin (Complex.I * (u : ℂ)) ^ 2 =
      ((1 + r * Real.sinh u ^ 2 : ℝ) : ℂ) := by
    rw [hsin]
    push_cast
    ring
  rw [hrad, Real.sqrt_eq_rpow, Complex.ofReal_cpow hnonneg (1 / 2 : ℝ)]
  push_cast
  rfl

private lemma neg_I_mul_incompleteEllipticEImag_of_nonneg {α E r : ℝ} (hE : 0 ≤ E)
    (hnonneg : ∀ u ∈ uIcc 0 α, 0 ≤ 1 + r * Real.sinh u ^ 2) :
    -Complex.I * (E : ℂ) * incompleteEllipticEImag α (r : ℂ) =
      ((∫ u in (0 : ℝ)..α, √(E ^ 2 * (1 + r * Real.sinh u ^ 2)) : ℝ) : ℂ) := by
  have hcongr : (∫ u in (0 : ℝ)..α,
        (1 - (r : ℂ) * Complex.sin (Complex.I * u) ^ 2) ^ (1 / 2 : ℂ)) =
      ((∫ u in (0 : ℝ)..α, √(1 + r * Real.sinh u ^ 2) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun u hu ↦
      complex_integrand_imag_eq_of_nonneg r u (hnonneg u hu)
  rw [incompleteEllipticEImag_apply, hcongr]
  have hi : -Complex.I * (E : ℂ) * (Complex.I *
        ((∫ u in (0 : ℝ)..α, √(1 + r * Real.sinh u ^ 2) : ℝ) : ℂ)) =
      ((E * ∫ u in (0 : ℝ)..α, √(1 + r * Real.sinh u ^ 2) : ℝ) : ℂ) := by
    calc -Complex.I * (E : ℂ) * (Complex.I *
          ((∫ u in (0 : ℝ)..α, √(1 + r * Real.sinh u ^ 2) : ℝ) : ℂ))
        = (-(Complex.I * Complex.I)) * (E : ℂ) *
            ((∫ u in (0 : ℝ)..α, √(1 + r * Real.sinh u ^ 2) : ℝ) : ℂ) := by ring
      _ = ((E * ∫ u in (0 : ℝ)..α, √(1 + r * Real.sinh u ^ 2) : ℝ) : ℂ) := by
            rw [Complex.I_mul_I, neg_neg, one_mul, Complex.ofReal_mul]
  rw [hi]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [Real.sqrt_mul (sq_nonneg E), Real.sqrt_sq hE]

/-- Exact imaginary-axis incomplete elliptic integral representation of the phase-space action
integral (`article2-v5.tex:246`, repaired parameter $m = -a^4 / E^2$):
$\int_0^{E/|a|} g(x)\,dx =
-i E\,\mathcal{E}\bigl(i\mathrm{arsinh}(E/a^2)\,\big|\,-a^4/E^2\bigr)$. -/
theorem integral_phaseSpaceUpperBound_eq_incompleteEllipticEImag {a E : ℝ} (ha : a ≠ 0)
    (hE : 0 < E) :
    ((∫ x in (0 : ℝ)..(E / |a|), phaseSpaceUpperBound a E x : ℝ) : ℂ) =
      -Complex.I * (E : ℂ) *
        incompleteEllipticEImag (Real.arsinh (E / a ^ 2)) (-((a ^ 4 / E ^ 2 : ℝ) : ℂ)) := by
  set α : ℝ := Real.arsinh (E / a ^ 2)
  have hα : 0 ≤ α := Real.arsinh_nonneg_iff.2 (div_nonneg hE.le (sq_nonneg a))
  have hnonneg : ∀ u ∈ uIcc 0 α, 0 ≤ 1 + -(a ^ 4 / E ^ 2) * Real.sinh u ^ 2 := fun u hu ↦ by
    rw [uIcc_of_le hα] at hu
    have hsinh : |Real.sinh u| ≤ E / a ^ 2 := by
      have h1 := abs_sinh_le_iff_abs_le.2 (abs_le.2 ⟨by linarith [hu.1], hu.2⟩)
      rwa [Real.sinh_arsinh] at h1
    have hsq : Real.sinh u ^ 2 ≤ (E / a ^ 2) ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (abs_le.1 hsinh).1 (abs_le.1 hsinh).2
    have hprod : (a ^ 4 / E ^ 2) * (E / a ^ 2) ^ 2 = 1 := by field_simp
    have hle : (a ^ 4 / E ^ 2) * Real.sinh u ^ 2 ≤ 1 := by
      calc (a ^ 4 / E ^ 2) * Real.sinh u ^ 2
          ≤ (a ^ 4 / E ^ 2) * (E / a ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 1 := hprod
    linarith
  have heval := neg_I_mul_incompleteEllipticEImag_of_nonneg hE.le hnonneg
  rw [Complex.ofReal_neg] at heval
  rw [heval]
  congr 1
  rw [classicalAction_eq_uv_integral ha]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  congr 1
  field_simp
  ring

/-- Repaired incomplete elliptic formula (`article2-v5.tex:246`, $h = 2\pi\hbar$) for
`semiclassicalStateCount a E ħ` with prefactor $-2i / (\pi\hbar) = -4i / (2\pi\hbar)$ and
parameter $-a^4 / E^2$. -/
theorem semiclassicalStateCount_eq_incompleteEllipticEImag {a E : ℝ} (ha : a ≠ 0) (hE : 0 < E)
    (ħ : ℝ) :
    (semiclassicalStateCount a E ħ : ℂ) =
      -((2 * Complex.I) / (Real.pi * ħ)) * E *
        incompleteEllipticEImag (Real.arsinh (E / a ^ 2)) (-((a ^ 4 / E ^ 2 : ℝ) : ℂ)) := by
  rw [semiclassicalStateCount_eq_integral, Complex.ofReal_mul,
    integral_phaseSpaceUpperBound_eq_incompleteEllipticEImag ha hE]
  push_cast
  ring

private lemma paper_incompleteEllipticEImag_eval {a E : ℝ} (hE : 0 < E) :
    -Complex.I * (E : ℂ) *
        incompleteEllipticEImag (Real.arsinh (E / a ^ 2)) ((a ^ 4 / E ^ 2 : ℝ) : ℂ) =
      ((∫ u in (0 : ℝ)..Real.arsinh (E / a ^ 2), √(E ^ 2 + a ^ 4 * Real.sinh u ^ 2) : ℝ) : ℂ) := by
  rw [neg_I_mul_incompleteEllipticEImag_of_nonneg hE.le fun _ _ ↦ by positivity]
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  congr 1
  field_simp

/-- Erratum (`article2-v5.tex:246`): evaluating the incomplete elliptic representation at the
compiled positive parameter $m = +a^4 / E^2$ gives a strictly larger real value than
$\int_0^{E/|a|} g(x)\,dx$. -/
theorem incompleteEllipticEImag_paper_param_strictly_gt {a E : ℝ} (ha : a ≠ 0) (hE : 0 < E) :
    ∫ x in (0 : ℝ)..(E / |a|), phaseSpaceUpperBound a E x <
      (-Complex.I * (E : ℂ) *
        incompleteEllipticEImag (Real.arsinh (E / a ^ 2)) ((a ^ 4 / E ^ 2 : ℝ) : ℂ)).re := by
  set α : ℝ := Real.arsinh (E / a ^ 2)
  have hα : 0 < α := Real.arsinh_pos_iff.2 (div_pos hE (sq_pos_of_ne_zero ha))
  rw [classicalAction_eq_uv_integral ha, paper_incompleteEllipticEImag_eval hE,
    Complex.ofReal_re]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hα
    (Continuous.continuousOn (Continuous.sqrt (by fun_prop)))
    (Continuous.continuousOn (Continuous.sqrt (by fun_prop))) ?_ ?_
  · intro u _
    have hnn : 0 ≤ a ^ 4 * Real.sinh u ^ 2 := by positivity
    exact Real.sqrt_le_sqrt (by linarith)
  · refine ⟨α, right_mem_Icc.2 hα.le, Real.sqrt_lt_sqrt ?_ ?_⟩
    · rw [Real.sinh_arsinh]
      have ha4 : a ^ 4 ≠ 0 := pow_ne_zero 4 ha
      have heq : E ^ 2 - a ^ 4 * (E / a ^ 2) ^ 2 = 0 := by field_simp; ring
      linarith
    · have hpos : 0 < a ^ 4 * Real.sinh α ^ 2 := by
        rw [Real.sinh_arsinh]
        positivity
      linarith

/-- Erratum (`article2-v5.tex:246`): the raw action integral disagrees with the compiled right-hand
side at parameter $+a^4 / E^2$. -/
theorem incompleteEllipticEImag_paper_param_ne {a E : ℝ} (ha : a ≠ 0) (hE : 0 < E) :
    ((∫ x in (0 : ℝ)..(E / |a|), phaseSpaceUpperBound a E x : ℝ) : ℂ) ≠
      -Complex.I * (E : ℂ) *
        incompleteEllipticEImag (Real.arsinh (E / a ^ 2)) ((a ^ 4 / E ^ 2 : ℝ) : ℂ) := by
  intro h
  have hre := congrArg Complex.re h
  rw [Complex.ofReal_re] at hre
  exact (incompleteEllipticEImag_paper_param_strictly_gt ha hE).ne hre

/-- Erratum (`article2-v5.tex:246`): even with $h = 2\pi\hbar$ giving the prefactor
$-\frac{4i}{2\pi\hbar}$, the compiled positive parameter $+a^4 / E^2$ fails to match
`semiclassicalStateCount a E ħ` for all $a \ne 0$, $E > 0$, and $\hbar \ne 0$. -/
theorem semiclassicalStateCount_ne_v2_incompleteEllipticEImag {a E ħ : ℝ} (ha : a ≠ 0)
    (hE : 0 < E) (hħ : ħ ≠ 0) :
    (semiclassicalStateCount a E ħ : ℂ) ≠
      -((4 * Complex.I) / (2 * Real.pi * ħ)) * E *
        incompleteEllipticEImag (Real.arsinh (E / a ^ 2)) ((a ^ 4 / E ^ 2 : ℝ) : ℂ) := by
  have hrhs : -((4 * Complex.I) / (2 * (Real.pi : ℂ) * (ħ : ℂ))) * (E : ℂ) *
        incompleteEllipticEImag (Real.arsinh (E / a ^ 2)) ((a ^ 4 / E ^ 2 : ℝ) : ℂ) =
      ((4 / (2 * Real.pi * ħ) : ℝ) : ℂ) * (-Complex.I * (E : ℂ) *
        incompleteEllipticEImag (Real.arsinh (E / a ^ 2)) ((a ^ 4 / E ^ 2 : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [semiclassicalStateCount_eq_four_div_two_pi_hbar, Complex.ofReal_mul, hrhs]
  intro h
  have hcoeff : ((4 / (2 * Real.pi * ħ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2
      (div_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hħ))
  exact incompleteEllipticEImag_paper_param_ne ha hE (mul_left_cancel₀ hcoeff h)

/-! ### Complete elliptic integral identity (`article2-v5.tex:252`) and `CE-2` refutation
(`article2-v5.tex:255-258`) -/

/-- Exact complete elliptic integral identity (`article2-v5.tex:252`) for all $a \ne 0$ and
$0 \le E$:
$\int_0^{E/|a|} \sqrt{\frac{E^2 - a^2 x^2}{x^2 + a^2}}\,dx =
\frac{E^2 + a^4}{a^2}\mathcal{K}(-E^2/a^4) - a^2 \mathcal{E}(-E^2/a^4)$. -/
theorem integral_phaseSpaceUpperBound_eq_elliptic {a E : ℝ} (ha : a ≠ 0) (hE : 0 ≤ E) :
    ∫ x in (0 : ℝ)..(E / |a|), phaseSpaceUpperBound a E x =
      ((E ^ 2 + a ^ 4) / a ^ 2) * TauCeti.Real.ellipticKParam (-E ^ 2 / a ^ 4) -
        a ^ 2 * TauCeti.Real.ellipticEParam (-E ^ 2 / a ^ 4) := by
  rcases eq_or_lt_of_le hE with rfl | hEpos
  · simp only [zero_div, intervalIntegral.integral_same, zero_pow two_ne_zero, zero_add,
      neg_zero, TauCeti.Real.ellipticKParam_zero, TauCeti.Real.ellipticEParam_zero]
    field_simp
    ring
  · set s : ℝ := -E ^ 2 / a ^ 4
    have hs_lt : s < 1 := by
      have : 0 ≤ E ^ 2 / a ^ 4 := by positivity
      linarith [show s = -(E ^ 2 / a ^ 4) by ring]
    have hs_ne : s ≠ 0 := by
      simp only [s, ne_eq, div_eq_zero_iff, neg_eq_zero, pow_eq_zero_iff two_ne_zero, not_or]
      exact ⟨hEpos.ne', pow_ne_zero 4 ha⟩
    have hs_nonneg : 0 ≤ -s := by dsimp only [s]; rw [neg_div, neg_neg]; positivity
    have hsub := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := π / 2)
      (f := fun θ ↦ (E / |a|) * Real.sin θ) (f' := fun θ ↦ (E / |a|) * Real.cos θ)
      (g := phaseSpaceUpperBound a E) (fun θ _ ↦ (Real.hasDerivAt_sin θ).const_mul (E / |a|))
      (by fun_prop) (continuous_phaseSpaceUpperBound ha E).continuousOn
    simp only [Real.sin_zero, mul_zero, Real.sin_pi_div_two, mul_one, Function.comp_apply] at hsub
    have htrig : (∫ θ in (0 : ℝ)..π / 2,
          phaseSpaceUpperBound a E ((E / |a|) * Real.sin θ) * ((E / |a|) * Real.cos θ)) =
        ∫ θ in (0 : ℝ)..π / 2,
          (E ^ 2 / a ^ 2) * ((1 - s * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) -
            Real.sin θ ^ 2 * (1 - s * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ)) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le pi_div_two_pos.le] at hθ
      have hcos0 : 0 ≤ Real.cos θ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
      have ha_abs : 0 < |a| := abs_pos.2 ha
      have hΔ : 0 < 1 - s * Real.sin θ ^ 2 := by
        linarith [mul_nonneg hs_nonneg (sq_nonneg (Real.sin θ))]
      have hnum : E ^ 2 - a ^ 2 * ((E / |a|) * Real.sin θ) ^ 2 = (E * Real.cos θ) ^ 2 := by
        calc E ^ 2 - a ^ 2 * ((E / |a|) * Real.sin θ) ^ 2
            = E ^ 2 * (1 - Real.sin θ ^ 2) := by
                rw [mul_pow, div_pow, sq_abs]; field_simp
          _ = (E * Real.cos θ) ^ 2 := by rw [← Real.cos_sq', mul_pow]
      have hden : ((E / |a|) * Real.sin θ) ^ 2 + a ^ 2 = a ^ 2 * (1 - s * Real.sin θ ^ 2) := by
        simp only [s]; rw [mul_pow, div_pow, sq_abs]; field_simp; ring
      rw [phaseSpaceUpperBound_apply, hnum, hden, Real.sqrt_div (sq_nonneg _),
        Real.sqrt_sq (mul_nonneg hEpos.le hcos0), Real.sqrt_mul (sq_nonneg a),
        Real.sqrt_sq_eq_abs]
      have hrpow : (√(1 - s * Real.sin θ ^ 2))⁻¹ = (1 - s * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hΔ.le, neg_div]
      have hcos2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := Real.cos_sq' θ
      calc (E * Real.cos θ / (|a| * √(1 - s * Real.sin θ ^ 2))) * (E / |a| * Real.cos θ)
          = (E ^ 2 / |a| ^ 2) * (Real.cos θ ^ 2 * (√(1 - s * Real.sin θ ^ 2))⁻¹) := by ring
        _ = (E ^ 2 / a ^ 2) * ((1 - Real.sin θ ^ 2) * (1 - s * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ)) := by
              rw [sq_abs, hrpow, hcos2]
        _ = (E ^ 2 / a ^ 2) * ((1 - s * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) -
              Real.sin θ ^ 2 * (1 - s * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ)) := by ring
    have hc1 : Continuous fun θ : ℝ ↦ (1 - s * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) :=
      Continuous.rpow_const (by fun_prop) fun θ ↦ Or.inl
        (by linarith [mul_nonneg hs_nonneg (sq_nonneg (Real.sin θ))])
    have hc2 : Continuous fun θ : ℝ ↦ Real.sin θ ^ 2 * (1 - s * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) :=
      (Real.continuous_sin.pow 2).mul hc1
    rw [← hsub, htrig, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      ← TauCeti.Real.ellipticKParam_def,
      TauCeti.Real.integral_sin_sq_mul_rpow_neg_half hs_lt hs_ne]
    simp only [s]; field_simp; ring

theorem classicalAction_eq_elliptic {a E : ℝ} (ha : a ≠ 0) (hE : 0 ≤ E) :
    classicalAction a E =
      (2 / Real.pi) * (((E ^ 2 + a ^ 4) / a ^ 2) * TauCeti.Real.ellipticKParam (-E ^ 2 / a ^ 4) -
        a ^ 2 * TauCeti.Real.ellipticEParam (-E ^ 2 / a ^ 4)) := by
  rw [classicalAction_apply, integral_phaseSpaceUpperBound_eq_elliptic ha hE]

/-- Exact complete elliptic formula (`article2-v5.tex:252`, where v2 fixes the prefactor to
$\frac{4}{2\pi\hbar} = \frac{2}{\pi\hbar}$) for `semiclassicalStateCount a E ħ`. -/
theorem semiclassicalStateCount_eq_elliptic {a E : ℝ} (ha : a ≠ 0) (hE : 0 ≤ E) (ħ : ℝ) :
    semiclassicalStateCount a E ħ =
      (2 / (Real.pi * ħ)) *
        (((E ^ 2 + a ^ 4) / a ^ 2) * TauCeti.Real.ellipticKParam (-E ^ 2 / a ^ 4) -
          a ^ 2 * TauCeti.Real.ellipticEParam (-E ^ 2 / a ^ 4)) := by
  rw [semiclassicalStateCount_eq_integral,
    integral_phaseSpaceUpperBound_eq_elliptic ha hE]

/-- Integral expression of `TauCeti.Real.ellipticEParam (-E ^ 2 / a ^ 4)`, matching the middle
integral of Eq. (`CE-2`) (`article2-v5.tex:255-258`). -/
theorem ellipticEParam_neg_sq_div_eq_integral (a E : ℝ) :
    TauCeti.Real.ellipticEParam (-E ^ 2 / a ^ 4) =
      ∫ θ in (0 : ℝ)..π / 2, √(1 + (E ^ 2 / a ^ 4) * Real.sin θ ^ 2) := by
  rw [TauCeti.Real.ellipticEParam_def]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [show 1 - (-E ^ 2 / a ^ 4) * Real.sin θ ^ 2 = 1 + (E ^ 2 / a ^ 4) * Real.sin θ ^ 2 by ring,
    Real.sqrt_eq_rpow]

/-- Erratum (`CE-2`, `article2-v5.tex:255-258`): at $E = 0$,
$\mathcal{E}(0) = \pi/2 \ne \pi/a^2 = \frac{2}{a^2}\mathcal{K}(0) = T_0$ whenever $a \ne 0$ and
$a^2 \ne 2$. -/
theorem ellipticEParam_ne_classicalPeriod_at_zero {a : ℝ} (ha : a ≠ 0) (ha2 : a ^ 2 ≠ 2) :
    TauCeti.Real.ellipticEParam (-((0 : ℝ) ^ 2) / a ^ 4) ≠ classicalPeriod a 0 := by
  rw [classicalPeriod_def]
  simp only [zero_pow two_ne_zero, neg_zero, zero_div, TauCeti.Real.ellipticEParam_zero,
    TauCeti.Real.ellipticKParam_zero]
  intro h
  have h1 : 2 / a ^ 2 = 1 :=
    mul_right_cancel₀ pi_div_two_pos.ne' (by simpa using h.symm)
  exact ha2 ((div_eq_one_iff_eq (pow_ne_zero 2 ha)).1 h1).symm

/-- Erratum (`CE-2`, `article2-v5.tex:255-258`): whenever $2 \le a^2$ and $E \ne 0$,
$T_E = \frac{2}{a^2}\mathcal{K}(-E^2/a^4) \le \mathcal{K}(-E^2/a^4) < \mathcal{E}(-E^2/a^4)$. -/
theorem classicalPeriod_lt_ellipticEParam_of_two_le_sq {a E : ℝ} (ha : 2 ≤ a ^ 2)
    (hE : E ≠ 0) :
    classicalPeriod a E < TauCeti.Real.ellipticEParam (-E ^ 2 / a ^ 4) := by
  have ha2 : 0 < a ^ 2 := by linarith
  have ha4 : 0 < a ^ 4 := by
    rw [show a ^ 4 = (a ^ 2) ^ 2 by ring]
    exact sq_pos_of_pos ha2
  have hs_neg : -E ^ 2 / a ^ 4 < 0 := by
    have hpos : 0 < E ^ 2 / a ^ 4 := div_pos (sq_pos_of_ne_zero hE) ha4
    linarith [show -E ^ 2 / a ^ 4 = -(E ^ 2 / a ^ 4) by ring]
  have hK_pos : 0 < TauCeti.Real.ellipticKParam (-E ^ 2 / a ^ 4) :=
    TauCeti.Real.ellipticKParam_pos (hs_neg.trans zero_lt_one)
  have hcoeff : 2 / a ^ 2 ≤ 1 := (div_le_one ha2).2 ha
  have hle : classicalPeriod a E ≤ TauCeti.Real.ellipticKParam (-E ^ 2 / a ^ 4) := by
    rw [classicalPeriod_def]
    exact mul_le_of_le_one_left hK_pos.le hcoeff
  exact hle.trans_lt (TauCeti.Real.ellipticKParam_lt_ellipticEParam_of_neg hs_neg)

/-- Erratum (`CE-2`, `article2-v5.tex:255-258`): strict inequality implies
$\mathcal{E}(-E^2/a^4) \ne \frac{2}{a^2}\mathcal{K}(-E^2/a^4)$ for $2 \le a^2$ and $E \ne 0$. -/
theorem ellipticEParam_ne_classicalPeriod_of_two_le_sq {a E : ℝ} (ha : 2 ≤ a ^ 2)
    (hE : E ≠ 0) :
    TauCeti.Real.ellipticEParam (-E ^ 2 / a ^ 4) ≠ classicalPeriod a E :=
  (classicalPeriod_lt_ellipticEParam_of_two_le_sq ha hE).ne'

/-- Erratum (`CE-2`, `article2-v5.tex:255-258`): for every $a \ne 0$, since
$\mathcal{E}(-E^2/a^4) \ge \pi/2$ while $T_E \to 0$ as $E \to \infty$, Eq. (`CE-2`) fails
eventually for all sufficiently large $E$. -/
theorem ellipticEParam_ne_classicalPeriod_eventually {a : ℝ} (ha : a ≠ 0) :
    ∀ᶠ E in atTop, TauCeti.Real.ellipticEParam (-E ^ 2 / a ^ 4) ≠ classicalPeriod a E := by
  have hT_lt : ∀ᶠ E in atTop, classicalPeriod a E < Real.pi / 2 :=
    (tendsto_classicalPeriod_zero ha).eventually (Iio_mem_nhds pi_div_two_pos)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hT_lt] with E hE hT
  have hs_neg : -E ^ 2 / a ^ 4 < 0 := by
    have hpos : 0 < E ^ 2 / a ^ 4 := div_pos (sq_pos_of_ne_zero hE.ne') (by positivity)
    linarith [show -E ^ 2 / a ^ 4 = -(E ^ 2 / a ^ 4) by ring]
  exact (hT.trans (TauCeti.Real.pi_div_two_lt_ellipticEParam_of_neg hs_neg)).ne'

/-! ### Derivative $dI/dE$, level spacing $\Delta E$, and asymptotics (`E-s`, `E-s-lim`) -/

/-- Exact derivative of the classical action variable:
for $a \ne 0$ and $0 < E$, $\frac{dI}{dE} = \frac{E\,T_E}{\pi}$. -/
theorem hasDerivAt_classicalAction {a E : ℝ} (ha : a ≠ 0) (hE : 0 < E) :
    HasDerivAt (classicalAction a) (E * classicalPeriod a E / Real.pi) E := by
  set F : ℝ → ℝ := fun e ↦
    (2 / Real.pi) *
      (((e ^ 2 + a ^ 4) / a ^ 2) * TauCeti.Real.ellipticKParam (-e ^ 2 / a ^ 4) -
        a ^ 2 * TauCeti.Real.ellipticEParam (-e ^ 2 / a ^ 4))
  have hs_lt : -E ^ 2 / a ^ 4 < 1 := by
    have hnn : 0 ≤ E ^ 2 / a ^ 4 := by positivity
    rw [neg_div]; linarith
  have hs_ne : -E ^ 2 / a ^ 4 ≠ 0 := by
    simp only [ne_eq, div_eq_zero_iff, neg_eq_zero, pow_eq_zero_iff two_ne_zero, not_or]
    exact ⟨hE.ne', pow_ne_zero 4 ha⟩
  have hs_deriv : HasDerivAt (fun e : ℝ ↦ -e ^ 2 / a ^ 4) (-2 * E / a ^ 4) E :=
    (((hasDerivAt_pow 2 E).neg).div_const (a ^ 4)).congr_deriv (by simp)
  have hK := (TauCeti.Real.hasDerivAt_ellipticKParam hs_lt hs_ne).comp E hs_deriv
  have hEparam := (TauCeti.Real.hasDerivAt_ellipticEParam hs_lt hs_ne).comp E hs_deriv
  have hcoeff : HasDerivAt (fun e : ℝ ↦ (e ^ 2 + a ^ 4) / a ^ 2) (2 * E / a ^ 2) E :=
    (((hasDerivAt_pow 2 E).add_const (a ^ 4)).div_const (a ^ 2)).congr_deriv (by simp)
  have hF : HasDerivAt F (E * classicalPeriod a E / Real.pi) E := by
    refine (((hcoeff.mul hK).sub (hEparam.const_mul (a ^ 2))).const_mul (2 / Real.pi)).congr_deriv
      ?_
    dsimp only [Function.comp_apply]
    rw [classicalPeriod_def]
    have ha4 : a ^ 4 ≠ 0 := pow_ne_zero 4 ha
    have hE2 : E ≠ 0 := hE.ne'
    have h1s : 1 - -E ^ 2 / a ^ 4 = (E ^ 2 + a ^ 4) / a ^ 4 := by field_simp; ring
    have hsum : E ^ 2 + a ^ 4 ≠ 0 := by positivity
    rw [h1s]
    set K := TauCeti.Real.ellipticKParam (-E ^ 2 / a ^ 4)
    set Ep := TauCeti.Real.ellipticEParam (-E ^ 2 / a ^ 4)
    field_simp; ring
  refine hF.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hE] with e he
  exact classicalAction_eq_elliptic ha (le_of_lt he)

/-- For $a \ne 0$, `classicalAction a` is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_classicalAction {a : ℝ} (ha : a ≠ 0) :
    StrictMonoOn (classicalAction a) (Set.Ici 0) := by
  set F : ℝ → ℝ := fun e ↦
    (2 / Real.pi) *
      (((e ^ 2 + a ^ 4) / a ^ 2) * TauCeti.Real.ellipticKParam (-e ^ 2 / a ^ 4) -
        a ^ 2 * TauCeti.Real.ellipticEParam (-e ^ 2 / a ^ 4))
  have hF_cont : Continuous F := by
    have hmap : Continuous fun e : ℝ ↦ -e ^ 2 / a ^ 4 := by fun_prop
    have hmaps : MapsTo (fun e : ℝ ↦ -e ^ 2 / a ^ 4) univ (Iio 1) := fun e _ ↦ by
      have hnn : 0 ≤ e ^ 2 / a ^ 4 := by positivity
      dsimp only; rw [mem_Iio, neg_div]; linarith
    have hKc := continuousOn_univ.1 (TauCeti.Real.continuousOn_ellipticKParam.comp
      hmap.continuousOn hmaps)
    have hEc := continuousOn_univ.1 (TauCeti.Real.continuousOn_ellipticEParam.comp
      hmap.continuousOn hmaps)
    exact continuous_const.mul ((((by fun_prop : Continuous fun e : ℝ ↦ (e ^ 2 + a ^ 4) / a ^ 2).mul
      hKc).sub (continuous_const.mul hEc)))
  have hcont : ContinuousOn (classicalAction a) (Ici 0) :=
    hF_cont.continuousOn.congr fun _ he ↦ classicalAction_eq_elliptic ha he
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont fun E hE ↦ ?_
  rw [interior_Ici] at hE
  rw [(hasDerivAt_classicalAction ha hE).deriv]
  exact div_pos (mul_pos hE (classicalPeriod_pos ha E)) Real.pi_pos

/-- Classical circular frequency $\omega_E = 2\pi / T_E$ (`E-s`, `article2-v5.tex:264, 267`). -/
def circularFrequency (a E : ℝ) : ℝ := 2 * Real.pi / classicalPeriod a E

theorem circularFrequency_def (a : ℝ) :
    circularFrequency a = fun E ↦ 2 * Real.pi / classicalPeriod a E := (rfl)

@[simp] theorem circularFrequency_apply (a E : ℝ) :
    circularFrequency a E = 2 * Real.pi / classicalPeriod a E := (rfl)

theorem circularFrequency_pos {a : ℝ} (ha : a ≠ 0) (E : ℝ) : 0 < circularFrequency a E :=
  div_pos (mul_pos two_pos Real.pi_pos) (classicalPeriod_pos ha E)

/-- Semiclassical energy gap between adjacent bound states:
$\Delta E = \frac{\pi \hbar}{T_E E}$ (`E-s`, `article2-v5.tex:264`). -/
def semiclassicalEnergyGap (a E ħ : ℝ) : ℝ := Real.pi * ħ / (classicalPeriod a E * E)

theorem semiclassicalEnergyGap_def (a E : ℝ) :
    semiclassicalEnergyGap a E = fun ħ ↦ Real.pi * ħ / (classicalPeriod a E * E) := (rfl)

@[simp] theorem semiclassicalEnergyGap_apply (a E ħ : ℝ) :
    semiclassicalEnergyGap a E ħ = Real.pi * ħ / (classicalPeriod a E * E) := (rfl)

theorem semiclassicalEnergyGap_pos {a E ħ : ℝ} (ha : a ≠ 0) (hE : 0 < E) (hħ : 0 < ħ) :
    0 < semiclassicalEnergyGap a E ħ :=
  div_pos (mul_pos Real.pi_pos hħ) (mul_pos (classicalPeriod_pos ha E) hE)

/-- Relation $\Delta E = \hbar \left(\frac{dI}{dE}\right)^{-1}$ (`E-s`, `article2-v5.tex:264`). -/
theorem semiclassicalEnergyGap_eq_inv_deriv {a E : ℝ} (ha : a ≠ 0) (hE : E ≠ 0) (ħ : ℝ) :
    semiclassicalEnergyGap a E ħ = ħ / (E * classicalPeriod a E / Real.pi) := by
  have hT : classicalPeriod a E ≠ 0 := (classicalPeriod_pos ha E).ne'
  rw [semiclassicalEnergyGap_apply]
  field_simp

/-- Circular-frequency expression $\Delta E = \frac{\omega_E \hbar}{2 E}$
(`E-s`, `article2-v5.tex:264`). -/
theorem semiclassicalEnergyGap_eq_circularFrequency {a E : ℝ} (ha : a ≠ 0) (hE : E ≠ 0) (ħ : ℝ) :
    semiclassicalEnergyGap a E ħ = circularFrequency a E * ħ / (2 * E) := by
  have hT : classicalPeriod a E ≠ 0 := (classicalPeriod_pos ha E).ne'
  rw [semiclassicalEnergyGap_apply, circularFrequency_apply]
  field_simp

private lemma tendsto_two_mul_log_four_mul_div_atTop {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun E : ℝ ↦ 2 * Real.log (4 * E / a ^ 2)) atTop atTop :=
  (Real.tendsto_log_atTop.comp
    ((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).atTop_div_const
      (sq_pos_of_ne_zero ha))).const_mul_atTop (by norm_num)

/-- High-energy level-spacing asymptotic (`E-s-lim`, `article2-v5.tex:270`):
$\Delta E \cdot 2\ln(4E/a^2) \to \pi \hbar$ as $E \to \infty$. -/
theorem tendsto_semiclassicalEnergyGap_mul_two_log {a : ℝ} (ha : a ≠ 0) (ħ : ℝ) :
    Tendsto (fun E ↦ semiclassicalEnergyGap a E ħ * (2 * Real.log (4 * E / a ^ 2)))
      atTop (𝓝 (Real.pi * ħ)) := by
  have hlog_top := tendsto_two_mul_log_four_mul_div_atTop ha
  have hinv : Tendsto
      (fun E : ℝ ↦ (Real.pi * ħ) *
        (classicalPeriod a E / ((2 / E) * Real.log (4 * E / a ^ 2)))⁻¹)
      atTop (𝓝 ((Real.pi * ħ) * 1⁻¹)) :=
    tendsto_const_nhds.mul ((tendsto_classicalPeriod_div_log_asymptotic ha).inv₀ one_ne_zero)
  simp only [inv_one, mul_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlog_top.eventually_gt_atTop 0] with E hE hlog
  have hT : classicalPeriod a E ≠ 0 := (classicalPeriod_pos ha E).ne'
  have hlog' : Real.log (4 * E / a ^ 2) ≠ 0 := by linarith
  rw [semiclassicalEnergyGap_apply]
  field_simp

/-- Asymptotic ratio equivalence (`E-s-lim`, `article2-v5.tex:270`):
$\Delta E / \frac{\pi \hbar}{2 \ln(4E/a^2)} \to 1$ as $E \to \infty$. -/
theorem tendsto_semiclassicalEnergyGap_div_asymptotic {a ħ : ℝ} (ha : a ≠ 0) (hħ : ħ ≠ 0) :
    Tendsto (fun E ↦ semiclassicalEnergyGap a E ħ /
        (Real.pi * ħ / (2 * Real.log (4 * E / a ^ 2))))
      atTop (𝓝 1) := by
  have hpiħ : Real.pi * ħ ≠ 0 := mul_ne_zero Real.pi_ne_zero hħ
  have hlim : Tendsto
      (fun E : ℝ ↦ (semiclassicalEnergyGap a E ħ * (2 * Real.log (4 * E / a ^ 2))) /
        (Real.pi * ħ))
      atTop (𝓝 ((Real.pi * ħ) / (Real.pi * ħ))) :=
    (tendsto_semiclassicalEnergyGap_mul_two_log ha ħ).div_const (Real.pi * ħ)
  rw [div_self hpiħ] at hlim
  refine hlim.congr' ?_
  filter_upwards with E
  field_simp

private lemma tendsto_log_div_log_four_mul_div_atTop {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun E : ℝ ↦ Real.log E / Real.log (4 * E / a ^ 2)) atTop (𝓝 1) := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hdiv : Tendsto (fun E : ℝ ↦ 1 + Real.log (4 / a ^ 2) / Real.log E) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  simp only [add_zero] at hdiv
  have hinv : Tendsto (fun E : ℝ ↦ (1 + Real.log (4 / a ^ 2) / Real.log E)⁻¹) atTop (𝓝 1) := by
    simpa only [inv_one] using hdiv.inv₀ one_ne_zero
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), Real.tendsto_log_atTop.eventually_gt_atTop 0]
    with E hE hlogE
  have hlog_split : Real.log (4 * E / a ^ 2) = Real.log (4 / a ^ 2) + Real.log E := by
    rw [show 4 * E / a ^ 2 = (4 / a ^ 2) * E by ring,
      Real.log_mul (div_pos (by norm_num) ha2).ne' hE.ne']
  rw [hlog_split, one_add_div hlogE.ne', inv_div, add_comm (Real.log E)]

/-- Verification of the v2 asymptotic prose (`article2-v5.tex:275`, "proportional to the inverse
power of $\ln E$"): $\Delta E \cdot \ln E \to \frac{\pi \hbar}{2}$ as $E \to \infty$. -/
theorem tendsto_semiclassicalEnergyGap_mul_log {a : ℝ} (ha : a ≠ 0) (ħ : ℝ) :
    Tendsto (fun E ↦ semiclassicalEnergyGap a E ħ * Real.log E) atTop (𝓝 (Real.pi * ħ / 2)) := by
  have hlog_top := tendsto_two_mul_log_four_mul_div_atTop ha
  have hprod : Tendsto
      (fun E : ℝ ↦ (semiclassicalEnergyGap a E ħ * (2 * Real.log (4 * E / a ^ 2))) *
        ((1 / 2 : ℝ) * (Real.log E / Real.log (4 * E / a ^ 2))))
      atTop (𝓝 ((Real.pi * ħ) * ((1 / 2 : ℝ) * 1))) :=
    (tendsto_semiclassicalEnergyGap_mul_two_log ha ħ).mul
      (tendsto_const_nhds.mul (tendsto_log_div_log_four_mul_div_atTop ha))
  rw [mul_one, show (Real.pi * ħ) * (1 / 2 : ℝ) = Real.pi * ħ / 2 by ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [hlog_top.eventually_gt_atTop 0] with E hlog
  have hlog' : Real.log (4 * E / a ^ 2) ≠ 0 := by linarith
  rw [mul_assoc (semiclassicalEnergyGap a E ħ),
    ← mul_assoc (2 * Real.log (4 * E / a ^ 2)) (1 / 2 : ℝ),
    show (2 * Real.log (4 * E / a ^ 2)) * (1 / 2 : ℝ) = Real.log (4 * E / a ^ 2) by ring,
    mul_div_cancel₀ _ hlog']

/-- Inverse-logarithmic asymptotic ratio equivalence (`article2-v5.tex:275`):
$\Delta E / \frac{\pi \hbar}{2 \ln E} \to 1$ as $E \to \infty$. -/
theorem tendsto_semiclassicalEnergyGap_div_log_asymptotic {a ħ : ℝ} (ha : a ≠ 0) (hħ : ħ ≠ 0) :
    Tendsto (fun E ↦ semiclassicalEnergyGap a E ħ / (Real.pi * ħ / (2 * Real.log E)))
      atTop (𝓝 1) := by
  have hpiħ : Real.pi * ħ / 2 ≠ 0 := div_ne_zero (mul_ne_zero Real.pi_ne_zero hħ) two_ne_zero
  have hlim : Tendsto
      (fun E : ℝ ↦ (semiclassicalEnergyGap a E ħ * Real.log E) / (Real.pi * ħ / 2))
      atTop (𝓝 ((Real.pi * ħ / 2) / (Real.pi * ħ / 2))) :=
    (tendsto_semiclassicalEnergyGap_mul_log ha ħ).div_const (Real.pi * ħ / 2)
  rw [div_self hpiħ] at hlim
  refine hlim.congr' ?_
  filter_upwards with E
  rw [div_div_eq_mul_div, div_div_eq_mul_div]
  ring

/-- The semiclassical level spacing vanishes at high energy: $\Delta E \to 0$ as $E \to \infty$. -/
theorem tendsto_semiclassicalEnergyGap_zero {a : ℝ} (ha : a ≠ 0) (ħ : ℝ) :
    Tendsto (fun E ↦ semiclassicalEnergyGap a E ħ) atTop (𝓝 0) := by
  have hlog_top := tendsto_two_mul_log_four_mul_div_atTop ha
  have hlim : Tendsto
      (fun E : ℝ ↦ (semiclassicalEnergyGap a E ħ * (2 * Real.log (4 * E / a ^ 2))) *
        (2 * Real.log (4 * E / a ^ 2))⁻¹)
      atTop (𝓝 ((Real.pi * ħ) * 0)) :=
    (tendsto_semiclassicalEnergyGap_mul_two_log ha ħ).mul
      (tendsto_inv_atTop_zero.comp hlog_top)
  simp only [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hlog_top.eventually_gt_atTop 0] with E hlog
  have hlog_ne : Real.log (4 * E / a ^ 2) ≠ 0 := by linarith
  field_simp

/-- Confirmation of slower-than-polynomial decay matching `article2-v5.tex:275` ("proportional to
the inverse power of $\ln E$"): for every $\alpha > 0$ and $\hbar > 0$,
$E^\alpha \Delta E \to +\infty$ as $E \to \infty$, so $\Delta E$ decays strictly slower than every
negative power of $E$. -/
theorem tendsto_rpow_mul_semiclassicalEnergyGap_atTop {a ħ α : ℝ} (ha : a ≠ 0) (hħ : 0 < ħ)
    (hα : 0 < α) :
    Tendsto (fun E ↦ E ^ α * semiclassicalEnergyGap a E ħ) atTop atTop := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hlog_top := tendsto_two_mul_log_four_mul_div_atTop ha
  have hrpow_top : Tendsto (fun E : ℝ ↦ E ^ α) atTop atTop := tendsto_rpow_atTop hα
  have hratio_zero : Tendsto (fun E : ℝ ↦ 2 * Real.log (4 * E / a ^ 2) / E ^ α) atTop (𝓝 0) := by
    have h1 : Tendsto (fun E : ℝ ↦ 2 * Real.log (4 / a ^ 2) / E ^ α) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hrpow_top
    have h2 : Tendsto (fun E : ℝ ↦ 2 * (Real.log E / E ^ α)) atTop (𝓝 (2 * 0)) :=
      (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero.const_mul 2
    have hsum := h1.add h2
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with E hE
    have hlog_split : Real.log (4 * E / a ^ 2) = Real.log (4 / a ^ 2) + Real.log E := by
      rw [show 4 * E / a ^ 2 = (4 / a ^ 2) * E by ring,
        Real.log_mul (div_pos (by norm_num) ha2).ne' hE.ne']
    rw [hlog_split]
    ring
  have hratio_gt : Tendsto (fun E : ℝ ↦ 2 * Real.log (4 * E / a ^ 2) / E ^ α) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hratio_zero, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ), hlog_top.eventually_gt_atTop 0] with E hE hlog
    exact div_pos hlog (Real.rpow_pos_of_pos hE α)
  have hpow_div_top : Tendsto (fun E : ℝ ↦ E ^ α / (2 * Real.log (4 * E / a ^ 2)))
      atTop atTop := by
    refine (tendsto_inv_nhdsGT_zero.comp hratio_gt).congr' ?_
    filter_upwards with E
    simp [Function.comp_apply]
  have hprod := (tendsto_semiclassicalEnergyGap_mul_two_log ha ħ).pos_mul_atTop
    (mul_pos Real.pi_pos hħ) hpow_div_top
  refine hprod.congr' ?_
  filter_upwards [hlog_top.eventually_gt_atTop 0] with E hlog
  have hlog_ne : Real.log (4 * E / a ^ 2) ≠ 0 := by linarith
  field_simp

/-- Non-vacuity witness for Section 3 (`article2-v5.tex:203-276`) at $a = 1$, $E = 3$, and
$\hbar = 1$, together with the `CE-2` refutation at $a = 1, E = 0$. -/
theorem semiclassicalSpectrum_witness_one :
    0 < classicalAction 1 3 ∧
      classicalAction 1 3 = (MeasureTheory.volume (phaseSpaceRegion 1 3)).toReal / (2 * Real.pi) ∧
      MeasureTheory.volume (uvPhaseSpaceRegion 1 3) = MeasureTheory.volume (phaseSpaceRegion 1 3) ∧
      classicalAction 1 3 =
        (2 / Real.pi) * ∫ u in (0 : ℝ)..Real.arsinh 3, √(9 - Real.sinh u ^ 2) ∧
      semiclassicalStateCount 1 3 1 =
        (4 / (2 * Real.pi * 1)) * ∫ x in (0 : ℝ)..3, phaseSpaceUpperBound 1 3 x ∧
      semiclassicalStateCount 1 3 1 =
        (2 / Real.pi) * (10 * TauCeti.Real.ellipticKParam (-9) -
          TauCeti.Real.ellipticEParam (-9)) ∧
      classicalAction 1 3 / (2 * Real.pi * 1) ≠ semiclassicalStateCount 1 3 1 ∧
      (4 / 1 : ℝ) * ∫ x in (0 : ℝ)..3, phaseSpaceUpperBound 1 3 x ≠
        semiclassicalStateCount 1 3 1 ∧
      ((∫ x in (0 : ℝ)..3, phaseSpaceUpperBound 1 3 x : ℝ) : ℂ) =
        -Complex.I * 3 * incompleteEllipticEImag (Real.arsinh 3) (-((1 / 9 : ℝ) : ℂ)) ∧
      ∫ x in (0 : ℝ)..3, phaseSpaceUpperBound 1 3 x <
        (-Complex.I * 3 * incompleteEllipticEImag (Real.arsinh 3) ((1 / 9 : ℝ) : ℂ)).re ∧
      (semiclassicalStateCount 1 3 1 : ℂ) ≠
        -((4 * Complex.I) / (2 * Real.pi * 1)) * 3 *
          incompleteEllipticEImag (Real.arsinh 3) ((1 / 9 : ℝ) : ℂ) ∧
      TauCeti.Real.ellipticEParam (-((0 : ℝ) ^ 2) / 1 ^ 4) ≠ classicalPeriod 1 0 ∧
      HasDerivAt (classicalAction 1) (3 * classicalPeriod 1 3 / Real.pi) 3 ∧
      0 < semiclassicalEnergyGap 1 3 1 ∧
      semiclassicalEnergyGap 1 3 1 = circularFrequency 1 3 * 1 / (2 * 3) := by
  have h3sq : (3 : ℝ) ^ 2 = 9 := by norm_num
  have h91 : (9 : ℝ) + 1 = 10 := by norm_num
  refine ⟨classicalAction_pos_of_pos one_ne_zero (by norm_num),
    classicalAction_eq_volume_div one_ne_zero (by norm_num),
    volume_uvPhaseSpaceRegion_eq one_ne_zero (by norm_num), ?_, ?_, ?_,
    classicalAction_div_two_pi_hbar_ne_semiclassicalStateCount
      one_ne_zero (by norm_num) one_ne_zero,
    ?_, ?_, ?_, ?_,
    ellipticEParam_ne_classicalPeriod_at_zero one_ne_zero (by norm_num),
    hasDerivAt_classicalAction one_ne_zero (by norm_num),
    semiclassicalEnergyGap_pos one_ne_zero (by norm_num) one_pos,
    semiclassicalEnergyGap_eq_circularFrequency one_ne_zero (by norm_num) 1⟩
  · simpa only [classicalAction_apply, abs_one, div_one, one_pow, one_mul, h3sq] using
      congrArg (fun t ↦ (2 / Real.pi) * t) (classicalAction_eq_uv_integral (a := 1) (E := 3)
        one_ne_zero)
  · simpa only [abs_one, div_one] using
      semiclassicalStateCount_eq_four_div_two_pi_hbar 1 3 1
  · simpa only [mul_one, one_mul, one_pow, div_one, h3sq, h91] using
      semiclassicalStateCount_eq_elliptic (a := 1) (E := 3) one_ne_zero (by norm_num) 1
  · simpa only [abs_one, div_one] using
      four_div_hbar_ne_semiclassicalStateCount (a := 1) (E := 3) (ħ := 1)
        one_ne_zero (by norm_num) one_ne_zero
  · simpa [one_pow, abs_one, div_one, h3sq] using
      integral_phaseSpaceUpperBound_eq_incompleteEllipticEImag (a := 1) (E := 3)
        one_ne_zero (by norm_num)
  · simpa [one_pow, abs_one, div_one, h3sq] using
      incompleteEllipticEImag_paper_param_strictly_gt (a := 1) (E := 3)
        one_ne_zero (by norm_num)
  · simpa [one_pow, div_one, h3sq] using
      semiclassicalStateCount_ne_v2_incompleteEllipticEImag (a := 1) (E := 3) (ħ := 1)
        one_ne_zero (by norm_num) one_ne_zero

end Papers.arxiv_2308_11648
