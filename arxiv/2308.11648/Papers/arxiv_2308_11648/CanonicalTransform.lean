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

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2308_11648.ClassicalDynamics
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Asymptotic

/-!
# High-Energy Asymptotics, Phase-Space Area, and Canonical Transformation

Formalization of Section 2 (`article2-v5.tex:149-201`) of Yu-Qi Chen and Zhao-Feng Ge,
*A Regularized $(XP)^2$ Model* (`arXiv:2308.11648v2`), using standard Lean axioms only.

## Main declarations

* `tendsto_classicalPeriod_zero`, `tendsto_mul_classicalPeriod_sub_log`,
  `tendsto_classicalPeriod_div_log_asymptotic`: high-energy asymptotics of the classical period
  $T_E \sim \frac{2}{E}\ln\!\left(\frac{4E}{a^2}\right)$ (`Te-lim`).
* `heuristicPeriodApprox`, `heuristicPeriodApprox_eq_integral`,
  `tendsto_heuristicPeriodApprox_div_classicalPeriod`: heuristic high-energy integral
  approximation `T-E-sem` (`x-dot-appx`) and its asymptotic equivalence with $T_E$.
* `phaseSpaceRegion`, `phaseSpaceUpperBound`, `volume_phaseSpaceRegion`,
  `volume_real_phaseSpaceRegion`, `phaseSpaceBoundary_mem`: compactness, measurability, boundary
  characterization, and exact area of the allowed phase-space region (`fig:2`).
* `canonicalUVMap`, `canonicalUVInv`, `canonicalUVEquiv`, `stdSymplecticForm_fderiv_canonicalUVMap`,
  `poissonBracket_canonicalUVMap_coord`, `poissonBracket_comp_canonicalUVMap`, `uvHamiltonian`,
  `classicalHamiltonian_canonicalUVMap`, `hamiltonianVectorField_uvHamiltonian`,
  `hasDerivAt_classical_comp_canonicalUVMap_iff`: canonical transformation $(u, v) \leftrightarrow
  (x, p)$ (`x-u`, `p-uv`), preservation of `TauCeti.stdSymplecticForm` and Poisson brackets,
  transformed Hamiltonian (`H-uv`), and equivalence of Hamiltonian flows.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_11648

open Real Filter Set intervalIntegral MeasureTheory
open scoped InnerProductSpace Topology

/-! ### High-energy asymptotics of the classical period (`Te-lim`, `article2-v5.tex:152-154`) -/

private lemma one_sub_div_sqrt_one_add_sq (c : ℝ) :
    1 - (c / √(1 + c ^ 2)) ^ 2 = (1 + c ^ 2)⁻¹ := by
  have hpos : 0 < 1 + c ^ 2 := by positivity
  rw [div_pow, Real.sq_sqrt hpos.le, one_sub_div hpos.ne']
  field_simp; ring

private lemma sqrt_one_sub_div_sqrt_one_add_sq (c : ℝ) :
    √(1 - (c / √(1 + c ^ 2)) ^ 2) = (√(1 + c ^ 2))⁻¹ := by
  rw [one_sub_div_sqrt_one_add_sq, ← Real.sqrt_inv, Real.sqrt_eq_iff_eq_sq]
  · simp [Real.sq_sqrt (by positivity : 0 ≤ 1 + c ^ 2)]
  · positivity
  · positivity

private lemma tendsto_div_sqrt_one_add_sq_nhdsLT_one :
    Tendsto (fun c : ℝ ↦ c / √(1 + c ^ 2)) atTop (𝓝[<] 1) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hlim : Tendsto (fun c : ℝ ↦ (√(1 + c⁻¹ ^ 2))⁻¹) atTop (𝓝 1) := by
      have h0 : Tendsto (fun c : ℝ ↦ 1 + c⁻¹ ^ 2) atTop (𝓝 (1 + 0 ^ 2)) :=
        tendsto_const_nhds.add ((tendsto_inv_atTop_zero).pow 2)
      simpa using (h0.sqrt).inv₀ (by norm_num)
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    have hs : √(1 + c ^ 2) = c * √(1 + c⁻¹ ^ 2) := by
      have hfac : 1 + c ^ 2 = c ^ 2 * (1 + c⁻¹ ^ 2) := by field_simp; ring
      rw [hfac, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    rw [hs]
    field_simp
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with c _
    rw [mem_Iio, div_lt_one (Real.sqrt_pos.2 (by positivity))]
    exact Real.lt_sqrt_of_sq_lt (by linarith)

private lemma tendsto_legendreK_sub_log_four_mul :
    Tendsto (fun c : ℝ ↦ TauCeti.Real.legendreK (c / √(1 + c ^ 2)) - Real.log (4 * c))
      atTop (𝓝 0) := by
  have h1 : Tendsto
      (fun c : ℝ ↦ TauCeti.Real.legendreK (c / √(1 + c ^ 2)) - Real.log (4 * √(1 + c ^ 2)))
      atTop (𝓝 0) := by
    have hK := TauCeti.Real.tendsto_legendreK_sub_log_nhdsLT_one.comp
      tendsto_div_sqrt_one_add_sq_nhdsLT_one
    refine hK.congr' ?_
    filter_upwards with c
    dsimp only [Function.comp_apply]
    rw [sqrt_one_sub_div_sqrt_one_add_sq, div_inv_eq_mul]
  have h2 : Tendsto (fun c : ℝ ↦ Real.log (4 * √(1 + c ^ 2)) - Real.log (4 * c))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun c : ℝ ↦ Real.log √(1 + c⁻¹ ^ 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun c : ℝ ↦ √(1 + c⁻¹ ^ 2)) atTop (𝓝 √(1 + 0 ^ 2)) :=
        (tendsto_const_nhds.add (tendsto_inv_atTop_zero.pow 2)).sqrt
      simpa using h0.log (by norm_num)
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    have hfac : 4 * √(1 + c ^ 2) = 4 * c * √(1 + c⁻¹ ^ 2) := by
      have hsq : 1 + c ^ 2 = c ^ 2 * (1 + c⁻¹ ^ 2) := by field_simp; ring
      rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]; ring
    rw [hfac, Real.log_mul (by positivity) (Real.sqrt_pos.2 (by positivity)).ne']
    ring
  simpa [sub_eq_add_neg, add_assoc] using h1.add h2

private lemma tendsto_sub_one_mul_log_four_mul :
    Tendsto (fun c : ℝ ↦ (c / √(1 + c ^ 2) - 1) * Real.log (4 * c)) atTop (𝓝 0) := by
  have hbound : Tendsto (fun c : ℝ ↦ (Real.log 4 + Real.log c) / c) atTop (𝓝 0) := by
    have h1 : Tendsto (fun c : ℝ ↦ Real.log 4 / c) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun c : ℝ ↦ Real.log c / c) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    simpa [add_div] using h1.add h2
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc
  have hs_pos : 0 < √(1 + c ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hc_le_s : c ≤ √(1 + c ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have hsub : 1 - c / √(1 + c ^ 2) = (√(1 + c ^ 2) * (√(1 + c ^ 2) + c))⁻¹ := by
    have hconj : (√(1 + c ^ 2) - c) * (√(1 + c ^ 2) + c) = 1 := by
      calc (√(1 + c ^ 2) - c) * (√(1 + c ^ 2) + c)
          = √(1 + c ^ 2) ^ 2 - c ^ 2 := by ring
        _ = (1 + c ^ 2) - c ^ 2 := by rw [Real.sq_sqrt (by positivity)]
        _ = 1 := by ring
    rw [one_sub_div hs_pos.ne']
    refine eq_inv_of_mul_eq_one_left ?_
    calc (√(1 + c ^ 2) - c) / √(1 + c ^ 2) * (√(1 + c ^ 2) * (√(1 + c ^ 2) + c))
        = (√(1 + c ^ 2) - c) * (√(1 + c ^ 2) + c) := by field_simp
      _ = 1 := hconj
  have hle_inv : |c / √(1 + c ^ 2) - 1| ≤ c⁻¹ := by
    have h0 : 0 ≤ 1 - c / √(1 + c ^ 2) := sub_nonneg.2 ((div_le_one hs_pos).2 hc_le_s)
    rw [abs_sub_comm, abs_of_nonneg h0, hsub]
    refine inv_anti₀ (by linarith) ?_
    nlinarith [hc, hc_le_s]
  have hlog_nonneg : 0 ≤ Real.log (4 * c) := Real.log_nonneg (by linarith)
  have hlog_eq : Real.log (4 * c) = Real.log 4 + Real.log c :=
    Real.log_mul (by norm_num) (by linarith)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hlog_nonneg]
  calc |c / √(1 + c ^ 2) - 1| * Real.log (4 * c)
      ≤ c⁻¹ * Real.log (4 * c) := mul_le_mul_of_nonneg_right hle_inv hlog_nonneg
    _ = (Real.log 4 + Real.log c) / c := by rw [hlog_eq, inv_mul_eq_div]

/-- High-energy remainder asymptotic (`Te-lim`, `article2-v5.tex:152-154`):
$E\,T_E - 2\ln(4E/a^2) \to 0$ as $E \to \infty$ for any $a \ne 0$. -/
theorem tendsto_mul_classicalPeriod_sub_log {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun E ↦ E * classicalPeriod a E - 2 * Real.log (4 * E / a ^ 2)) atTop (𝓝 0) := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hc : Tendsto (fun E : ℝ ↦ E / a ^ 2) atTop atTop := tendsto_id.atTop_div_const ha2
  have hmain : Tendsto
      (fun c : ℝ ↦
        2 * ((c / √(1 + c ^ 2)) *
            (TauCeti.Real.legendreK (c / √(1 + c ^ 2)) - Real.log (4 * c)) +
          (c / √(1 + c ^ 2) - 1) * Real.log (4 * c)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun c : ℝ ↦
        (c / √(1 + c ^ 2)) * (TauCeti.Real.legendreK (c / √(1 + c ^ 2)) - Real.log (4 * c)))
        atTop (𝓝 (1 * 0)) :=
      (tendsto_div_sqrt_one_add_sq_nhdsLT_one.mono_left le_rfl |>.mono_right
        nhdsWithin_le_nhds).mul tendsto_legendreK_sub_log_four_mul
    simpa using (h1.add tendsto_sub_one_mul_log_four_mul).const_mul 2
  refine (hmain.comp hc).congr' ?_
  filter_upwards with E
  dsimp only [Function.comp_apply]
  rw [classicalPeriod_eq_legendreK]
  have hring : E * ((2 / a ^ 2) * TauCeti.Real.legendreK ((E / a ^ 2) / √(1 + (E / a ^ 2) ^ 2)) /
      √(1 + (E / a ^ 2) ^ 2)) =
      2 * ((E / a ^ 2) / √(1 + (E / a ^ 2) ^ 2)) *
        TauCeti.Real.legendreK ((E / a ^ 2) / √(1 + (E / a ^ 2) ^ 2)) := by
    ring
  rw [hring, mul_div_assoc (4 : ℝ) E (a ^ 2)]
  ring

/-- The classical period vanishes in the high-energy limit: $T_E \to 0$ as $E \to \infty$. -/
theorem tendsto_classicalPeriod_zero {a : ℝ} (ha : a ≠ 0) :
    Tendsto (classicalPeriod a) atTop (𝓝 0) := by
  have ha2 : (a ^ 2) ≠ 0 := pow_ne_zero 2 ha
  have h1 : Tendsto
      (fun E : ℝ ↦ (E * classicalPeriod a E - 2 * Real.log (4 * E / a ^ 2)) * E⁻¹)
      atTop (𝓝 (0 * 0)) :=
    (tendsto_mul_classicalPeriod_sub_log ha).mul tendsto_inv_atTop_zero
  have h2 : Tendsto
      (fun E : ℝ ↦ 2 * Real.log (4 / a ^ 2) * E⁻¹ + 2 * (Real.log E / E))
      atTop (𝓝 (2 * Real.log (4 / a ^ 2) * 0 + 2 * 0)) :=
    (tendsto_const_nhds.mul tendsto_inv_atTop_zero).add
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul 2)
  have hsum := h1.add h2
  simp only [mul_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with E hE
  have hlog : Real.log (4 * E / a ^ 2) = Real.log (4 / a ^ 2) + Real.log E := by
    rw [show 4 * E / a ^ 2 = (4 / a ^ 2) * E by ring,
      Real.log_mul (div_ne_zero (by norm_num) ha2) hE.ne']
  rw [hlog]
  field_simp
  ring

/-- Leading logarithmic asymptotic of the classical period (`Te-lim`, `article2-v5.tex:152-154`):
$T_E / \bigl(\frac{2}{E}\ln(4E/a^2)\bigr) \to 1$ as $E \to \infty$. -/
theorem tendsto_classicalPeriod_div_log_asymptotic {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun E ↦ classicalPeriod a E / ((2 / E) * Real.log (4 * E / a ^ 2)))
      atTop (𝓝 1) := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have harg : Tendsto (fun E : ℝ ↦ 4 * E / a ^ 2) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).atTop_div_const ha2
  have hlog_top : Tendsto (fun E : ℝ ↦ 2 * Real.log (4 * E / a ^ 2)) atTop atTop :=
    (Real.tendsto_log_atTop.comp harg).const_mul_atTop (by norm_num)
  have hquot : Tendsto
      (fun E : ℝ ↦ 1 + (E * classicalPeriod a E - 2 * Real.log (4 * E / a ^ 2)) *
        (2 * Real.log (4 * E / a ^ 2))⁻¹)
      atTop (𝓝 (1 + 0 * 0)) :=
    tendsto_const_nhds.add ((tendsto_mul_classicalPeriod_sub_log ha).mul
      (tendsto_inv_atTop_zero.comp hlog_top))
  simp only [mul_zero, add_zero] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlog_top.eventually_gt_atTop 0] with E hE hlog
  set L : ℝ := Real.log (4 * E / a ^ 2)
  have hL : L ≠ 0 := by linarith
  field_simp
  ring

/-! ### Heuristic high-energy integral (`x-dot-appx`, `T-E-sem`, `article2-v5.tex:164, 170`) -/

/-- Exact rewrite underlying the high-energy approximation $\dot{x} \simeq 2 E x$
(`x-dot-appx`, `article2-v5.tex:164`):
on $H(x, p) = E^2 + a^4$ with $x > 0, p \ge 0, E > 0$,
$\dot{x} = 2 p (x^2 + a^2) = 2 E x \sqrt{(1 + a^2/x^2)(1 - a^2 x^2 / E^2)}$. -/
theorem two_mul_snd_mul_sq_add_eq_heuristic_factor {a E x p : ℝ} (hE : 0 < E) (hx : 0 < x)
    (hp : 0 ≤ p) (hH : classicalHamiltonian a (x, p) = E ^ 2 + a ^ 4) :
    2 * p * (x ^ 2 + a ^ 2) =
      2 * E * x * √((1 + a ^ 2 / x ^ 2) * (1 - a ^ 2 * x ^ 2 / E ^ 2)) := by
  rw [two_mul_snd_mul_sq_add_eq_of_nonneg hH hp]
  have hfac : (x ^ 2 + a ^ 2) * (E ^ 2 - a ^ 2 * x ^ 2) =
      (E * x) ^ 2 * ((1 + a ^ 2 / x ^ 2) * (1 - a ^ 2 * x ^ 2 / E ^ 2)) := by
    field_simp
  rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos hE hx).le]
  ring

/-- The heuristic high-energy period approximation
$T_E^{\mathrm{sem}} = \frac{2}{E} \ln\frac{E}{a^2}$ (`T-E-sem`, `article2-v5.tex:170`). -/
def heuristicPeriodApprox (a E : ℝ) : ℝ := (2 / E) * Real.log (E / a ^ 2)

theorem heuristicPeriodApprox_def (a E : ℝ) :
    heuristicPeriodApprox a E = (2 / E) * Real.log (E / a ^ 2) := (rfl)

@[simp] theorem heuristicPeriodApprox_apply (a E : ℝ) :
    heuristicPeriodApprox a E = (2 / E) * Real.log (E / a ^ 2) := (rfl)

/-- Exact evaluation of the heuristic integral (`T-E-sem`, `article2-v5.tex:170`) for $a \ne 0$
and $0 < E$ (in particular for $a^2 < E$):
$\frac{2}{E} \int_{a^2/|a|}^{E/|a|} \frac{dx}{x} = \frac{2}{E} \ln\frac{E}{a^2}$. -/
theorem heuristicPeriodApprox_eq_integral {a E : ℝ} (ha : a ≠ 0) (hE : 0 < E) :
    (2 / E) * ∫ x in (a ^ 2 / |a|)..(E / |a|), x⁻¹ = heuristicPeriodApprox a E := by
  have ha_abs : 0 < |a| := abs_pos.2 ha
  have hlo : 0 < a ^ 2 / |a| := div_pos (sq_pos_of_ne_zero ha) ha_abs
  have hhi : 0 < E / |a| := div_pos hE ha_abs
  rw [integral_inv_of_pos hlo hhi, heuristicPeriodApprox_apply]
  congr 2
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  field_simp

/-- Positive-$a$ form of `heuristicPeriodApprox_eq_integral`:
for $a > 0, E > 0$, $\frac{2}{E}\int_a^{E/a} \frac{dx}{x} = \frac{2}{E}\ln\frac{E}{a^2}$. -/
theorem heuristicPeriodApprox_eq_integral_of_pos {a E : ℝ} (ha : 0 < a) (hE : 0 < E) :
    (2 / E) * ∫ x in a..(E / a), x⁻¹ = heuristicPeriodApprox a E := by
  simpa [abs_of_pos ha, pow_two, mul_div_cancel_right₀ a ha.ne'] using
    heuristicPeriodApprox_eq_integral ha.ne' hE

/-- The heuristic approximation agrees asymptotically with `classicalPeriod a E` as
$E \to \infty$. -/
theorem tendsto_heuristicPeriodApprox_div_classicalPeriod {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun E ↦ heuristicPeriodApprox a E / classicalPeriod a E) atTop (𝓝 1) := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have harg : Tendsto (fun E : ℝ ↦ 4 * E / a ^ 2) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).atTop_div_const ha2
  have hlog_top : Tendsto (fun E : ℝ ↦ Real.log (4 * E / a ^ 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp harg
  have hratio : Tendsto (fun E : ℝ ↦ 1 - Real.log 4 / Real.log (4 * E / a ^ 2))
      atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog_top)
  simp only [sub_zero] at hratio
  have hcomb : Tendsto
      (fun E : ℝ ↦ (1 - Real.log 4 / Real.log (4 * E / a ^ 2)) *
        (classicalPeriod a E / ((2 / E) * Real.log (4 * E / a ^ 2)))⁻¹)
      atTop (𝓝 (1 * 1⁻¹)) :=
    hratio.mul ((tendsto_classicalPeriod_div_log_asymptotic ha).inv₀ one_ne_zero)
  simp only [inv_one, mul_one] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlog_top.eventually_gt_atTop 0] with E hE hlog
  have hT : classicalPeriod a E ≠ 0 := (classicalPeriod_pos ha E).ne'
  have hlog_ne : Real.log (4 * E / a ^ 2) ≠ 0 := hlog.ne'
  have hlog_split : Real.log (E / a ^ 2) = Real.log (4 * E / a ^ 2) - Real.log 4 := by
    rw [show 4 * E / a ^ 2 = 4 * (E / a ^ 2) by ring,
      Real.log_mul (by norm_num) (div_pos hE ha2).ne']
    ring
  rw [heuristicPeriodApprox_apply, hlog_split]
  field_simp

/-! ### Allowed phase-space region and area (`fig:2`, `article2-v5.tex:176-181`) -/

/-- The allowed phase-space region $\{z \in \mathbb{R}^2 \mid H(z) \le E^2 + a^4\}$
(`fig:2`, `article2-v5.tex:176-181`). -/
def phaseSpaceRegion (a E : ℝ) : Set (ℝ × ℝ) :=
  {z | classicalHamiltonian a z ≤ E ^ 2 + a ^ 4}

theorem phaseSpaceRegion_def (a E : ℝ) :
    phaseSpaceRegion a E = {z | classicalHamiltonian a z ≤ E ^ 2 + a ^ 4} := (rfl)

@[simp] theorem mem_phaseSpaceRegion_iff (a E : ℝ) (z : ℝ × ℝ) :
    z ∈ phaseSpaceRegion a E ↔ classicalHamiltonian a z ≤ E ^ 2 + a ^ 4 := Iff.rfl

/-- Positive momentum boundary profile $g(x) = \sqrt{\frac{E^2 - a^2 x^2}{x^2 + a^2}}$. -/
def phaseSpaceUpperBound (a E x : ℝ) : ℝ :=
  √((E ^ 2 - a ^ 2 * x ^ 2) / (x ^ 2 + a ^ 2))

theorem phaseSpaceUpperBound_def (a E : ℝ) :
    phaseSpaceUpperBound a E = fun x ↦ √((E ^ 2 - a ^ 2 * x ^ 2) / (x ^ 2 + a ^ 2)) := (rfl)

@[simp] theorem phaseSpaceUpperBound_apply (a E x : ℝ) :
    phaseSpaceUpperBound a E x = √((E ^ 2 - a ^ 2 * x ^ 2) / (x ^ 2 + a ^ 2)) := (rfl)

theorem phaseSpaceUpperBound_neg (a E x : ℝ) :
    phaseSpaceUpperBound a E (-x) = phaseSpaceUpperBound a E x := by
  simp [phaseSpaceUpperBound_apply]

theorem continuous_phaseSpaceUpperBound {a : ℝ} (ha : a ≠ 0) (E : ℝ) :
    Continuous (phaseSpaceUpperBound a E) := by
  rw [phaseSpaceUpperBound_def]
  refine Continuous.sqrt (Continuous.div (by fun_prop) (by fun_prop) fun x ↦ ?_)
  have : 0 < x ^ 2 + a ^ 2 := by positivity
  exact this.ne'

theorem measurableSet_phaseSpaceRegion (a E : ℝ) :
    MeasurableSet (phaseSpaceRegion a E) := by
  rw [phaseSpaceRegion_def]
  have hcont : Continuous (classicalHamiltonian a) := by
    rw [classicalHamiltonian_def a]; fun_prop
  exact (isClosed_le hcont continuous_const).measurableSet

theorem isCompact_phaseSpaceRegion {a E : ℝ} (ha : a ≠ 0) (hE : 0 ≤ E) :
    IsCompact (phaseSpaceRegion a E) :=
  isCompact_classicalHamiltonian_sublevel ha hE

/-- For $a \ne 0$ and $|x| \le E/|a|$, the upper and lower curves $(x, \pm g(x))$ lie on the
energy level $H(x, p) = E^2 + a^4$. -/
theorem phaseSpaceBoundary_mem {a E x : ℝ} (ha : a ≠ 0) (hx : |x| ≤ E / |a|) :
    classicalHamiltonian a (x, phaseSpaceUpperBound a E x) = E ^ 2 + a ^ 4 ∧
      classicalHamiltonian a (x, -phaseSpaceUpperBound a E x) = E ^ 2 + a ^ 4 := by
  have ha_abs : 0 < |a| := abs_pos.2 ha
  have hmul : |x| * |a| ≤ E := (le_div_iff₀ ha_abs).1 hx
  have hsq : a ^ 2 * x ^ 2 ≤ E ^ 2 := by
    have hE0 : 0 ≤ E := (mul_nonneg (abs_nonneg x) (abs_nonneg a)).trans hmul
    have h1 : (|x| * |a|) ^ 2 ≤ E ^ 2 := by gcongr
    simpa [mul_pow, sq_abs, mul_comm] using h1
  have hden : 0 < x ^ 2 + a ^ 2 := by positivity
  have hg2 : phaseSpaceUpperBound a E x ^ 2 = (E ^ 2 - a ^ 2 * x ^ 2) / (x ^ 2 + a ^ 2) := by
    rw [phaseSpaceUpperBound_apply, Real.sq_sqrt (div_nonneg (sub_nonneg.2 hsq) hden.le)]
  have hpos : classicalHamiltonian a (x, phaseSpaceUpperBound a E x) = E ^ 2 + a ^ 4 := by
    rw [classicalHamiltonian_apply, hg2]
    field_simp; ring
  refine ⟨hpos, ?_⟩
  simpa [classicalHamiltonian_apply] using hpos

private lemma mem_phaseSpaceRegion_iff_mem_Icc {a E x p : ℝ} (ha : a ≠ 0)
    (hx : x ∈ Icc (-(E / |a|)) (E / |a|)) :
    (x, p) ∈ phaseSpaceRegion a E ↔
      p ∈ Icc (-phaseSpaceUpperBound a E x) (phaseSpaceUpperBound a E x) := by
  have hden : 0 < x ^ 2 + a ^ 2 := by positivity
  have hmul : |x| * |a| ≤ E := (le_div_iff₀ (abs_pos.2 ha)).1 (abs_le.2 hx)
  have hnum : 0 ≤ E ^ 2 - a ^ 2 * x ^ 2 := by
    have hE0 : 0 ≤ E := (mul_nonneg (abs_nonneg x) (abs_nonneg a)).trans hmul
    have h1 : (|x| * |a|) ^ 2 ≤ E ^ 2 := by gcongr
    nlinarith [show a ^ 2 * x ^ 2 = (|x| * |a|) ^ 2 by rw [mul_pow, sq_abs, sq_abs]; ring]
  have hg0 : 0 ≤ phaseSpaceUpperBound a E x := Real.sqrt_nonneg _
  have hg2 : phaseSpaceUpperBound a E x ^ 2 = (E ^ 2 - a ^ 2 * x ^ 2) / (x ^ 2 + a ^ 2) := by
    rw [phaseSpaceUpperBound_apply, Real.sq_sqrt (div_nonneg hnum hden.le)]
  rw [mem_phaseSpaceRegion_iff, classicalHamiltonian_apply]
  have hiff : (x ^ 2 + a ^ 2) * (p ^ 2 + a ^ 2) ≤ E ^ 2 + a ^ 4 ↔
      p ^ 2 ≤ phaseSpaceUpperBound a E x ^ 2 := by
    rw [hg2, le_div_iff₀ hden]
    constructor <;> intro h <;> linarith
  rw [hiff, sq_le_sq, abs_of_nonneg hg0, mem_Icc, abs_le]

/-- Exact area (2D Lebesgue measure) of the allowed phase-space region
(`fig:2`, `article2-v5.tex:176-181`):
$\mathrm{vol}(\Omega_{a,E}) = 4 \int_0^{E/|a|} \sqrt{\frac{E^2 - a^2 x^2}{x^2 + a^2}}\,dx$. -/
theorem volume_phaseSpaceRegion {a E : ℝ} (ha : a ≠ 0) (hE : 0 ≤ E) :
    MeasureTheory.volume (phaseSpaceRegion a E) =
      ENNReal.ofReal (4 * ∫ x in (0 : ℝ)..(E / |a|), phaseSpaceUpperBound a E x) := by
  set L : ℝ := E / |a|
  have hL : 0 ≤ L := div_nonneg hE (abs_nonneg a)
  have hvol_prod : (volume : Measure (ℝ × ℝ)) = volume.prod volume :=
    Measure.volume_eq_prod ℝ ℝ
  rw [hvol_prod, Measure.prod_apply (measurableSet_phaseSpaceRegion a E)]
  have hslice : (fun x : ℝ ↦ (volume : Measure ℝ) (Prod.mk x ⁻¹' phaseSpaceRegion a E)) =
      (Icc (-L) L).indicator fun x ↦ ENNReal.ofReal (2 * phaseSpaceUpperBound a E x) := by
    ext x
    rw [indicator_apply]
    split_ifs with hx
    · have hpre : Prod.mk x ⁻¹' phaseSpaceRegion a E =
          Icc (-phaseSpaceUpperBound a E x) (phaseSpaceUpperBound a E x) := by
        ext p; exact mem_phaseSpaceRegion_iff_mem_Icc ha hx
      rw [hpre, Real.volume_Icc]
      congr 1; ring
    · have hpre : Prod.mk x ⁻¹' phaseSpaceRegion a E = ∅ := by
        ext p
        simp only [mem_preimage, mem_phaseSpaceRegion_iff, mem_empty_iff_false, iff_false]
        intro hH
        exact hx (abs_le.1 (abs_fst_le_of_classicalHamiltonian_le ha hE hH))
      rw [hpre, measure_empty]
  rw [hslice, lintegral_indicator measurableSet_Icc]
  have hcont : Continuous fun x : ℝ ↦ 2 * phaseSpaceUpperBound a E x :=
    continuous_const.mul (continuous_phaseSpaceUpperBound ha E)
  have hint_set : IntegrableOn (fun x : ℝ ↦ 2 * phaseSpaceUpperBound a E x) (Icc (-L) L) :=
    hcont.continuousOn.integrableOn_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Icc (-L) L)] fun x : ℝ ↦ 2 * phaseSpaceUpperBound a E x :=
    ae_of_all _ fun x ↦ mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_set hnn]
  congr 1
  have hle : -L ≤ L := by linarith
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-L) 0)
    (hcont.intervalIntegrable (μ := volume) 0 L)
  have hneg : (∫ x in (-L)..0, 2 * phaseSpaceUpperBound a E x) =
      ∫ x in (0 : ℝ)..L, 2 * phaseSpaceUpperBound a E x := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := L)
      (fun x ↦ 2 * phaseSpaceUpperBound a E x)
    simp only [neg_zero] at hcomp
    simpa [phaseSpaceUpperBound_neg] using hcomp.symm
  rw [← hsplit, hneg, intervalIntegral.integral_const_mul]
  ring

/-- Real-valued area of the allowed phase-space region (`fig:2`, `article2-v5.tex:176-181`). -/
theorem volume_real_phaseSpaceRegion {a E : ℝ} (ha : a ≠ 0) (hE : 0 ≤ E) :
    (MeasureTheory.volume (phaseSpaceRegion a E)).toReal =
      4 * ∫ x in (0 : ℝ)..(E / |a|), phaseSpaceUpperBound a E x := by
  rw [volume_phaseSpaceRegion ha hE, ENNReal.toReal_ofReal]
  refine mul_nonneg (by norm_num) ?_
  refine intervalIntegral.integral_nonneg (div_nonneg hE (abs_nonneg a)) fun _ _ ↦
    Real.sqrt_nonneg _

/-! ### Canonical transformation $(u, v) \leftrightarrow (x, p)$
(`x-u`, `p-uv`, `H-uv`, `article2-v5.tex:185-193`) -/

/-- Forward canonical transformation $(u, v) \mapsto (a \sinh u, \frac{v}{a \cosh u})$
(`x-u`, `p-uv`, `article2-v5.tex:185-188`). -/
def canonicalUVMap (a : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (a * Real.sinh w.1, w.2 / (a * Real.cosh w.1))

theorem canonicalUVMap_def (a : ℝ) :
    canonicalUVMap a = fun w ↦ (a * Real.sinh w.1, w.2 / (a * Real.cosh w.1)) := (rfl)

@[simp] theorem canonicalUVMap_apply (a : ℝ) (w : ℝ × ℝ) :
    canonicalUVMap a w = (a * Real.sinh w.1, w.2 / (a * Real.cosh w.1)) := (rfl)

/-- Inverse canonical transformation
$(x, p) \mapsto (\mathrm{arsinh}(x/a), a p \cosh(\mathrm{arsinh}(x/a)))$. -/
def canonicalUVInv (a : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (Real.arsinh (z.1 / a), a * z.2 * Real.cosh (Real.arsinh (z.1 / a)))

theorem canonicalUVInv_def (a : ℝ) :
    canonicalUVInv a =
      fun z ↦ (Real.arsinh (z.1 / a), a * z.2 * Real.cosh (Real.arsinh (z.1 / a))) := (rfl)

@[simp] theorem canonicalUVInv_apply (a : ℝ) (z : ℝ × ℝ) :
    canonicalUVInv a z =
      (Real.arsinh (z.1 / a), a * z.2 * Real.cosh (Real.arsinh (z.1 / a))) := (rfl)

theorem canonicalUVInv_canonicalUVMap {a : ℝ} (ha : a ≠ 0) (w : ℝ × ℝ) :
    canonicalUVInv a (canonicalUVMap a w) = w := by
  have hc : Real.cosh w.1 ≠ 0 := (Real.cosh_pos w.1).ne'
  ext <;> simp only [canonicalUVInv_apply, canonicalUVMap_apply]
  · rw [mul_div_cancel_left₀ _ ha, Real.arsinh_sinh]
  · rw [mul_div_cancel_left₀ _ ha, Real.arsinh_sinh]; field_simp

theorem canonicalUVMap_canonicalUVInv {a : ℝ} (ha : a ≠ 0) (z : ℝ × ℝ) :
    canonicalUVMap a (canonicalUVInv a z) = z := by
  have hc : Real.cosh (Real.arsinh (z.1 / a)) ≠ 0 := (Real.cosh_pos _).ne'
  ext <;> simp only [canonicalUVMap_apply, canonicalUVInv_apply, Real.sinh_arsinh]
  · field_simp
  · field_simp

theorem contDiff_canonicalUVMap (a : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (canonicalUVMap a) := by
  rw [canonicalUVMap_def]
  have hsinh : ContDiff ℝ n fun w : ℝ × ℝ ↦ Real.sinh w.1 :=
    Real.contDiff_sinh.comp contDiff_fst
  have hcosh : ContDiff ℝ n fun w : ℝ × ℝ ↦ Real.cosh w.1 :=
    Real.contDiff_cosh.comp contDiff_fst
  refine (contDiff_const.mul hsinh).prodMk ?_
  by_cases ha : a = 0
  · subst ha; simpa using (contDiff_const : ContDiff ℝ n fun _ : ℝ × ℝ ↦ (0 : ℝ))
  · exact contDiff_snd.div (contDiff_const.mul hcosh) fun w ↦
      mul_ne_zero ha (Real.cosh_pos w.1).ne'

theorem contDiff_canonicalUVInv (a : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (canonicalUVInv a) := by
  rw [canonicalUVInv_def]
  have harsinh : ContDiff ℝ n fun z : ℝ × ℝ ↦ Real.arsinh (z.1 / a) :=
    Real.contDiff_arsinh.comp (contDiff_fst.div_const a)
  exact harsinh.prodMk ((contDiff_const.mul contDiff_snd).mul (Real.contDiff_cosh.comp harsinh))

/-- The canonical transformation $(u, v) \leftrightarrow (x, p)$ as a homeomorphism of
$\mathbb{R} \times \mathbb{R}$ for $a \ne 0$. -/
def canonicalUVEquiv {a : ℝ} (ha : a ≠ 0) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun := canonicalUVMap a
  invFun := canonicalUVInv a
  left_inv := canonicalUVInv_canonicalUVMap ha
  right_inv := canonicalUVMap_canonicalUVInv ha
  continuous_toFun := (contDiff_canonicalUVMap a (n := 0)).continuous
  continuous_invFun := (contDiff_canonicalUVInv a (n := 0)).continuous

@[simp] theorem coe_canonicalUVEquiv {a : ℝ} (ha : a ≠ 0) :
    ⇑(canonicalUVEquiv ha) = canonicalUVMap a := (rfl)

@[simp] theorem coe_canonicalUVEquiv_symm {a : ℝ} (ha : a ≠ 0) :
    ⇑(canonicalUVEquiv ha).symm = canonicalUVInv a := (rfl)

theorem hasFDerivAt_canonicalUVMap {a : ℝ} (ha : a ≠ 0) (w : ℝ × ℝ) :
    HasFDerivAt (canonicalUVMap a)
      (((a * Real.cosh w.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((-w.2 * Real.sinh w.1 / (a * Real.cosh w.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (a * Real.cosh w.1)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)) w := by
  have hc : Real.cosh w.1 ≠ 0 := (Real.cosh_pos w.1).ne'
  have hden : a * Real.cosh w.1 ≠ 0 := mul_ne_zero ha hc
  have h1 : HasFDerivAt (fun y : ℝ × ℝ ↦ a * Real.sinh y.1)
      ((a * Real.cosh w.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) w :=
    (((Real.hasDerivAt_sinh w.1).comp_hasFDerivAt w
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := w))).const_mul a).congr_fderiv
      (by ext <;> simp)
  have hden_f : HasFDerivAt (fun y : ℝ × ℝ ↦ a * Real.cosh y.1)
      ((a * Real.sinh w.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) w :=
    (((Real.hasDerivAt_cosh w.1).comp_hasFDerivAt w
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := w))).const_mul a).congr_fderiv
      (by ext <;> simp)
  have hinv := (hasDerivAt_inv hden).comp_hasFDerivAt w hden_f
  have h2 : HasFDerivAt (fun y : ℝ × ℝ ↦ y.2 / (a * Real.cosh y.1))
      ((-w.2 * Real.sinh w.1 / (a * Real.cosh w.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (a * Real.cosh w.1)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) w := by
    have hmul := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := w)).mul hinv
    refine (hmul.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ div_eq_mul_inv y.2 (a * Real.cosh y.1))).congr_fderiv ?_
    ext <;> simp; field_simp
  exact (h1.prodMk h2).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ rfl)

private lemma fderiv_canonicalUVMap_comp_inv {a : ℝ} (ha : a ≠ 0) (w v : ℝ × ℝ) :
    fderiv ℝ (canonicalUVMap a) w (fderiv ℝ (canonicalUVInv a) (canonicalUVMap a w) v) = v := by
  have hd1 : HasFDerivAt (canonicalUVMap a) (fderiv ℝ (canonicalUVMap a) w)
      (canonicalUVInv a (canonicalUVMap a w)) := by
    rw [canonicalUVInv_canonicalUVMap ha w]
    exact ((contDiff_canonicalUVMap a (n := 1)).differentiable one_ne_zero w).hasFDerivAt
  have hd2 : DifferentiableAt ℝ (canonicalUVInv a) (canonicalUVMap a w) :=
    (contDiff_canonicalUVInv a (n := 1)).differentiable one_ne_zero (canonicalUVMap a w)
  have hcomp : HasFDerivAt (canonicalUVMap a ∘ canonicalUVInv a)
      ((fderiv ℝ (canonicalUVMap a) w).comp (fderiv ℝ (canonicalUVInv a) (canonicalUVMap a w)))
      (canonicalUVMap a w) :=
    hd1.comp (canonicalUVMap a w) hd2.hasFDerivAt
  have hid : canonicalUVMap a ∘ canonicalUVInv a = id :=
    funext (canonicalUVMap_canonicalUVInv ha)
  rw [hid] at hcomp
  have heq := hcomp.unique (hasFDerivAt_id (canonicalUVMap a w))
  simpa using DFunLike.congr_fun heq v

private lemma fderiv_canonicalUVInv_comp_map {a : ℝ} (ha : a ≠ 0) (w v : ℝ × ℝ) :
    fderiv ℝ (canonicalUVInv a) (canonicalUVMap a w) (fderiv ℝ (canonicalUVMap a) w v) = v := by
  have hd1 : DifferentiableAt ℝ (canonicalUVMap a) w :=
    (contDiff_canonicalUVMap a (n := 1)).differentiable one_ne_zero w
  have hd2 : DifferentiableAt ℝ (canonicalUVInv a) (canonicalUVMap a w) :=
    (contDiff_canonicalUVInv a (n := 1)).differentiable one_ne_zero (canonicalUVMap a w)
  have hcomp : HasFDerivAt (canonicalUVInv a ∘ canonicalUVMap a)
      ((fderiv ℝ (canonicalUVInv a) (canonicalUVMap a w)).comp (fderiv ℝ (canonicalUVMap a) w))
      w :=
    hd2.hasFDerivAt.comp w hd1.hasFDerivAt
  have hid : canonicalUVInv a ∘ canonicalUVMap a = id :=
    funext (canonicalUVInv_canonicalUVMap ha)
  rw [hid] at hcomp
  have heq := hcomp.unique (hasFDerivAt_id w)
  simpa using DFunLike.congr_fun heq v

/-- Symplecticity of `canonicalUVMap a`: its Fréchet derivative preserves
`TauCeti.stdSymplecticForm` at every point for $a \ne 0$. -/
theorem stdSymplecticForm_fderiv_canonicalUVMap {a : ℝ} (ha : a ≠ 0) (w ξ₁ ξ₂ : ℝ × ℝ) :
    TauCeti.stdSymplecticForm (V := ℝ)
        (fderiv ℝ (canonicalUVMap a) w ξ₁) (fderiv ℝ (canonicalUVMap a) w ξ₂) =
      TauCeti.stdSymplecticForm (V := ℝ) ξ₁ ξ₂ := by
  have hc : Real.cosh w.1 ≠ 0 := (Real.cosh_pos w.1).ne'
  rw [(hasFDerivAt_canonicalUVMap ha w).fderiv]
  simp only [TauCeti.stdSymplecticForm_apply, ContinuousLinearMap.prod_apply,
    add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, RCLike.inner_apply, conj_trivial]
  field_simp; ring

/-- The coordinate functions of `canonicalUVMap a` satisfy $\{x, p\}_{u, v} = 1$ for $a \ne 0$. -/
theorem poissonBracket_canonicalUVMap_coord {a : ℝ} (ha : a ≠ 0) (w : ℝ × ℝ) :
    (TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket
        (fun y ↦ (canonicalUVMap a y).1) (fun y ↦ (canonicalUVMap a y).2) w = 1 := by
  have hc : Real.cosh w.1 ≠ 0 := (Real.cosh_pos w.1).ne'
  have hL := hasFDerivAt_canonicalUVMap ha w
  have hf1 : HasFDerivAt (fun y ↦ (canonicalUVMap a y).1)
      ((innerSL ℝ (a * Real.cosh w.1)).coprod (innerSL ℝ 0)) w :=
    hL.fst.congr_fderiv (by ext <;> simp)
  have hf2 : HasFDerivAt (fun y ↦ (canonicalUVMap a y).2)
      ((innerSL ℝ (-w.2 * Real.sinh w.1 / (a * Real.cosh w.1 ^ 2))).coprod
        (innerSL ℝ (a * Real.cosh w.1)⁻¹)) w :=
    hL.snd.congr_fderiv (by ext <;> simp)
  rw [TauCeti.stdSymplecticForm_poissonBracket hf1 hf2]
  simp only [RCLike.inner_apply, conj_trivial]
  field_simp; ring

/-- Intertwining of Hamiltonian vector fields under `canonicalUVMap a` ($a \ne 0$). -/
theorem fderiv_canonicalUVMap_hamiltonianVectorField_comp {a : ℝ} (ha : a ≠ 0)
    {H : ℝ × ℝ → ℝ} {w : ℝ × ℝ} (hH : DifferentiableAt ℝ H (canonicalUVMap a w)) :
    fderiv ℝ (canonicalUVMap a) w
        ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
          (H ∘ canonicalUVMap a) w) =
      (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField H (canonicalUVMap a w) := by
  have hL := (hasFDerivAt_canonicalUVMap ha w).differentiableAt.hasFDerivAt
  rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]
  intro v
  set η := fderiv ℝ (canonicalUVInv a) (canonicalUVMap a w) v
  have hv : fderiv ℝ (canonicalUVMap a) w η = v := fderiv_canonicalUVMap_comp_inv ha w v
  rw [← hv, stdSymplecticForm_fderiv_canonicalUVMap ha w,
    (TauCeti.stdSymplecticForm (V := ℝ)).apply_hamiltonianVectorField,
    (hH.hasFDerivAt.comp w hL).fderiv]
  rfl

/-- Pullback of any Poisson bracket by `canonicalUVMap a` ($a \ne 0$). -/
theorem poissonBracket_comp_canonicalUVMap {a : ℝ} (ha : a ≠ 0)
    {F G : ℝ × ℝ → ℝ} {w : ℝ × ℝ} (hF : DifferentiableAt ℝ F (canonicalUVMap a w))
    (hG : DifferentiableAt ℝ G (canonicalUVMap a w)) :
    (TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket
        (F ∘ canonicalUVMap a) (G ∘ canonicalUVMap a) w =
      (TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket F G (canonicalUVMap a w) := by
  rw [TauCeti.SymplecticForm.poissonBracket_def, TauCeti.SymplecticForm.poissonBracket_def,
    ← stdSymplecticForm_fderiv_canonicalUVMap ha w,
    fderiv_canonicalUVMap_hamiltonianVectorField_comp ha hF,
    fderiv_canonicalUVMap_hamiltonianVectorField_comp ha hG]

/-- The transformed Hamiltonian $H_{\mathrm{uv}}(u, v) = v^2 + a^4 \cosh^2 u$
(`H-uv`, `article2-v5.tex:193`). -/
def uvHamiltonian (a : ℝ) (w : ℝ × ℝ) : ℝ := w.2 ^ 2 + a ^ 4 * Real.cosh w.1 ^ 2

theorem uvHamiltonian_def (a : ℝ) :
    uvHamiltonian a = fun w ↦ w.2 ^ 2 + a ^ 4 * Real.cosh w.1 ^ 2 := (rfl)

@[simp] theorem uvHamiltonian_apply (a : ℝ) (w : ℝ × ℝ) :
    uvHamiltonian a w = w.2 ^ 2 + a ^ 4 * Real.cosh w.1 ^ 2 := (rfl)

/-- Hyperbolic identity (`H-uv`, `article2-v5.tex:193`):
$v^2 + a^4 \cosh^2 u = v^2 + a^4 \sinh^2 u + a^4$. -/
theorem uvHamiltonian_eq_sinh (a u v : ℝ) :
    uvHamiltonian a (u, v) = v ^ 2 + a ^ 4 * Real.sinh u ^ 2 + a ^ 4 := by
  rw [uvHamiltonian_apply]
  linear_combination a ^ 4 * Real.cosh_sq_sub_sinh_sq u

/-- Under `canonicalUVMap a` ($a \ne 0$), `classicalHamiltonian a` pulls back to
`uvHamiltonian a`. -/
theorem classicalHamiltonian_canonicalUVMap {a : ℝ} (ha : a ≠ 0) (w : ℝ × ℝ) :
    classicalHamiltonian a (canonicalUVMap a w) = uvHamiltonian a w := by
  have hc : Real.cosh w.1 ≠ 0 := (Real.cosh_pos w.1).ne'
  rw [classicalHamiltonian_apply, canonicalUVMap_apply, uvHamiltonian_apply]
  have h1 : (a * Real.sinh w.1) ^ 2 + a ^ 2 = a ^ 2 * Real.cosh w.1 ^ 2 := by
    linear_combination -(a ^ 2 * Real.cosh_sq_sub_sinh_sq w.1)
  rw [h1, div_pow]
  field_simp

theorem uvHamiltonian_canonicalUVInv {a : ℝ} (ha : a ≠ 0) (z : ℝ × ℝ) :
    uvHamiltonian a (canonicalUVInv a z) = classicalHamiltonian a z := by
  rw [← classicalHamiltonian_canonicalUVMap ha, canonicalUVMap_canonicalUVInv ha]

theorem hasFDerivAt_uvHamiltonian (a u v : ℝ) :
    HasFDerivAt (uvHamiltonian a)
      ((innerSL ℝ (2 * a ^ 4 * Real.sinh u * Real.cosh u)).coprod (innerSL ℝ (2 * v)))
      (u, v) := by
  have h1 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2 ^ 2)
      ((2 * v) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) := by
    simpa [pow_two] using ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (u, v))).pow 2)
  have hcosh : HasFDerivAt (fun w : ℝ × ℝ ↦ Real.cosh w.1)
      (Real.sinh u • ContinuousLinearMap.fst ℝ ℝ ℝ) (u, v) := by
    have h0 : HasFDerivAt (Real.cosh ∘ Prod.fst)
        (Real.sinh u • ContinuousLinearMap.fst ℝ ℝ ℝ) (u, v) :=
      (Real.hasDerivAt_cosh u).comp_hasFDerivAt (u, v)
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (u, v)))
    exact h0
  have h2 : HasFDerivAt (fun w : ℝ × ℝ ↦ a ^ 4 * Real.cosh w.1 ^ 2)
      ((2 * a ^ 4 * Real.sinh u * Real.cosh u) • ContinuousLinearMap.fst ℝ ℝ ℝ) (u, v) := by
    refine ((hcosh.pow 2).const_mul (a ^ 4)).congr_fderiv ?_
    ext <;> simp; ring
  refine ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  ext <;> simp

/-- Hamiltonian vector field of `uvHamiltonian a`: $(2v, -2a^4 \sinh u \cosh u)$. -/
theorem hamiltonianVectorField_uvHamiltonian (a u v : ℝ) :
    (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField (uvHamiltonian a) (u, v) =
      (2 * v, -2 * a ^ 4 * Real.sinh u * Real.cosh u) := by
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_uvHamiltonian a u v)]
  ext <;> simp

@[simp] theorem hamiltonianVectorField_uvHamiltonian_apply (a : ℝ) (w : ℝ × ℝ) :
    (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField (uvHamiltonian a) w =
      (2 * w.2, -2 * a ^ 4 * Real.sinh w.1 * Real.cosh w.1) := by
  simpa using hamiltonianVectorField_uvHamiltonian a w.1 w.2

/-- Componentwise Hamilton's equations for `uvHamiltonian a`:
$\dot{u} = 2 v$, $\dot{v} = -2 a^4 \sinh u \cosh u$. -/
theorem hasDerivAt_uv_iff {a : ℝ} {η : ℝ → ℝ × ℝ} {t : ℝ} :
    HasDerivAt η ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (uvHamiltonian a) (η t)) t ↔
      HasDerivAt (fun s ↦ (η s).1) (2 * (η t).2) t ∧
        HasDerivAt (fun s ↦ (η s).2) (-2 * a ^ 4 * Real.sinh (η t).1 * Real.cosh (η t).1) t := by
  rw [hamiltonianVectorField_uvHamiltonian_apply]
  exact ⟨fun h ↦ ⟨h.fst, h.snd⟩, fun ⟨h1, h2⟩ ↦ h1.prodMk h2⟩

/-- Equivalence of classical dynamics (`H-c` at `article2-v5.tex:88` and `H-uv` at
`article2-v5.tex:193`): for $a \ne 0$, a curve $\eta$ solves
Hamilton's equations for `uvHamiltonian a` at $t$ if and only if
$s \mapsto \mathrm{canonicalUVMap}\;a\;(\eta(s))$ solves Hamilton's equations for
`classicalHamiltonian a` at $t$. -/
theorem hasDerivAt_classical_comp_canonicalUVMap_iff {a : ℝ} (ha : a ≠ 0)
    (η : ℝ → ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ canonicalUVMap a (η s))
        ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
          (classicalHamiltonian a) (canonicalUVMap a (η t))) t ↔
      HasDerivAt η
        ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
          (uvHamiltonian a) (η t)) t := by
  have hcomp_eq : classicalHamiltonian a ∘ canonicalUVMap a = uvHamiltonian a :=
    funext (classicalHamiltonian_canonicalUVMap ha)
  have hH : DifferentiableAt ℝ (classicalHamiltonian a) (canonicalUVMap a (η t)) := by
    have hp := hasFDerivAt_classicalHamiltonian a
      (canonicalUVMap a (η t)).1 (canonicalUVMap a (η t)).2
    exact (by simpa using hp : HasFDerivAt (classicalHamiltonian a) _ _).differentiableAt
  have hX : fderiv ℝ (canonicalUVMap a) (η t)
        ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField (uvHamiltonian a) (η t)) =
      (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (classicalHamiltonian a) (canonicalUVMap a (η t)) := by
    rw [← hcomp_eq]
    exact fderiv_canonicalUVMap_hamiltonianVectorField_comp ha hH
  have hmap_fd : HasFDerivAt (canonicalUVMap a) (fderiv ℝ (canonicalUVMap a) (η t)) (η t) :=
    ((contDiff_canonicalUVMap a (n := 1)).differentiable one_ne_zero (η t)).hasFDerivAt
  have hinv_fd : HasFDerivAt (canonicalUVInv a)
      (fderiv ℝ (canonicalUVInv a) (canonicalUVMap a (η t))) (canonicalUVMap a (η t)) :=
    ((contDiff_canonicalUVInv a (n := 1)).differentiable one_ne_zero _).hasFDerivAt
  constructor
  · intro h
    have hev : η =ᶠ[𝓝 t] canonicalUVInv a ∘ (fun s ↦ canonicalUVMap a (η s)) :=
      Eventually.of_forall fun s ↦ (canonicalUVInv_canonicalUVMap ha (η s)).symm
    refine ((hinv_fd.comp_hasDerivAt t h).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [← hX, fderiv_canonicalUVInv_comp_map ha]
  · intro h
    have h1 := hmap_fd.comp_hasDerivAt t h
    rw [hX] at h1
    exact h1

/-- Inverse-direction equivalence of Hamiltonian flows under `canonicalUVInv a` ($a \ne 0$). -/
theorem hasDerivAt_uv_comp_canonicalUVInv_iff {a : ℝ} (ha : a ≠ 0)
    (γ : ℝ → ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ canonicalUVInv a (γ s))
        ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
          (uvHamiltonian a) (canonicalUVInv a (γ t))) t ↔
      HasDerivAt γ
        ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
          (classicalHamiltonian a) (γ t)) t := by
  have hfun : (fun s ↦ canonicalUVMap a (canonicalUVInv a (γ s))) = γ :=
    funext fun s ↦ canonicalUVMap_canonicalUVInv ha (γ s)
  have hmain :=
    (hasDerivAt_classical_comp_canonicalUVMap_iff ha (fun s ↦ canonicalUVInv a (γ s)) t).symm
  rwa [hfun, canonicalUVMap_canonicalUVInv ha] at hmain

/-- Non-vacuity witness at $a = 1$, $E = 3$, and $(u, v) = (0, 3)$. -/
theorem canonicalTransform_witness_one :
    0 < classicalPeriod 1 3 ∧
      heuristicPeriodApprox 1 3 = (2 / 3 : ℝ) * ∫ x in (1 : ℝ)..3, x⁻¹ ∧
      (0, (3 : ℝ)) ∈ phaseSpaceRegion 1 3 ∧
      classicalHamiltonian 1 (0, phaseSpaceUpperBound 1 3 0) = 10 ∧
      (MeasureTheory.volume (phaseSpaceRegion 1 3)).toReal =
        4 * ∫ x in (0 : ℝ)..3, phaseSpaceUpperBound 1 3 x ∧
      canonicalUVInv 1 (canonicalUVMap 1 (0, 3)) = (0, 3) ∧
      canonicalUVMap 1 (0, 3) = (0, 3) ∧
      classicalHamiltonian 1 (canonicalUVMap 1 (0, 3)) = uvHamiltonian 1 (0, 3) ∧
      uvHamiltonian 1 (0, 3) = 10 ∧
      (TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket
        (fun w ↦ (canonicalUVMap 1 w).1) (fun w ↦ (canonicalUVMap 1 w).2) (0, 3) = 1 ∧
      (∀ t, HasDerivAt (fun s ↦ canonicalUVInv 1 (classicalX 1 3 s, classicalP 1 3 s))
        ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
          (uvHamiltonian 1) (canonicalUVInv 1 (classicalX 1 3 t, classicalP 1 3 t))) t) := by
  refine ⟨classicalPeriod_pos one_ne_zero 3, ?_, ?_, ?_, ?_,
    canonicalUVInv_canonicalUVMap one_ne_zero (0, 3), ?_,
    classicalHamiltonian_canonicalUVMap one_ne_zero (0, 3), ?_,
    poissonBracket_canonicalUVMap_coord one_ne_zero (0, 3), fun t ↦ ?_⟩
  · simp
  · norm_num [mem_phaseSpaceRegion_iff, classicalHamiltonian_apply]
  · have hb := (phaseSpaceBoundary_mem (a := 1) (E := 3) (x := 0) one_ne_zero (by norm_num)).1
    exact hb.trans (by norm_num)
  · simpa using volume_real_phaseSpaceRegion (a := 1) (E := 3) one_ne_zero (by norm_num)
  · simp [canonicalUVMap_apply]
  · simp [uvHamiltonian_apply]; norm_num
  · exact (hasDerivAt_uv_comp_canonicalUVInv_iff one_ne_zero
      (fun s ↦ (classicalX 1 3 s, classicalP 1 3 s)) t).2
      (hasDerivAt_classicalTrajectory one_ne_zero 3 t)

end Papers.arxiv_2308_11648
