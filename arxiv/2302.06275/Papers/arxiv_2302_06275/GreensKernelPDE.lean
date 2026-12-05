module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaywan Chung, Yong-Jung Kim, Min-Gi Lee,
   "Random walk with heterogeneous sojourn time", arXiv:2302.06275,
   https://arxiv.org/abs/2302.06275, DOI: https://doi.org/10.1007/s10884-025-10409-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06275.GreensKernel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Interface Continuity, Interior PDEs, Rescaled Green's Function, and Steady State

Formalization of the global interface continuity of `W(t, y; a)` and `γ(x) G(t, x; a)`, the
interior partial differential equations `w_t = γ(y) w_{yy}` and `v_t = ((1 / τ) v)_{xx}` away
from `x = 0` (`\eqref{5.2}`, `\eqref{GV}`), the diffusive time-rescaled Green's function
`G_D(t, x; a) = G(D t, x; a)` (`\eqref{GVD}`), and the steady-state mass-conservation constant
`C = (∫ u_0) / (∫ τ)` (`\eqref{6.C}`) with the four-step periodic sojourn time (`\eqref{6.1}`)
from Sections 5 and 6 of Jaywan Chung, Yong-Jung Kim, and Min-Gi Lee,
*Random walk with heterogeneous sojourn time*
(`SojournTime_arxiv.tex`).

## Main declarations

- **Interface continuity**: `continuous_greensW`, `continuous_gammaDiff_mul_greensG`.
- **Interior PDEs**: `greensW_pde`, `greensW_deriv_pde`, `greensG_pde`, `greensG_deriv_pde`.
- **Rescaled Green's function (`\eqref{GVD}`)**: `greensGRescaled`, `greensGRescaled_def`,
  `greensGRescaled_div`, `greensGRescaled_pos`, `greensGRescaled_pde`,
  `greensGRescaled_deriv_pde`.
- **Steady-state mass conservation (`\eqref{6.C}`, `\eqref{6.1}`)**: `steadyStateConst`,
  `steadyStateConst_def`, `integral_steadyStateConst_mul`, `piecewiseSojournFour`,
  `piecewiseSojournFour_def`, `integral_piecewiseSojournFour`.

## Source correspondence

- `SojournTime_arxiv.tex` (Sections 5–6, lines 630–848).
- `\eqref{GV}`, `\eqref{5.2}`, `\eqref{G}`: `continuous_gammaDiff_mul_greensG`, `greensW_pde`,
  `greensG_pde`.
- `\eqref{GVD}`: `greensGRescaled`, `greensGRescaled_div`, `greensGRescaled_pde`.
- `\eqref{6.C}`, `\eqref{6.1}`: `steadyStateConst`, `integral_steadyStateConst_mul`,
  `piecewiseSojournFour`, `integral_piecewiseSojournFour`.
-/

public noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Papers.arxiv_2302_06275

/-! ### Smooth Zero-Extended Duhamel Kernel `∂_t erfc(z / √(4 c r))` -/

section DuhamelKernelPDE

private theorem exp_neg_div_le_pow5 {A r : ℝ} (hA : 0 < A) (hr : 0 < r) :
    Real.exp (-A / r) ≤ 3125 * r ^ 5 / A ^ 5 := by
  have h1 : A / (5 * r) ≤ Real.exp (A / (5 * r)) := by
    linarith [Real.add_one_le_exp (A / (5 * r))]
  have h2 : (A / (5 * r)) ^ 5 ≤ Real.exp (A / r) := by
    calc
      (A / (5 * r)) ^ 5 ≤ (Real.exp (A / (5 * r))) ^ 5 :=
        pow_le_pow_left₀ (by positivity) h1 5
      _ = Real.exp (5 * (A / (5 * r))) := by rw [← Real.exp_nat_mul]; norm_num
      _ = Real.exp (A / r) := by ring_nf
  have hpos : 0 < (A / (5 * r)) ^ 5 := by positivity
  calc
    Real.exp (-A / r) = (Real.exp (A / r))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    _ ≤ ((A / (5 * r)) ^ 5)⁻¹ := inv_anti₀ hpos h2
    _ = 3125 * r ^ 5 / A ^ 5 := by field_simp [hA.ne', hr.ne']; ring

private theorem exp_neg_sq_div_le_pow5 {c r z : ℝ} (hc : 0 < c) (hr : 0 < r) (hz : 0 < z) :
    Real.exp (-z ^ 2 / (4 * c * r)) ≤ 3125 * (4 * c) ^ 5 * r ^ 5 / z ^ 10 := by
  have hrew : -z ^ 2 / (4 * c * r) = -(z ^ 2 / (4 * c)) / r := by ring
  rw [hrew]
  refine le_trans (exp_neg_div_le_pow5 (A := z ^ 2 / (4 * c)) (r := r) (by positivity) hr)
    (le_of_eq ?_)
  field_simp [hc.ne', hz.ne', hr.ne']

private def duhamelDt_dr (c r z : ℝ) : ℝ :=
  if 0 < r then
    (z / (Real.sqrt (4 * Real.pi * c) * r ^ 2 * Real.sqrt r)) *
      (z ^ 2 / (4 * c * r) - 3 / 2) * Real.exp (-z ^ 2 / (4 * c * r))
  else 0

private def duhamelDt_dz (c r z : ℝ) : ℝ :=
  if 0 < r then
    (1 / (Real.sqrt (4 * Real.pi * c) * r * Real.sqrt r)) *
      (1 - z ^ 2 / (2 * c * r)) * Real.exp (-z ^ 2 / (4 * c * r))
  else 0

private def duhamelDt_dzz (c r z : ℝ) : ℝ :=
  if 0 < r then
    (z / (c * Real.sqrt (4 * Real.pi * c) * r ^ 2 * Real.sqrt r)) *
      (z ^ 2 / (4 * c * r) - 3 / 2) * Real.exp (-z ^ 2 / (4 * c * r))
  else 0

private theorem duhamelDt_pde {c r z : ℝ} (hc : 0 < c) :
    duhamelDt_dr c r z = c * duhamelDt_dzz c r z := by
  dsimp [duhamelDt_dr, duhamelDt_dzz]
  split_ifs
  · field_simp [hc.ne']
  · ring

private theorem abs_erfcKernel1DExt_dt_le_pow3 {c r z : ℝ} (hc : 0 < c) (hz : 0 < z) :
    |erfcKernel1DExt_dt c r z| ≤
      (3125 * (4 * c) ^ 5 / (Real.sqrt (4 * Real.pi * c) * z ^ 9)) *
        |r| ^ 3 * Real.sqrt |r| := by
  rw [erfcKernel1DExt_dt_def]
  split_ifs with hr
  · rw [erfcKernel1D_dt_def, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hr]
    have hden_pos : 0 < Real.sqrt (4 * Real.pi * c) * r * Real.sqrt r := by positivity
    rw [abs_of_pos (div_pos hz hden_pos)]
    have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
    have hsqne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
    have hπcne : Real.sqrt (4 * Real.pi * c) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hdiv : r ^ 4 / Real.sqrt r = r ^ 3 * Real.sqrt r := by
      rw [div_eq_iff hsqne, mul_assoc, hsq, ← pow_succ]
    calc
      z / (Real.sqrt (4 * Real.pi * c) * r * Real.sqrt r) * Real.exp (-z ^ 2 / (4 * c * r))
          ≤ z / (Real.sqrt (4 * Real.pi * c) * r * Real.sqrt r) *
              (3125 * (4 * c) ^ 5 * r ^ 5 / z ^ 10) :=
            mul_le_mul_of_nonneg_left (exp_neg_sq_div_le_pow5 hc hr hz) (by positivity)
      _ = (3125 * (4 * c) ^ 5 / (Real.sqrt (4 * Real.pi * c) * z ^ 9)) *
            (r ^ 4 / Real.sqrt r) := by
            field_simp [hc.ne', hz.ne', hr.ne', hsqne, hπcne]
      _ = (3125 * (4 * c) ^ 5 / (Real.sqrt (4 * Real.pi * c) * z ^ 9)) *
            r ^ 3 * Real.sqrt r := by
            rw [hdiv]; ring
  · simp only [abs_zero]; positivity

private theorem abs_duhamelDt_dr_le {c r z : ℝ} (hc : 0 < c) (hz : 0 < z) :
    |duhamelDt_dr c r z| ≤
      (3125 * (4 * c) ^ 5 / (Real.sqrt (4 * Real.pi * c) * z ^ 9)) *
        (z ^ 2 / (4 * c) + 3 * |r| / 2) * |r| * Real.sqrt |r| := by
  dsimp [duhamelDt_dr]
  split_ifs with hr
  · rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hr]
    have hden_pos : 0 < Real.sqrt (4 * Real.pi * c) * r ^ 2 * Real.sqrt r := by positivity
    rw [abs_of_pos (div_pos hz hden_pos)]
    have hmid : |z ^ 2 / (4 * c * r) - 3 / 2| ≤ (z ^ 2 / (4 * c) + 3 * r / 2) / r := by
      rw [le_div_iff₀ hr]
      calc
        |z ^ 2 / (4 * c * r) - 3 / 2| * r
            = |(z ^ 2 / (4 * c * r) - 3 / 2) * r| := by
                conv_lhs => rhs; rw [← abs_of_pos hr]
                rw [← abs_mul]
        _ = |z ^ 2 / (4 * c) - 3 * r / 2| := by
              congr 1; field_simp [hc.ne', hr.ne']
        _ ≤ |z ^ 2 / (4 * c)| + |3 * r / 2| := abs_sub _ _
        _ = z ^ 2 / (4 * c) + 3 * r / 2 := by
              rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
    have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
    have hsqne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
    have hπcne : Real.sqrt (4 * Real.pi * c) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hdiv : r ^ 2 / Real.sqrt r = r * Real.sqrt r := by
      rw [div_eq_iff hsqne, mul_assoc, hsq, sq]
    calc
      z / (Real.sqrt (4 * Real.pi * c) * r ^ 2 * Real.sqrt r) *
          |z ^ 2 / (4 * c * r) - 3 / 2| * Real.exp (-z ^ 2 / (4 * c * r))
          ≤ z / (Real.sqrt (4 * Real.pi * c) * r ^ 2 * Real.sqrt r) *
              ((z ^ 2 / (4 * c) + 3 * r / 2) / r) *
              (3125 * (4 * c) ^ 5 * r ^ 5 / z ^ 10) := by
            refine mul_le_mul ?_ (exp_neg_sq_div_le_pow5 hc hr hz)
              (Real.exp_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left hmid (by positivity)
      _ = (3125 * (4 * c) ^ 5 / (Real.sqrt (4 * Real.pi * c) * z ^ 9)) *
            (z ^ 2 / (4 * c) + 3 * r / 2) * (r ^ 2 / Real.sqrt r) := by
            field_simp [hc.ne', hz.ne', hr.ne', hsqne, hπcne]
      _ = (3125 * (4 * c) ^ 5 / (Real.sqrt (4 * Real.pi * c) * z ^ 9)) *
            (z ^ 2 / (4 * c) + 3 * r / 2) * r * Real.sqrt r := by
            rw [hdiv]; ring
  · simp only [abs_zero]; positivity

private theorem abs_duhamelDt_dz_le {c r z : ℝ} (hc : 0 < c) (hz : 0 < z) :
    |duhamelDt_dz c r z| ≤
      (3125 * (4 * c) ^ 5 / (Real.sqrt (4 * Real.pi * c) * z ^ 10)) *
        (|r| + z ^ 2 / (2 * c)) * r ^ 2 * Real.sqrt |r| := by
  dsimp [duhamelDt_dz]
  split_ifs with hr
  · rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hr]
    have hden_pos : 0 < Real.sqrt (4 * Real.pi * c) * r * Real.sqrt r := by positivity
    rw [abs_of_pos (div_pos one_pos hden_pos)]
    have hmid : |1 - z ^ 2 / (2 * c * r)| ≤ (r + z ^ 2 / (2 * c)) / r := by
      rw [le_div_iff₀ hr]
      calc
        |1 - z ^ 2 / (2 * c * r)| * r
            = |(1 - z ^ 2 / (2 * c * r)) * r| := by
                conv_lhs => rhs; rw [← abs_of_pos hr]
                rw [← abs_mul]
        _ = |r - z ^ 2 / (2 * c)| := by
              congr 1; field_simp [hc.ne', hr.ne']
        _ ≤ |r| + |z ^ 2 / (2 * c)| := abs_sub _ _
        _ = r + z ^ 2 / (2 * c) := by
              rw [abs_of_pos hr, abs_of_pos (by positivity)]
    have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
    have hsqne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
    have hπcne : Real.sqrt (4 * Real.pi * c) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hdiv : r ^ 3 / Real.sqrt r = r ^ 2 * Real.sqrt r := by
      rw [div_eq_iff hsqne, mul_assoc, hsq, ← pow_succ]
    calc
      1 / (Real.sqrt (4 * Real.pi * c) * r * Real.sqrt r) *
          |1 - z ^ 2 / (2 * c * r)| * Real.exp (-z ^ 2 / (4 * c * r))
          ≤ 1 / (Real.sqrt (4 * Real.pi * c) * r * Real.sqrt r) *
              ((r + z ^ 2 / (2 * c)) / r) *
              (3125 * (4 * c) ^ 5 * r ^ 5 / z ^ 10) := by
            refine mul_le_mul ?_ (exp_neg_sq_div_le_pow5 hc hr hz)
              (Real.exp_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left hmid (by positivity)
      _ = (3125 * (4 * c) ^ 5 / (Real.sqrt (4 * Real.pi * c) * z ^ 10)) *
            (r + z ^ 2 / (2 * c)) * (r ^ 3 / Real.sqrt r) := by
            field_simp [hc.ne', hz.ne', hr.ne', hsqne, hπcne]
      _ = (3125 * (4 * c) ^ 5 / (Real.sqrt (4 * Real.pi * c) * z ^ 10)) *
            (r + z ^ 2 / (2 * c)) * r ^ 2 * Real.sqrt r := by
            rw [hdiv]; ring
  · simp only [abs_zero]; positivity

private theorem abs_duhamelDt_dzz_le {c r z : ℝ} (hc : 0 < c) (hz : 0 < z) :
    |duhamelDt_dzz c r z| ≤
      (3125 * (4 * c) ^ 5 / (c * Real.sqrt (4 * Real.pi * c) * z ^ 9)) *
        (z ^ 2 / (4 * c) + 3 * |r| / 2) * |r| * Real.sqrt |r| := by
  have h := abs_duhamelDt_dr_le (c := c) (r := r) (z := z) hc hz
  rw [duhamelDt_pde hc, abs_mul, abs_of_pos hc] at h
  have hle : |duhamelDt_dzz c r z| ≤
      ((3125 * (4 * c) ^ 5 / (Real.sqrt (4 * Real.pi * c) * z ^ 9)) *
        (z ^ 2 / (4 * c) + 3 * |r| / 2) * |r| * Real.sqrt |r|) / c :=
    (le_div_iff₀' hc).mpr h
  refine le_trans hle (le_of_eq ?_)
  field_simp [hc.ne']

private theorem hasDerivAt_erfcKernel1DExt_dt_time {c r z : ℝ} (hc : 0 < c) (hz : 0 < z) :
    HasDerivAt (fun s ↦ erfcKernel1DExt_dt c s z) (duhamelDt_dr c r z) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hev : (fun s ↦ erfcKernel1DExt_dt c s z) =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hr] with s hs
      rw [erfcKernel1DExt_dt_def]
      split_ifs
      · linarith [mem_Iio.mp hs]
      · rfl
    dsimp [duhamelDt_dr]
    split_ifs
    · linarith
    · exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
  · dsimp [duhamelDt_dr]
    split_ifs
    · linarith
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      have h0 : erfcKernel1DExt_dt c 0 z = 0 := by simp [erfcKernel1DExt_dt_def]
      let C : ℝ := 3125 * (4 * c) ^ 5 / (Real.sqrt (4 * Real.pi * c) * z ^ 9)
      have hlim : Tendsto (fun t : ℝ ↦ C * t ^ 2 * Real.sqrt |t|) (𝓝[≠] 0) (𝓝 0) := by
        have hc0 : Continuous (fun t : ℝ ↦ C * t ^ 2 * Real.sqrt |t|) := by fun_prop
        have h0' : C * (0 : ℝ) ^ 2 * Real.sqrt |(0 : ℝ)| = 0 := by simp
        have h1 := hc0.continuousWithinAt (s := {0}ᶜ) (x := 0)
        rw [ContinuousWithinAt, h0'] at h1
        exact h1
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
          (fun _ ↦ norm_nonneg _) (fun t ↦ ?_))
      rw [Real.norm_eq_abs, smul_eq_mul, zero_add, h0, sub_zero, abs_mul, abs_inv]
      by_cases ht : t = 0
      · subst ht; simp
      · have hbd := abs_erfcKernel1DExt_dt_le_pow3 (c := c) (r := t) hc hz
        calc
          |t|⁻¹ * |erfcKernel1DExt_dt c t z|
              ≤ |t|⁻¹ * (C * |t| ^ 3 * Real.sqrt |t|) :=
                mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (abs_nonneg t))
          _ = C * t ^ 2 * Real.sqrt |t| := by
                have habs_ne : |t| ≠ 0 := abs_ne_zero.mpr ht
                have habs_sq : |t| ^ 2 = t ^ 2 := sq_abs t
                calc
                  |t|⁻¹ * (C * |t| ^ 3 * Real.sqrt |t|)
                      = C * (|t|⁻¹ * |t|) * |t| ^ 2 * Real.sqrt |t| := by ring
                  _ = C * 1 * t ^ 2 * Real.sqrt |t| := by
                        rw [inv_mul_cancel₀ habs_ne, habs_sq]
                  _ = C * t ^ 2 * Real.sqrt |t| := by ring
  · have hev : (fun s ↦ erfcKernel1DExt_dt c s z) =ᶠ[𝓝 r] fun s ↦ erfcKernel1D_dt c s z := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      rw [erfcKernel1DExt_dt_def, ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ioi.mp hs) h]
    dsimp [duhamelDt_dr]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have h4πc : 0 < 4 * Real.pi * c := by positivity
    have hr_ne : r ≠ 0 := hr.ne'
    have hsq_r : HasDerivAt (fun s : ℝ ↦ Real.sqrt s) (1 / (2 * Real.sqrt r)) r :=
      (hasDerivAt_id r).sqrt hr_ne
    have hpow : HasDerivAt (fun s : ℝ ↦ s * Real.sqrt s)
        (1 * Real.sqrt r + r * (1 / (2 * Real.sqrt r))) r :=
      (hasDerivAt_id r).mul hsq_r
    have hden : HasDerivAt (fun s : ℝ ↦ Real.sqrt (4 * Real.pi * c) * (s * Real.sqrt s))
        (Real.sqrt (4 * Real.pi * c) * (1 * Real.sqrt r + r * (1 / (2 * Real.sqrt r)))) r :=
      hpow.const_mul _
    have hden_ne : Real.sqrt (4 * Real.pi * c) * (r * Real.sqrt r) ≠ 0 := by positivity
    have hinv := (hden.inv hden_ne).const_mul z
    have harg : HasDerivAt (fun s : ℝ ↦ -z ^ 2 / (4 * c * s)) (z ^ 2 / (4 * c * r ^ 2)) r := by
      have hi : HasDerivAt (fun s : ℝ ↦ (-z ^ 2 / (4 * c)) * s⁻¹)
          ((-z ^ 2 / (4 * c)) * (-(r ^ 2)⁻¹)) r :=
        (hasDerivAt_inv hr_ne).const_mul _
      refine (hi.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · ring
      · field_simp [hc.ne', hr_ne]
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-z ^ 2 / (4 * c * s)))
        (Real.exp (-z ^ 2 / (4 * c * r)) * (z ^ 2 / (4 * c * r ^ 2))) r :=
      (Real.hasDerivAt_exp _).comp r harg
    have hprod := hinv.mul hexp
    refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · dsimp only [Pi.mul_apply, Pi.inv_apply]; rw [erfcKernel1D_dt_def]; ring
    · have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
      have hsqne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
      have hπcne : Real.sqrt (4 * Real.pi * c) ≠ 0 := (Real.sqrt_pos.mpr h4πc).ne'
      calc
        z * (-(Real.sqrt (4 * Real.pi * c) * (1 * Real.sqrt r + r * (1 / (2 * Real.sqrt r)))) /
            (Real.sqrt (4 * Real.pi * c) * (r * Real.sqrt r)) ^ 2) *
            Real.exp (-z ^ 2 / (4 * c * r)) +
          z * (Real.sqrt (4 * Real.pi * c) * (r * Real.sqrt r))⁻¹ *
            (Real.exp (-z ^ 2 / (4 * c * r)) * (z ^ 2 / (4 * c * r ^ 2)))
            = (z / (Real.sqrt (4 * Real.pi * c) * r ^ 2 * Real.sqrt r)) *
                (z ^ 2 / (4 * c * r) - 3 / 2) * Real.exp (-z ^ 2 / (4 * c * r)) := by
              rw [mul_pow, mul_pow, hsq]
              field_simp [hc.ne', hr_ne, hsqne, hπcne]
              rw [hsq]
              ring

private theorem hasDerivAt_erfcKernel1DExt_dt_space {c r z : ℝ} (hc : 0 < c) :
    HasDerivAt (fun w ↦ erfcKernel1DExt_dt c r w) (duhamelDt_dz c r z) z := by
  simp_rw [erfcKernel1DExt_dt_def]
  dsimp [duhamelDt_dz]
  split_ifs with hr
  · have hlin : HasDerivAt (fun w : ℝ ↦ w / (Real.sqrt (4 * Real.pi * c) * r * Real.sqrt r))
        (1 / (Real.sqrt (4 * Real.pi * c) * r * Real.sqrt r)) z := by
      simpa [one_div] using (hasDerivAt_id z).div_const
        (Real.sqrt (4 * Real.pi * c) * r * Real.sqrt r)
    have harg : HasDerivAt (fun w : ℝ ↦ -w ^ 2 / (4 * c * r)) (-z / (2 * c * r)) z := by
      refine ((hasDerivAt_pow 2 z).neg.div_const (4 * c * r)).congr_deriv ?_
      field_simp [hc.ne', hr.ne']
      ring
    have hexp : HasDerivAt (fun w : ℝ ↦ Real.exp (-w ^ 2 / (4 * c * r)))
        (Real.exp (-z ^ 2 / (4 * c * r)) * (-z / (2 * c * r))) z :=
      (Real.hasDerivAt_exp _).comp z harg
    refine ((hlin.mul hexp).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by
        dsimp only [Pi.mul_apply]; rw [erfcKernel1D_dt_def])).congr_deriv ?_
    have hsqne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
    have hπcne : Real.sqrt (4 * Real.pi * c) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hc.ne', hr.ne', hsqne, hπcne]
    ring
  · exact hasDerivAt_const z (0 : ℝ)

private theorem hasDerivAt_duhamelDt_dz_space {c r z : ℝ} (hc : 0 < c) :
    HasDerivAt (fun w ↦ duhamelDt_dz c r w) (duhamelDt_dzz c r z) z := by
  dsimp [duhamelDt_dz, duhamelDt_dzz]
  split_ifs with hr
  · have hpoly : HasDerivAt (fun w : ℝ ↦ 1 - w ^ 2 / (2 * c * r)) (-z / (c * r)) z := by
      refine (((hasDerivAt_pow 2 z).div_const (2 * c * r)).const_sub 1).congr_deriv ?_
      field_simp [hc.ne', hr.ne']
      ring
    have harg : HasDerivAt (fun w : ℝ ↦ -w ^ 2 / (4 * c * r)) (-z / (2 * c * r)) z := by
      refine ((hasDerivAt_pow 2 z).neg.div_const (4 * c * r)).congr_deriv ?_
      field_simp [hc.ne', hr.ne']
      ring
    have hexp : HasDerivAt (fun w : ℝ ↦ Real.exp (-w ^ 2 / (4 * c * r)))
        (Real.exp (-z ^ 2 / (4 * c * r)) * (-z / (2 * c * r))) z :=
      (Real.hasDerivAt_exp _).comp z harg
    refine (((hpoly.mul hexp).const_mul
      (1 / (Real.sqrt (4 * Real.pi * c) * r * Real.sqrt r))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by dsimp only [Pi.mul_apply]; ring)).congr_deriv ?_
    have hsqne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
    have hπcne : Real.sqrt (4 * Real.pi * c) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hc.ne', hr.ne', hsqne, hπcne]
    ring
  · exact hasDerivAt_const z (0 : ℝ)

private theorem continuousOn_duhamelDt_dr {c : ℝ} (hc : 0 < c) :
    ContinuousOn (fun p : ℝ × ℝ ↦ duhamelDt_dr c p.1 p.2) (univ ×ˢ Ioi 0) := by
  intro ⟨r, z⟩ hp
  have hz : 0 < z := hp.2
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hev : (fun p : ℝ × ℝ ↦ duhamelDt_dr c p.1 p.2) =ᶠ[𝓝 (r, z)] fun _ ↦ (0 : ℝ) := by
      have hmem : {p : ℝ × ℝ | p.1 < 0} ∈ 𝓝 (r, z) :=
        (continuous_fst.isOpen_preimage _ isOpen_Iio).mem_nhds hr
      filter_upwards [hmem] with p hp1
      dsimp [duhamelDt_dr]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd hp1 (not_lt.mpr h.le)]
    exact (continuousAt_const.congr hev.symm).continuousWithinAt
  · have h0 : duhamelDt_dr c 0 z = 0 := by simp [duhamelDt_dr]
    have hz_half : 0 < z / 2 := half_pos hz
    let C : ℝ := (3125 * (4 * c) ^ 5 / (Real.sqrt (4 * Real.pi * c) * (z / 2) ^ 9)) *
      ((2 * z) ^ 2 / (4 * c) + 3 * 1 / 2)
    have hlim : Tendsto (fun p : ℝ × ℝ ↦ C * |p.1| * Real.sqrt |p.1|) (𝓝 (0, z)) (𝓝 0) := by
      have hc0 : Continuous (fun p : ℝ × ℝ ↦ C * |p.1| * Real.sqrt |p.1|) := by fun_prop
      have h0' : C * |(0, z).1| * Real.sqrt |(0, z).1| = 0 := by simp
      have h1 := hc0.continuousAt (x := (0, z))
      rwa [ContinuousAt, h0'] at h1
    have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ duhamelDt_dr c p.1 p.2) (0, z) := by
      rw [ContinuousAt, h0]
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
      have hnhds : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, z), |p.1| < 1 ∧ z / 2 < p.2 ∧ p.2 < 2 * z := by
        refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
        · exact (continuous_abs.comp continuous_fst |>.isOpen_preimage _ isOpen_Iio).mem_nhds
            (show |(0, z).1| < 1 by simp)
        · exact (continuous_snd.isOpen_preimage _ isOpen_Ioi).mem_nhds
            (show z / 2 < (0, z).2 by dsimp; linarith)
        · exact (continuous_snd.isOpen_preimage _ isOpen_Iio).mem_nhds
            (show (0, z).2 < 2 * z by dsimp; linarith)
      filter_upwards [hnhds] with p ⟨hr1, hzp1, hzp2⟩
      rw [Real.norm_eq_abs]
      have hp2_pos : 0 < p.2 := lt_trans hz_half hzp1
      have hbd := abs_duhamelDt_dr_le (c := c) (r := p.1) (z := p.2) hc hp2_pos
      refine le_trans hbd ?_
      have hc1 : 3125 * (4 * c) ^ 5 / (Real.sqrt (4 * Real.pi * c) * p.2 ^ 9) ≤
          3125 * (4 * c) ^ 5 / (Real.sqrt (4 * Real.pi * c) * (z / 2) ^ 9) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz_half.le hzp1.le 9) (by positivity))
      have hc2 : p.2 ^ 2 / (4 * c) + 3 * |p.1| / 2 ≤ (2 * z) ^ 2 / (4 * c) + 3 * 1 / 2 := by
        have hdiv_le : p.2 ^ 2 / (4 * c) ≤ (2 * z) ^ 2 / (4 * c) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hp2_pos.le hzp2.le 2) (by positivity)
        linarith
      have hmul : (3125 * (4 * c) ^ 5 / (Real.sqrt (4 * Real.pi * c) * p.2 ^ 9)) *
          (p.2 ^ 2 / (4 * c) + 3 * |p.1| / 2) ≤ C :=
        mul_le_mul hc1 hc2 (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hmul (abs_nonneg _)) (Real.sqrt_nonneg _)
    exact hcont.continuousWithinAt
  · have hev : (fun p : ℝ × ℝ ↦ duhamelDt_dr c p.1 p.2) =ᶠ[𝓝 (r, z)]
        fun p : ℝ × ℝ ↦
          (p.2 / (Real.sqrt (4 * Real.pi * c) * p.1 ^ 2 * Real.sqrt p.1)) *
            (p.2 ^ 2 / (4 * c * p.1) - 3 / 2) * Real.exp (-p.2 ^ 2 / (4 * c * p.1)) := by
      have hmem : {p : ℝ × ℝ | 0 < p.1} ∈ 𝓝 (r, z) :=
        (continuous_fst.isOpen_preimage _ isOpen_Ioi).mem_nhds hr
      filter_upwards [hmem] with p hp1
      dsimp [duhamelDt_dr]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hp1 h]
    have hcont_pos : ContinuousAt
        (fun p : ℝ × ℝ ↦
          (p.2 / (Real.sqrt (4 * Real.pi * c) * p.1 ^ 2 * Real.sqrt p.1)) *
            (p.2 ^ 2 / (4 * c * p.1) - 3 / 2) * Real.exp (-p.2 ^ 2 / (4 * c * p.1)))
        (r, z) := by
      fun_prop (disch := positivity)
    exact (hcont_pos.congr hev.symm).continuousWithinAt

private theorem continuousOn_duhamelDt_dz {c : ℝ} (hc : 0 < c) :
    ContinuousOn (fun p : ℝ × ℝ ↦ duhamelDt_dz c p.1 p.2) (univ ×ˢ Ioi 0) := by
  intro ⟨r, z⟩ hp
  have hz : 0 < z := hp.2
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hev : (fun p : ℝ × ℝ ↦ duhamelDt_dz c p.1 p.2) =ᶠ[𝓝 (r, z)] fun _ ↦ (0 : ℝ) := by
      have hmem : {p : ℝ × ℝ | p.1 < 0} ∈ 𝓝 (r, z) :=
        (continuous_fst.isOpen_preimage _ isOpen_Iio).mem_nhds hr
      filter_upwards [hmem] with p hp1
      dsimp [duhamelDt_dz]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd hp1 (not_lt.mpr h.le)]
    exact (continuousAt_const.congr hev.symm).continuousWithinAt
  · have h0 : duhamelDt_dz c 0 z = 0 := by simp [duhamelDt_dz]
    have hz_half : 0 < z / 2 := half_pos hz
    let C : ℝ := (3125 * (4 * c) ^ 5 / (Real.sqrt (4 * Real.pi * c) * (z / 2) ^ 10)) *
      (1 + (2 * z) ^ 2 / (2 * c))
    have hlim : Tendsto (fun p : ℝ × ℝ ↦ C * p.1 ^ 2 * Real.sqrt |p.1|) (𝓝 (0, z)) (𝓝 0) := by
      have hc0 : Continuous (fun p : ℝ × ℝ ↦ C * p.1 ^ 2 * Real.sqrt |p.1|) := by fun_prop
      have h0' : C * (0, z).1 ^ 2 * Real.sqrt |(0, z).1| = 0 := by simp
      have h1 := hc0.continuousAt (x := (0, z))
      rwa [ContinuousAt, h0'] at h1
    have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ duhamelDt_dz c p.1 p.2) (0, z) := by
      rw [ContinuousAt, h0]
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
      have hnhds : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, z), |p.1| < 1 ∧ z / 2 < p.2 ∧ p.2 < 2 * z := by
        refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
        · exact (continuous_abs.comp continuous_fst |>.isOpen_preimage _ isOpen_Iio).mem_nhds
            (show |(0, z).1| < 1 by simp)
        · exact (continuous_snd.isOpen_preimage _ isOpen_Ioi).mem_nhds
            (show z / 2 < (0, z).2 by dsimp; linarith)
        · exact (continuous_snd.isOpen_preimage _ isOpen_Iio).mem_nhds
            (show (0, z).2 < 2 * z by dsimp; linarith)
      filter_upwards [hnhds] with p ⟨hr1, hzp1, hzp2⟩
      rw [Real.norm_eq_abs]
      have hp2_pos : 0 < p.2 := lt_trans hz_half hzp1
      have hbd := abs_duhamelDt_dz_le (c := c) (r := p.1) (z := p.2) hc hp2_pos
      refine le_trans hbd ?_
      have hc1 : 3125 * (4 * c) ^ 5 / (Real.sqrt (4 * Real.pi * c) * p.2 ^ 10) ≤
          3125 * (4 * c) ^ 5 / (Real.sqrt (4 * Real.pi * c) * (z / 2) ^ 10) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz_half.le hzp1.le 10) (by positivity))
      have hc2 : |p.1| + p.2 ^ 2 / (2 * c) ≤ 1 + (2 * z) ^ 2 / (2 * c) := by
        have hdiv_le : p.2 ^ 2 / (2 * c) ≤ (2 * z) ^ 2 / (2 * c) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hp2_pos.le hzp2.le 2) (by positivity)
        linarith
      have hmul : (3125 * (4 * c) ^ 5 / (Real.sqrt (4 * Real.pi * c) * p.2 ^ 10)) *
          (|p.1| + p.2 ^ 2 / (2 * c)) ≤ C :=
        mul_le_mul hc1 hc2 (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hmul (sq_nonneg _)) (Real.sqrt_nonneg _)
    exact hcont.continuousWithinAt
  · have hev : (fun p : ℝ × ℝ ↦ duhamelDt_dz c p.1 p.2) =ᶠ[𝓝 (r, z)]
        fun p : ℝ × ℝ ↦
          (1 / (Real.sqrt (4 * Real.pi * c) * p.1 * Real.sqrt p.1)) *
            (1 - p.2 ^ 2 / (2 * c * p.1)) * Real.exp (-p.2 ^ 2 / (4 * c * p.1)) := by
      have hmem : {p : ℝ × ℝ | 0 < p.1} ∈ 𝓝 (r, z) :=
        (continuous_fst.isOpen_preimage _ isOpen_Ioi).mem_nhds hr
      filter_upwards [hmem] with p hp1
      dsimp [duhamelDt_dz]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hp1 h]
    have hcont_pos : ContinuousAt
        (fun p : ℝ × ℝ ↦
          (1 / (Real.sqrt (4 * Real.pi * c) * p.1 * Real.sqrt p.1)) *
            (1 - p.2 ^ 2 / (2 * c * p.1)) * Real.exp (-p.2 ^ 2 / (4 * c * p.1)))
        (r, z) := by
      fun_prop (disch := positivity)
    exact (hcont_pos.congr hev.symm).continuousWithinAt

private theorem continuousOn_duhamelDt_dzz {c : ℝ} (hc : 0 < c) :
    ContinuousOn (fun p : ℝ × ℝ ↦ duhamelDt_dzz c p.1 p.2) (univ ×ˢ Ioi 0) := by
  have hfun : (fun p : ℝ × ℝ ↦ duhamelDt_dzz c p.1 p.2) =
      fun p : ℝ × ℝ ↦ c⁻¹ * duhamelDt_dr c p.1 p.2 := by
    ext p; rw [duhamelDt_pde hc]; field_simp [hc.ne']
  rw [hfun]
  exact continuousOn_const.mul (continuousOn_duhamelDt_dr hc)

/-! ### Duhamel Representation and Interior PDEs for `W(t, y; a)` and `G(t, x; a)` -/

private theorem measurable_erfcKernel1DExt_dt_sub (c r u : ℝ) :
    Measurable (fun s : ℝ ↦ erfcKernel1DExt_dt c (r - s) u) := by
  simp_rw [erfcKernel1DExt_dt_def, erfcKernel1D_dt_def]
  refine Measurable.ite (measurableSet_lt measurable_const (measurable_const.sub measurable_id))
    ?_ measurable_const
  exact ((measurable_const.div ((measurable_const.mul
      (measurable_const.sub measurable_id)).mul
    (Real.continuous_sqrt.measurable.comp (measurable_const.sub measurable_id))))).mul
    (Real.continuous_exp.measurable.comp (measurable_const.div
      (measurable_const.mul (measurable_const.sub measurable_id))))

private theorem integrableOn_interfaceBoundaryG {a T : ℝ} (hT : 0 < T) :
    IntegrableOn (interfaceBoundaryG a) (Ioc 0 T) volume := by
  have h1 : -(1 : ℝ) < -(1 / 2 : ℝ) := by norm_num
  have hIoo := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -(1 / 2 : ℝ)) hT).mpr h1
  have hIoc : IntegrableOn (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) (Ioc 0 T) volume :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hIoo
  have hsqrt2 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hnum_pos : 0 < Real.sqrt 2 - 1 := sub_pos.mpr hsqrt2
  let C : ℝ := (Real.sqrt 2 - 1) / Real.sqrt Real.pi
  refine Integrable.mono' (hIoc.const_mul C) ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    have hfn : interfaceBoundaryG a = fun s : ℝ ↦
        ((Real.sqrt 2 - 1) / Real.sqrt (Real.pi * s)) *
          Real.exp (-a ^ 2 / (4 * gammaDiff a * s)) := funext (interfaceBoundaryG_def a)
    rw [hfn]
    exact (measurable_const.div (Real.continuous_sqrt.measurable.comp
        (measurable_const.mul measurable_id))).mul
      (Real.continuous_exp.measurable.comp
        (measurable_const.div (measurable_const.mul measurable_id)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs_pos : 0 < s := hs.1
    rw [Real.norm_eq_abs, interfaceBoundaryG_def]
    have hγa : 0 < gammaDiff a := gammaDiff_pos a
    have hexp_le : Real.exp (-a ^ 2 / (4 * gammaDiff a * s)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg a]) (by positivity)
    rw [abs_of_nonneg (by positivity)]
    calc
      ((Real.sqrt 2 - 1) / Real.sqrt (Real.pi * s)) * Real.exp (-a ^ 2 / (4 * gammaDiff a * s))
          ≤ ((Real.sqrt 2 - 1) / Real.sqrt (Real.pi * s)) * 1 :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = C * s ^ (-(1 / 2 : ℝ)) := by
            dsimp [C]
            rw [Real.sqrt_mul Real.pi_pos.le, Real.rpow_neg hs_pos.le, ← Real.sqrt_eq_rpow]
            ring

private def duhamelBoundaryIntegral (c a t z : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..(t + 2), interfaceBoundaryG a s * erfcKernel1DExt_dt c (t - s) z

private theorem greensBoundaryTerm_eq_duhamel {t y a : ℝ} (ht : 0 < t) (hy : y ≠ 0) :
    greensBoundaryTerm t y a = duhamelBoundaryIntegral (gammaDiff y) a t |y| := by
  have hγ : 0 < gammaDiff y := gammaDiff_pos y
  have hy_abs : 0 < |y| := abs_pos.mpr hy
  rw [greensBoundaryTerm_def, duhamel_change_of_variables ht hy, duhamelBoundaryIntegral]
  have hsplit : (∫ s in (0 : ℝ)..(t + 2),
      interfaceBoundaryG a s * erfcKernel1DExt_dt (gammaDiff y) (t - s) |y|) =
      (∫ s in (0 : ℝ)..t,
        interfaceBoundaryG a s * erfcKernel1DExt_dt (gammaDiff y) (t - s) |y|) +
      (∫ s in t..(t + 2),
        interfaceBoundaryG a s * erfcKernel1DExt_dt (gammaDiff y) (t - s) |y|) := by
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
      have hcomm : (fun s : ℝ ↦ interfaceBoundaryG a s *
          erfcKernel1DExt_dt (gammaDiff y) (t - s) |y|) =
          fun s : ℝ ↦ erfcKernel1DExt_dt (gammaDiff y) (t - s) |y| * interfaceBoundaryG a s := by
        ext s; ring
      rw [hcomm]
      let C_bd : ℝ := (3125 * (4 * gammaDiff y) ^ 5 /
        (Real.sqrt (4 * Real.pi * gammaDiff y) * |y| ^ 9)) * t ^ 3 * Real.sqrt t
      refine (integrableOn_interfaceBoundaryG ht).bdd_mul (c := C_bd)
        (measurable_erfcKernel1DExt_dt_sub _ t _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_eq_abs]
      have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
      have hts_le : t - s ≤ t := by linarith [hs.1]
      have hbd := abs_erfcKernel1DExt_dt_le_pow3 (c := gammaDiff y) (r := t - s) hγ hy_abs
      rw [abs_of_nonneg hts] at hbd
      refine le_trans hbd ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hts hts_le 3) (by positivity))
        (Real.sqrt_le_sqrt hts_le) (Real.sqrt_nonneg _) (by positivity)
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      have hzero : EqOn
          (fun s : ℝ ↦ interfaceBoundaryG a s * erfcKernel1DExt_dt (gammaDiff y) (t - s) |y|)
          (fun _ ↦ 0) (uIoc t (t + 2)) := by
        intro s hs
        rw [uIoc_of_le (by linarith), mem_Ioc] at hs
        dsimp only
        rw [erfcKernel1DExt_dt_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [hs.1]),
          mul_zero]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
        (intervalIntegrable_const.congr hzero.symm)
  have hzero2 : (∫ s in t..(t + 2),
      interfaceBoundaryG a s * erfcKernel1DExt_dt (gammaDiff y) (t - s) |y|) = 0 := by
    have hcongr : (∫ s in t..(t + 2),
        interfaceBoundaryG a s * erfcKernel1DExt_dt (gammaDiff y) (t - s) |y|) =
        ∫ _ in t..(t + 2), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (by linarith), mem_Icc] at hs
      rw [erfcKernel1DExt_dt_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [hs.1]),
        mul_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hsplit, hzero2, add_zero, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  have hne_t : ∀ᵐ s : ℝ ∂volume, s ≠ t := compl_mem_ae_iff.mpr (measure_singleton t)
  filter_upwards [hne_t] with s hst hs
  rw [uIoc_of_le ht.le] at hs
  have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
  have hs_pos : 0 < s := hs.1
  rw [erfcKernel1DExt_dt_def, ite_eq_left_iff.mpr fun h ↦ absurd hts h,
    erfcKernel1D_dt_def, interfaceBoundaryG_def]
  have hpow : (t - s) ^ ((3 : ℝ) / 2) = (t - s) * Real.sqrt (t - s) := by
    rw [show (3 : ℝ) / 2 = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add hts,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hsq1 : Real.sqrt (Real.pi * s) = Real.sqrt Real.pi * Real.sqrt s :=
    Real.sqrt_mul Real.pi_pos.le s
  have hsq2 : Real.sqrt (4 * Real.pi * gammaDiff y) =
      2 * Real.sqrt Real.pi * Real.sqrt (gammaDiff y) := by
    rw [show 4 * Real.pi * gammaDiff y = (2 ^ 2 * Real.pi) * gammaDiff y by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hπ_eq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  rw [hpow, hsq1, hsq2]
  have hne : Real.sqrt Real.pi ≠ 0 ∧ Real.sqrt (gammaDiff y) ≠ 0 ∧
      Real.sqrt s ≠ 0 ∧ Real.sqrt (t - s) ≠ 0 :=
    ⟨(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hγ).ne',
      (Real.sqrt_pos.mpr hs_pos).ne', (Real.sqrt_pos.mpr hts).ne'⟩
  calc
    (2 * (Real.sqrt 2 - 1) / Real.pi) *
        (Real.exp (-a ^ 2 / (4 * gammaDiff a * s)) *
          (|y| / (4 * Real.sqrt (gammaDiff y) * Real.sqrt s * ((t - s) * Real.sqrt (t - s)))) *
          Real.exp (-y ^ 2 / (4 * gammaDiff y * (t - s))))
        = ((Real.sqrt 2 - 1) / (Real.sqrt Real.pi * Real.sqrt s)) *
            Real.exp (-a ^ 2 / (4 * gammaDiff a * s)) *
            ((|y| / (2 * Real.sqrt Real.pi * Real.sqrt (gammaDiff y) * (t - s) *
              Real.sqrt (t - s))) * Real.exp (-|y| ^ 2 / (4 * gammaDiff y * (t - s)))) := by
          rw [sq_abs]
          have hts_ne : t - s ≠ 0 := hts.ne'
          field_simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, hts_ne]
          rw [hπ_eq]
          ring

private theorem duhamelBoundaryIntegral_pde {c a t z : ℝ}
    (hc : 0 < c) (ht : 0 < t) (hz : 0 < z) :
    ∃ I_z I_t I_zz : ℝ,
      HasDerivAt (fun w ↦ duhamelBoundaryIntegral c a t w) I_z z ∧
      HasDerivAt (fun r ↦ duhamelBoundaryIntegral c a r z) I_t t ∧
      HasDerivAt (fun w ↦ deriv (duhamelBoundaryIntegral c a t) w) I_zz z ∧
      I_t = c * I_zz := by
  have hT : 0 < t + 2 := by linarith
  have hg_int : IntegrableOn (interfaceBoundaryG a) (Ioc 0 (t + 2)) volume :=
    integrableOn_interfaceBoundaryG hT
  have hε_t : 0 < min (t / 2) (1 / 2) := lt_min (half_pos ht) (by norm_num)
  let δt : ℝ := min (t / 2) (1 / 2)
  have hmeas_dr : Measurable (fun s : ℝ ↦ duhamelDt_dr c (t - s) z) := by
    unfold duhamelDt_dr
    refine Measurable.ite (measurableSet_lt measurable_const (measurable_const.sub measurable_id))
      ?_ measurable_const
    exact (((measurable_const.div (((measurable_const.mul
        ((measurable_const.sub measurable_id).pow_const 2))).mul
      (Real.continuous_sqrt.measurable.comp (measurable_const.sub measurable_id))))).mul
      ((measurable_const.div (measurable_const.mul (measurable_const.sub measurable_id))).sub
        measurable_const)).mul
      (Real.continuous_exp.measurable.comp (measurable_const.div
        (measurable_const.mul (measurable_const.sub measurable_id))))
  have hmeas_dz : ∀ u : ℝ, Measurable (fun s : ℝ ↦ duhamelDt_dz c (t - s) u) := by
    intro u
    unfold duhamelDt_dz
    refine Measurable.ite (measurableSet_lt measurable_const (measurable_const.sub measurable_id))
      ?_ measurable_const
    exact (((measurable_const.div (((measurable_const.mul
        (measurable_const.sub measurable_id))).mul
      (Real.continuous_sqrt.measurable.comp (measurable_const.sub measurable_id))))).mul
      (measurable_const.sub (measurable_const.div
        (measurable_const.mul (measurable_const.sub measurable_id))))).mul
      (Real.continuous_exp.measurable.comp (measurable_const.div
        (measurable_const.mul (measurable_const.sub measurable_id))))
  have hint_trunc : ∀ r ∈ Metric.ball t δt, ∀ B : ℝ, r + 1 ≤ B →
      (∫ s in (0 : ℝ)..B, interfaceBoundaryG a s * erfcKernel1DExt_dt c (r - s) z) =
        ∫ s in (0 : ℝ)..(r + 1), interfaceBoundaryG a s * erfcKernel1DExt_dt c (r - s) z := by
    intro r hr B hB
    rw [Metric.mem_ball, Real.dist_eq] at hr
    have hr_pos : 0 < r := by
      have : |r - t| < t / 2 := lt_of_lt_of_le hr (min_le_left _ _)
      linarith [(abs_lt.mp this).1]
    have hsplit : (∫ s in (0 : ℝ)..B,
        interfaceBoundaryG a s * erfcKernel1DExt_dt c (r - s) z) =
        (∫ s in (0 : ℝ)..(r + 1),
          interfaceBoundaryG a s * erfcKernel1DExt_dt c (r - s) z) +
        (∫ s in (r + 1)..B,
          interfaceBoundaryG a s * erfcKernel1DExt_dt c (r - s) z) := by
      refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
        have hcomm : (fun s : ℝ ↦ interfaceBoundaryG a s * erfcKernel1DExt_dt c (r - s) z) =
            fun s : ℝ ↦ erfcKernel1DExt_dt c (r - s) z * interfaceBoundaryG a s := by ext s; ring
        rw [hcomm]
        let C_tr : ℝ := (3125 * (4 * c) ^ 5 / (Real.sqrt (4 * Real.pi * c) * z ^ 9)) *
          (r + 1) ^ 3 * Real.sqrt (r + 1)
        refine (integrableOn_interfaceBoundaryG (by linarith)).bdd_mul (c := C_tr)
          (measurable_erfcKernel1DExt_dt_sub c r z).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [Real.norm_eq_abs]
        have hrs : |r - s| ≤ r + 1 := abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
        refine le_trans (abs_erfcKernel1DExt_dt_le_pow3 (c := c) (r := r - s) hc hz) ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hrs 3)
          (by positivity)) (Real.sqrt_le_sqrt hrs) (Real.sqrt_nonneg _) (by positivity)
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hB]
        have hzero : EqOn
            (fun s : ℝ ↦ interfaceBoundaryG a s * erfcKernel1DExt_dt c (r - s) z)
            (fun _ ↦ 0) (uIoc (r + 1) B) := by
          intro s hs
          rw [uIoc_of_le hB, mem_Ioc] at hs
          dsimp only
          rw [erfcKernel1DExt_dt_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [hs.1]),
            mul_zero]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hB).mp
          (intervalIntegrable_const.congr hzero.symm)
    have hzero2 : (∫ s in (r + 1)..B,
        interfaceBoundaryG a s * erfcKernel1DExt_dt c (r - s) z) = 0 := by
      have hcongr : (∫ s in (r + 1)..B,
          interfaceBoundaryG a s * erfcKernel1DExt_dt c (r - s) z) =
          ∫ _ in (r + 1)..B, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hB, mem_Icc] at hs
        rw [erfcKernel1DExt_dt_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [hs.1]),
          mul_zero]
      rw [hcongr, intervalIntegral.integral_zero]
    rw [hsplit, hzero2, add_zero]
  have hbdd_erfc : ∀ u : ℝ, 0 < u →
      IntegrableOn (fun s ↦ interfaceBoundaryG a s * erfcKernel1DExt_dt c (t - s) u)
        (Ioc 0 (t + 2)) volume := by
    intro u hu
    have hcomm : (fun s : ℝ ↦ interfaceBoundaryG a s * erfcKernel1DExt_dt c (t - s) u) =
        fun s : ℝ ↦ erfcKernel1DExt_dt c (t - s) u * interfaceBoundaryG a s := by ext s; ring
    rw [hcomm]
    refine hg_int.bdd_mul (c := (3125 * (4 * c) ^ 5 / (Real.sqrt (4 * Real.pi * c) * u ^ 9)) *
      (t + 2) ^ 3 * Real.sqrt (t + 2))
      (measurable_erfcKernel1DExt_dt_sub c t u).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs]
    have hts : |t - s| ≤ t + 2 := abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
    refine le_trans (abs_erfcKernel1DExt_dt_le_pow3 (c := c) (r := t - s) hc hu) ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hts 3)
      (by positivity)) (Real.sqrt_le_sqrt hts) (Real.sqrt_nonneg _) (by positivity)
  let Ct : ℝ := (3125 * (4 * c) ^ 5 / (Real.sqrt (4 * Real.pi * c) * z ^ 9)) *
    (z ^ 2 / (4 * c) + 3 * (t + 3) / 2) * (t + 3) * Real.sqrt (t + 3)
  have htime_deriv : HasDerivAt (fun r ↦ duhamelBoundaryIntegral c a r z)
      (∫ s in (0 : ℝ)..(t + 2), interfaceBoundaryG a s * duhamelDt_dr c (t - s) z) t := by
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioc 0 (t + 2))) (x₀ := t) (s := Metric.ball t δt)
      (F := fun r s ↦ interfaceBoundaryG a s * erfcKernel1DExt_dt c (r - s) z)
      (F' := fun r s ↦ interfaceBoundaryG a s * duhamelDt_dr c (r - s) z)
      (bound := fun s ↦ |interfaceBoundaryG a s| * Ct)
      (Metric.ball_mem_nhds t hε_t) ?_ ?_ ?_ ?_ ?_ ?_
    · have hev_int : (fun r ↦ duhamelBoundaryIntegral c a r z) =ᶠ[𝓝 t] fun r ↦
          ∫ s in Ioc 0 (t + 2), interfaceBoundaryG a s * erfcKernel1DExt_dt c (r - s) z := by
        filter_upwards [Metric.ball_mem_nhds t hε_t] with r hr
        have hr_lt : r + 1 ≤ t + 2 := by
          rw [Metric.mem_ball, Real.dist_eq] at hr
          linarith [(abs_lt.mp (lt_of_lt_of_le hr (min_le_right _ _))).2]
        dsimp only [duhamelBoundaryIntegral]
        rw [← intervalIntegral.integral_of_le hT.le,
          hint_trunc r hr (r + 2) (by linarith), hint_trunc r hr (t + 2) hr_lt]
      simp_rw [intervalIntegral.integral_of_le hT.le]
      exact h.2.congr_of_eventuallyEq hev_int
    · exact Filter.Eventually.of_forall fun r ↦ (hg_int.aestronglyMeasurable).mul
        (measurable_erfcKernel1DExt_dt_sub c r z).aestronglyMeasurable
    · exact hbdd_erfc z hz
    · exact (hg_int.aestronglyMeasurable).mul hmeas_dr.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs r hr
      rw [Metric.mem_ball, Real.dist_eq] at hr
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine le_trans (abs_duhamelDt_dr_le (c := c) (r := r - s) (z := z) hc hz) ?_
      have hrs_le : |r - s| ≤ t + 3 := by
        have h1 : |r - t| ≤ 1 / 2 := le_trans hr.le (min_le_right _ _)
        have h2 : |t - s| ≤ t + 2 := abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
        calc
          |r - s| = |(r - t) + (t - s)| := by ring_nf
          _ ≤ |r - t| + |t - s| := abs_add_le _ _
          _ ≤ 1 / 2 + (t + 2) := add_le_add h1 h2
          _ ≤ t + 3 := by linarith
      dsimp [Ct]
      refine mul_le_mul ?_ (Real.sqrt_le_sqrt hrs_le) (Real.sqrt_nonneg _) (by positivity)
      refine mul_le_mul ?_ hrs_le (abs_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · exact hg_int.norm.mul_const Ct
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _ r _
      have hcomp := (hasDerivAt_erfcKernel1DExt_dt_time (c := c) (r := r - s) (z := z) hc hz).comp
        r ((hasDerivAt_id r).sub_const s)
      simpa using hcomp.const_mul (interfaceBoundaryG a s)
  let Cz : ℝ := (3125 * (4 * c) ^ 5 / (Real.sqrt (4 * Real.pi * c) * (z / 2) ^ 10)) *
    ((t + 2) + (2 * z) ^ 2 / (2 * c)) * (t + 2) ^ 2 * Real.sqrt (t + 2)
  have hspace1_deriv : ∀ w ∈ Metric.ball z (z / 2),
      HasDerivAt (fun u ↦ duhamelBoundaryIntegral c a t u)
        (∫ s in (0 : ℝ)..(t + 2), interfaceBoundaryG a s * duhamelDt_dz c (t - s) w) w := by
    intro w hw
    have hw_ball : z / 2 < w ∧ w < 2 * z := by
      rw [Metric.mem_ball, Real.dist_eq] at hw
      obtain ⟨h1, h2⟩ := abs_lt.mp hw
      exact ⟨by linarith, by linarith⟩
    have hw_pos : 0 < w := lt_trans (half_pos hz) hw_ball.1
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioc 0 (t + 2))) (x₀ := w) (s := Metric.ball z (z / 2))
      (F := fun u s ↦ interfaceBoundaryG a s * erfcKernel1DExt_dt c (t - s) u)
      (F' := fun u s ↦ interfaceBoundaryG a s * duhamelDt_dz c (t - s) u)
      (bound := fun s ↦ |interfaceBoundaryG a s| * Cz)
      (Metric.isOpen_ball.mem_nhds hw) ?_ ?_ ?_ ?_ ?_ ?_
    · dsimp only [duhamelBoundaryIntegral]
      simp_rw [intervalIntegral.integral_of_le hT.le]
      exact h.2
    · exact Filter.Eventually.of_forall fun u ↦ (hg_int.aestronglyMeasurable).mul
        (measurable_erfcKernel1DExt_dt_sub c t u).aestronglyMeasurable
    · exact hbdd_erfc w hw_pos
    · exact (hg_int.aestronglyMeasurable).mul (hmeas_dz w).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs u hu
      rw [Metric.mem_ball, Real.dist_eq] at hu
      have hu_bounds : z / 2 < u ∧ u < 2 * z := by
        obtain ⟨h1, h2⟩ := abs_lt.mp hu
        exact ⟨by linarith, by linarith⟩
      have hu_pos : 0 < u := lt_trans (half_pos hz) hu_bounds.1
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hbd := abs_duhamelDt_dz_le (c := c) (r := t - s) (z := u) hc hu_pos
      refine le_trans hbd ?_
      have hts_le : |t - s| ≤ t + 2 := abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
      dsimp [Cz]
      have hc1 : 3125 * (4 * c) ^ 5 / (Real.sqrt (4 * Real.pi * c) * u ^ 10) ≤
          3125 * (4 * c) ^ 5 / (Real.sqrt (4 * Real.pi * c) * (z / 2) ^ 10) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hz).le hu_bounds.1.le 10)
            (by positivity))
      have hc2 : |t - s| + u ^ 2 / (2 * c) ≤ (t + 2) + (2 * z) ^ 2 / (2 * c) := by
        have hsq : u ^ 2 / (2 * c) ≤ (2 * z) ^ 2 / (2 * c) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hu_pos.le hu_bounds.2.le 2) (by positivity)
        linarith
      rw [← sq_abs (t - s)]
      refine mul_le_mul ?_ (Real.sqrt_le_sqrt hts_le) (Real.sqrt_nonneg _) (by positivity)
      refine mul_le_mul ?_ (pow_le_pow_left₀ (abs_nonneg _) hts_le 2) (sq_nonneg _) (by positivity)
      exact mul_le_mul hc1 hc2 (by positivity) (by positivity)
    · exact hg_int.norm.mul_const Cz
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _ u _
      exact (hasDerivAt_erfcKernel1DExt_dt_space (c := c) (r := t - s) (z := u) hc).const_mul _
  let Czz : ℝ := (3125 * (4 * c) ^ 5 / (c * Real.sqrt (4 * Real.pi * c) * (z / 2) ^ 9)) *
    ((2 * z) ^ 2 / (4 * c) + 3 * (t + 2) / 2) * (t + 2) * Real.sqrt (t + 2)
  have hspace2_aux : HasDerivAt
      (fun w ↦ ∫ s in (0 : ℝ)..(t + 2), interfaceBoundaryG a s * duhamelDt_dz c (t - s) w)
      (∫ s in (0 : ℝ)..(t + 2), interfaceBoundaryG a s * duhamelDt_dzz c (t - s) z) z := by
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioc 0 (t + 2))) (x₀ := z) (s := Metric.ball z (z / 2))
      (F := fun u s ↦ interfaceBoundaryG a s * duhamelDt_dz c (t - s) u)
      (F' := fun u s ↦ interfaceBoundaryG a s * duhamelDt_dzz c (t - s) u)
      (bound := fun s ↦ |interfaceBoundaryG a s| * Czz)
      (Metric.ball_mem_nhds z (half_pos hz)) ?_ ?_ ?_ ?_ ?_ ?_
    · simp_rw [intervalIntegral.integral_of_le hT.le]
      exact h.2
    · exact Filter.Eventually.of_forall fun u ↦ (hg_int.aestronglyMeasurable).mul
        (hmeas_dz u).aestronglyMeasurable
    · have hcomm : (fun s : ℝ ↦ interfaceBoundaryG a s * duhamelDt_dz c (t - s) z) =
          fun s : ℝ ↦ duhamelDt_dz c (t - s) z * interfaceBoundaryG a s := by ext s; ring
      rw [hcomm]
      let Cdz : ℝ := (3125 * (4 * c) ^ 5 / (Real.sqrt (4 * Real.pi * c) * z ^ 10)) *
        ((t + 2) + z ^ 2 / (2 * c)) * (t + 2) ^ 2 * Real.sqrt (t + 2)
      refine hg_int.bdd_mul (c := Cdz) (hmeas_dz z).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_eq_abs]
      have hts : |t - s| ≤ t + 2 := abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
      refine le_trans (abs_duhamelDt_dz_le (c := c) (r := t - s) (z := z) hc hz) ?_
      rw [← sq_abs (t - s)]
      refine mul_le_mul ?_ (Real.sqrt_le_sqrt hts) (Real.sqrt_nonneg _) (by positivity)
      refine mul_le_mul ?_ (pow_le_pow_left₀ (abs_nonneg _) hts 2) (sq_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · rw [show (fun s : ℝ ↦ interfaceBoundaryG a s * duhamelDt_dzz c (t - s) z) =
          fun s : ℝ ↦ c⁻¹ * (interfaceBoundaryG a s * duhamelDt_dr c (t - s) z) by
        ext s; rw [duhamelDt_pde hc]; field_simp [hc.ne'] ]
      exact ((hg_int.aestronglyMeasurable).mul hmeas_dr.aestronglyMeasurable).const_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs u hu
      rw [Metric.mem_ball, Real.dist_eq] at hu
      have hu_bounds : z / 2 < u ∧ u < 2 * z := by
        obtain ⟨h1, h2⟩ := abs_lt.mp hu; exact ⟨by linarith, by linarith⟩
      have hu_pos : 0 < u := lt_trans (half_pos hz) hu_bounds.1
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hbd := abs_duhamelDt_dzz_le (c := c) (r := t - s) (z := u) hc hu_pos
      refine le_trans hbd ?_
      have hts_le : |t - s| ≤ t + 2 := abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
      dsimp [Czz]
      have hc1 : 3125 * (4 * c) ^ 5 / (c * Real.sqrt (4 * Real.pi * c) * u ^ 9) ≤
          3125 * (4 * c) ^ 5 / (c * Real.sqrt (4 * Real.pi * c) * (z / 2) ^ 9) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hz).le hu_bounds.1.le 9)
            (by positivity))
      have hc2 : u ^ 2 / (4 * c) + 3 * |t - s| / 2 ≤
          (2 * z) ^ 2 / (4 * c) + 3 * (t + 2) / 2 := by
        have hsq : u ^ 2 / (4 * c) ≤ (2 * z) ^ 2 / (4 * c) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hu_pos.le hu_bounds.2.le 2) (by positivity)
        linarith
      refine mul_le_mul ?_ (Real.sqrt_le_sqrt hts_le) (Real.sqrt_nonneg _) (by positivity)
      refine mul_le_mul ?_ hts_le (abs_nonneg _) (by positivity)
      exact mul_le_mul hc1 hc2 (by positivity) (by positivity)
    · exact hg_int.norm.mul_const Czz
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _ u _
      exact (hasDerivAt_duhamelDt_dz_space (c := c) (r := t - s) (z := u) hc).const_mul _
  have hspace2_deriv : HasDerivAt (fun w ↦ deriv (duhamelBoundaryIntegral c a t) w)
      (∫ s in (0 : ℝ)..(t + 2), interfaceBoundaryG a s * duhamelDt_dzz c (t - s) z) z := by
    have hev : (fun w ↦ deriv (duhamelBoundaryIntegral c a t) w) =ᶠ[𝓝 z]
        fun w ↦ ∫ s in (0 : ℝ)..(t + 2), interfaceBoundaryG a s * duhamelDt_dz c (t - s) w := by
      filter_upwards [Metric.ball_mem_nhds z (half_pos hz)] with w hw
      exact (hspace1_deriv w hw).deriv
    exact hspace2_aux.congr_of_eventuallyEq hev
  refine ⟨_, _, _, hspace1_deriv z (Metric.mem_ball_self (half_pos hz)),
    htime_deriv, hspace2_deriv, ?_⟩
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [duhamelDt_pde hc]
  ring

private theorem greensBoundaryTerm_differentiableAt {t y a : ℝ} (ht : 0 < t) (hy : y ≠ 0) :
    DifferentiableAt ℝ (greensBoundaryTerm t · a) y := by
  have hγ : 0 < gammaDiff y := gammaDiff_pos y
  have hy_abs : 0 < |y| := abs_pos.mpr hy
  obtain ⟨_, _, _, hIz, _, _, _⟩ := duhamelBoundaryIntegral_pde hγ ht hy_abs
  have hdiff_abs : DifferentiableAt ℝ (duhamelBoundaryIntegral (gammaDiff y) a t) |y| :=
    hIz.differentiableAt
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · have hev_fn : (fun w ↦ greensBoundaryTerm t w a) =ᶠ[𝓝 y]
        fun w ↦ duhamelBoundaryIntegral (gammaDiff y) a t (-w) := by
      filter_upwards [Iio_mem_nhds hy_neg] with w hw
      have hw_neg : w < 0 := mem_Iio.mp hw
      rw [greensBoundaryTerm_eq_duhamel ht hw_neg.ne, abs_of_neg hw_neg,
        gammaDiff_of_neg hw_neg, gammaDiff_of_neg hy_neg]
    have hd : DifferentiableAt ℝ (duhamelBoundaryIntegral (gammaDiff y) a t) (-y) := by
      rwa [abs_of_neg hy_neg] at hdiff_abs
    exact ((hd.hasDerivAt.comp y (hasDerivAt_neg y)).congr_of_eventuallyEq hev_fn).differentiableAt
  · exact absurd rfl hy
  · have hev_fn : (fun w ↦ greensBoundaryTerm t w a) =ᶠ[𝓝 y]
        fun w ↦ duhamelBoundaryIntegral (gammaDiff y) a t w := by
      filter_upwards [Ioi_mem_nhds hy_pos] with w hw
      have hw_pos : 0 < w := mem_Ioi.mp hw
      rw [greensBoundaryTerm_eq_duhamel ht hw_pos.ne', abs_of_pos hw_pos,
        gammaDiff_of_pos hw_pos, gammaDiff_of_pos hy_pos]
    have hd : DifferentiableAt ℝ (duhamelBoundaryIntegral (gammaDiff y) a t) y := by
      rwa [abs_of_pos hy_pos] at hdiff_abs
    exact (hd.hasDerivAt.congr_of_eventuallyEq hev_fn).differentiableAt

private theorem greensBoundaryTerm_pde {t y a : ℝ} (ht : 0 < t) (hy : y ≠ 0) :
    ∃ b_t b_yy : ℝ,
      HasDerivAt (fun s ↦ greensBoundaryTerm s y a) b_t t ∧
      HasDerivAt (fun x ↦ deriv (fun w ↦ greensBoundaryTerm t w a) x) b_yy y ∧
      b_t = gammaDiff y * b_yy := by
  have hγ : 0 < gammaDiff y := gammaDiff_pos y
  have hy_abs : 0 < |y| := abs_pos.mpr hy
  obtain ⟨_, I_t, I_zz, _, hIt, hIzz, hpde⟩ := duhamelBoundaryIntegral_pde hγ ht hy_abs
  have hev_t : (fun s ↦ greensBoundaryTerm s y a) =ᶠ[𝓝 t]
      fun s ↦ duhamelBoundaryIntegral (gammaDiff y) a s |y| := by
    have hmem : Metric.ball t (min (t / 2) (1 / 2)) ∈ 𝓝 t :=
      Metric.ball_mem_nhds t (lt_min (half_pos ht) (by norm_num))
    filter_upwards [hmem] with s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hs_pos : 0 < s := by
      have : |s - t| < t / 2 := lt_of_lt_of_le hs (min_le_left _ _)
      linarith [(abs_lt.mp this).1]
    rw [greensBoundaryTerm_eq_duhamel hs_pos hy]
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · rw [abs_of_neg hy_neg] at hIzz
    have hev_x : (fun x ↦ deriv (fun w ↦ greensBoundaryTerm t w a) x) =ᶠ[𝓝 y]
        fun x ↦ -deriv (duhamelBoundaryIntegral (gammaDiff y) a t) (-x) := by
      filter_upwards [Iio_mem_nhds hy_neg] with x hx
      have hx_mem : Iio (0 : ℝ) ∈ 𝓝 x := Iio_mem_nhds hx
      have hev_fn : (fun w ↦ greensBoundaryTerm t w a) =ᶠ[𝓝 x]
          fun w ↦ duhamelBoundaryIntegral (gammaDiff y) a t (-w) := by
        filter_upwards [hx_mem] with w hw
        have hw_neg : w < 0 := mem_Iio.mp hw
        rw [greensBoundaryTerm_eq_duhamel ht hw_neg.ne, abs_of_neg hw_neg,
          gammaDiff_of_neg hw_neg, gammaDiff_of_neg hy_neg]
      rw [hev_fn.deriv_eq]
      by_cases hdiff : DifferentiableAt ℝ (duhamelBoundaryIntegral (gammaDiff y) a t) (-x)
      · have hcomp := hdiff.hasDerivAt.comp x (hasDerivAt_neg x)
        simpa [Function.comp_def] using hcomp.deriv
      · have hndiff : ¬ DifferentiableAt ℝ
            (fun w ↦ duhamelBoundaryIntegral (gammaDiff y) a t (-w)) x := by
          intro hd
          have hd' : DifferentiableAt ℝ
              (fun w ↦ duhamelBoundaryIntegral (gammaDiff y) a t (-w)) (-(-x)) := by
            rwa [neg_neg]
          have hcomp := hd'.hasDerivAt.comp (-x) (hasDerivAt_neg (-x))
          have hrew : ((fun w ↦ duhamelBoundaryIntegral (gammaDiff y) a t (-w)) ∘ Neg.neg) =
              duhamelBoundaryIntegral (gammaDiff y) a t := by ext w; simp
          rw [hrew] at hcomp
          exact hdiff hcomp.differentiableAt
        rw [deriv_zero_of_not_differentiableAt hndiff, deriv_zero_of_not_differentiableAt hdiff,
          neg_zero]
    have hyy : HasDerivAt (fun x ↦ deriv (fun w ↦ greensBoundaryTerm t w a) x) I_zz y := by
      have hcomp := (hIzz.comp y (hasDerivAt_neg y)).neg
      refine (hcomp.congr_of_eventuallyEq hev_x).congr_deriv ?_
      ring
    exact ⟨I_t, I_zz, hIt.congr_of_eventuallyEq hev_t, hyy, hpde⟩
  · exact absurd rfl hy
  · rw [abs_of_pos hy_pos] at hIzz
    have hev_x : (fun x ↦ deriv (fun w ↦ greensBoundaryTerm t w a) x) =ᶠ[𝓝 y]
        fun x ↦ deriv (duhamelBoundaryIntegral (gammaDiff y) a t) x := by
      filter_upwards [Ioi_mem_nhds hy_pos] with x hx
      have hx_mem : Ioi (0 : ℝ) ∈ 𝓝 x := Ioi_mem_nhds hx
      have hev_fn : (fun w ↦ greensBoundaryTerm t w a) =ᶠ[𝓝 x]
          fun w ↦ duhamelBoundaryIntegral (gammaDiff y) a t w := by
        filter_upwards [hx_mem] with w hw
        have hw_pos : 0 < w := mem_Ioi.mp hw
        rw [greensBoundaryTerm_eq_duhamel ht hw_pos.ne', abs_of_pos hw_pos,
          gammaDiff_of_pos hw_pos, gammaDiff_of_pos hy_pos]
      exact hev_fn.deriv_eq
    exact ⟨I_t, I_zz, hIt.congr_of_eventuallyEq hev_t, hIzz.congr_of_eventuallyEq hev_x, hpde⟩

private theorem greensReflectedTerm_differentiableAt {t y a : ℝ} (ht : 0 < t) (hy : y ≠ 0) :
    DifferentiableAt ℝ (fun w ↦ greensReflectedTerm t w a) y := by
  have hγ : 0 < gammaDiff y := gammaDiff_pos y
  by_cases hsame : (0 < a ∧ 0 < y) ∨ (a < 0 ∧ y < 0)
  · have hmem : {u : ℝ | (0 < a ∧ 0 < u) ∨ (a < 0 ∧ u < 0)} ∈ 𝓝 y := by
      rcases hsame with ⟨ha, hy_pos⟩ | ⟨ha, hy_neg⟩
      · filter_upwards [Ioi_mem_nhds hy_pos] with u hu
        exact Or.inl ⟨ha, mem_Ioi.mp hu⟩
      · filter_upwards [Iio_mem_nhds hy_neg] with u hu
        exact Or.inr ⟨ha, mem_Iio.mp hu⟩
    have huγ : ∀ᶠ u in 𝓝 y, gammaDiff u = gammaDiff y := by
      rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
      · filter_upwards [Iio_mem_nhds hy_neg] with u hu
        rw [gammaDiff_of_neg (mem_Iio.mp hu), gammaDiff_of_neg hy_neg]
      · exact absurd rfl hy
      · filter_upwards [Ioi_mem_nhds hy_pos] with u hu
        rw [gammaDiff_of_pos (mem_Ioi.mp hu), gammaDiff_of_pos hy_pos]
    have hsub : HasDerivAt (fun u : ℝ ↦ heatKernel1D (gammaDiff y) t (u - a))
        (heatKernel1D (gammaDiff y) t (y - a) * (-(y - a) / (2 * gammaDiff y * t))) y := by
      simpa [Function.comp_def] using
        (hasDerivAt_heatKernel1D_space (c := gammaDiff y) (t := t) (r := y - a) hγ ht).comp
          y ((hasDerivAt_id y).sub_const a)
    have hadd : HasDerivAt (fun u : ℝ ↦ heatKernel1D (gammaDiff y) t (u + a))
        (heatKernel1D (gammaDiff y) t (y + a) * (-(y + a) / (2 * gammaDiff y * t))) y := by
      simpa [Function.comp_def] using
        (hasDerivAt_heatKernel1D_space (c := gammaDiff y) (t := t) (r := y + a) hγ ht).comp
          y ((hasDerivAt_id y).add_const a)
    have hev : (fun u ↦ greensReflectedTerm t u a) =ᶠ[𝓝 y]
        fun u ↦ gammaDiff y *
          (heatKernel1D (gammaDiff y) t (u - a) - heatKernel1D (gammaDiff y) t (u + a)) := by
      filter_upwards [hmem, huγ] with u hu1 hu2
      rw [greensReflectedTerm_def, ite_eq_left_iff.mpr fun h ↦ absurd hu1 h, hu2,
        heatKernel1D_def, heatKernel1D_def]
      ring
    exact (((hsub.sub hadd).const_mul (gammaDiff y)).congr_of_eventuallyEq hev).differentiableAt
  · have hopen : {u : ℝ | ¬ ((0 < a ∧ 0 < u) ∨ (a < 0 ∧ u < 0))} ∈ 𝓝 y := by
      rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
      · filter_upwards [Iio_mem_nhds hy_neg] with u hu
        intro h
        rcases h with ⟨_, h1⟩ | ⟨h2, _⟩
        · linarith [mem_Iio.mp hu]
        · exact absurd (Or.inr ⟨h2, hy_neg⟩) hsame
      · exact absurd rfl hy
      · filter_upwards [Ioi_mem_nhds hy_pos] with u hu
        intro h
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd (Or.inl ⟨h1, hy_pos⟩) hsame
        · linarith [mem_Ioi.mp hu]
    have hev : (fun u ↦ greensReflectedTerm t u a) =ᶠ[𝓝 y] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [hopen] with u hu
      rw [greensReflectedTerm_def, ite_eq_right_iff.mpr fun h ↦ absurd h hu]
    exact ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev).differentiableAt

private theorem greensReflectedTerm_pde {t y a : ℝ} (ht : 0 < t) (hy : y ≠ 0) :
    ∃ r_t r_yy : ℝ,
      HasDerivAt (fun s ↦ greensReflectedTerm s y a) r_t t ∧
      HasDerivAt (fun x ↦ deriv (fun w ↦ greensReflectedTerm t w a) x) r_yy y ∧
      r_t = gammaDiff y * r_yy := by
  have hγ : 0 < gammaDiff y := gammaDiff_pos y
  by_cases hsame : (0 < a ∧ 0 < y) ∨ (a < 0 ∧ y < 0)
  · have hopen : {x : ℝ | (0 < a ∧ 0 < x) ∨ (a < 0 ∧ x < 0)} ∈ 𝓝 y := by
      rcases hsame with ⟨ha, hy_pos⟩ | ⟨ha, hy_neg⟩
      · filter_upwards [Ioi_mem_nhds hy_pos] with x hx
        exact Or.inl ⟨ha, mem_Ioi.mp hx⟩
      · filter_upwards [Iio_mem_nhds hy_neg] with x hx
        exact Or.inr ⟨ha, mem_Iio.mp hx⟩
    have hγ_const : ∀ᶠ x in 𝓝 y, gammaDiff x = gammaDiff y := by
      rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
      · filter_upwards [Iio_mem_nhds hy_neg] with x hx
        rw [gammaDiff_of_neg (mem_Iio.mp hx), gammaDiff_of_neg hy_neg]
      · exact absurd rfl hy
      · filter_upwards [Ioi_mem_nhds hy_pos] with x hx
        rw [gammaDiff_of_pos (mem_Ioi.mp hx), gammaDiff_of_pos hy_pos]
    let K_t : ℝ := gammaDiff y *
      (heatKernel1D (gammaDiff y) t (y - a) *
          ((y - a) ^ 2 / (4 * gammaDiff y * t ^ 2) - 1 / (2 * t)) -
       heatKernel1D (gammaDiff y) t (y + a) *
          ((y + a) ^ 2 / (4 * gammaDiff y * t ^ 2) - 1 / (2 * t)))
    let K_yy : ℝ := gammaDiff y *
      (heatKernel1D (gammaDiff y) t (y - a) *
          ((y - a) ^ 2 / (4 * gammaDiff y ^ 2 * t ^ 2) - 1 / (2 * gammaDiff y * t)) -
       heatKernel1D (gammaDiff y) t (y + a) *
          ((y + a) ^ 2 / (4 * gammaDiff y ^ 2 * t ^ 2) - 1 / (2 * gammaDiff y * t)))
    have ht_deriv : HasDerivAt (fun s ↦ greensReflectedTerm s y a) K_t t := by
      have h1 := ((hasDerivAt_heatKernel1D_time (c := gammaDiff y) (r := y - a) hγ ht).sub
        (hasDerivAt_heatKernel1D_time (c := gammaDiff y) (r := y + a) hγ ht)).const_mul
        (gammaDiff y)
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
      dsimp only [Pi.sub_apply]
      rw [greensReflectedTerm_def, ite_eq_left_iff.mpr fun h ↦ absurd hsame h,
        heatKernel1D_def, heatKernel1D_def]
      ring
    have hx1 : ∀ x ∈ {x : ℝ | (0 < a ∧ 0 < x) ∨ (a < 0 ∧ x < 0)} ∩
        {x : ℝ | gammaDiff x = gammaDiff y},
        HasDerivAt (fun w ↦ greensReflectedTerm t w a)
          (gammaDiff y *
            (heatKernel1D (gammaDiff y) t (x - a) * (-(x - a) / (2 * gammaDiff y * t)) -
             heatKernel1D (gammaDiff y) t (x + a) * (-(x + a) / (2 * gammaDiff y * t)))) x := by
      intro x ⟨hx_same, hxγ⟩
      have hsub : HasDerivAt (fun u : ℝ ↦ heatKernel1D (gammaDiff y) t (u - a))
          (heatKernel1D (gammaDiff y) t (x - a) * (-(x - a) / (2 * gammaDiff y * t))) x := by
        simpa [Function.comp_def] using
          (hasDerivAt_heatKernel1D_space (c := gammaDiff y) (t := t) (r := x - a) hγ ht).comp
            x ((hasDerivAt_id x).sub_const a)
      have hadd : HasDerivAt (fun u : ℝ ↦ heatKernel1D (gammaDiff y) t (u + a))
          (heatKernel1D (gammaDiff y) t (x + a) * (-(x + a) / (2 * gammaDiff y * t))) x := by
        simpa [Function.comp_def] using
          (hasDerivAt_heatKernel1D_space (c := gammaDiff y) (t := t) (r := x + a) hγ ht).comp
            x ((hasDerivAt_id x).add_const a)
      refine ((hsub.sub hadd).const_mul (gammaDiff y)).congr_of_eventuallyEq ?_
      have hmem : {u : ℝ | (0 < a ∧ 0 < u) ∨ (a < 0 ∧ u < 0)} ∈ 𝓝 x := by
        rcases hx_same with ⟨ha, hx_pos⟩ | ⟨ha, hx_neg⟩
        · filter_upwards [Ioi_mem_nhds hx_pos] with u hu
          exact Or.inl ⟨ha, mem_Ioi.mp hu⟩
        · filter_upwards [Iio_mem_nhds hx_neg] with u hu
          exact Or.inr ⟨ha, mem_Iio.mp hu⟩
      have huγ : ∀ᶠ u in 𝓝 x, gammaDiff u = gammaDiff y := by
        rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
        · filter_upwards [Iio_mem_nhds hx_neg] with u hu
          rw [gammaDiff_of_neg (mem_Iio.mp hu), ← hxγ, gammaDiff_of_neg hx_neg]
        · exact absurd rfl (by rcases hx_same with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith)
        · filter_upwards [Ioi_mem_nhds hx_pos] with u hu
          rw [gammaDiff_of_pos (mem_Ioi.mp hu), ← hxγ, gammaDiff_of_pos hx_pos]
      filter_upwards [hmem, huγ] with u hu1 hu2
      dsimp only [Pi.sub_apply]
      rw [greensReflectedTerm_def, ite_eq_left_iff.mpr fun h ↦ absurd hu1 h, hu2,
        heatKernel1D_def, heatKernel1D_def]
      ring
    have hx2_aux : HasDerivAt
        (fun x ↦ gammaDiff y *
          (heatKernel1D (gammaDiff y) t (x - a) * (-(x - a) / (2 * gammaDiff y * t)) -
           heatKernel1D (gammaDiff y) t (x + a) * (-(x + a) / (2 * gammaDiff y * t))))
        K_yy y := by
      have hsub : HasDerivAt
          (fun x ↦ heatKernel1D (gammaDiff y) t (x - a) * (-(x - a) / (2 * gammaDiff y * t)))
          (heatKernel1D (gammaDiff y) t (y - a) *
            ((y - a) ^ 2 / (4 * gammaDiff y ^ 2 * t ^ 2) - 1 / (2 * gammaDiff y * t))) y := by
        simpa [Function.comp_def] using
          (hasDerivAt_heatKernel1D_space_deriv (c := gammaDiff y) (t := t)
            (r := y - a) hγ ht).comp y ((hasDerivAt_id y).sub_const a)
      have hadd : HasDerivAt
          (fun x ↦ heatKernel1D (gammaDiff y) t (x + a) * (-(x + a) / (2 * gammaDiff y * t)))
          (heatKernel1D (gammaDiff y) t (y + a) *
            ((y + a) ^ 2 / (4 * gammaDiff y ^ 2 * t ^ 2) - 1 / (2 * gammaDiff y * t))) y := by
        simpa [Function.comp_def] using
          (hasDerivAt_heatKernel1D_space_deriv (c := gammaDiff y) (t := t)
            (r := y + a) hγ ht).comp y ((hasDerivAt_id y).add_const a)
      exact (hsub.sub hadd).const_mul (gammaDiff y)
    have hyy : HasDerivAt (fun x ↦ deriv (fun w ↦ greensReflectedTerm t w a) x) K_yy y := by
      have hev : (fun x ↦ deriv (fun w ↦ greensReflectedTerm t w a) x) =ᶠ[𝓝 y]
          fun x ↦ gammaDiff y *
            (heatKernel1D (gammaDiff y) t (x - a) * (-(x - a) / (2 * gammaDiff y * t)) -
             heatKernel1D (gammaDiff y) t (x + a) * (-(x + a) / (2 * gammaDiff y * t))) := by
        filter_upwards [hopen, hγ_const] with x hx1' hx2'
        exact (hx1 x ⟨hx1', hx2'⟩).deriv
      exact hx2_aux.congr_of_eventuallyEq hev
    refine ⟨K_t, K_yy, ht_deriv, hyy, ?_⟩
    dsimp [K_t, K_yy]
    rw [heatKernel1D_pde (c := gammaDiff y) (t := t) (r := y - a) hγ ht,
      heatKernel1D_pde (c := gammaDiff y) (t := t) (r := y + a) hγ ht]
    ring
  · have hopen : {x : ℝ | ¬ ((0 < a ∧ 0 < x) ∨ (a < 0 ∧ x < 0))} ∈ 𝓝 y := by
      rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
      · filter_upwards [Iio_mem_nhds hy_neg] with x hx
        intro h
        rcases h with ⟨_, h1⟩ | ⟨h2, _⟩
        · linarith [mem_Iio.mp hx]
        · exact absurd (Or.inr ⟨h2, hy_neg⟩) hsame
      · exact absurd rfl hy
      · filter_upwards [Ioi_mem_nhds hy_pos] with x hx
        intro h
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd (Or.inl ⟨h1, hy_pos⟩) hsame
        · linarith [mem_Ioi.mp hx]
    have ht_deriv : HasDerivAt (fun s ↦ greensReflectedTerm s y a) 0 t := by
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ ?_)
      dsimp only
      rw [greensReflectedTerm_def, ite_eq_right_iff.mpr fun h ↦ absurd h hsame]
    have hyy : HasDerivAt (fun x ↦ deriv (fun w ↦ greensReflectedTerm t w a) x) 0 y := by
      have hev : (fun x ↦ deriv (fun w ↦ greensReflectedTerm t w a) x) =ᶠ[𝓝 y]
          fun _ : ℝ ↦ (0 : ℝ) := by
        filter_upwards [Filter.inter_mem hopen (isOpen_ne.mem_nhds hy)] with x ⟨hx, hx0⟩
        have hx_nhds : {u : ℝ | ¬ ((0 < a ∧ 0 < u) ∨ (a < 0 ∧ u < 0))} ∈ 𝓝 x := by
          rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
          · filter_upwards [Iio_mem_nhds hx_neg] with u hu
            intro h
            rcases h with ⟨_, h1⟩ | ⟨h2, _⟩
            · linarith [mem_Iio.mp hu]
            · exact hx (Or.inr ⟨h2, hx_neg⟩)
          · exact absurd rfl hx0
          · filter_upwards [Ioi_mem_nhds hx_pos] with u hu
            intro h
            rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hx (Or.inl ⟨h1, hx_pos⟩)
            · linarith [mem_Ioi.mp hu]
        have hev_fn : (fun w ↦ greensReflectedTerm t w a) =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℝ) := by
          filter_upwards [hx_nhds] with u hu
          rw [greensReflectedTerm_def, ite_eq_right_iff.mpr fun h ↦ absurd h hu]
        rw [hev_fn.deriv_eq, deriv_const]
      exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev
    exact ⟨0, 0, ht_deriv, hyy, by ring⟩

end DuhamelKernelPDE

/-! ### Interface Continuity, Interior PDEs, Rescaled Green's Function, and Steady State -/

section InterfaceContinuityAndPDEs

/-- Global spatial continuity of `W(t, ·; a)` across the interface `y = 0` for `t > 0`
(Section 5.1, line 684). -/
theorem continuous_greensW {t a : ℝ} (ht : 0 < t) :
    Continuous (fun y ↦ greensW t y a) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y = 0
  · subst hy
    rw [ContinuousAt]
    exact tendsto_greensW_zero ht
  · have hb := greensBoundaryTerm_differentiableAt (a := a) ht hy
    have hr := greensReflectedTerm_differentiableAt (a := a) ht hy
    have hev : (fun w ↦ greensW t w a) =ᶠ[𝓝 y]
        fun w ↦ greensBoundaryTerm t w a + greensReflectedTerm t w a := by
      filter_upwards [isOpen_ne.mem_nhds hy] with w hw
      rw [greensW_def, ite_eq_right_iff.mpr fun h ↦ absurd h hw]
    exact ((hb.add hr).continuousAt).congr hev.symm

/-- Global `C^0` spatial continuity of the flux product `γ(x) G(t, x; a)` on `ℝ` for `t > 0`
(Section 5.1, line 684). -/
theorem continuous_gammaDiff_mul_greensG {t a : ℝ} (ht : 0 < t) :
    Continuous (fun x ↦ gammaDiff x * greensG t x a) := by
  have hfun : (fun x ↦ gammaDiff x * greensG t x a) = fun x ↦ greensW t x a := by
    ext x
    rw [greensG_def, ← mul_assoc, gammaDiff_mul_tauSojourn, one_mul]
  rw [hfun]
  exact continuous_greensW ht

/-- Explicit Green's function `W(t, y; a)` solves `w_t = γ(y) w_{yy}` away from the interface
`y = 0` (`\eqref{5.2}`). -/
theorem greensW_pde {t y a : ℝ} (ht : 0 < t) (hy : y ≠ 0) :
    ∃ w_t w_yy : ℝ,
      HasDerivAt (fun s ↦ greensW s y a) w_t t ∧
      HasDerivAt (fun x ↦ deriv (fun w ↦ greensW t w a) x) w_yy y ∧
      w_t = gammaDiff y * w_yy := by
  obtain ⟨b_t, b_yy, hbt, hbyy, hpde_b⟩ := greensBoundaryTerm_pde (a := a) ht hy
  obtain ⟨r_t, r_yy, hrt, hryy, hpde_r⟩ := greensReflectedTerm_pde (a := a) ht hy
  have ht_w : HasDerivAt (fun s ↦ greensW s y a) (b_t + r_t) t := by
    refine (hbt.add hrt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [greensW_def, ite_eq_right_iff.mpr fun h ↦ absurd h hy]
  have hev_x : (fun x ↦ deriv (fun w ↦ greensW t w a) x) =ᶠ[𝓝 y]
      fun x ↦ deriv (fun w ↦ greensBoundaryTerm t w a) x +
        deriv (fun w ↦ greensReflectedTerm t w a) x := by
    filter_upwards [isOpen_ne.mem_nhds hy] with x hx
    have hev_fn : (fun w ↦ greensW t w a) =ᶠ[𝓝 x]
        fun w ↦ greensBoundaryTerm t w a + greensReflectedTerm t w a := by
      filter_upwards [isOpen_ne.mem_nhds hx] with w hw
      rw [greensW_def, ite_eq_right_iff.mpr fun h ↦ absurd h hw]
    rw [hev_fn.deriv_eq,
      deriv_fun_add (greensBoundaryTerm_differentiableAt ht hx)
        (greensReflectedTerm_differentiableAt ht hx)]
  refine ⟨b_t + r_t, b_yy + r_yy, ht_w, (hbyy.add hryy).congr_of_eventuallyEq hev_x, ?_⟩
  rw [hpde_b, hpde_r]
  ring

/-- Direct `deriv` form of `greensW_pde`: `∂_t W(t, y; a) = γ(y) ∂_{yy} W(t, y; a)` for `y ≠ 0`. -/
theorem greensW_deriv_pde {t y a : ℝ} (ht : 0 < t) (hy : y ≠ 0) :
    deriv (fun s ↦ greensW s y a) t = gammaDiff y * deriv (deriv (fun w ↦ greensW t w a)) y := by
  obtain ⟨w_t, w_yy, hwt, hwyy, hpde⟩ := greensW_pde ht hy
  rw [hwt.deriv, hwyy.deriv, hpde]

/-- Explicit Green's function `G(t, x; a)` solves `v_t = ((1 / τ) v)_{xx}` away from the
interface `x = 0` (`\eqref{GV}`). -/
theorem greensG_pde {t x a : ℝ} (ht : 0 < t) (hx : x ≠ 0) :
    ∃ v_t flux_xx : ℝ,
      HasDerivAt (fun s ↦ greensG s x a) v_t t ∧
      HasDerivAt (fun z ↦ deriv (fun u ↦ gammaDiff u * greensG t u a) z) flux_xx x ∧
      v_t = flux_xx := by
  obtain ⟨w_t, w_yy, hwt, hwyy, hpde⟩ := greensW_pde (a := a) ht hx
  have ht_v : HasDerivAt (fun s ↦ greensG s x a) (tauSojourn x * w_t) t := by
    simpa [greensG_def] using hwt.const_mul (tauSojourn x)
  have hflux_fn : (fun u ↦ gammaDiff u * greensG t u a) = fun w ↦ greensW t w a := by
    ext u
    rw [greensG_def, ← mul_assoc, gammaDiff_mul_tauSojourn, one_mul]
  have hxx_v : HasDerivAt (fun z ↦ deriv (fun u ↦ gammaDiff u * greensG t u a) z) w_yy x := by
    rw [hflux_fn]
    exact hwyy
  refine ⟨tauSojourn x * w_t, w_yy, ht_v, hxx_v, ?_⟩
  rw [hpde, ← mul_assoc, tauSojourn_mul_gammaDiff, one_mul]

/-- Direct `deriv` form of `greensG_pde`: `∂_t G(t, x; a) = ∂_{xx} (γ(x) G(t, x; a))`
for `x ≠ 0`. -/
theorem greensG_deriv_pde {t x a : ℝ} (ht : 0 < t) (hx : x ≠ 0) :
    deriv (fun s ↦ greensG s x a) t =
      deriv (deriv (fun u ↦ gammaDiff u * greensG t u a)) x := by
  obtain ⟨v_t, flux_xx, hvt, hxx, hpde⟩ := greensG_pde ht hx
  rw [hvt.deriv, hxx.deriv, hpde]

/-! ### Section 5.2: Diffusivity-Rescaled Green's Function (`\eqref{GVD}`) -/

/-- Diffusivity-rescaled Green's function `G_D(t, x; a) = G(D t, x; a)` solving
`v_t = D ((1 / τ) v)_{xx}` with `v(0, x) = δ(x - a)` (`\eqref{GVD}`, lines 780–783). -/
def greensGRescaled (D t x a : ℝ) : ℝ :=
  greensG (D * t) x a

/-- Definitional unfolding lemma for `greensGRescaled`. -/
theorem greensGRescaled_def (D t x a : ℝ) :
    greensGRescaled D t x a = greensG (D * t) x a := by
  unfold greensGRescaled; rfl

/-- Time-rescaling equivalence: the solution of `\eqref{GV}` at `t = t₀` equals the solution of
`\eqref{GVD}` at `t = t₀ / D` (Section 5.2, line 783). -/
theorem greensGRescaled_div {D t₀ x a : ℝ} (hD : D ≠ 0) :
    greensGRescaled D (t₀ / D) x a = greensG t₀ x a := by
  rw [greensGRescaled_def, mul_div_cancel₀ _ hD]

/-- Strict positivity of `greensGRescaled` for `D > 0` and `t > 0`. -/
theorem greensGRescaled_pos {D t x a : ℝ} (hD : 0 < D) (ht : 0 < t) :
    0 < greensGRescaled D t x a := by
  rw [greensGRescaled_def]
  exact greensG_pos (mul_pos hD ht)

/-- `greensGRescaled D` solves `v_t = D ((1 / τ) v)_{xx}` away from `x = 0` (`\eqref{GVD}`). -/
theorem greensGRescaled_pde {D t x a : ℝ} (hD : 0 < D) (ht : 0 < t) (hx : x ≠ 0) :
    ∃ v_t flux_xx : ℝ,
      HasDerivAt (fun s ↦ greensGRescaled D s x a) v_t t ∧
      HasDerivAt (fun z ↦ deriv (fun u ↦ gammaDiff u * greensGRescaled D t u a) z) flux_xx x ∧
      v_t = D * flux_xx := by
  obtain ⟨v_t, flux_xx, hvt, hxx, hpde⟩ := greensG_pde (a := a) (mul_pos hD ht) hx
  have ht_rescaled : HasDerivAt (fun s ↦ greensGRescaled D s x a) (v_t * D) t := by
    have hmul : HasDerivAt (fun s : ℝ ↦ D * s) D t := by
      simpa using (hasDerivAt_id t).const_mul D
    simpa [greensGRescaled_def, Function.comp_def] using hvt.comp t hmul
  have hxx_rescaled : HasDerivAt
      (fun z ↦ deriv (fun u ↦ gammaDiff u * greensGRescaled D t u a) z) flux_xx x := by
    simpa [greensGRescaled_def] using hxx
  refine ⟨v_t * D, flux_xx, ht_rescaled, hxx_rescaled, ?_⟩
  rw [hpde]
  ring

/-- Direct `deriv` form of `greensGRescaled_pde`. -/
theorem greensGRescaled_deriv_pde {D t x a : ℝ} (hD : 0 < D) (ht : 0 < t) (hx : x ≠ 0) :
    deriv (fun s ↦ greensGRescaled D s x a) t =
      D * deriv (deriv (fun u ↦ gammaDiff u * greensGRescaled D t u a)) x := by
  obtain ⟨v_t, flux_xx, hvt, hxx, hpde⟩ := greensGRescaled_pde hD ht hx
  rw [hvt.deriv, hxx.deriv, hpde]

/-! ### Section 6: Steady-State Proportionality Constant (`\eqref{6.C}`, `\eqref{6.1}`) -/

/-- Steady-state proportionality constant `C = (∫ u₀(x) dx) / (∫ τ(x) dx)` (`\eqref{6.C}`,
line 837). -/
def steadyStateConst (u₀ τ : ℝ → ℝ) (L : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..L, u₀ x) / (∫ x in (0 : ℝ)..L, τ x)

/-- Definitional unfolding lemma for `steadyStateConst`. -/
theorem steadyStateConst_def (u₀ τ : ℝ → ℝ) (L : ℝ) :
    steadyStateConst u₀ τ L = (∫ x in (0 : ℝ)..L, u₀ x) / (∫ x in (0 : ℝ)..L, τ x) := by
  unfold steadyStateConst; rfl

/-- Mass-conservation identity `∫ (C * τ(x)) dx = ∫ u₀(x) dx` for `C = steadyStateConst u₀ τ L`
(`\eqref{6.C}`, line 835). -/
theorem integral_steadyStateConst_mul {u₀ τ : ℝ → ℝ} {L : ℝ}
    (hτ : (∫ x in (0 : ℝ)..L, τ x) ≠ 0) :
    (∫ x in (0 : ℝ)..L, steadyStateConst u₀ τ L * τ x) = ∫ x in (0 : ℝ)..L, u₀ x := by
  rw [intervalIntegral.integral_const_mul, steadyStateConst_def, div_mul_cancel₀ _ hτ]

/-- Four-step piecewise constant sojourn time `τ(x) ∈ {1, 2, 3, 4}` on `Ω = (0, 4)`
(`\eqref{6.1}`, lines 841–847). -/
def piecewiseSojournFour (x : ℝ) : ℝ :=
  if x < 1 then 1 else if x < 2 then 2 else if x < 3 then 3 else 4

/-- Definitional unfolding lemma for `piecewiseSojournFour`. -/
theorem piecewiseSojournFour_def (x : ℝ) :
    piecewiseSojournFour x = if x < 1 then 1 else if x < 2 then 2 else if x < 3 then 3 else 4 := by
  unfold piecewiseSojournFour; rfl

@[simp]
theorem piecewiseSojournFour_of_lt_one {x : ℝ} (hx : x < 1) :
    piecewiseSojournFour x = 1 := by
  simp [piecewiseSojournFour_def, hx]

theorem piecewiseSojournFour_of_mem_Ioo_one_two {x : ℝ} (hx : x ∈ Ioo (1 : ℝ) 2) :
    piecewiseSojournFour x = 2 := by
  rw [piecewiseSojournFour_def]
  split_ifs with h1 h2 h3
  · linarith [hx.1]
  · rfl
  · exact absurd hx.2 h2
  · exact absurd hx.2 h2

theorem piecewiseSojournFour_of_mem_Ioo_two_three {x : ℝ} (hx : x ∈ Ioo (2 : ℝ) 3) :
    piecewiseSojournFour x = 3 := by
  rw [piecewiseSojournFour_def]
  split_ifs with h1 h2 h3
  · linarith [hx.1]
  · linarith [hx.1]
  · rfl
  · exact absurd hx.2 h3

theorem piecewiseSojournFour_of_mem_Ioo_three_four {x : ℝ} (hx : x ∈ Ioo (3 : ℝ) 4) :
    piecewiseSojournFour x = 4 := by
  rw [piecewiseSojournFour_def]
  split_ifs with h1 h2 h3
  · linarith [hx.1]
  · linarith [hx.1]
  · linarith [hx.1]
  · rfl

/-- Total sojourn integral `∫_0^4 τ(x) dx = 1 + 2 + 3 + 4 = 10` for the four-step periodic
example `\eqref{6.1}`. -/
theorem integral_piecewiseSojournFour :
    (∫ x in (0 : ℝ)..4, piecewiseSojournFour x) = 10 := by
  have hsub : ∀ a b c : ℝ, a ≤ b → (∀ x ∈ Ioo a b, piecewiseSojournFour x = c) →
      IntervalIntegrable piecewiseSojournFour volume a b ∧
        (∫ x in a..b, piecewiseSojournFour x) = c * (b - a) := by
    intro a b c hab hc
    have hne_b : ∀ᵐ x : ℝ ∂volume, x ≠ b := compl_mem_ae_iff.mpr (measure_singleton b)
    have hae : ∀ᵐ x : ℝ ∂volume, x ∈ uIoc a b → piecewiseSojournFour x = c := by
      filter_upwards [hne_b] with x hxb hx
      rw [uIoc_of_le hab] at hx
      exact hc x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
    refine ⟨(intervalIntegrable_const (c := c)).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (by
        filter_upwards [hae] with x hx hmem; exact (hx hmem).symm)), ?_⟩
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul,
      mul_comm]
  obtain ⟨hi01, h01⟩ := hsub 0 1 1 (by norm_num) fun x hx ↦
    piecewiseSojournFour_of_lt_one hx.2
  obtain ⟨hi12, h12⟩ := hsub 1 2 2 (by norm_num) fun x hx ↦
    piecewiseSojournFour_of_mem_Ioo_one_two hx
  obtain ⟨hi23, h23⟩ := hsub 2 3 3 (by norm_num) fun x hx ↦
    piecewiseSojournFour_of_mem_Ioo_two_three hx
  obtain ⟨hi34, h34⟩ := hsub 3 4 4 (by norm_num) fun x hx ↦
    piecewiseSojournFour_of_mem_Ioo_three_four hx
  have hsplit1 : (∫ x in (0 : ℝ)..4, piecewiseSojournFour x) =
      (∫ x in (0 : ℝ)..1, piecewiseSojournFour x) + (∫ x in (1 : ℝ)..4, piecewiseSojournFour x) :=
    (intervalIntegral.integral_add_adjacent_intervals hi01 ((hi12.trans hi23).trans hi34)).symm
  have hsplit2 : (∫ x in (1 : ℝ)..4, piecewiseSojournFour x) =
      (∫ x in (1 : ℝ)..2, piecewiseSojournFour x) + (∫ x in (2 : ℝ)..4, piecewiseSojournFour x) :=
    (intervalIntegral.integral_add_adjacent_intervals hi12 (hi23.trans hi34)).symm
  have hsplit3 : (∫ x in (2 : ℝ)..4, piecewiseSojournFour x) =
      (∫ x in (2 : ℝ)..3, piecewiseSojournFour x) + (∫ x in (3 : ℝ)..4, piecewiseSojournFour x) :=
    (intervalIntegral.integral_add_adjacent_intervals hi23 hi34).symm
  rw [hsplit1, hsplit2, hsplit3, h01, h12, h23, h34]
  norm_num

end InterfaceContinuityAndPDEs
end Papers.arxiv_2302_06275
