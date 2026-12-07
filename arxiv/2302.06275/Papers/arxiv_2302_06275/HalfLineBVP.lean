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

public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# One-Dimensional Heat Kernels and Half-Line Boundary Value Problems

Formalization of the one-dimensional heat and complementary error function kernels and the
positive and negative half-line initial-boundary value problem solutions (`(5.5)`,
`(5.6)`) in Section 5.1 of Jaywan Chung, Yong-Jung Kim, and Min-Gi Lee,
*Random walk with heterogeneous sojourn time*
(`SojournTime_arxiv.tex`).

## Main declarations

- **One-dimensional heat and complementary error kernels**: `heatKernel1D`,
  `heatKernel1D_pde`, `erfcKernel1D`, `erfcKernel1DDt`, `erfcKernel1DDz`,
  `erfcKernel1DDzz`, `erfcKernel1D_pde`, `erfcKernel1DExt`, `erfcKernel1DExtDt`,
  `erfcKernel1DExtDz`, `erfcKernel1DExtDzz`, `erfcKernel1DExt_pde`.
- **Half-line initial-boundary value solutions**: `halfLineSolPos`, `halfLineSolNeg`,
  `halfLineSolPos_pde`, `halfLineSolPos_deriv_pde`, `halfLineSolNeg_pde`,
  `halfLineSolNeg_deriv_pde`.

## Source correspondence

- `SojournTime_arxiv.tex` (Section 5.1, lines 663–689).
- `(5.5)`: `halfLineSolPos`, `halfLineSolPos_pde`, `halfLineSolPos_deriv_pde`.
- `(5.6)`: `halfLineSolNeg`, `halfLineSolNeg_pde`, `halfLineSolNeg_deriv_pde`.
-/

public noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval
open TauCeti.Real

namespace Papers.arxiv_2302_06275

/-! ### Section 5.1: One-Dimensional Heat and Complementary Error Kernels -/

section HeatAndErfcKernels

private theorem hasDerivAt_inv_sqrt_mul {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    HasDerivAt (fun r ↦ 1 / Real.sqrt (a * r)) (-1 / (2 * s * Real.sqrt (a * s))) s := by
  have has : 0 < a * s := mul_pos ha hs
  have hmul : HasDerivAt (fun r ↦ a * r) a s := by
    simpa using (hasDerivAt_id s).const_mul a
  have hsqrt : HasDerivAt (fun r ↦ Real.sqrt (a * r)) (a / (2 * Real.sqrt (a * s))) s := by
    refine (hmul.sqrt has.ne').congr_deriv ?_
    ring
  have hinv := hsqrt.inv (Real.sqrt_pos.mpr has).ne'
  refine (hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
  · rw [Pi.inv_apply, one_div]
  · have hsqne : Real.sqrt (a * s) ≠ 0 := (Real.sqrt_pos.mpr has).ne'
    have hsq : Real.sqrt (a * s) ^ 2 = a * s := Real.sq_sqrt has.le
    calc
      -(a / (2 * Real.sqrt (a * s))) / Real.sqrt (a * s) ^ 2
          = -a / (2 * Real.sqrt (a * s) ^ 2 * Real.sqrt (a * s)) := by ring
      _ = -a / (2 * (a * s) * Real.sqrt (a * s)) := by rw [hsq]
      _ = -1 / (2 * s * Real.sqrt (a * s)) := by field_simp [ha.ne', hs.ne', hsqne]

/-- One-dimensional fundamental heat kernel `(4 π c t)^(-1/2) exp(-r^2 / (4 c t))`. -/
def heatKernel1D (c t r : ℝ) : ℝ :=
  (1 / Real.sqrt (4 * Real.pi * c * t)) * Real.exp (-r ^ 2 / (4 * c * t))

/-- Definitional unfolding lemma for `heatKernel1D`. -/
theorem heatKernel1D_def (c t r : ℝ) :
    heatKernel1D c t r =
      (1 / Real.sqrt (4 * Real.pi * c * t)) * Real.exp (-r ^ 2 / (4 * c * t)) := by
  unfold heatKernel1D; rfl

/-- Time derivative of `heatKernel1D c · r` for `0 < c` and `0 < t`. -/
theorem hasDerivAt_heatKernel1D_time {c t r : ℝ} (hc : 0 < c) (ht : 0 < t) :
    HasDerivAt (fun s ↦ heatKernel1D c s r)
      (heatKernel1D c t r * (r ^ 2 / (4 * c * t ^ 2) - 1 / (2 * t))) t := by
  have h4πc : 0 < 4 * Real.pi * c := by positivity
  have h4c : 0 < 4 * c := by positivity
  have h1 := hasDerivAt_inv_sqrt_mul h4πc ht
  have harg : HasDerivAt (fun s ↦ -r ^ 2 / (4 * c * s)) (r ^ 2 / (4 * c * t ^ 2)) t := by
    have hinv : HasDerivAt (fun s ↦ (-r ^ 2 / (4 * c)) * s⁻¹)
        ((-r ^ 2 / (4 * c)) * -(t ^ 2)⁻¹) t :=
      (hasDerivAt_inv ht.ne').const_mul (-r ^ 2 / (4 * c))
    refine (hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · ring
    · field_simp [hc.ne', ht.ne']
  have h2 : HasDerivAt (fun s ↦ Real.exp (-r ^ 2 / (4 * c * s)))
      (Real.exp (-r ^ 2 / (4 * c * t)) * (r ^ 2 / (4 * c * t ^ 2))) t :=
    (Real.hasDerivAt_exp _).comp t harg
  refine (h1.mul h2).congr_deriv ?_
  rw [heatKernel1D_def]
  have hsqne : Real.sqrt (4 * Real.pi * c * t) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos h4πc ht)).ne'
  field_simp [h4πc.ne', h4c.ne', ht.ne', hsqne]
  ring

/-- First spatial derivative of `heatKernel1D c t ·` for `0 < c` and `0 < t`. -/
theorem hasDerivAt_heatKernel1D_space {c t r : ℝ} (hc : 0 < c) (ht : 0 < t) :
    HasDerivAt (fun x ↦ heatKernel1D c t x)
      (heatKernel1D c t r * (-r / (2 * c * t))) r := by
  have harg : HasDerivAt (fun x ↦ -x ^ 2 / (4 * c * t)) (-r / (2 * c * t)) r := by
    have hsq := (hasDerivAt_pow 2 r).neg.div_const (4 * c * t)
    refine hsq.congr_deriv ?_
    field_simp [hc.ne', ht.ne']
    ring
  have hexp : HasDerivAt (fun x ↦ Real.exp (-x ^ 2 / (4 * c * t)))
      (Real.exp (-r ^ 2 / (4 * c * t)) * (-r / (2 * c * t))) r :=
    (Real.hasDerivAt_exp _).comp r harg
  refine (hexp.const_mul (1 / Real.sqrt (4 * Real.pi * c * t))).congr_deriv ?_
  rw [heatKernel1D_def]
  ring

/-- Second spatial derivative of `heatKernel1D c t ·` for `0 < c` and `0 < t`. -/
theorem hasDerivAt_heatKernel1D_space_deriv {c t r : ℝ} (hc : 0 < c) (ht : 0 < t) :
    HasDerivAt (fun x ↦ heatKernel1D c t x * (-x / (2 * c * t)))
      (heatKernel1D c t r * (r ^ 2 / (4 * c ^ 2 * t ^ 2) - 1 / (2 * c * t))) r := by
  have h1 := hasDerivAt_heatKernel1D_space (r := r) hc ht
  have h2 : HasDerivAt (fun x ↦ -x / (2 * c * t)) (-1 / (2 * c * t)) r := by
    simpa using ((hasDerivAt_id r).neg.div_const (2 * c * t))
  refine (h1.mul h2).congr_deriv ?_
  field_simp [hc.ne', ht.ne']
  ring

/-- `heatKernel1D` solves the 1D heat equation `∂_t K = c ∂_{rr} K`. -/
theorem heatKernel1D_pde {c t r : ℝ} (hc : 0 < c) (ht : 0 < t) :
    heatKernel1D c t r * (r ^ 2 / (4 * c * t ^ 2) - 1 / (2 * t)) =
      c * (heatKernel1D c t r * (r ^ 2 / (4 * c ^ 2 * t ^ 2) - 1 / (2 * c * t))) := by
  field_simp [hc.ne', ht.ne']

/-- Complementary error boundary kernel `erfc (z / √(4 c s))` for `s > 0`. -/
def erfcKernel1D (c s z : ℝ) : ℝ :=
  erfc (z / Real.sqrt (4 * c * s))

/-- Definitional unfolding lemma for `erfcKernel1D`. -/
theorem erfcKernel1D_def (c s z : ℝ) :
    erfcKernel1D c s z = erfc (z / Real.sqrt (4 * c * s)) := by
  unfold erfcKernel1D; rfl

/-- Time derivative formula for `erfcKernel1D` on `s > 0`. -/
def erfcKernel1DDt (c s z : ℝ) : ℝ :=
  (z / (Real.sqrt (4 * Real.pi * c) * s * Real.sqrt s)) * Real.exp (-z ^ 2 / (4 * c * s))

/-- Definitional unfolding lemma for `erfcKernel1DDt`. -/
theorem erfcKernel1DDt_def (c s z : ℝ) :
    erfcKernel1DDt c s z =
      (z / (Real.sqrt (4 * Real.pi * c) * s * Real.sqrt s)) * Real.exp (-z ^ 2 / (4 * c * s)) := by
  unfold erfcKernel1DDt; rfl

/-- Backward-compatible definitional unfolding lemma for `erfcKernel1DDt`. -/
theorem erfcKernel1D_dt_def (c s z : ℝ) :
    erfcKernel1DDt c s z =
      (z / (Real.sqrt (4 * Real.pi * c) * s * Real.sqrt s)) * Real.exp (-z ^ 2 / (4 * c * s)) :=
  erfcKernel1DDt_def c s z

/-- First spatial derivative formula for `erfcKernel1D` on `s > 0`. -/
def erfcKernel1DDz (c s z : ℝ) : ℝ :=
  (-1 / Real.sqrt (Real.pi * c * s)) * Real.exp (-z ^ 2 / (4 * c * s))

/-- Definitional unfolding lemma for `erfcKernel1DDz`. -/
theorem erfcKernel1DDz_def (c s z : ℝ) :
    erfcKernel1DDz c s z =
      (-1 / Real.sqrt (Real.pi * c * s)) * Real.exp (-z ^ 2 / (4 * c * s)) := by
  unfold erfcKernel1DDz; rfl

/-- Backward-compatible definitional unfolding lemma for `erfcKernel1DDz`. -/
theorem erfcKernel1D_dz_def (c s z : ℝ) :
    erfcKernel1DDz c s z =
      (-1 / Real.sqrt (Real.pi * c * s)) * Real.exp (-z ^ 2 / (4 * c * s)) :=
  erfcKernel1DDz_def c s z

/-- Second spatial derivative formula for `erfcKernel1D` on `s > 0`. -/
def erfcKernel1DDzz (c s z : ℝ) : ℝ :=
  (z / (2 * c * Real.sqrt (Real.pi * c) * s * Real.sqrt s)) * Real.exp (-z ^ 2 / (4 * c * s))

/-- Definitional unfolding lemma for `erfcKernel1DDzz`. -/
theorem erfcKernel1DDzz_def (c s z : ℝ) :
    erfcKernel1DDzz c s z =
      (z / (2 * c * Real.sqrt (Real.pi * c) * s * Real.sqrt s)) *
        Real.exp (-z ^ 2 / (4 * c * s)) := by
  unfold erfcKernel1DDzz; rfl

/-- Backward-compatible definitional unfolding lemma for `erfcKernel1DDzz`. -/
theorem erfcKernel1D_dzz_def (c s z : ℝ) :
    erfcKernel1DDzz c s z =
      (z / (2 * c * Real.sqrt (Real.pi * c) * s * Real.sqrt s)) *
        Real.exp (-z ^ 2 / (4 * c * s)) :=
  erfcKernel1DDzz_def c s z

/-- Time derivative of `erfcKernel1D c · z` for `0 < c` and `0 < s`. -/
theorem hasDerivAt_erfcKernel1D_time {c s z : ℝ} (hc : 0 < c) (hs : 0 < s) :
    HasDerivAt (fun r ↦ erfcKernel1D c r z) (erfcKernel1DDt c s z) s := by
  have h4c : 0 < 4 * c := by positivity
  have h4cs : 0 < 4 * c * s := by positivity
  have harg : HasDerivAt (fun r ↦ z / Real.sqrt (4 * c * r))
      (-(z / (2 * s * Real.sqrt (4 * c * s)))) s := by
    have h1 := (hasDerivAt_inv_sqrt_mul h4c hs).const_mul z
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
    · rw [div_eq_mul_one_div]
    · ring
  have hcomp : HasDerivAt (fun r ↦ erfc (z / Real.sqrt (4 * c * r)))
      (-(2 / Real.sqrt Real.pi * Real.exp (-(z / Real.sqrt (4 * c * s)) ^ 2)) *
        -(z / (2 * s * Real.sqrt (4 * c * s)))) s :=
    (hasDerivAt_erfc (z / Real.sqrt (4 * c * s))).comp s harg
  refine hcomp.congr_deriv ?_
  rw [erfcKernel1DDt_def]
  have hsq1 : Real.sqrt (4 * c * s) = 2 * Real.sqrt c * Real.sqrt s := by
    rw [show 4 * c * s = (2 ^ 2 * c) * s by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hsq2 : Real.sqrt (4 * Real.pi * c) = 2 * Real.sqrt Real.pi * Real.sqrt c := by
    rw [show 4 * Real.pi * c = (2 ^ 2 * Real.pi) * c by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hexp : -((z / Real.sqrt (4 * c * s)) ^ 2) = -z ^ 2 / (4 * c * s) := by
    rw [div_pow, Real.sq_sqrt h4cs.le]
    ring
  rw [hexp, hsq1, hsq2]
  have hne : Real.sqrt Real.pi ≠ 0 ∧ Real.sqrt c ≠ 0 ∧ Real.sqrt s ≠ 0 :=
    ⟨(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hc).ne',
      (Real.sqrt_pos.mpr hs).ne'⟩
  field_simp [hne.1, hne.2.1, hne.2.2, hs.ne']

/-- First spatial derivative of `erfcKernel1D c s ·` for `0 < c` and `0 < s`. -/
theorem hasDerivAt_erfcKernel1D_space {c s z : ℝ} (hc : 0 < c) (hs : 0 < s) :
    HasDerivAt (fun w ↦ erfcKernel1D c s w) (erfcKernel1DDz c s z) z := by
  have h4cs : 0 < 4 * c * s := by positivity
  have harg : HasDerivAt (fun w ↦ w / Real.sqrt (4 * c * s)) (1 / Real.sqrt (4 * c * s)) z := by
    simpa using (hasDerivAt_id z).div_const (Real.sqrt (4 * c * s))
  have hcomp : HasDerivAt (fun w ↦ erfc (w / Real.sqrt (4 * c * s)))
      (-(2 / Real.sqrt Real.pi * Real.exp (-(z / Real.sqrt (4 * c * s)) ^ 2)) *
        (1 / Real.sqrt (4 * c * s))) z :=
    (hasDerivAt_erfc (z / Real.sqrt (4 * c * s))).comp z harg
  refine hcomp.congr_deriv ?_
  rw [erfcKernel1DDz_def]
  have hsq1 : Real.sqrt (4 * c * s) = 2 * Real.sqrt c * Real.sqrt s := by
    rw [show 4 * c * s = (2 ^ 2 * c) * s by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hsq2 : Real.sqrt (Real.pi * c * s) = Real.sqrt Real.pi * Real.sqrt c * Real.sqrt s := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have hexp : -((z / Real.sqrt (4 * c * s)) ^ 2) = -z ^ 2 / (4 * c * s) := by
    rw [div_pow, Real.sq_sqrt h4cs.le]
    ring
  rw [hexp, hsq1, hsq2]
  have hne : Real.sqrt Real.pi ≠ 0 ∧ Real.sqrt c ≠ 0 ∧ Real.sqrt s ≠ 0 :=
    ⟨(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hc).ne',
      (Real.sqrt_pos.mpr hs).ne'⟩
  field_simp [hne.1, hne.2.1, hne.2.2]

/-- Second spatial derivative of `erfcKernel1D c s ·` for `0 < c` and `0 < s`. -/
theorem hasDerivAt_erfcKernel1D_space_deriv {c s z : ℝ} (hc : 0 < c) (hs : 0 < s) :
    HasDerivAt (fun w ↦ erfcKernel1DDz c s w) (erfcKernel1DDzz c s z) z := by
  have harg : HasDerivAt (fun w ↦ -w ^ 2 / (4 * c * s)) (-z / (2 * c * s)) z := by
    have hsq := (hasDerivAt_pow 2 z).neg.div_const (4 * c * s)
    refine hsq.congr_deriv ?_
    field_simp [hc.ne', hs.ne']
    ring
  have hexp : HasDerivAt (fun w ↦ Real.exp (-w ^ 2 / (4 * c * s)))
      (Real.exp (-z ^ 2 / (4 * c * s)) * (-z / (2 * c * s))) z :=
    (Real.hasDerivAt_exp _).comp z harg
  refine (hexp.const_mul (-1 / Real.sqrt (Real.pi * c * s))).congr_deriv ?_
  rw [erfcKernel1DDzz_def]
  have hsq1 : Real.sqrt (Real.pi * c * s) = Real.sqrt (Real.pi * c) * Real.sqrt s := by
    rw [Real.sqrt_mul (by positivity)]
  rw [hsq1]
  have hne : Real.sqrt (Real.pi * c) ≠ 0 ∧ Real.sqrt s ≠ 0 :=
    ⟨(Real.sqrt_pos.mpr (by positivity)).ne', (Real.sqrt_pos.mpr hs).ne'⟩
  field_simp [hc.ne', hs.ne', hne.1, hne.2]

/-- `erfcKernel1D` solves the 1D heat equation `∂_s E = c ∂_{zz} E`. -/
theorem erfcKernel1D_pde {c s z : ℝ} (hc : 0 < c) (hs : 0 < s) :
    erfcKernel1DDt c s z = c * erfcKernel1DDzz c s z := by
  rw [erfcKernel1DDt_def, erfcKernel1DDzz_def]
  have hsq : Real.sqrt (4 * Real.pi * c) = 2 * Real.sqrt (Real.pi * c) := by
    rw [show 4 * Real.pi * c = 2 ^ 2 * (Real.pi * c) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  rw [hsq]
  have hne : Real.sqrt (Real.pi * c) ≠ 0 ∧ Real.sqrt s ≠ 0 :=
    ⟨(Real.sqrt_pos.mpr (by positivity)).ne', (Real.sqrt_pos.mpr hs).ne'⟩
  field_simp [hc.ne', hs.ne', hne.1, hne.2]

private theorem exp_neg_div_le_cube {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    Real.exp (-a / s) ≤ 27 * s ^ 3 / a ^ 3 := by
  have h1 : a / (3 * s) ≤ Real.exp (a / (3 * s)) := by
    linarith [Real.add_one_le_exp (a / (3 * s))]
  have h2 : (a / (3 * s)) ^ 3 ≤ Real.exp (a / s) := by
    calc
      (a / (3 * s)) ^ 3 ≤ (Real.exp (a / (3 * s))) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h1 3
      _ = Real.exp (3 * (a / (3 * s))) := by rw [← Real.exp_nat_mul]; norm_num
      _ = Real.exp (a / s) := by ring_nf
  have hpos : 0 < (a / (3 * s)) ^ 3 := by positivity
  calc
    Real.exp (-a / s) = (Real.exp (a / s))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    _ ≤ ((a / (3 * s)) ^ 3)⁻¹ := inv_anti₀ hpos h2
    _ = 27 * s ^ 3 / a ^ 3 := by field_simp [ha.ne', hs.ne']; ring

private theorem erfc_le_exp_neg_sq {x : ℝ} (hx : 1 ≤ x) :
    erfc x ≤ Real.exp (-x ^ 2) := by
  let φ : ℝ → ℝ := fun t ↦ erfc t - Real.exp (-t ^ 2)
  have hderiv : ∀ t ∈ Ici (1 : ℝ),
      HasDerivWithinAt φ ((2 * t - 2 / Real.sqrt Real.pi) * Real.exp (-t ^ 2)) (Ici 1) t := by
    intro t _
    have h1 := (hasDerivAt_erfc t).hasDerivWithinAt (s := Ici 1)
    have h2 : HasDerivAt (fun u ↦ Real.exp (-u ^ 2)) (-2 * t * Real.exp (-t ^ 2)) t := by
      have hsq := (hasDerivAt_pow 2 t).neg
      refine ((Real.hasDerivAt_exp _).comp t hsq).congr_deriv ?_
      simp only [Pi.neg_apply]
      ring
    refine (h1.sub h2.hasDerivWithinAt).congr_deriv ?_
    ring
  have hmono : MonotoneOn φ (Ici 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
      (f' := fun t ↦ (2 * t - 2 / Real.sqrt Real.pi) * Real.exp (-t ^ 2)) ?_ ?_ ?_
    · exact (continuous_erfc.sub (Real.continuous_exp.comp (continuous_pow 2).neg)).continuousOn
    · intro t ht
      exact (hderiv t (interior_subset ht)).mono interior_subset
    · intro t ht
      have ht1 : (1 : ℝ) < t := by simpa [interior_Ici] using ht
      have hπ : 1 < Real.sqrt Real.pi := by
        rw [Real.lt_sqrt (by norm_num)]
        linarith [Real.pi_gt_three]
      have hcoeff : 0 ≤ 2 * t - 2 / Real.sqrt Real.pi := by
        have : 2 / Real.sqrt Real.pi < 2 := by
          rw [div_lt_iff₀ (by positivity)]
          linarith
        linarith
      exact mul_nonneg hcoeff (Real.exp_nonneg _)
  have htend : Tendsto φ atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t ^ 2)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      refine tendsto_neg_atTop_atBot.comp ?_
      exact tendsto_pow_atTop (by norm_num)
    simpa [φ] using tendsto_erfc_atTop.sub hexp
  have hle : φ x ≤ 0 := by
    refine ge_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop x] with y hy
    exact hmono hx (le_trans hx hy) hy
  linarith [show φ x ≤ 0 from hle]

/-- Zero-extended complementary error kernel `if 0 < s then erfcKernel1D c s z else 0`. -/
def erfcKernel1DExt (c s z : ℝ) : ℝ :=
  if 0 < s then erfcKernel1D c s z else 0

/-- Definitional unfolding lemma for `erfcKernel1DExt`. -/
theorem erfcKernel1DExt_def (c s z : ℝ) :
    erfcKernel1DExt c s z = if 0 < s then erfcKernel1D c s z else 0 := by
  unfold erfcKernel1DExt; rfl

/-- Zero-extended time derivative of `erfcKernel1DExt`. -/
def erfcKernel1DExtDt (c s z : ℝ) : ℝ :=
  if 0 < s then erfcKernel1DDt c s z else 0

/-- Definitional unfolding lemma for `erfcKernel1DExtDt`. -/
theorem erfcKernel1DExtDt_def (c s z : ℝ) :
    erfcKernel1DExtDt c s z = if 0 < s then erfcKernel1DDt c s z else 0 := by
  unfold erfcKernel1DExtDt; rfl

/-- Backward-compatible definitional unfolding lemma for `erfcKernel1DExtDt`. -/
theorem erfcKernel1DExt_dt_def (c s z : ℝ) :
    erfcKernel1DExtDt c s z = if 0 < s then erfcKernel1DDt c s z else 0 :=
  erfcKernel1DExtDt_def c s z

/-- Zero-extended first spatial derivative of `erfcKernel1DExt`. -/
def erfcKernel1DExtDz (c s z : ℝ) : ℝ :=
  if 0 < s then erfcKernel1DDz c s z else 0

/-- Definitional unfolding lemma for `erfcKernel1DExtDz`. -/
theorem erfcKernel1DExtDz_def (c s z : ℝ) :
    erfcKernel1DExtDz c s z = if 0 < s then erfcKernel1DDz c s z else 0 := by
  unfold erfcKernel1DExtDz; rfl

/-- Backward-compatible definitional unfolding lemma for `erfcKernel1DExtDz`. -/
theorem erfcKernel1DExt_dz_def (c s z : ℝ) :
    erfcKernel1DExtDz c s z = if 0 < s then erfcKernel1DDz c s z else 0 :=
  erfcKernel1DExtDz_def c s z

/-- Zero-extended second spatial derivative of `erfcKernel1DExt`. -/
def erfcKernel1DExtDzz (c s z : ℝ) : ℝ :=
  if 0 < s then erfcKernel1DDzz c s z else 0

/-- Definitional unfolding lemma for `erfcKernel1DExtDzz`. -/
theorem erfcKernel1DExtDzz_def (c s z : ℝ) :
    erfcKernel1DExtDzz c s z = if 0 < s then erfcKernel1DDzz c s z else 0 := by
  unfold erfcKernel1DExtDzz; rfl

/-- Backward-compatible definitional unfolding lemma for `erfcKernel1DExtDzz`. -/
theorem erfcKernel1DExt_dzz_def (c s z : ℝ) :
    erfcKernel1DExtDzz c s z = if 0 < s then erfcKernel1DDzz c s z else 0 :=
  erfcKernel1DExtDzz_def c s z

/-- `erfcKernel1DExt` solves the 1D heat equation `∂_s E = c ∂_{zz} E` for all `s : ℝ`. -/
theorem erfcKernel1DExt_pde {c s z : ℝ} (hc : 0 < c) :
    erfcKernel1DExtDt c s z = c * erfcKernel1DExtDzz c s z := by
  rw [erfcKernel1DExtDt_def, erfcKernel1DExtDzz_def]
  split_ifs with hs
  · exact erfcKernel1D_pde hc hs
  · ring

private theorem abs_erfcKernel1DExt_dt_le {c s z : ℝ} (hc : 0 < c) (hz : 0 < z) :
    |erfcKernel1DExtDt c s z| ≤
      (27 * (4 * c) ^ 3 / (Real.sqrt (4 * Real.pi * c) * z ^ 5)) * |s| * Real.sqrt |s| := by
  rw [erfcKernel1DExtDt_def]
  split_ifs with hs
  · rw [erfcKernel1DDt_def, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hs]
    have hden_pos : 0 < Real.sqrt (4 * Real.pi * c) * s * Real.sqrt s := by positivity
    rw [abs_of_pos (div_pos hz hden_pos)]
    have hexp := exp_neg_div_le_cube (a := z ^ 2 / (4 * c)) (s := s) (by positivity) hs
    have hrew : -z ^ 2 / (4 * c * s) = -(z ^ 2 / (4 * c)) / s := by ring
    rw [hrew]
    have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
    have hsqne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    have hπcne : Real.sqrt (4 * Real.pi * c) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hdiv : s ^ 2 / Real.sqrt s = s * Real.sqrt s := by
      rw [div_eq_iff hsqne, mul_assoc, hsq, sq]
    calc
      z / (Real.sqrt (4 * Real.pi * c) * s * Real.sqrt s) * Real.exp (-(z ^ 2 / (4 * c)) / s)
          ≤ z / (Real.sqrt (4 * Real.pi * c) * s * Real.sqrt s) *
              (27 * s ^ 3 / (z ^ 2 / (4 * c)) ^ 3) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (27 * (4 * c) ^ 3 / (Real.sqrt (4 * Real.pi * c) * z ^ 5)) * (s ^ 2 / Real.sqrt s) := by
            field_simp [hc.ne', hz.ne', hs.ne', hsqne, hπcne]
      _ = (27 * (4 * c) ^ 3 / (Real.sqrt (4 * Real.pi * c) * z ^ 5)) * s * Real.sqrt s := by
            rw [hdiv]; ring
  · simp only [abs_zero]; positivity

private theorem abs_erfcKernel1DExt_dz_le {c s z : ℝ} (hc : 0 < c) (hz : 0 < z) :
    |erfcKernel1DExtDz c s z| ≤
      (27 * (4 * c) ^ 3 / (Real.sqrt (Real.pi * c) * z ^ 6)) * s ^ 2 * Real.sqrt |s| := by
  rw [erfcKernel1DExtDz_def]
  split_ifs with hs
  · rw [erfcKernel1DDz_def, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hs, abs_div,
      abs_neg, abs_one, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
    have hexp := exp_neg_div_le_cube (a := z ^ 2 / (4 * c)) (s := s) (by positivity) hs
    have hrew : -z ^ 2 / (4 * c * s) = -(z ^ 2 / (4 * c)) / s := by ring
    rw [hrew, Real.sqrt_mul (by positivity)]
    have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
    have hsqne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    have hπcne : Real.sqrt (Real.pi * c) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hdiv : s ^ 3 / Real.sqrt s = s ^ 2 * Real.sqrt s := by
      rw [div_eq_iff hsqne, mul_assoc, hsq, ← pow_succ]
    calc
      1 / (Real.sqrt (Real.pi * c) * Real.sqrt s) * Real.exp (-(z ^ 2 / (4 * c)) / s)
          ≤ 1 / (Real.sqrt (Real.pi * c) * Real.sqrt s) * (27 * s ^ 3 / (z ^ 2 / (4 * c)) ^ 3) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (27 * (4 * c) ^ 3 / (Real.sqrt (Real.pi * c) * z ^ 6)) * (s ^ 3 / Real.sqrt s) := by
            field_simp [hc.ne', hz.ne', hs.ne', hsqne, hπcne]
      _ = (27 * (4 * c) ^ 3 / (Real.sqrt (Real.pi * c) * z ^ 6)) * s ^ 2 * Real.sqrt s := by
            rw [hdiv]; ring
  · simp only [abs_zero]; positivity

private theorem hasDerivAt_erfcKernel1DExt_time {c s z : ℝ} (hc : 0 < c) (hz : 0 < z) :
    HasDerivAt (fun r ↦ erfcKernel1DExt c r z) (erfcKernel1DExtDt c s z) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hev : (fun r ↦ erfcKernel1DExt c r z) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs] with r hr
      rw [erfcKernel1DExt_def]
      split_ifs
      · linarith [mem_Iio.mp hr]
      · rfl
    rw [erfcKernel1DExtDt_def]
    split_ifs
    · linarith
    · exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [erfcKernel1DExtDt_def]
    split_ifs
    · linarith
    · rw [hasDerivAt_iff_tendsto_slope_zero]; simp only [zero_add]
      have h0 : erfcKernel1DExt c 0 z = 0 := by
        rw [erfcKernel1DExt_def]; split_ifs; rfl
      let C : ℝ := 27 * (4 * c) ^ 3 / z ^ 6
      have hbound : ∀ᶠ r in 𝓝[≠] (0 : ℝ),
          ‖r⁻¹ • (erfcKernel1DExt c r z - erfcKernel1DExt c 0 z)‖ ≤ C * r ^ 2 := by
        have hδ : 0 < z ^ 2 / (4 * c) := by positivity
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ)] with r hr
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hr
        rw [h0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, erfcKernel1DExt_def]
        split_ifs with hrp
        · rw [erfcKernel1D_def, abs_of_pos (erfc_pos _), abs_of_pos hrp]
          have h1 : 1 ≤ z / Real.sqrt (4 * c * r) := by
            rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)), one_mul, Real.sqrt_le_iff]
            refine ⟨hz.le, ?_⟩
            have hrlt : r < z ^ 2 / (4 * c) := lt_of_le_of_lt (le_abs_self r) hr
            rw [lt_div_iff₀ (by positivity)] at hrlt; linarith
          have herfc := erfc_le_exp_neg_sq h1
          have hsq : -((z / Real.sqrt (4 * c * r)) ^ 2) = -(z ^ 2 / (4 * c)) / r := by
            rw [div_pow, Real.sq_sqrt (by positivity)]; ring
          rw [hsq] at herfc
          have hexp := exp_neg_div_le_cube (a := z ^ 2 / (4 * c)) (s := r) (by positivity) hrp
          have hle : erfc (z / Real.sqrt (4 * c * r)) ≤ C * r ^ 3 :=
            (herfc.trans hexp).trans_eq (by dsimp [C]; field_simp [hc.ne', hz.ne'])
          calc
            r⁻¹ * erfc (z / Real.sqrt (4 * c * r)) ≤ r⁻¹ * (C * r ^ 3) :=
              mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hrp.le)
            _ = C * r ^ 2 := by field_simp [hrp.ne']
        · rw [abs_zero, mul_zero]; positivity
      have hlim : Continuous (fun r : ℝ ↦ C * r ^ 2) := by fun_prop
      refine squeeze_zero_norm' hbound ?_
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (hlim.tendsto (0 : ℝ))
  · have hev : (fun r ↦ erfcKernel1DExt c r z) =ᶠ[𝓝 s] fun r ↦ erfcKernel1D c r z := by
      filter_upwards [Ioi_mem_nhds hs] with r hr
      rw [erfcKernel1DExt_def]
      split_ifs
      · rfl
      · exact absurd hr ‹_›
    rw [erfcKernel1DExtDt_def]
    split_ifs
    · exact (hasDerivAt_erfcKernel1D_time hc hs).congr_of_eventuallyEq hev
    · exact absurd hs ‹_›

private theorem hasDerivAt_erfcKernel1DExt_space {c s z : ℝ} (hc : 0 < c) :
    HasDerivAt (fun w ↦ erfcKernel1DExt c s w) (erfcKernel1DExtDz c s z) z := by
  rw [erfcKernel1DExtDz_def]
  split_ifs with hs
  · have hfun : (fun w ↦ erfcKernel1DExt c s w) = fun w ↦ erfcKernel1D c s w := by
      ext w; rw [erfcKernel1DExt_def]; split_ifs; rfl
    rw [hfun]; exact hasDerivAt_erfcKernel1D_space hc hs
  · have hfun : (fun w ↦ erfcKernel1DExt c s w) = fun _ ↦ (0 : ℝ) := by
      ext w; rw [erfcKernel1DExt_def]; split_ifs; rfl
    rw [hfun]; exact hasDerivAt_const z (0 : ℝ)

private theorem hasDerivAt_erfcKernel1DExt_space_deriv {c s z : ℝ} (hc : 0 < c) :
    HasDerivAt (fun w ↦ erfcKernel1DExtDz c s w) (erfcKernel1DExtDzz c s z) z := by
  rw [erfcKernel1DExtDzz_def]
  split_ifs with hs
  · have hfun : (fun w ↦ erfcKernel1DExtDz c s w) = fun w ↦ erfcKernel1DDz c s w := by
      ext w; rw [erfcKernel1DExtDz_def]; split_ifs; rfl
    rw [hfun]; exact hasDerivAt_erfcKernel1D_space_deriv hc hs
  · have hfun : (fun w ↦ erfcKernel1DExtDz c s w) = fun _ ↦ (0 : ℝ) := by
      ext w; rw [erfcKernel1DExtDz_def]; split_ifs; rfl
    rw [hfun]; exact hasDerivAt_const z (0 : ℝ)

private theorem continuousOn_erfcKernel1DExt_dt {c z₀ : ℝ} (hc : 0 < c) (hz₀ : 0 < z₀) :
    ContinuousOn (fun p : ℝ × ℝ ↦ erfcKernel1DExtDt c p.2 p.1)
      (Metric.closedBall z₀ (z₀ / 2) ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  rintro ⟨⟨w, s⟩, hw_mem, _⟩
  have hw := hw_mem
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hw
  have hwp : 0 < w := by linarith
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hev : (Metric.closedBall z₀ (z₀ / 2) ×ˢ univ).domRestrict
        (fun p : ℝ × ℝ ↦ erfcKernel1DExtDt c p.2 p.1) =ᶠ[𝓝 ⟨(w, s), ⟨hw_mem, trivial⟩⟩]
        fun _ ↦ (0 : ℝ) := by
      have hnhds : ((univ : Set ℝ) ×ˢ Iio (0 : ℝ)) ∈ 𝓝 (w, s) :=
        (isOpen_univ.prod isOpen_Iio).mem_nhds ⟨trivial, hs⟩
      filter_upwards [continuousAt_subtype_val.preimage_mem_nhds hnhds] with ⟨⟨w', s'⟩, _⟩ hmem
      simp only [domRestrict_apply, erfcKernel1DExtDt_def]
      split_ifs
      · linarith [mem_Iio.mp hmem.2]
      · rfl
    exact continuousAt_const.congr hev.symm
  · rw [ContinuousAt, domRestrict_apply, erfcKernel1DExtDt_def]
    split_ifs
    · linarith
    · refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      let C : ℝ := 27 * (4 * c) ^ 3 / (Real.sqrt (4 * Real.pi * c) * (z₀ / 2) ^ 5)
      have hlim : Continuous (fun q : (Metric.closedBall z₀ (z₀ / 2) ×ˢ (univ : Set ℝ)) ↦
          C * |q.1.2| * Real.sqrt |q.1.2|) := by fun_prop
      refine squeeze_zero (g := fun q : (Metric.closedBall z₀ (z₀ / 2) ×ˢ (univ : Set ℝ)) ↦
          C * |q.1.2| * Real.sqrt |q.1.2|) (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) ?_
      · rcases q with ⟨⟨w', s'⟩, hw', _⟩
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hw'
        have hw'p : 0 < w' := by linarith
        rw [domRestrict_apply, Real.norm_eq_abs]
        refine (abs_erfcKernel1DExt_dt_le hc hw'p).trans ?_
        have hpow : (z₀ / 2) ^ 5 ≤ w' ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
        have hle : 27 * (4 * c) ^ 3 / (Real.sqrt (4 * Real.pi * c) * w' ^ 5) ≤ C := by
          dsimp [C]; gcongr
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle (abs_nonneg _)) (Real.sqrt_nonneg _)
      · simpa using hlim.tendsto ⟨(w, 0), ⟨hw_mem, trivial⟩⟩
  · have hev : (Metric.closedBall z₀ (z₀ / 2) ×ˢ univ).domRestrict
        (fun p : ℝ × ℝ ↦ erfcKernel1DExtDt c p.2 p.1) =ᶠ[𝓝 ⟨(w, s), ⟨hw_mem, trivial⟩⟩]
        fun q ↦ erfcKernel1DDt c q.1.2 q.1.1 := by
      have hnhds : ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) ∈ 𝓝 (w, s) :=
        (isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, hs⟩
      filter_upwards [continuousAt_subtype_val.preimage_mem_nhds hnhds] with ⟨⟨w', s'⟩, _⟩ hmem
      simp only [domRestrict_apply, erfcKernel1DExtDt_def]
      split_ifs
      · rfl
      · exact absurd hmem.2 ‹_›
    refine ContinuousAt.congr ?_ hev.symm
    have hcont : ContinuousAt (fun q : (Metric.closedBall z₀ (z₀ / 2) ×ˢ (univ : Set ℝ)) ↦
        (q.1.1 / (Real.sqrt (4 * Real.pi * c) * q.1.2 * Real.sqrt q.1.2)) *
          Real.exp (-q.1.1 ^ 2 / (4 * c * q.1.2))) ⟨(w, s), ⟨hw_mem, trivial⟩⟩ := by
      have hfst : Continuous (fun q : (Metric.closedBall z₀ (z₀ / 2) ×ˢ (univ : Set ℝ)) ↦ q.1.1) :=
        continuous_fst.comp continuous_subtype_val
      have hsnd : Continuous (fun q : (Metric.closedBall z₀ (z₀ / 2) ×ˢ (univ : Set ℝ)) ↦ q.1.2) :=
        continuous_snd.comp continuous_subtype_val
      refine (hfst.continuousAt.div ?_ ?_).mul
        (Real.continuous_exp.continuousAt.comp ((hfst.pow 2).neg.continuousAt.div ?_ ?_))
      · exact ((continuous_const.mul hsnd).mul (Real.continuous_sqrt.comp hsnd)).continuousAt
      · have : 0 < Real.sqrt (4 * Real.pi * c) * s * Real.sqrt s := by positivity
        exact this.ne'
      · exact (continuous_const.mul hsnd).continuousAt
      · exact (mul_pos (by positivity) hs).ne'
    simpa only [erfcKernel1DDt_def] using hcont

private theorem continuous_erfcKernel1DExt_dt {c z : ℝ} (hc : 0 < c) (hz : 0 < z) :
    Continuous (fun s ↦ erfcKernel1DExtDt c s z) := by
  have hcomp : (fun s ↦ erfcKernel1DExtDt c s z) =
      (fun p : ℝ × ℝ ↦ erfcKernel1DExtDt c p.2 p.1) ∘ (fun s ↦ (z, s)) := rfl
  rw [hcomp]
  exact (continuousOn_erfcKernel1DExt_dt hc hz).comp_continuous
    (continuous_const.prodMk continuous_id)
    (fun _ ↦ ⟨Metric.mem_closedBall_self (half_pos hz).le, trivial⟩)

private theorem continuousOn_erfcKernel1DExt_dz {c z₀ : ℝ} (hc : 0 < c) (hz₀ : 0 < z₀) :
    ContinuousOn (fun p : ℝ × ℝ ↦ erfcKernel1DExtDz c p.2 p.1)
      (Metric.closedBall z₀ (z₀ / 2) ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  rintro ⟨⟨w, s⟩, hw_mem, _⟩
  have hw := hw_mem
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hw
  have hwp : 0 < w := by linarith
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hev : (Metric.closedBall z₀ (z₀ / 2) ×ˢ univ).domRestrict
        (fun p : ℝ × ℝ ↦ erfcKernel1DExtDz c p.2 p.1) =ᶠ[𝓝 ⟨(w, s), ⟨hw_mem, trivial⟩⟩]
        fun _ ↦ (0 : ℝ) := by
      have hnhds : ((univ : Set ℝ) ×ˢ Iio (0 : ℝ)) ∈ 𝓝 (w, s) :=
        (isOpen_univ.prod isOpen_Iio).mem_nhds ⟨trivial, hs⟩
      filter_upwards [continuousAt_subtype_val.preimage_mem_nhds hnhds] with ⟨⟨w', s'⟩, _⟩ hmem
      simp only [domRestrict_apply, erfcKernel1DExtDz_def]
      split_ifs
      · linarith [mem_Iio.mp hmem.2]
      · rfl
    exact continuousAt_const.congr hev.symm
  · rw [ContinuousAt, domRestrict_apply, erfcKernel1DExtDz_def]
    split_ifs
    · linarith
    · refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      let C : ℝ := 27 * (4 * c) ^ 3 / (Real.sqrt (Real.pi * c) * (z₀ / 2) ^ 6)
      have hlim : Continuous (fun q : (Metric.closedBall z₀ (z₀ / 2) ×ˢ (univ : Set ℝ)) ↦
          C * q.1.2 ^ 2 * Real.sqrt |q.1.2|) := by fun_prop
      refine squeeze_zero (g := fun q : (Metric.closedBall z₀ (z₀ / 2) ×ˢ (univ : Set ℝ)) ↦
          C * q.1.2 ^ 2 * Real.sqrt |q.1.2|) (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) ?_
      · rcases q with ⟨⟨w', s'⟩, hw', _⟩
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hw'
        have hw'p : 0 < w' := by linarith
        rw [domRestrict_apply, Real.norm_eq_abs]
        refine (abs_erfcKernel1DExt_dz_le hc hw'p).trans ?_
        have hpow : (z₀ / 2) ^ 6 ≤ w' ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
        have hle : 27 * (4 * c) ^ 3 / (Real.sqrt (Real.pi * c) * w' ^ 6) ≤ C := by
          dsimp [C]; gcongr
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (Real.sqrt_nonneg _)
      · simpa using hlim.tendsto ⟨(w, 0), ⟨hw_mem, trivial⟩⟩
  · have hev : (Metric.closedBall z₀ (z₀ / 2) ×ˢ univ).domRestrict
        (fun p : ℝ × ℝ ↦ erfcKernel1DExtDz c p.2 p.1) =ᶠ[𝓝 ⟨(w, s), ⟨hw_mem, trivial⟩⟩]
        fun q ↦ erfcKernel1DDz c q.1.2 q.1.1 := by
      have hnhds : ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) ∈ 𝓝 (w, s) :=
        (isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, hs⟩
      filter_upwards [continuousAt_subtype_val.preimage_mem_nhds hnhds] with ⟨⟨w', s'⟩, _⟩ hmem
      simp only [domRestrict_apply, erfcKernel1DExtDz_def]
      split_ifs
      · rfl
      · exact absurd hmem.2 ‹_›
    refine ContinuousAt.congr ?_ hev.symm
    have hcont : ContinuousAt (fun q : (Metric.closedBall z₀ (z₀ / 2) ×ˢ (univ : Set ℝ)) ↦
        (-1 / Real.sqrt (Real.pi * c * q.1.2)) *
          Real.exp (-q.1.1 ^ 2 / (4 * c * q.1.2))) ⟨(w, s), ⟨hw_mem, trivial⟩⟩ := by
      have hfst : Continuous (fun q : (Metric.closedBall z₀ (z₀ / 2) ×ˢ (univ : Set ℝ)) ↦ q.1.1) :=
        continuous_fst.comp continuous_subtype_val
      have hsnd : Continuous (fun q : (Metric.closedBall z₀ (z₀ / 2) ×ˢ (univ : Set ℝ)) ↦ q.1.2) :=
        continuous_snd.comp continuous_subtype_val
      refine (continuousAt_const.div ?_ ?_).mul
        (Real.continuous_exp.continuousAt.comp ((hfst.pow 2).neg.continuousAt.div ?_ ?_))
      · exact (Real.continuous_sqrt.comp (continuous_const.mul hsnd)).continuousAt
      · exact (Real.sqrt_pos.mpr (by positivity)).ne'
      · exact (continuous_const.mul hsnd).continuousAt
      · exact (mul_pos (by positivity) hs).ne'
    simpa only [erfcKernel1DDz_def] using hcont

private theorem continuous_erfcKernel1DExt_dz {c z : ℝ} (hc : 0 < c) (hz : 0 < z) :
    Continuous (fun s ↦ erfcKernel1DExtDz c s z) := by
  have hcomp : (fun s ↦ erfcKernel1DExtDz c s z) =
      (fun p : ℝ × ℝ ↦ erfcKernel1DExtDz c p.2 p.1) ∘ (fun s ↦ (z, s)) := rfl
  rw [hcomp]
  exact (continuousOn_erfcKernel1DExt_dz hc hz).comp_continuous
    (continuous_const.prodMk continuous_id)
    (fun _ ↦ ⟨Metric.mem_closedBall_self (half_pos hz).le, trivial⟩)

private theorem continuousOn_erfcKernel1DExt_dzz {c z₀ : ℝ} (hc : 0 < c) (hz₀ : 0 < z₀) :
    ContinuousOn (fun p : ℝ × ℝ ↦ erfcKernel1DExtDzz c p.2 p.1)
      (Metric.closedBall z₀ (z₀ / 2) ×ˢ univ) := by
  have heq : (fun p : ℝ × ℝ ↦ erfcKernel1DExtDzz c p.2 p.1) =
      fun p ↦ c⁻¹ * erfcKernel1DExtDt c p.2 p.1 := by
    ext p; rw [erfcKernel1DExt_pde hc, inv_mul_cancel_left₀ hc.ne']
  rw [heq]
  exact continuousOn_const.mul (continuousOn_erfcKernel1DExt_dt hc hz₀)

private theorem hasDerivAt_setIntegral_Ioc_of_continuous {a b x₀ r : ℝ} (hr : 0 < r)
    (F F' : ℝ → ℝ → ℝ)
    (hF_cont : ∀ x ∈ Metric.ball x₀ r, ContinuousOn (F x) (Icc a b))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2)
      (Metric.closedBall x₀ (r / 2) ×ˢ Icc a b))
    (hderiv : ∀ ξ ∈ Ioc a b, ∀ x ∈ Metric.ball x₀ (r / 2), HasDerivAt (F · ξ) (F' x ξ) x) :
    HasDerivAt (fun x ↦ ∫ ξ in Ioc a b, F x ξ) (∫ ξ in Ioc a b, F' x₀ ξ) x₀ := by
  have hcomp : IsCompact (Metric.closedBall x₀ (r / 2) ×ˢ Icc a b) :=
    (isCompact_closedBall x₀ (r / 2)).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hF'_cont
  have hr2 : 0 < r / 2 := half_pos hr
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x₀ hr2)
    (F' := F') (bound := fun _ ↦ max M 0) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx
    exact ((hF_cont x hx).aestronglyMeasurable_of_isCompact isCompact_Icc
      measurableSet_Icc).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  · exact (hF_cont x₀ (Metric.mem_ball_self hr)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · have hcont0 : ContinuousOn (F' x₀) (Icc a b) :=
      hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun ξ hξ ↦ ⟨Metric.mem_closedBall_self hr2.le, hξ⟩)
    exact (hcont0.aestronglyMeasurable_of_isCompact isCompact_Icc
      measurableSet_Icc).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ x hx
    exact (hM (x, ξ) ⟨Metric.ball_subset_closedBall hx, Ioc_subset_Icc_self hξ⟩).trans
      (le_max_left _ _)
  · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ x hx
    exact hderiv ξ hξ x hx

end HeatAndErfcKernels

/-! ### Section 5.1 (continued): Half-Line Initial-Boundary Value Solutions -/

section HalfLineBVP

/-- Half-line initial-boundary value solution on `{y > 0}` (`(5.5)`). -/
def halfLineSolPos (f g g' : ℝ → ℝ) (t y : ℝ) : ℝ :=
  ((1 / Real.sqrt (2 * Real.pi * t)) *
      ∫ ξ in Ioi (0 : ℝ),
        (1 / 2) * f ξ *
          (Real.exp (-((ξ - y) ^ 2) / (2 * t)) - Real.exp (-((ξ + y) ^ 2) / (2 * t)))) +
    (∫ η in (0 : ℝ)..t, g' η * erfc (y / Real.sqrt (2 * (t - η)))) +
    g 0 * erfc (y / Real.sqrt (2 * t))

/-- Definitional unfolding lemma for `halfLineSolPos`. -/
theorem halfLineSolPos_def (f g g' : ℝ → ℝ) (t y : ℝ) :
    halfLineSolPos f g g' t y =
      ((1 / Real.sqrt (2 * Real.pi * t)) *
          ∫ ξ in Ioi (0 : ℝ),
            (1 / 2) * f ξ *
              (Real.exp (-((ξ - y) ^ 2) / (2 * t)) - Real.exp (-((ξ + y) ^ 2) / (2 * t)))) +
        (∫ η in (0 : ℝ)..t, g' η * erfc (y / Real.sqrt (2 * (t - η)))) +
        g 0 * erfc (y / Real.sqrt (2 * t)) := by
  unfold halfLineSolPos; rfl

/-- Half-line initial-boundary value solution on `{y < 0}` (`(5.6)`). -/
def halfLineSolNeg (f g g' : ℝ → ℝ) (t y : ℝ) : ℝ :=
  ((-1 / (2 * Real.sqrt (Real.pi * t))) *
      ∫ ξ in Ioi (0 : ℝ),
        f (-ξ) *
          (Real.exp (-((ξ - y) ^ 2) / (4 * t)) - Real.exp (-((ξ + y) ^ 2) / (4 * t)))) +
    (∫ η in (0 : ℝ)..t, g' η * erfc (-y / (2 * Real.sqrt (t - η)))) +
    g 0 * erfc (-y / (2 * Real.sqrt t))

/-- Definitional unfolding lemma for `halfLineSolNeg`. -/
theorem halfLineSolNeg_def (f g g' : ℝ → ℝ) (t y : ℝ) :
    halfLineSolNeg f g g' t y =
      ((-1 / (2 * Real.sqrt (Real.pi * t))) *
          ∫ ξ in Ioi (0 : ℝ),
            f (-ξ) *
              (Real.exp (-((ξ - y) ^ 2) / (4 * t)) - Real.exp (-((ξ + y) ^ 2) / (4 * t)))) +
        (∫ η in (0 : ℝ)..t, g' η * erfc (-y / (2 * Real.sqrt (t - η)))) +
        g 0 * erfc (-y / (2 * Real.sqrt t)) := by
  unfold halfLineSolNeg; rfl

private def halfLineHeatSol (c : ℝ) (φ g g' : ℝ → ℝ) (t z : ℝ) : ℝ :=
  (∫ ξ in Ioi (0 : ℝ), φ ξ * (heatKernel1D c t (z - ξ) - heatKernel1D c t (z + ξ))) +
    (∫ η in (0 : ℝ)..t, g' η * erfcKernel1D c (t - η) z) +
    g 0 * erfcKernel1D c t z

private theorem halfLineSolPos_eq_halfLineHeatSol {f g g' : ℝ → ℝ} {t y : ℝ} :
    halfLineSolPos f g g' t y =
      halfLineHeatSol (1 / 2) (fun ξ ↦ (1 / 2) * f ξ) g g' t y := by
  rw [halfLineSolPos_def, halfLineHeatSol, ← MeasureTheory.integral_const_mul]
  have h1 : 4 * (1 / 2 : ℝ) * t = 2 * t := by ring
  have h2 : 4 * Real.pi * (1 / 2 : ℝ) * t = 2 * Real.pi * t := by ring
  have h3 : ∀ η, 4 * (1 / 2 : ℝ) * (t - η) = 2 * (t - η) := fun η ↦ by ring
  simp only [erfcKernel1D_def, h1, h3]
  refine congrArg (fun I : ℝ ↦
      I + (∫ η in (0 : ℝ)..t, g' η * erfc (y / Real.sqrt (2 * (t - η)))) +
        g 0 * erfc (y / Real.sqrt (2 * t))) ?_
  refine setIntegral_congr_fun (measurableSet_Ioi (α := ℝ)) fun ξ _ ↦ ?_
  rw [heatKernel1D_def, heatKernel1D_def, h1, h2]
  have hsq1 : -((y - ξ) ^ 2) = -((ξ - y) ^ 2) := by ring
  have hsq2 : -((y + ξ) ^ 2) = -((ξ + y) ^ 2) := by ring
  rw [hsq1, hsq2]
  ring

private theorem halfLineSolNeg_eq_halfLineHeatSol {f g g' : ℝ → ℝ} {t y : ℝ} :
    halfLineSolNeg f g g' t y =
      halfLineHeatSol 1 (fun ξ ↦ f (-ξ)) g g' t (-y) := by
  rw [halfLineSolNeg_def, halfLineHeatSol]
  have hsq0 : Real.sqrt (4 * Real.pi * 1 * t) = 2 * Real.sqrt (Real.pi * t) := by
    rw [show 4 * Real.pi * 1 * t = 2 ^ 2 * (Real.pi * t) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have hsq1 : ∀ η, Real.sqrt (4 * 1 * (t - η)) = 2 * Real.sqrt (t - η) := by
    intro η
    by_cases hη : t - η ≤ 0
    · have hη4 : 4 * 1 * (t - η) ≤ 0 := by linarith
      rw [Real.sqrt_eq_zero_of_nonpos hη4, Real.sqrt_eq_zero_of_nonpos hη, mul_zero]
    · push Not at hη
      rw [show 4 * 1 * (t - η) = 2 ^ 2 * (t - η) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
  have hsq2 : Real.sqrt (4 * 1 * t) = 2 * Real.sqrt t := by
    rw [show 4 * 1 * t = 2 ^ 2 * t by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  simp only [erfcKernel1D_def, hsq1, hsq2]
  refine congrArg (fun I : ℝ ↦
      I + (∫ η in (0 : ℝ)..t, g' η * erfc (-y / (2 * Real.sqrt (t - η)))) +
        g 0 * erfc (-y / (2 * Real.sqrt t))) ?_
  rw [← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_Ioi (α := ℝ)) fun ξ _ ↦ ?_
  rw [heatKernel1D_def, heatKernel1D_def, hsq0]
  have h1 : 4 * (1 : ℝ) * t = 4 * t := by ring
  have h2 : -((-y - ξ) ^ 2) = -((ξ + y) ^ 2) := by ring
  have h3 : -((-y + ξ) ^ 2) = -((ξ - y) ^ 2) := by ring
  rw [h1, h2, h3]
  ring

private theorem halfLineHeatSol_pde {c : ℝ} {φ g g' : ℝ → ℝ} (hc : 0 < c)
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) (hg'_cont : Continuous g')
    {t z : ℝ} (ht : 0 < t) (hz : 0 < z) :
    ∃ u_t u_zz : ℝ,
      HasDerivAt (fun s ↦ halfLineHeatSol c φ g g' s z) u_t t ∧
      DifferentiableAt ℝ (halfLineHeatSol c φ g g' t) z ∧
      HasDerivAt (fun x ↦ deriv (halfLineHeatSol c φ g g' t) x) u_zz z ∧
      u_t = c * u_zz := by
  obtain ⟨R₀, hR₀⟩ := hφ_supp.isCompact.bddAbove
  let R : ℝ := max 1 (R₀ + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hIoi_eq : ∀ s w,
      (∫ ξ in Ioi (0 : ℝ), φ ξ * (heatKernel1D c s (w - ξ) - heatKernel1D c s (w + ξ))) =
      (∫ ξ in Ioc (0 : ℝ) R, φ ξ * (heatKernel1D c s (w - ξ) - heatKernel1D c s (w + ξ))) := by
    intro s w
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))) Ioc_subset_Ioi_self ?_
    intro ξ ⟨hξ0, hξR⟩
    rw [mem_Ioc, not_and_or] at hξR
    have hgt : R < ξ := by
      rcases hξR with h1 | h2
      · exact absurd (mem_Ioi.mp hξ0) h1
      · exact lt_of_not_ge h2
    have hnot : ξ ∉ tsupport φ := by
      intro hmem
      have hle : ξ ≤ R₀ := hR₀ hmem
      have : R₀ + 1 ≤ R := le_max_right _ _
      linarith
    have hφ0 : φ ξ = 0 := by
      by_contra hne
      exact hnot (subset_tsupport φ hne)
    rw [hφ0, zero_mul]
  let T : ℝ := t + 1
  have hT_pos : 0 < T := by dsimp [T]; linarith
  have hDuhamel_eq : ∀ s ∈ Metric.ball t (min (t / 2) (1 / 2)), ∀ w : ℝ,
      (∫ η in (0 : ℝ)..s, g' η * erfcKernel1D c (s - η) w) =
      (∫ η in Ioc (0 : ℝ) T, g' η * erfcKernel1DExt c (s - η) w) := by
    intro s hs w
    rw [Metric.mem_ball, Real.dist_eq, abs_lt, lt_min_iff] at hs
    have hst : -(t / 2) < s - t := by
      have : -min (t / 2) (1 / 2 : ℝ) < s - t := hs.1
      have : min (t / 2) (1 / 2 : ℝ) ≤ t / 2 := min_le_left _ _
      linarith
    have hs0 : 0 < s := by linarith
    have hsT : s ≤ T := by dsimp [T]; linarith [hs.2.2]
    have hint_le : ∀ {a b : ℝ}, a ≤ b →
        IntervalIntegrable (fun η ↦ g' η * erfcKernel1DExt c (s - η) w) volume a b := by
      intro a b hab
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      have hmeas : AEStronglyMeasurable (fun η ↦ erfcKernel1DExt c (s - η) w)
          (volume.restrict (Ioc a b)) := by
        refine Measurable.aestronglyMeasurable ?_
        have hlt : MeasurableSet {η : ℝ | 0 < s - η} :=
          measurableSet_lt measurable_const (measurable_const.sub measurable_id)
        have herfc_meas : Measurable (fun η ↦ erfcKernel1D c (s - η) w) := by
          unfold erfcKernel1D
          exact continuous_erfc.measurable.comp
            (measurable_const.div (Real.continuous_sqrt.measurable.comp
              (measurable_const.mul (measurable_const.sub measurable_id))))
        exact herfc_meas.ite hlt measurable_const
      have hbdd : ∀ᵐ η ∂(volume.restrict (Ioc a b)), ‖erfcKernel1DExt c (s - η) w‖ ≤ 2 := by
        refine Filter.Eventually.of_forall fun η ↦ ?_
        rw [Real.norm_eq_abs, erfcKernel1DExt_def]
        split_ifs
        · rw [erfcKernel1D_def, abs_of_pos (erfc_pos _)]
          exact (erfc_lt_two _).le
        · simp
      have hg'Ioc : IntegrableOn g' (Ioc a b) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hg'_cont.intervalIntegrable a b)
      exact (Integrable.bdd_mul hg'Ioc hmeas hbdd).congr
        (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
    rw [← intervalIntegral.integral_of_le hT_pos.le,
      ← intervalIntegral.integral_add_adjacent_intervals (hint_le hs0.le) (hint_le hsT)]
    have hzero : (∫ η in s..T, g' η * erfcKernel1DExt c (s - η) w) = 0 := by
      rw [intervalIntegral.integral_of_le hsT]
      refine setIntegral_eq_zero_of_forall_eq_zero fun η hη ↦ ?_
      rw [erfcKernel1DExt_def]
      split_ifs
      · linarith [hη.1]
      · ring
    rw [hzero, add_zero]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ η ∂volume, η ≠ s := ae_iff.mpr (by simp)
    filter_upwards [hne] with η hηs hηmem
    rw [uIoc_of_le hs0.le] at hηmem
    have hlt : η < s := lt_of_le_of_ne hηmem.2 hηs
    rw [erfcKernel1DExt_def]
    split_ifs
    · rfl
    · linarith
  -- Time derivative of `halfLineHeatSol c φ g g' · z` at `t`
  let K_t : ℝ → ℝ → ℝ := fun s r ↦
    heatKernel1D c s r * (r ^ 2 / (4 * c * s ^ 2) - 1 / (2 * s))
  let I1_t : ℝ := ∫ ξ in Ioc (0 : ℝ) R, φ ξ * (K_t t (z - ξ) - K_t t (z + ξ))
  let I2_t : ℝ := ∫ η in Ioc (0 : ℝ) T, g' η * erfcKernel1DExtDt c (t - η) z
  let I3_t : ℝ := g 0 * erfcKernel1DDt c t z
  have hI1_time : HasDerivAt (fun s ↦
      ∫ ξ in Ioc (0 : ℝ) R, φ ξ * (heatKernel1D c s (z - ξ) - heatKernel1D c s (z + ξ)))
      I1_t t := by
    refine hasDerivAt_setIntegral_Ioc_of_continuous (half_pos ht)
      (fun s ξ ↦ φ ξ * (heatKernel1D c s (z - ξ) - heatKernel1D c s (z + ξ)))
      (fun s ξ ↦ φ ξ * (K_t s (z - ξ) - K_t s (z + ξ))) ?_ ?_ ?_
    · intro s hs _
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      have hs0 : 0 < s := by linarith
      unfold heatKernel1D
      fun_prop (disch := positivity)
    · intro ⟨s, ξ⟩ ⟨hs, _⟩
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hs
      have hs0 : 0 < s := by linarith
      dsimp [K_t]; unfold heatKernel1D
      fun_prop (disch := positivity)
    · intro ξ _ s hs
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      have hs0 : 0 < s := by linarith
      exact ((hasDerivAt_heatKernel1D_time hc hs0).sub
        (hasDerivAt_heatKernel1D_time hc hs0)).const_mul (φ ξ)
  have hI2_time : HasDerivAt (fun s ↦
      ∫ η in Ioc (0 : ℝ) T, g' η * erfcKernel1DExt c (s - η) z) I2_t t := by
    refine hasDerivAt_setIntegral_Ioc_of_continuous (half_pos zero_lt_one)
      (fun s η ↦ g' η * erfcKernel1DExt c (s - η) z)
      (fun s η ↦ g' η * erfcKernel1DExtDt c (s - η) z) ?_ ?_ ?_
    · intro s _
      refine (hg'_cont.mul ?_).continuousOn
      have hdiff_all : Differentiable ℝ (fun η ↦ erfcKernel1DExt c (s - η) z) := fun η ↦
        ((hasDerivAt_erfcKernel1DExt_time hc hz).comp η
          ((hasDerivAt_id η).const_sub s)).differentiableAt
      exact hdiff_all.continuous
    · refine (continuous_iff_continuousAt.mpr fun p : ℝ × ℝ ↦ ?_).continuousOn
      refine (hg'_cont.continuousAt.comp continuousAt_snd).mul ?_
      exact (continuous_erfcKernel1DExt_dt hc hz).continuousAt.comp
        (continuousAt_fst.sub continuousAt_snd)
    · intro η _ s _
      have hcomp := (hasDerivAt_erfcKernel1DExt_time (s := s - η) hc hz).comp s
        ((hasDerivAt_id s).sub_const η)
      refine (hcomp.const_mul (g' η)).congr_deriv ?_
      ring
  have hI3_time : HasDerivAt (fun s ↦ g 0 * erfcKernel1D c s z) I3_t t :=
    (hasDerivAt_erfcKernel1D_time hc ht).const_mul (g 0)
  have hδt : 0 < min (t / 2) (1 / 2 : ℝ) := lt_min (half_pos ht) (half_pos zero_lt_one)
  have htime_all : HasDerivAt (fun s ↦ halfLineHeatSol c φ g g' s z) (I1_t + I2_t + I3_t) t := by
    have hev : (fun s ↦ halfLineHeatSol c φ g g' s z) =ᶠ[𝓝 t] fun s ↦
        (∫ ξ in Ioc (0 : ℝ) R, φ ξ * (heatKernel1D c s (z - ξ) - heatKernel1D c s (z + ξ))) +
        (∫ η in Ioc (0 : ℝ) T, g' η * erfcKernel1DExt c (s - η) z) +
        g 0 * erfcKernel1D c s z := by
      filter_upwards [Metric.ball_mem_nhds t hδt] with s hs
      rw [halfLineHeatSol, hIoi_eq s z, hDuhamel_eq s hs z]
    exact ((hI1_time.add hI2_time).add hI3_time).congr_of_eventuallyEq hev
  -- First and second spatial derivatives of `halfLineHeatSol c φ g g' t ·` at `w ∈ ball z (z / 8)`
  let K_x : ℝ → ℝ := fun r ↦ heatKernel1D c t r * (-r / (2 * c * t))
  let K_xx : ℝ → ℝ := fun r ↦ heatKernel1D c t r * (r ^ 2 / (4 * c ^ 2 * t ^ 2) - 1 / (2 * c * t))
  let u_x : ℝ → ℝ := fun w ↦
    (∫ ξ in Ioc (0 : ℝ) R, φ ξ * (K_x (w - ξ) - K_x (w + ξ))) +
    (∫ η in Ioc (0 : ℝ) T, g' η * erfcKernel1DExtDz c (t - η) w) +
    g 0 * erfcKernel1DDz c t w
  have ht_mem : t ∈ Metric.ball t (min (t / 2) (1 / 2)) := Metric.mem_ball_self hδt
  have hu_x_deriv : ∀ w ∈ Metric.ball z (z / 8),
      HasDerivAt (fun x ↦ halfLineHeatSol c φ g g' t x) (u_x w) w := by
    intro w hw
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hw
    have hwp : 0 < w := by linarith
    have h1 : HasDerivAt (fun x ↦
        ∫ ξ in Ioc (0 : ℝ) R, φ ξ * (heatKernel1D c t (x - ξ) - heatKernel1D c t (x + ξ)))
        (∫ ξ in Ioc (0 : ℝ) R, φ ξ * (K_x (w - ξ) - K_x (w + ξ))) w := by
      refine hasDerivAt_setIntegral_Ioc_of_continuous (half_pos hwp)
        (fun x ξ ↦ φ ξ * (heatKernel1D c t (x - ξ) - heatKernel1D c t (x + ξ)))
        (fun x ξ ↦ φ ξ * (K_x (x - ξ) - K_x (x + ξ))) ?_ ?_ ?_
      · intro x _ _
        unfold heatKernel1D; fun_prop (disch := positivity)
      · intro ⟨x, ξ⟩ _
        dsimp [K_x]; unfold heatKernel1D; fun_prop (disch := positivity)
      · intro ξ _ x _
        have ha : HasDerivAt (fun u ↦ heatKernel1D c t (u - ξ)) (K_x (x - ξ)) x := by
          have h := (hasDerivAt_heatKernel1D_space hc ht).comp x ((hasDerivAt_id x).sub_const ξ)
          simpa only [Function.comp_def, id_eq, mul_one, K_x] using h
        have hb : HasDerivAt (fun u ↦ heatKernel1D c t (u + ξ)) (K_x (x + ξ)) x := by
          have h := (hasDerivAt_heatKernel1D_space hc ht).comp x ((hasDerivAt_id x).add_const ξ)
          simpa only [Function.comp_def, id_eq, mul_one, K_x] using h
        exact (ha.sub hb).const_mul (φ ξ)
    have h2 : HasDerivAt (fun x ↦
        ∫ η in Ioc (0 : ℝ) T, g' η * erfcKernel1DExt c (t - η) x)
        (∫ η in Ioc (0 : ℝ) T, g' η * erfcKernel1DExtDz c (t - η) w) w := by
      refine hasDerivAt_setIntegral_Ioc_of_continuous (half_pos hwp)
        (fun x η ↦ g' η * erfcKernel1DExt c (t - η) x)
        (fun x η ↦ g' η * erfcKernel1DExtDz c (t - η) x) ?_ ?_ ?_
      · intro x hx
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
        have hxp : 0 < x := by linarith
        refine (hg'_cont.mul ?_).continuousOn
        have hdiff_all : Differentiable ℝ (fun η ↦ erfcKernel1DExt c (t - η) x) := fun η ↦
          ((hasDerivAt_erfcKernel1DExt_time hc hxp).comp η
            ((hasDerivAt_id η).const_sub t)).differentiableAt
        exact hdiff_all.continuous
      · have hsub : ContinuousOn (fun p : ℝ × ℝ ↦ g' p.2 * erfcKernel1DExtDz c (t - p.2) p.1)
            (Metric.closedBall z (z / 2) ×ˢ Icc 0 T) := by
          refine (hg'_cont.continuousOn.comp continuousOn_snd fun _ _ ↦ mem_univ _).mul ?_
          exact (continuousOn_erfcKernel1DExt_dz hc hz).comp
            (continuousOn_fst.prodMk (continuousOn_const.sub continuousOn_snd))
            (fun p hp ↦ ⟨hp.1, mem_univ _⟩)
        refine hsub.mono (Set.prod_mono ?_ Subset.rfl)
        intro x hx
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx ⊢
        constructor <;> linarith
      · intro η _ x _
        exact (hasDerivAt_erfcKernel1DExt_space hc).const_mul (g' η)
    have h3 : HasDerivAt (fun x ↦ g 0 * erfcKernel1D c t x) (g 0 * erfcKernel1DDz c t w) w :=
      (hasDerivAt_erfcKernel1D_space hc ht).const_mul (g 0)
    have hfun : (fun x ↦ halfLineHeatSol c φ g g' t x) = fun x ↦
        (∫ ξ in Ioc (0 : ℝ) R, φ ξ * (heatKernel1D c t (x - ξ) - heatKernel1D c t (x + ξ))) +
        (∫ η in Ioc (0 : ℝ) T, g' η * erfcKernel1DExt c (t - η) x) +
        g 0 * erfcKernel1D c t x := by
      ext x; rw [halfLineHeatSol, hIoi_eq t x, hDuhamel_eq t ht_mem x]
    rw [hfun]
    exact (h1.add h2).add h3
  -- Second spatial derivative at `z`
  let I1_zz : ℝ := ∫ ξ in Ioc (0 : ℝ) R, φ ξ * (K_xx (z - ξ) - K_xx (z + ξ))
  let I2_zz : ℝ := ∫ η in Ioc (0 : ℝ) T, g' η * erfcKernel1DExtDzz c (t - η) z
  let I3_zz : ℝ := g 0 * erfcKernel1DDzz c t z
  have hI1_zz : HasDerivAt (fun x ↦ ∫ ξ in Ioc (0 : ℝ) R, φ ξ * (K_x (x - ξ) - K_x (x + ξ)))
      I1_zz z := by
    refine hasDerivAt_setIntegral_Ioc_of_continuous (half_pos hz)
      (fun x ξ ↦ φ ξ * (K_x (x - ξ) - K_x (x + ξ)))
      (fun x ξ ↦ φ ξ * (K_xx (x - ξ) - K_xx (x + ξ))) ?_ ?_ ?_
    · intro x _ _
      dsimp [K_x]; unfold heatKernel1D; fun_prop (disch := positivity)
    · intro ⟨x, ξ⟩ _
      dsimp [K_xx]; unfold heatKernel1D; fun_prop (disch := positivity)
    · intro ξ _ x _
      have ha : HasDerivAt (fun u ↦ K_x (u - ξ)) (K_xx (x - ξ)) x := by
        have h := (hasDerivAt_heatKernel1D_space_deriv hc ht).comp x ((hasDerivAt_id x).sub_const ξ)
        simpa only [Function.comp_def, id_eq, mul_one, K_x, K_xx] using h
      have hb : HasDerivAt (fun u ↦ K_x (u + ξ)) (K_xx (x + ξ)) x := by
        have h := (hasDerivAt_heatKernel1D_space_deriv hc ht).comp x ((hasDerivAt_id x).add_const ξ)
        simpa only [Function.comp_def, id_eq, mul_one, K_x, K_xx] using h
      exact (ha.sub hb).const_mul (φ ξ)
  have hI2_zz : HasDerivAt (fun x ↦ ∫ η in Ioc (0 : ℝ) T, g' η * erfcKernel1DExtDz c (t - η) x)
      I2_zz z := by
    refine hasDerivAt_setIntegral_Ioc_of_continuous (half_pos hz)
      (fun x η ↦ g' η * erfcKernel1DExtDz c (t - η) x)
      (fun x η ↦ g' η * erfcKernel1DExtDzz c (t - η) x) ?_ ?_ ?_
    · intro x hx
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      have hxp : 0 < x := by linarith
      exact (hg'_cont.mul ((continuous_erfcKernel1DExt_dz hc hxp).comp
        (continuous_const.sub continuous_id))).continuousOn
    · refine (hg'_cont.continuousOn.comp continuousOn_snd fun _ _ ↦ mem_univ _).mul ?_
      exact (continuousOn_erfcKernel1DExt_dzz hc hz).comp
        (continuousOn_fst.prodMk (continuousOn_const.sub continuousOn_snd))
        (fun p hp ↦ ⟨Metric.mem_closedBall.mpr
          (le_trans (Metric.mem_closedBall.mp hp.1) (by linarith)), mem_univ _⟩)
    · intro η _ x _
      exact (hasDerivAt_erfcKernel1DExt_space_deriv hc).const_mul (g' η)
  have hI3_zz : HasDerivAt (fun x ↦ g 0 * erfcKernel1DDz c t x) I3_zz z :=
    (hasDerivAt_erfcKernel1D_space_deriv hc ht).const_mul (g 0)
  have hzz_all : HasDerivAt (fun x ↦ deriv (halfLineHeatSol c φ g g' t) x)
      (I1_zz + I2_zz + I3_zz) z := by
    have hev : (fun x ↦ deriv (halfLineHeatSol c φ g g' t) x) =ᶠ[𝓝 z] u_x := by
      filter_upwards [Metric.ball_mem_nhds z (by positivity : 0 < z / 8)] with x hx
      exact (hu_x_deriv x hx).deriv
    exact ((hI1_zz.add hI2_zz).add hI3_zz).congr_of_eventuallyEq hev
  refine ⟨I1_t + I2_t + I3_t, I1_zz + I2_zz + I3_zz, htime_all,
    (hu_x_deriv z (Metric.mem_ball_self (by positivity))).differentiableAt, hzz_all, ?_⟩
  have h1_eq : I1_t = c * I1_zz := by
    dsimp [I1_t, I1_zz]
    rw [← integral_const_mul]
    congr 1; ext ξ
    dsimp [K_t, K_xx]
    rw [heatKernel1D_pde hc ht, heatKernel1D_pde hc ht]
    ring
  have h2_eq : I2_t = c * I2_zz := by
    dsimp [I2_t, I2_zz]
    rw [← integral_const_mul]
    congr 1; ext η
    rw [erfcKernel1DExt_pde hc]
    ring
  have h3_eq : I3_t = c * I3_zz := by
    dsimp [I3_t, I3_zz]
    rw [erfcKernel1D_pde hc ht]
    ring
  rw [h1_eq, h2_eq, h3_eq]
  ring

/-- The positive half-line solution `halfLineSolPos` solves `∂_t w_+ = (1 / 2) ∂_{yy} w_+`
for `t > 0` and `y > 0` (`(5.5)`). -/
theorem halfLineSolPos_pde {f g g' : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) (hg'_cont : Continuous g') {t y : ℝ}
    (ht : 0 < t) (hy : 0 < y) :
    ∃ w_t w_yy : ℝ,
      HasDerivAt (fun s ↦ halfLineSolPos f g g' s y) w_t t ∧
      HasDerivAt (fun x ↦ deriv (halfLineSolPos f g g' t) x) w_yy y ∧
      w_t = (1 / 2) * w_yy := by
  have hφ_cont : Continuous (fun ξ ↦ (1 / 2 : ℝ) * f ξ) := continuous_const.mul hf_cont
  have hφ_supp : HasCompactSupport (fun ξ ↦ (1 / 2 : ℝ) * f ξ) := hf_supp.comp_left (by simp)
  obtain ⟨u_t, u_zz, hut, _, huzz, hpde⟩ :=
    halfLineHeatSol_pde (by norm_num : (0 : ℝ) < 1 / 2) hφ_cont hφ_supp hg'_cont ht hy
  have hfun_t : (fun s ↦ halfLineSolPos f g g' s y) =
      fun s ↦ halfLineHeatSol (1 / 2) (fun ξ ↦ (1 / 2) * f ξ) g g' s y := by
    ext s; exact halfLineSolPos_eq_halfLineHeatSol
  have hfun_x : (fun x ↦ deriv (halfLineSolPos f g g' t) x) =
      fun x ↦ deriv (halfLineHeatSol (1 / 2) (fun ξ ↦ (1 / 2) * f ξ) g g' t) x := by
    ext x
    have h1 : halfLineSolPos f g g' t =
        halfLineHeatSol (1 / 2) (fun ξ ↦ (1 / 2) * f ξ) g g' t := by
      ext w; exact halfLineSolPos_eq_halfLineHeatSol
    rw [h1]
  rw [hfun_t, hfun_x]
  exact ⟨u_t, u_zz, hut, huzz, hpde⟩

/-- Direct `deriv` form of `halfLineSolPos_pde`: `∂_t w_+ = (1 / 2) ∂_{yy} w_+`. -/
theorem halfLineSolPos_deriv_pde {f g g' : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) (hg'_cont : Continuous g') {t y : ℝ}
    (ht : 0 < t) (hy : 0 < y) :
    deriv (fun s ↦ halfLineSolPos f g g' s y) t =
      (1 / 2) * deriv (deriv (halfLineSolPos f g g' t)) y := by
  obtain ⟨w_t, w_yy, hwt, hwyy, hpde⟩ := halfLineSolPos_pde hf_cont hf_supp hg'_cont ht hy
  rw [hwt.deriv, hwyy.deriv, hpde]

/-- The negative half-line solution `halfLineSolNeg` solves `∂_t w_- = ∂_{yy} w_-`
for `t > 0` and `y < 0` (`(5.6)`). -/
theorem halfLineSolNeg_pde {f g g' : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) (hg'_cont : Continuous g') {t y : ℝ}
    (ht : 0 < t) (hy : y < 0) :
    ∃ w_t w_yy : ℝ,
      HasDerivAt (fun s ↦ halfLineSolNeg f g g' s y) w_t t ∧
      HasDerivAt (fun x ↦ deriv (halfLineSolNeg f g g' t) x) w_yy y ∧
      w_t = w_yy := by
  have hφ_cont : Continuous (fun ξ ↦ f (-ξ)) := hf_cont.comp continuous_neg
  have hφ_supp : HasCompactSupport (fun ξ ↦ f (-ξ)) := by
    simpa [Function.comp_def] using hf_supp.comp_homeomorph (Homeomorph.neg ℝ)
  obtain ⟨u_t, u_zz, hut, _, huzz, hpde⟩ :=
    halfLineHeatSol_pde zero_lt_one hφ_cont hφ_supp hg'_cont ht (neg_pos.mpr hy)
  have hev_t : (fun s ↦ halfLineSolNeg f g g' s y) =ᶠ[𝓝 t]
      fun s ↦ halfLineHeatSol 1 (fun ξ ↦ f (-ξ)) g g' s (-y) := by
    filter_upwards [Ioi_mem_nhds ht] with s _
    exact halfLineSolNeg_eq_halfLineHeatSol
  have hev_x : (fun x ↦ deriv (halfLineSolNeg f g g' t) x) =ᶠ[𝓝 y]
      fun x ↦ -deriv (halfLineHeatSol 1 (fun ξ ↦ f (-ξ)) g g' t) (-x) := by
    filter_upwards [Iio_mem_nhds hy] with x hx
    have hfun : halfLineSolNeg f g g' t =
        (halfLineHeatSol 1 (fun ξ ↦ f (-ξ)) g g' t) ∘ Neg.neg := by
      ext w; exact halfLineSolNeg_eq_halfLineHeatSol
    obtain ⟨_, _, _, hdiff, _, _⟩ :=
      halfLineHeatSol_pde zero_lt_one hφ_cont hφ_supp hg'_cont ht (neg_pos.mpr hx)
    rw [hfun]
    have hcomp := hdiff.hasDerivAt.comp x (hasDerivAt_neg x)
    simpa [Function.comp_def] using hcomp.deriv
  have hzz_neg : HasDerivAt (fun x ↦ deriv (halfLineSolNeg f g g' t) x) u_zz y := by
    have hcomp := (huzz.comp y (hasDerivAt_neg y)).neg
    refine (hcomp.congr_of_eventuallyEq hev_x).congr_deriv ?_
    ring
  refine ⟨u_t, u_zz, hut.congr_of_eventuallyEq hev_t, hzz_neg, ?_⟩
  linarith

/-- Direct `deriv` form of `halfLineSolNeg_pde`: `∂_t w_- = ∂_{yy} w_-`. -/
theorem halfLineSolNeg_deriv_pde {f g g' : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) (hg'_cont : Continuous g') {t y : ℝ}
    (ht : 0 < t) (hy : y < 0) :
    deriv (fun s ↦ halfLineSolNeg f g g' s y) t =
      deriv (deriv (halfLineSolNeg f g g' t)) y := by
  obtain ⟨w_t, w_yy, hwt, hwyy, hpde⟩ := halfLineSolNeg_pde hf_cont hf_supp hg'_cont ht hy
  rw [hwt.deriv, hwyy.deriv, hpde]

end HalfLineBVP

end Papers.arxiv_2302_06275
