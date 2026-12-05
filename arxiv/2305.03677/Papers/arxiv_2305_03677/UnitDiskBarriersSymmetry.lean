module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobin A. Driscoll, Yuji Nakatsukasa, Lloyd
   N. Trefethen, "AAA Rational Approximation on a Continuum", arXiv:2305.03677,
   https://arxiv.org/abs/2305.03677, DOI: https://doi.org/10.1137/23m1570508. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.RealDiskAlgebra
public import Papers.arxiv_2305_03677.UnitDiskAAA

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Unit Disk Analytic Barriers, Inversion Pullback, and Schwarz Symmetry Breaking

Section 3 analytic barriers, unit-circle inversion pullback, and real-symmetry breaking from
Driscoll, Nakatsukasa, and Trefethen (`arXiv:2305.03677`):
1. `tanPowFourDisk` (`tan(z⁴) ∈ Complex.DiskAlgebra`, winding `4`), `tanInvFourCircle` (`tan(z⁻⁴)`
   with winding `-4`), exact infimum `Real.tanh 1`, uniform barrier against `Complex.DiskAlgebra`
   and pole-free barycentric approximants, and `eval_inv_pullback`.
2. `IsRealSymmetric`, conjugate-paired barycentric preservation into `Complex.RealDiskAlgebra`, and
   `exact_arithmetic_symmetry_breaking_witness` for `f z = z ^ 3 - z`.

## Source correspondence

`p.tex`: Sec. 3 (lines 619--676, Figs. 9--10; lines 762--780).

## Formalization Notes

None.
-/

public section

open Filter Metric Polynomial Set
open scoped ComplexConjugate Topology

namespace Papers.arxiv_2305_03677

open PaperLib.NumericalAnalysis

/-! ### 1. `tan(z⁴)` in `Complex.DiskAlgebra`, `tan(z⁻⁴)` Barrier `≥ Real.tanh 1`, & Inversion -/

section AnalyticBarrierAndInversion

private lemma cos_ne_zero_of_norm_le_one {w : ℂ} (hw : ‖w‖ ≤ 1) : Complex.cos w ≠ 0 := by
  intro h0; rcases Complex.cos_eq_zero_iff.mp h0 with ⟨k, rfl⟩
  have hnorm : ‖((2 * (k : ℂ) + 1) * Real.pi / 2)‖ = |(2 * (k : ℝ) + 1)| * (Real.pi / 2) := by
    rw [show ((2 * (k : ℂ) + 1) * Real.pi / 2) = (((2 * (k : ℝ) + 1) * (Real.pi / 2) : ℝ) : ℂ)
      by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (half_pos Real.pi_pos)]
  have : (1 : ℝ) ≤ |2 * (k : ℝ) + 1| := by exact_mod_cast Int.one_le_abs (by omega : 2 * k + 1 ≠ 0)
  rw [hnorm] at hw; nlinarith [Real.pi_gt_three]

/-- On `closedBall 0 1`, `Complex.cos (z ^ 4) ≠ 0`. -/
theorem tanPowFour_cos_ne_zero : ∀ z ∈ closedBall (0 : ℂ) 1, Complex.cos (z ^ 4) ≠ 0 :=
  fun _ hz ↦ cos_ne_zero_of_norm_le_one
    (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hz))

/-- The holomorphic function `z ↦ tan(z⁴)` as an element of `Complex.DiskAlgebra`. -/
noncomputable def tanPowFourDisk : Complex.DiskAlgebra :=
  ⟨⟨fun z : closedBall (0 : ℂ) 1 ↦ Complex.tan (z.1 ^ 4), by
      simp_rw [Complex.tan_eq_sin_div_cos]
      exact (Complex.continuous_sin.comp (continuous_subtype_val.pow 4)).div
        (Complex.continuous_cos.comp (continuous_subtype_val.pow 4))
        fun z ↦ tanPowFour_cos_ne_zero z.1 z.2⟩, by
    rw [Complex.mem_diskAlgebra_iff]; intro z hz
    have htan : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.tan (w ^ 4)) z :=
      DifferentiableAt.comp (f := fun w : ℂ ↦ w ^ 4) z
        (Complex.differentiableAt_tan.mpr (tanPowFour_cos_ne_zero z (ball_subset_closedBall hz)))
        (differentiableAt_id.pow 4)
    refine (htan.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact Complex.diskZeroExtend_of_mem _ (ball_subset_closedBall hw)⟩

/-- Definitional expansion of `Papers.arxiv_2305_03677.tanPowFourDisk`. -/
theorem tanPowFourDisk_def : (tanPowFourDisk.1 : closedBall (0 : ℂ) 1 → ℂ) =
    fun z : closedBall (0 : ℂ) 1 ↦ Complex.tan (z.1 ^ 4) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2305_03677.tanPowFourDisk`. -/
@[simp, grind =]
theorem coe_tanPowFourDisk_apply (z : closedBall (0 : ℂ) 1) :
    tanPowFourDisk.1 z = Complex.tan (z.1 ^ 4) := by rfl

/-- Boundary evaluation of `Papers.arxiv_2305_03677.tanPowFourDisk` on `UnitAddCircle`. -/
theorem diskBoundary_tanPowFourDisk_apply (t : UnitAddCircle) :
    Complex.diskBoundary tanPowFourDisk t = Complex.tan ((fourier (T := 1) 1 t : ℂ) ^ 4) := by rfl

/-- Continuous boundary symbol `t ↦ tan(e₁(t)⁻⁴)` on `UnitAddCircle`. -/
noncomputable def tanInvFourCircle : C(UnitAddCircle, ℂ) :=
  ⟨fun t ↦ Complex.tan ((fourier (T := 1) 1 t : ℂ) ^ (-4 : ℤ)), by
    have hf0 : Continuous fun t : UnitAddCircle ↦ (fourier (T := 1) 1 t : ℂ) := by fun_prop
    have hf : Continuous fun t : UnitAddCircle ↦ (fourier (T := 1) 1 t : ℂ) ^ (-4 : ℤ) :=
      hf0.zpow₀ (-4) fun t ↦ Or.inl (TauCeti.fourier_apply_ne_zero 1 t)
    simp_rw [Complex.tan_eq_sin_div_cos]
    exact (Complex.continuous_sin.comp hf).div (Complex.continuous_cos.comp hf) fun t ↦
      cos_ne_zero_of_norm_le_one (by rw [norm_zpow, fourier_apply, Circle.norm_coe, one_zpow])⟩

/-- Definitional expansion of `Papers.arxiv_2305_03677.tanInvFourCircle`. -/
theorem tanInvFourCircle_def : (tanInvFourCircle : UnitAddCircle → ℂ) =
    fun t ↦ Complex.tan ((fourier (T := 1) 1 t : ℂ) ^ (-4 : ℤ)) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2305_03677.tanInvFourCircle`. -/
@[simp, grind =]
theorem tanInvFourCircle_apply (t : UnitAddCircle) :
    tanInvFourCircle t = Complex.tan ((fourier (T := 1) 1 t : ℂ) ^ (-4 : ℤ)) := by rfl

/-- On `UnitAddCircle`, `tan(z⁻⁴) = conj (tan(z⁴))` since `z⁻¹ = conj z` and `tan` is real
symmetric. -/
theorem tanInvFourCircle_eq_star_diskBoundary :
    tanInvFourCircle = star (Complex.diskBoundary tanPowFourDisk) := by
  ext t; rw [tanInvFourCircle_apply, ContinuousMap.star_apply, diskBoundary_tanPowFourDisk_apply]
  have hstar : star (fourier (T := 1) 1 t : ℂ) = (fourier (T := 1) 1 t : ℂ)⁻¹ := by
    change starRingEnd ℂ _ = _
    rw [← Complex.inv_eq_conj (by rw [fourier_apply, Circle.norm_coe])]
  rw [show ((fourier (T := 1) 1 t : ℂ) ^ (-4 : ℤ)) = star ((fourier (T := 1) 1 t : ℂ) ^ 4) by
    rw [star_pow, hstar, zpow_neg]; exact (inv_pow _ 4).symm]
  exact Complex.tan_conj _

private lemma sinh_two_mul_le_mul_sinh_two {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    Real.sinh (2 * v) ≤ v * Real.sinh 2 := by
  let h : ℝ → ℝ := fun u ↦ u * Real.sinh 2 - Real.sinh (2 * u)
  let h' : ℝ → ℝ := fun u ↦ Real.sinh 2 - 2 * Real.cosh (2 * u)
  have hd : ∀ u : ℝ, HasDerivAt h (h' u) u := fun u ↦ by
    convert ((hasDerivAt_id' u).mul_const (Real.sinh 2)).sub ((Real.hasDerivAt_sinh (2 * u)).comp u
      (by simpa using (hasDerivAt_id' u).const_mul 2)) using 1 <;> [rfl; ring]
  suffices 0 ≤ h v by linarith
  by_contra hlt; push Not at hlt
  have hv_pos : 0 < v := lt_of_le_of_ne hv0 fun e ↦ by simp [h, ← e] at hlt
  have hv_lt1 : v < 1 := lt_of_le_of_ne hv1 fun e ↦ by simp [h, e] at hlt
  obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope h h' hv_pos (by fun_prop) fun u _ ↦ hd u
  obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope h h' hv_lt1 (by fun_prop) fun u _ ↦ hd u
  have h1 : h' c₁ < 0 := by
    rw [hs₁, show h 0 = 0 by simp [h], sub_zero, sub_zero]; exact div_neg_of_neg_of_pos hlt hv_pos
  have h2 : 0 < h' c₂ := by
    rw [hs₂, show h 1 = 0 by simp [h], zero_sub]
    exact div_pos (neg_pos.mpr hlt) (sub_pos.mpr hv_lt1)
  have hcosh := Real.cosh_le_cosh.mpr (show |2 * c₁| ≤ |2 * c₂| by
    rw [abs_of_pos (by linarith [hc₁.1]), abs_of_pos (by linarith [hc₂.1, hv_pos])]
    linarith [hc₁.2, hc₂.1])
  dsimp only [h'] at h1 h2; linarith

private lemma cosh_two_mul_ge_cos_two_mul_cosh_two {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) :
    Real.cos (2 * x) * Real.cosh 2 ≤ Real.cosh (2 * y) := by
  have hx_le : |x| ≤ 1 := by nlinarith [sq_abs x, sq_nonneg y]
  by_cases hpi : Real.pi / 4 ≤ |x|
  · have hcos_np : Real.cos (2 * x) ≤ 0 := by
      rw [← Real.cos_abs (2 * x), abs_mul, abs_of_pos two_pos]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_gt_three])
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hcos_np (Real.cosh_pos 2).le, Real.cosh_pos (2 * y)]
  push Not at hpi; let t : ℝ := Real.arcsin |x|
  have ht0 : 0 ≤ t := Real.arcsin_nonneg.mpr (abs_nonneg x)
  have htpi : t ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two |x|
  let g : ℝ → ℝ := fun s ↦ Real.cosh (2 * Real.cos s) - Real.cosh 2 * Real.cos (2 * Real.sin s)
  let g' : ℝ → ℝ := fun s ↦ 2 * Real.cos s * Real.cosh 2 * Real.sin (2 * Real.sin s) -
    2 * Real.sin s * Real.sinh (2 * Real.cos s)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦ by
    convert ((Real.hasDerivAt_cosh (2 * Real.cos s)).comp s
        ((Real.hasDerivAt_cos s).const_mul 2)).sub
      (((Real.hasDerivAt_cos (2 * Real.sin s)).comp s
        ((Real.hasDerivAt_sin s).const_mul 2)).const_mul (Real.cosh 2)) using 1 <;> [rfl; ring]
  have hg_nonneg : ∀ s ∈ interior (Icc 0 t), 0 ≤ g' s := fun s hs ↦ by
    have hs' := interior_subset hs
    have hcos_nn := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hs'.1], hs'.2.trans htpi⟩
    have hsin_nn :=
      Real.sin_nonneg_of_nonneg_of_le_pi hs'.1 (hs'.2.trans (by linarith [Real.pi_pos, htpi]))
    have hsin_le : Real.sin s ≤ |x| := by
      rw [← Real.sin_arcsin (by linarith [abs_nonneg x]) hx_le]
      exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos, hs'.1], hs'.2.trans htpi⟩
        ⟨by linarith [Real.pi_pos, ht0], htpi⟩ hs'.2
    have hmul_sin := Real.mul_le_sin (by linarith) (by linarith : 2 * Real.sin s ≤ Real.pi / 2)
    rw [show 2 / Real.pi * (2 * Real.sin s) = 4 / Real.pi * Real.sin s by ring] at hmul_sin
    have hpi4 : 1 < 4 / Real.pi := (one_lt_div Real.pi_pos).mpr Real.pi_lt_four
    have hch : Real.sinh 2 < Real.cosh 2 := by
      nlinarith [Real.cosh_sq_sub_sinh_sq 2, Real.cosh_pos 2]
    have h1 := mul_le_mul_of_nonneg_left hmul_sin
      (mul_nonneg (mul_nonneg two_pos.le hcos_nn) (Real.cosh_pos 2).le)
    have h2 := mul_le_mul_of_nonneg_left (sinh_two_mul_le_mul_sinh_two hcos_nn (Real.cos_le_one s))
      (mul_nonneg two_pos.le hsin_nn)
    have h3 := mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hsin_nn) hcos_nn)
      (by nlinarith [Real.cosh_pos 2] : 0 ≤ 4 / Real.pi * Real.cosh 2 - Real.sinh 2)
    dsimp only [g']; linarith
  have hgt : 0 ≤ g t := (by simp [g] : g 0 = 0) ▸ (monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Icc 0 t) (by fun_prop) (fun s _ ↦ (hg_deriv s).hasDerivWithinAt) hg_nonneg)
    (left_mem_Icc.mpr ht0) (right_mem_Icc.mpr ht0) ht0
  have hcos_t : Real.cos t = |y| := by
    rw [Real.cos_arcsin, show 1 - |x| ^ 2 = y ^ 2 by rw [sq_abs]; linarith, Real.sqrt_sq_eq_abs]
  dsimp only [g] at hgt; rw [Real.sin_arcsin (by linarith [abs_nonneg x]) hx_le, hcos_t] at hgt
  rcases abs_choice y with hy | hy <;> rcases abs_choice x with hx | hx <;>
    simp [hy, hx] at hgt <;> linarith

/-- On the unit circle `‖w‖ = 1`, `Real.tanh 1 ≤ ‖Complex.tan w‖`. -/
theorem norm_tan_ge_tanh_one_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) :
    Real.tanh 1 ≤ ‖Complex.tan w‖ := by
  have hcos_ne : Complex.cos w ≠ 0 := cos_ne_zero_of_norm_le_one hw.le
  have hxy : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hw
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h; linarith
  have hsin_sq : ‖Complex.sin w‖ ^ 2 = Real.sin w.re ^ 2 + Real.sinh w.im ^ 2 := by
    conv_lhs => rw [← Complex.re_add_im w]
    rw [← Complex.normSq_eq_norm_sq, Complex.sin_add_mul_I, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, Complex.normSq_add_mul_I]
    linear_combination Real.sin w.re ^ 2 * Real.cosh_sq w.im +
      Real.sinh w.im ^ 2 * Real.sin_sq_add_cos_sq w.re
  have hcos_sq : ‖Complex.cos w‖ ^ 2 = Real.cos w.re ^ 2 + Real.sinh w.im ^ 2 := by
    conv_lhs => rw [← Complex.re_add_im w]
    rw [← Complex.normSq_eq_norm_sq, Complex.cos_add_mul_I, sub_eq_add_neg, ← neg_mul,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.normSq_add_mul_I]
    linear_combination Real.cos w.re ^ 2 * Real.cosh_sq w.im +
      Real.sinh w.im ^ 2 * Real.sin_sq_add_cos_sq w.re
  have hcross : Real.sinh 1 ^ 2 * ‖Complex.cos w‖ ^ 2 ≤ ‖Complex.sin w‖ ^ 2 * Real.cosh 1 ^ 2 := by
    rw [hsin_sq, hcos_sq]
    have hge := cosh_two_mul_ge_cos_two_mul_cosh_two hxy; have h1 := Real.cos_two_mul' w.re
    have h2 : Real.cosh 2 = Real.cosh 1 ^ 2 + Real.sinh 1 ^ 2 := by simpa using Real.cosh_two_mul 1
    have h3 : Real.cosh (2 * w.im) = 1 + 2 * Real.sinh w.im ^ 2 := by
      rw [Real.cosh_two_mul, Real.cosh_sq]; ring
    have h4 := Real.cosh_sq_sub_sinh_sq 1; have h5 := Real.sin_sq_add_cos_sq w.re; nlinarith
  have hsq_le : Real.tanh 1 ^ 2 ≤ ‖Complex.tan w‖ ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, Complex.tan_eq_sin_div_cos, norm_div, div_pow,
      div_le_div_iff₀ (sq_pos_of_pos (Real.cosh_pos 1)) (sq_pos_of_pos (norm_pos_iff.mpr hcos_ne))]
    exact hcross
  have htanh_nn : 0 ≤ Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr zero_le_one) (Real.cosh_pos 1).le
  nlinarith [norm_nonneg (Complex.tan w)]

/-- Exact minimum modulus attainment `‖Complex.tan Complex.I‖ = Real.tanh 1`. -/
theorem norm_tan_I : ‖Complex.tan Complex.I‖ = Real.tanh 1 := by
  have hsin : Complex.sin Complex.I = (Real.sinh 1 : ℂ) * Complex.I := by
    simpa [Complex.ofReal_sinh] using Complex.sin_mul_I (1 : ℂ)
  have hcos : Complex.cos Complex.I = (Real.cosh 1 : ℂ) := by
    simpa [Complex.ofReal_cosh] using Complex.cos_mul_I (1 : ℂ)
  rw [Complex.tan_eq_sin_div_cos, hsin, hcos, norm_div, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.sinh_nonneg_iff.mpr zero_le_one), abs_of_pos (Real.cosh_pos 1),
    Real.tanh_eq_sinh_div_cosh]

/-- Exact attainment of `Real.tanh 1` for `tanInvFourCircle` at `t₀ = (1 / 16 : ℝ)`. -/
theorem norm_tanInvFourCircle_at_inv_sixteen :
    ‖tanInvFourCircle ((1 / 16 : ℝ) : UnitAddCircle)‖ = Real.tanh 1 := by
  rw [tanInvFourCircle_apply, fourier_coe_apply, ← Complex.exp_int_mul,
    show ((-4 : ℤ) : ℂ) *
        (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((1 / 16 : ℝ) : ℂ) / ((1 : ℝ) : ℂ)) =
      -(Real.pi : ℂ) / 2 * Complex.I by push_cast; ring,
    Complex.exp_neg_pi_div_two_mul_I, Complex.tan_neg, norm_neg, norm_tan_I]

/-- Exact infimum modulus of `tan(z⁻⁴)` on `UnitAddCircle`: `Real.tanh 1`. -/
theorem sInf_range_norm_tanInvFourCircle :
    sInf (Set.range fun t : UnitAddCircle ↦ ‖tanInvFourCircle t‖) = Real.tanh 1 := by
  refine le_antisymm ?_ (le_csInf ⟨‖tanInvFourCircle 0‖, 0, rfl⟩ ?_)
  · rw [← norm_tanInvFourCircle_at_inv_sixteen]
    exact csInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact norm_nonneg _⟩
      ⟨((1 / 16 : ℝ) : UnitAddCircle), rfl⟩
  · rintro _ ⟨t, rfl⟩; change Real.tanh 1 ≤ ‖tanInvFourCircle t‖; rw [tanInvFourCircle_apply]
    exact norm_tan_ge_tanh_one_of_norm_eq_one
      (by rw [norm_zpow, fourier_apply, Circle.norm_coe, one_zpow])

private lemma norm_exp_sub_taylor4 {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6)‖ ≤ 5 / 96 := by
  have h := Complex.exp_bound hz (n := 4) (by norm_num)
  rw [show (∑ m ∈ Finset.range 4, z ^ m / m.factorial) = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring] at h
  exact h.trans (by nlinarith [pow_le_one₀ (n := 4) (norm_nonneg z) hz])

/-- For `‖w‖ = 1`, `‖Complex.tan w - w‖ < 1` via degree-3 Taylor truncation of `exp (±I * w)`. -/
theorem norm_tan_sub_lt_one_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) :
    ‖Complex.tan w - w‖ < 1 := by
  have hcos_ne : Complex.cos w ≠ 0 := cos_ne_zero_of_norm_le_one hw.le
  set z : ℂ := Complex.I * w
  have hz : ‖z‖ = 1 := by rw [norm_mul, Complex.norm_I, one_mul, hw]
  have h1 := norm_exp_sub_taylor4 (z := z) hz.le
  have h2 := norm_exp_sub_taylor4 (z := -z) (by rw [norm_neg]; exact hz.le)
  set S1 : ℂ := 1 + z + z ^ 2 / 2 + z ^ 3 / 6
  set S2 : ℂ := 1 + -z + (-z) ^ 2 / 2 + (-z) ^ 3 / 6
  have hp : Complex.exp z = Complex.cos w + Complex.sin w * Complex.I := by
    rw [show z = w * Complex.I by ring, Complex.exp_mul_I]
  have hm : Complex.exp (-z) = Complex.cos w - Complex.sin w * Complex.I := by
    rw [show -z = -w * Complex.I by ring, Complex.exp_mul_I, Complex.cos_neg,
      Complex.sin_neg]; ring
  have hnum_id : 2 * Complex.I * (Complex.sin w - w * Complex.cos w) =
      (1 - z) * (Complex.exp z - S1) - (1 + z) * (Complex.exp (-z) - S2) - 2 * z ^ 3 / 3 := by
    rw [hp, hm]; dsimp [S1, S2, z]; ring_nf
  have h1m : ‖1 - z‖ ≤ 2 := (norm_sub_le 1 z).trans (by rw [norm_one, hz]; norm_num)
  have h1p : ‖1 + z‖ ≤ 2 := (norm_add_le 1 z).trans (by rw [norm_one, hz]; norm_num)
  have hnum_err : ‖Complex.sin w - w * Complex.cos w‖ ≤ 42 / 96 := by
    have ht := (norm_sub_le ((1 - z) * (Complex.exp z - S1) - (1 + z) * (Complex.exp (-z) - S2))
      (2 * z ^ 3 / 3)).trans (add_le_add (norm_sub_le _ _) le_rfl)
    rw [← hnum_id, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_ofNat, norm_pow, hz, one_pow,
      Complex.norm_ofNat] at ht
    nlinarith [mul_le_mul h1m h1 (norm_nonneg _) (by norm_num),
      mul_le_mul h1p h2 (norm_nonneg _) (by norm_num)]
  have hcos_lb : 43 / 96 ≤ ‖Complex.cos w‖ := by
    have hcos_id : 2 * Complex.cos w = (Complex.exp z - S1) + (Complex.exp (-z) - S2) +
        (2 - w ^ 2) := by
      rw [hp, hm]; dsimp [S1, S2, z]; ring_nf; rw [Complex.I_sq]; ring
    have h2w : 1 ≤ ‖2 - w ^ 2‖ := by
      have h := norm_add_le (2 - w ^ 2) (w ^ 2)
      rw [sub_add_cancel, Complex.norm_ofNat, norm_pow, hw, one_pow] at h; linarith
    have ht := norm_add_le (2 * Complex.cos w)
      (-((Complex.exp z - S1) + (Complex.exp (-z) - S2)))
    rw [show 2 * Complex.cos w + -((Complex.exp z - S1) + (Complex.exp (-z) - S2)) = 2 - w ^ 2 by
      rw [hcos_id]; ring, norm_neg, norm_mul, Complex.norm_ofNat] at ht
    linarith [norm_add_le (Complex.exp z - S1) (Complex.exp (-z) - S2)]
  rw [show Complex.tan w - w = (Complex.sin w - w * Complex.cos w) / Complex.cos w by
    rw [Complex.tan_eq_sin_div_cos, div_sub' hcos_ne, mul_comm (Complex.cos w) w], norm_div]
  exact (div_lt_one (by linarith)).mpr (by linarith)

/-- The winding number of `Complex.diskBoundary tanPowFourDisk` on `UnitAddCircle` is `4`. -/
theorem circleWindingNumber_tanPowFourDisk :
    TauCeti.circleWindingNumber (Complex.diskBoundary tanPowFourDisk) = 4 := by
  have hfour : ∀ t : UnitAddCircle,
      ((fourier (T := 1) 1 t : ℂ) ^ 4) = (fourier (T := 1) 4 t : ℂ) := fun t ↦ by
    induction t using QuotientAddGroup.induction_on with | H x =>
      simp only [fourier_coe_apply, Int.cast_one, Int.cast_ofNat, mul_one, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
  have hpert := TauCeti.circleWindingNumber_eq_of_norm_sub_lt (a := fourier (T := 1) 4)
    (b := Complex.diskBoundary tanPowFourDisk) fun t ↦ by
      have hnorm4 : ‖(fourier (T := 1) 4 t : ℂ)‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
      rw [diskBoundary_tanPowFourDisk_apply, hfour t, hnorm4]
      exact norm_tan_sub_lt_one_of_norm_eq_one hnorm4
  rw [hpert.2, TauCeti.circleWindingNumber_fourier]

/-- The winding number of `tanInvFourCircle` (`tan(z⁻⁴)`) on `UnitAddCircle` is `-4`. -/
theorem circleWindingNumber_tanInvFourCircle :
    TauCeti.circleWindingNumber tanInvFourCircle = -4 := by
  have hne : ∀ t : UnitAddCircle, Complex.diskBoundary tanPowFourDisk t ≠ 0 := fun t ht ↦ by
    have hnorm := norm_tan_ge_tanh_one_of_norm_eq_one (w := (fourier (T := 1) 1 t : ℂ) ^ 4)
      (by rw [norm_pow, fourier_apply, Circle.norm_coe, one_pow])
    rw [← diskBoundary_tanPowFourDisk_apply, ht, norm_zero, Real.tanh_eq_sinh_div_cosh] at hnorm
    linarith [div_pos (Real.sinh_pos_iff.mpr zero_lt_one) (Real.cosh_pos 1)]
  rw [tanInvFourCircle_eq_star_diskBoundary, TauCeti.circleWindingNumber_star hne,
    circleWindingNumber_tanPowFourDisk]

/-- Analytic approximation barrier: every `h : Complex.DiskAlgebra` satisfies
`Real.tanh 1 ≤ ‖tanInvFourCircle - Complex.diskBoundary h‖`. -/
theorem tanh_one_le_norm_tanInvFourCircle_sub_diskAlgebra (h : Complex.DiskAlgebra) :
    Real.tanh 1 ≤ ‖tanInvFourCircle - Complex.diskBoundary h‖ := by
  rw [← sInf_range_norm_tanInvFourCircle]
  exact Complex.sInf_range_norm_le_norm_sub_diskBoundary
    (by rw [circleWindingNumber_tanInvFourCircle]; norm_num) h

/-- Barycentric analytic approximation barrier (`mero = false`): every closed-disk pole-free
barycentric approximant has uniform circle error at least `Real.tanh 1` from `tan(z⁻⁴)`. -/
theorem tanh_one_le_norm_tanInvFourCircle_sub_barycentric {m : ℕ} (s w y : Fin m → ℂ)
    (hpole : ¬ HasBadPoleInClosedDisk s w) :
    Real.tanh 1 ≤
      ‖tanInvFourCircle - Complex.diskBoundary (barycentricDiskAlgebra s w y hpole)‖ :=
  tanh_one_le_norm_tanInvFourCircle_sub_diskAlgebra (barycentricDiskAlgebra s w y hpole)

private lemma barycentricDenPoly_eval_inv {ι 𝕜 : Type*} [DecidableEq ι] [Field 𝕜]
    (idx : Finset ι) {s w : ι → 𝕜} (hs : ∀ j ∈ idx, s j ≠ 0) {z : 𝕜} (hz : z ≠ 0) :
    (barycentricDenPoly idx s w).eval z⁻¹ = (-z⁻¹) ^ (idx.card - 1) * (∏ k ∈ idx, s k) *
      (barycentricDenPoly idx (fun j ↦ (s j)⁻¹) (fun j ↦ w j / s j)).eval z := by
  rw [barycentricDenPoly_def, barycentricDenPoly_def, Polynomial.eval_finsetSum,
    Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X]
  have hprod : (∏ k ∈ idx.erase j, (z⁻¹ - s k)) =
      (-z⁻¹) ^ (idx.card - 1) * (∏ k ∈ idx.erase j, s k) * ∏ k ∈ idx.erase j, (z - (s k)⁻¹) := by
    have hfac : ∀ k ∈ idx.erase j, z⁻¹ - s k = (-z⁻¹) * s k * (z - (s k)⁻¹) := fun k hk ↦ by
      have hsk : s k ≠ 0 := hs k (Finset.mem_of_mem_erase hk); field_simp [hz, hsk]; ring
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_erase_of_mem hj]
  rw [hprod, ← Finset.mul_prod_erase idx s hj]; field_simp [hs j hj]

/-- **Unit-circle / `z ↦ z⁻¹` inversion pullback** for barycentric rational functions (`mero = 1`
inversion symmetry): `r(z⁻¹)` equals the barycentric rational function with inverted nodes
`j ↦ (s j)⁻¹` and rescaled weights `j ↦ w j / s j` for every `z ≠ 0`. -/
theorem eval_inv_pullback {ι 𝕜 : Type*} [DecidableEq ι] [Field 𝕜] (idx : Finset ι)
    {s w : ι → 𝕜} (y : ι → 𝕜) (hs : ∀ j ∈ idx, s j ≠ 0) {z : 𝕜} (hz : z ≠ 0) :
    barycentricPolyQuot idx s w y z⁻¹ =
      barycentricPolyQuot idx (fun j ↦ (s j)⁻¹) (fun j ↦ w j / s j) y z := by
  have hnum : (barycentricNumPoly idx s w y).eval z⁻¹ =
      (-z⁻¹) ^ (idx.card - 1) * (∏ k ∈ idx, s k) *
        (barycentricNumPoly idx (fun j ↦ (s j)⁻¹) (fun j ↦ w j / s j) y).eval z := by
    rw [barycentricNumPoly_eq_barycentricDenPoly_mul, barycentricDenPoly_eval_inv idx hs hz,
      barycentricNumPoly_eq_barycentricDenPoly_mul,
      show (fun j ↦ w j * y j / s j) = fun j ↦ (w j / s j) * y j from funext fun j ↦ by ring]
  have hc : (-z⁻¹) ^ (idx.card - 1) * (∏ k ∈ idx, s k) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero hz))) (Finset.prod_ne_zero_iff.mpr hs)
  rw [barycentricPolyQuot_def, hnum, barycentricDenPoly_eval_inv idx hs hz,
    mul_div_mul_left _ _ hc, ← barycentricPolyQuot_def]

/-- `mero = 1` unit-circle pole preservation under the `z ↦ z⁻¹` inversion pullback. -/
theorem hasBadPoleOnCircle_inv_iff {m : ℕ} {s w : Fin m → ℂ} (hs : ∀ j, s j ≠ 0) :
    HasBadPoleOnCircle (fun j ↦ (s j)⁻¹) (fun j ↦ w j / s j) ↔ HasBadPoleOnCircle s w := by
  have hsupp : activeSupport (fun j ↦ w j / s j) = activeSupport w := by
    ext j; simp [mem_activeSupport, div_eq_zero_iff, hs j]
  have heq : ∀ z : ℂ, ‖z‖ = 1 →
      ((barycentricDenPoly (activeSupport w) (fun j ↦ (s j)⁻¹) (fun j ↦ w j / s j)).eval z = 0 ↔
        (barycentricDenPoly (activeSupport w) s w).eval z⁻¹ = 0) := fun z hz ↦ by
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hc : (-z⁻¹) ^ ((activeSupport w).card - 1) * (∏ k ∈ activeSupport w, s k) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero hz0)))
        (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hs k)
    rw [barycentricDenPoly_eval_inv (activeSupport w) (fun j _ ↦ hs j) hz0, mul_eq_zero]
    simp [hc]
  simp only [hasBadPoleOnCircle_iff, hsupp, mem_sphere_zero_iff_norm]
  exact ⟨fun ⟨z, hz, h0⟩ ↦ ⟨z⁻¹, by simp [hz], (heq z hz).mp h0⟩,
    fun ⟨z, hz, h0⟩ ↦ ⟨z⁻¹, by simp [hz], (heq z⁻¹ (by simp [hz])).mpr (by rwa [inv_inv])⟩⟩

end AnalyticBarrierAndInversion

/-! ### 2. Real / Schwarz Symmetry and Genuine Exact-Arithmetic Symmetry Breaking -/

section RealSymmetryAndBreaking

open Matrix

/-- A function `f : ℂ → ℂ` is real symmetric (Schwarz / conjugate symmetric) if
`star (f z) = f (star z)` for all `z : ℂ`. -/
def IsRealSymmetric (f : ℂ → ℂ) : Prop := ∀ z : ℂ, star (f z) = f (star z)

/-- Definitional expansion of `Papers.arxiv_2305_03677.IsRealSymmetric`. -/
theorem isRealSymmetric_def (f : ℂ → ℂ) :
    IsRealSymmetric f = ∀ z : ℂ, star (f z) = f (star z) := by rfl

/-- Characterization of `Papers.arxiv_2305_03677.IsRealSymmetric`. -/
@[simp, grind =]
theorem isRealSymmetric_iff {f : ℂ → ℂ} :
    IsRealSymmetric f ↔ ∀ z : ℂ, star (f z) = f (star z) := Iff.rfl

/-- `Complex.tan` is real symmetric. -/
theorem isRealSymmetric_tan : IsRealSymmetric Complex.tan := fun z ↦ (Complex.tan_conj z).symm

private lemma star_barycentricDenPoly_eval {ι : Type*} [DecidableEq ι] (idx : Finset ι)
    (σ : Equiv.Perm ι) (hmem : ∀ j : ι, j ∈ idx ↔ σ j ∈ idx) {s u : ι → ℂ}
    (hs : ∀ j, s (σ j) = star (s j)) (hu : ∀ j, u (σ j) = star (u j)) (z : ℂ) :
    star ((barycentricDenPoly idx s u).eval z) = (barycentricDenPoly idx s u).eval (star z) := by
  rw [barycentricDenPoly_def, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
  change (starRingEnd ℂ) (∑ j ∈ idx, _) = _; rw [map_sum]
  refine Finset.sum_equiv σ hmem fun j _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, map_mul, map_prod, map_sub]
  change star (u j) * ∏ k ∈ idx.erase j, (star z - star (s k)) =
    u (σ j) * ∏ k ∈ idx.erase (σ j), (star z - s k)
  rw [hu j]; congr 1
  exact Finset.prod_equiv σ
    (fun k ↦ by simp only [Finset.mem_erase, ne_eq, σ.injective.eq_iff, hmem k])
    fun k _ ↦ by rw [hs k]

/-- Conjugate-paired `(s, w, f)` under a permutation `σ` preserves real symmetry of
`barycentricPolyQuot (activeSupport w) s w f`. -/
theorem isRealSymmetric_barycentricPolyQuot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) {s w f : ι → ℂ} (hs : ∀ j, s (σ j) = star (s j))
    (hw : ∀ j, w (σ j) = star (w j)) (hf : ∀ j, f (σ j) = star (f j)) :
    IsRealSymmetric (barycentricPolyQuot (activeSupport w) s w f) := by
  have hmem : ∀ j : ι, j ∈ activeSupport w ↔ σ j ∈ activeSupport w := fun j ↦ by
    simp only [mem_activeSupport, hw j, star_ne_zero]
  intro z; rw [barycentricPolyQuot_def, barycentricPolyQuot_def]
  change (starRingEnd ℂ) (_ / _) = _; rw [map_div₀]
  refine congrArg₂ (· / ·) ?_ (star_barycentricDenPoly_eval _ σ hmem hs hw z)
  rw [barycentricNumPoly_eq_barycentricDenPoly_mul]
  exact star_barycentricDenPoly_eval _ σ hmem hs (fun j ↦ by simp [hw j, hf j]) z

/-- Conjugate-paired `(s, w, f)` with `s` injective on `activeSupport w` preserves real symmetry
of `barycentricReval (activeSupport w) s w f`. -/
theorem isRealSymmetric_barycentricReval {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) {s w f : ι → ℂ} (hinj : Set.InjOn s (activeSupport w))
    (hs : ∀ j, s (σ j) = star (s j)) (hw : ∀ j, w (σ j) = star (w j))
    (hf : ∀ j, f (σ j) = star (f j)) :
    IsRealSymmetric (barycentricReval (activeSupport w) s w f) := by
  classical
  intro z
  rw [barycentricReval_activeSupport_eq_barycentricPolyQuot hinj,
    barycentricReval_activeSupport_eq_barycentricPolyQuot hinj]
  exact isRealSymmetric_barycentricPolyQuot σ hs hw hf z

/-- Conjugate-paired pole-free barycentric approximants belong to `Complex.RealDiskAlgebra`. -/
theorem barycentricDiskAlgebra_mem_realDiskAlgebra {m : ℕ} (σ : Equiv.Perm (Fin m))
    {s w f : Fin m → ℂ} (hpole : ¬ HasBadPoleInClosedDisk s w)
    (hs : ∀ j, s (σ j) = star (s j)) (hw : ∀ j, w (σ j) = star (w j))
    (hf : ∀ j, f (σ j) = star (f j)) :
    barycentricDiskAlgebra s w f hpole ∈ Complex.RealDiskAlgebra := by
  rw [Complex.mem_realDiskAlgebra_iff, Complex.isDiskSchwarzSymmetric_iff]
  apply Subtype.ext; ext z
  rw [Complex.coe_diskSchwarzSymm_apply, coe_barycentricDiskAlgebra_apply,
    coe_barycentricDiskAlgebra_apply]
  simpa [RCLike.star_def] using
    (congrArg star (isRealSymmetric_barycentricPolyQuot σ hs hw hf z.1)).symm

private noncomputable def sbFn (z : ℂ) : ℂ := z ^ 3 - z
private noncomputable def sbTheta0 : Fin 2 → ℝ := ![0, Real.pi]
private noncomputable def sbTheta1 : Fin 3 → ℝ := ![0, Real.pi / 2, Real.pi]
private noncomputable def sbS1 : Fin 3 → ℂ := ![1, Complex.I, (-1 : ℂ)]
private noncomputable def sbX1 : Fin 3 → ℂ := fun i ↦ circleSampleGrid sbTheta1 1 (i, 0)
private noncomputable def sbOmega : ℂ :=
  ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I

private lemma circleNode_sbTheta1 : circleNode sbTheta1 = sbS1 := by
  ext j; fin_cases j <;>
    simp [circleNode_def, sbTheta1, sbS1, Complex.exp_pi_div_two_mul_I, Complex.exp_pi_mul_I]

private lemma exp_three_pi_div_two_mul_I :
    Complex.exp ((3 * Real.pi / 2 : ℂ) * Complex.I) = -Complex.I := by
  rw [show (3 * Real.pi / 2 : ℂ) * Complex.I = (Real.pi : ℂ) * Complex.I +
      (Real.pi / 2 : ℂ) * Complex.I by ring,
    Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]; ring

private lemma exp_two_mul_add_one_pi (n : ℕ) :
    Complex.exp (((2 * n + 1 : ℕ) : ℂ) * Real.pi * Complex.I) = -1 := by
  induction n with
  | zero => simp [Complex.exp_pi_mul_I]
  | succ n ih =>
    rw [show (((2 * (n + 1) + 1 : ℕ) : ℂ) * Real.pi * Complex.I) =
        2 * Real.pi * Complex.I + (((2 * n + 1 : ℕ) : ℂ) * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul, ih]

private lemma sb_greedy_residual :
    (∀ ik : Fin 2 × Fin 3, ‖sbFn (circleSampleGrid sbTheta0 3 ik)‖ ≤ 2) ∧
      (∀ ik : Fin 2 × Fin 3, ‖sbFn (circleSampleGrid sbTheta0 3 ik)‖ = 2 ↔
        circleSampleGrid sbTheta0 3 ik = Complex.I ∨
          circleSampleGrid sbTheta0 3 ik = -Complex.I) ∧
      circleSampleGrid sbTheta0 3 (0, 1) = Complex.I := by
  have hpi32 := exp_three_pi_div_two_mul_I
  have hang : ∀ i : Fin 2, ∀ k : Fin 3, circleSampleAngle sbTheta0 3 (i, k) =
      ((i.1 : ℝ) + ((k.1 : ℝ) + 1) / 4) * Real.pi := fun i k ↦ by
    fin_cases i <;> fin_cases k <;>
      simp [circleSampleAngle_def, circleArcGap_def, circleArcUpper_def, sbTheta0] <;> ring
  have h01 : circleSampleGrid sbTheta0 3 (0, 1) = Complex.I := by
    rw [circleSampleGrid_def, hang 0 1]; simp only [Fin.val_zero, Fin.val_one]
    convert Complex.exp_pi_div_two_mul_I using 2; push_cast; ring
  have h11 : circleSampleGrid sbTheta0 3 (1, 1) = -Complex.I := by
    rw [circleSampleGrid_def, hang 1 1]; simp only [Fin.val_one]
    convert hpi32 using 2; push_cast; ring
  have hI : ‖sbFn Complex.I‖ = 2 := by
    rw [show sbFn Complex.I = -2 * Complex.I by
      apply Complex.ext <;> simp [sbFn, pow_three]; ring]; simp
  have hnI : ‖sbFn (-Complex.I)‖ = 2 := by
    rw [show sbFn (-Complex.I) = 2 * Complex.I by
      apply Complex.ext <;> simp [sbFn, pow_three]; ring]; simp
  have hother : ∀ ik : Fin 2 × Fin 3, ik ≠ (0, 1) → ik ≠ (1, 1) →
      ‖sbFn (circleSampleGrid sbTheta0 3 ik)‖ < 2 := fun ⟨i, k⟩ h0 h1 ↦ by
    have hz : ‖circleSampleGrid sbTheta0 3 (i, k)‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (circleSampleGrid_mem_sphere _ _ _)
    have hpow4 : (circleSampleGrid sbTheta0 3 (i, k)) ^ 4 = -1 := by
      rw [circleSampleGrid_def, ← Complex.exp_nat_mul, hang]
      fin_cases i <;> fin_cases k <;>
        [skip; exact absurd rfl h0; skip; skip; exact absurd rfl h1; skip]
      · convert exp_two_mul_add_one_pi 0 using 2; push_cast; ring
      · convert exp_two_mul_add_one_pi 1 using 2; push_cast; ring
      · convert exp_two_mul_add_one_pi 2 using 2; push_cast; ring
      · convert exp_two_mul_add_one_pi 3 using 2; push_cast; ring
    have hsq : (circleSampleGrid sbTheta0 3 (i, k)) ^ 2 = Complex.I ∨
        (circleSampleGrid sbTheta0 3 (i, k)) ^ 2 = -Complex.I := by
      rcases mul_eq_zero.mp (show ((circleSampleGrid sbTheta0 3 (i, k)) ^ 2 - Complex.I) *
          ((circleSampleGrid sbTheta0 3 (i, k)) ^ 2 + Complex.I) = 0 by
        rw [show ((circleSampleGrid sbTheta0 3 (i, k)) ^ 2 - Complex.I) *
            ((circleSampleGrid sbTheta0 3 (i, k)) ^ 2 + Complex.I) =
            (circleSampleGrid sbTheta0 3 (i, k)) ^ 4 - Complex.I ^ 2 by ring,
          hpow4, Complex.I_sq]; norm_num) with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    rw [show sbFn (circleSampleGrid sbTheta0 3 (i, k)) =
        circleSampleGrid sbTheta0 3 (i, k) * (circleSampleGrid sbTheta0 3 (i, k) ^ 2 - 1) by
      dsimp [sbFn]; ring, norm_mul, hz, one_mul]
    have hsq2 : ‖circleSampleGrid sbTheta0 3 (i, k) ^ 2 - 1‖ ^ 2 = 2 := by
      rcases hsq with h | h <;> rw [h, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] <;>
        norm_num
    nlinarith [norm_nonneg (circleSampleGrid sbTheta0 3 (i, k) ^ 2 - 1)]
  refine ⟨fun ik ↦ ?_, fun ik ↦ ⟨fun heq ↦ ?_, fun hor ↦ ?_⟩, h01⟩
  · by_cases h1 : ik = (0, 1); · rw [h1, h01, hI]
    · by_cases h2 : ik = (1, 1); · rw [h2, h11, hnI]
      · exact (hother ik h1 h2).le
  · by_cases h1 : ik = (0, 1); · exact Or.inl (h1 ▸ h01)
    · by_cases h2 : ik = (1, 1); · exact Or.inr (h2 ▸ h11)
      · exact absurd heq (hother ik h1 h2).ne
  · rcases hor with h | h <;> rw [h] <;> [exact hI; exact hnI]

private lemma sbX1_vals :
    sbX1 0 = sbOmega ∧ sbX1 1 = Complex.I * sbOmega ∧ sbX1 2 = -Complex.I := by
  have hexp : Complex.exp ((Real.pi / 4 : ℂ) * Complex.I) = sbOmega := by
    rw [show (Real.pi / 4 : ℂ) * Complex.I = (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]; rfl
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [sbX1]; rw [circleSampleGrid_def]
    rw [show circleSampleAngle sbTheta1 1 (0, 0) = Real.pi / 4 by
      simp [circleSampleAngle_def, circleArcGap_def, sbTheta1]; ring]
    convert hexp using 2; push_cast; ring
  · dsimp only [sbX1]; rw [circleSampleGrid_def]
    rw [show circleSampleAngle sbTheta1 1 (1, 0) = 3 * Real.pi / 4 by
      simp [circleSampleAngle_def, circleArcGap_def, sbTheta1]; ring,
      show ((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I =
        (Real.pi / 2 : ℂ) * Complex.I + (Real.pi / 4 : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_div_two_mul_I, hexp]
  · dsimp only [sbX1]; rw [circleSampleGrid_def]
    rw [show circleSampleAngle sbTheta1 1 (2, 0) = 3 * Real.pi / 2 by
      simp [circleSampleAngle_def, circleArcGap_def, circleArcUpper_def, sbTheta1]; ring]
    convert exp_three_pi_div_two_mul_I using 2; push_cast; ring

private lemma sbOmega_sq : sbOmega ^ 2 = Complex.I := by
  apply Complex.ext <;> simp [sbOmega, sq]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num

private lemma sb_loewner_entry (i j : Fin 3) :
    barycentricLoewnerMatrix sbX1 (sbFn ∘ sbX1) sbS1 (sbFn ∘ sbS1) i j =
      sbX1 i ^ 2 + sbX1 i * sbS1 j + sbS1 j ^ 2 - 1 := by
  have hne : sbX1 i ≠ sbS1 j := by
    rcases sbX1_vals with ⟨hx0, hx1, hx2⟩
    have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    fin_cases i <;> fin_cases j <;> intro h <;>
      have hre := congrArg Complex.re h <;> have him := congrArg Complex.im h <;>
      simp [hx0, hx1, hx2, sbOmega, sbS1] at hre him; linarith
  rw [barycentricLoewnerMatrix_apply]; dsimp only [Function.comp_apply, sbFn]
  rw [show (sbX1 i ^ 3 - sbX1 i) - (sbS1 j ^ 3 - sbS1 j) =
      (sbX1 i - sbS1 j) * (sbX1 i ^ 2 + sbX1 i * sbS1 j + sbS1 j ^ 2 - 1) by ring,
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr hne)]

private lemma sbA_mulVec (v : Fin 3 → ℂ) :
    let A := barycentricLoewnerMatrix sbX1 (sbFn ∘ sbX1) sbS1 (sbFn ∘ sbS1)
    (A *ᵥ v) 0 = (Complex.I + sbOmega) * v 0 + (Complex.I + Complex.I * sbOmega - 2) * v 1 +
        (Complex.I - sbOmega) * v 2 ∧
      (A *ᵥ v) 1 = (-Complex.I + Complex.I * sbOmega) * v 0 + (-Complex.I - sbOmega - 2) * v 1 +
        (-Complex.I - Complex.I * sbOmega) * v 2 ∧
      (A *ᵥ v) 2 = (-1 - Complex.I) * v 0 + (-2) * v 1 + (-1 + Complex.I) * v 2 := by
  rcases sbX1_vals with ⟨hx0, hx1, hx2⟩
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [mulVec, dotProduct, Fin.sum_univ_three]; simp_rw [sb_loewner_entry])
  · rw [hx0]; simp only [sbS1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, sbOmega_sq]; apply Complex.ext <;> simp <;> ring
  · rw [hx1]; simp only [sbS1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [mul_pow, Complex.I_sq, sbOmega_sq]; apply Complex.ext <;> simp <;> ring
  · rw [hx2]; simp only [sbS1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; apply Complex.ext <;> simp <;> ring

private lemma norm_toLp_fin_three_sq (v : Fin 3 → ℂ) : ‖WithLp.toLp 2 v‖ ^ 2 =
    (v 0).re ^ 2 + (v 0).im ^ 2 + (v 1).re ^ 2 + (v 1).im ^ 2 + (v 2).re ^ 2 + (v 2).im ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma sb_loewner_candidate_le :
    minBarycentricLoewnerResidual sbX1 (sbFn ∘ sbX1) sbS1 (sbFn ∘ sbS1) ^ 2 ≤ 30 / 11 := by
  let A := barycentricLoewnerMatrix sbX1 (sbFn ∘ sbX1) sbS1 (sbFn ∘ sbS1)
  let u : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![-2, 1 - Complex.I, -1 + 2 * Complex.I]
  have hu_sq : ‖u‖ ^ 2 = 11 := by rw [norm_toLp_fin_three_sq]; simp; norm_num
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_sq; norm_num at hu_sq
  have hAu_sq : ‖WithLp.toLp 2 (A *ᵥ u.ofLp)‖ ^ 2 = 30 := by
    rcases sbA_mulVec u.ofLp with ⟨h0, h1, h2⟩
    rw [norm_toLp_fin_three_sq, h0, h1, h2]
    simp [u, sbOmega]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hray := minBarycentricLoewnerResidual_le_div_norm sbX1 (sbFn ∘ sbX1) sbS1 (sbFn ∘ sbS1) hu_ne
  have hsq := pow_le_pow_left₀ (minBarycentricLoewnerResidual_nonneg _ _ _ _) hray 2
  rw [div_pow, hAu_sq, hu_sq] at hsq; exact hsq

private lemma sb_loewner_zero_mid_ge {w : Fin 3 → ℂ} (hw_norm : ‖WithLp.toLp 2 w‖ = 1)
    (hw1 : w 1 = 0) :
    5 ≤ ‖WithLp.toLp 2 (barycentricLoewnerMatrix sbX1 (sbFn ∘ sbX1) sbS1 (sbFn ∘ sbS1) *ᵥ w)‖ ^
      2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_lt : Real.sqrt 2 < 3 / 2 := by nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hs2_gt : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hw_sq : (w 0).re ^ 2 + (w 0).im ^ 2 + (w 2).re ^ 2 + (w 2).im ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hw_norm; rw [norm_toLp_fin_three_sq, hw1] at h; simpa using h
  rcases sbA_mulVec w with ⟨h0, h1, h2⟩
  set ar := (w 0).re; set ai := (w 0).im; set br := (w 2).re; set bi := (w 2).im
  have hid : ‖WithLp.toLp 2
      (barycentricLoewnerMatrix sbX1 (sbFn ∘ sbX1) sbS1 (sbFn ∘ sbS1) *ᵥ w)‖ ^ 2 =
      6 * (ar ^ 2 + ai ^ 2 + br ^ 2 + bi ^ 2) - 4 * (Real.sqrt 2 - 1) * (ar * bi - ai * br) := by
    rw [norm_toLp_fin_three_sq, h0, h1, h2, hw1]; simp [sbOmega]; ring_nf; rw [hs2]; ring
  rw [hid, hw_sq]
  nlinarith [sq_nonneg (ar - bi), sq_nonneg (ai + br), sq_nonneg (ar + bi), sq_nonneg (ai - br)]

private lemma sb_isRealSymmetric_forces_param {w : Fin 3 → ℂ} (hw1 : w 1 ≠ 0)
    (hsym : IsRealSymmetric (barycentricPolyQuot (activeSupport w) sbS1 w (sbFn ∘ sbS1))) :
    ∃ α : ℝ, w = w 1 • ![(((α + 1) / 2 : ℝ) : ℂ) * (-1 + Complex.I), 1,
        (((α - 1) / 2 : ℝ) : ℂ) * (1 + Complex.I)] := by
  let c₀ := w 0 / w 1; let c₂ := w 2 / w 1; let w' : Fin 3 → ℂ := ![c₀, 1, c₂]
  have hw_eq : w = w 1 • w' := by ext j; fin_cases j <;> simp [w', c₀, c₂, mul_div_cancel₀ _ hw1]
  let Q₀ : Polynomial ℂ := barycentricDenPoly Finset.univ sbS1 w'
  have hQ₀_eval : ∀ z : ℂ, Q₀.eval z =
      (c₀ + 1 + c₂) * z ^ 2 + ((1 - Complex.I) * c₀ - (1 + Complex.I) * c₂) * z +
        (-Complex.I * c₀ - 1 + Complex.I * c₂) := fun z ↦ by
    rw [show Q₀ = barycentricDenPoly Finset.univ sbS1 w' from rfl, barycentricDenPoly_def,
      Fin.sum_univ_three, show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide,
      show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide,
      show (Finset.univ.erase (2 : Fin 3)) = {0, 1} by decide]
    simp [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2), Finset.prod_pair (by decide :
      (0 : Fin 3) ≠ 2), Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1), w', sbS1]; ring
  have hQ₀_ne : Q₀ ≠ 0 := fun h0 ↦ by
    have hI := hQ₀_eval Complex.I; rw [h0, Polynomial.eval_zero] at hI
    rw [show (c₀ + 1 + c₂) * Complex.I ^ 2 + ((1 - Complex.I) * c₀ - (1 + Complex.I) * c₂) *
        Complex.I + (-Complex.I * c₀ - 1 + Complex.I * c₂) = -2 by
      apply Complex.ext <;> simp <;> ring] at hI; norm_num at hI
  have hP₀_eval : ∀ z : ℂ, (barycentricNumPoly Finset.univ sbS1 w' (sbFn ∘ sbS1)).eval z =
      -2 * Complex.I * (z ^ 2 - 1) := fun z ↦ by
    rw [barycentricNumPoly_def, Fin.sum_univ_three,
      show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide]
    simp [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2), w', sbS1, sbFn, pow_three]; ring
  let R : Polynomial ℝ := Polynomial.C (c₀ + 1 + c₂).re * Polynomial.X ^ 2 +
    Polynomial.C ((1 - Complex.I) * c₀ - (1 + Complex.I) * c₂).re * Polynomial.X +
    Polynomial.C (-Complex.I * c₀ - 1 + Complex.I * c₂).re
  have hR_root : ∀ t : ℝ, t ≠ 1 → t ≠ -1 → Q₀.eval (t : ℂ) ≠ 0 → R.IsRoot t :=
      fun t ht1 htn1 hqt ↦ by
    have hnot : (t : ℂ) ∉ sbS1 '' ↑(Finset.univ : Finset (Fin 3)) := by
      rintro ⟨j, -, hj⟩; fin_cases j
      · exact ht1 (Complex.ofReal_inj.mp (by simpa [sbS1] using hj.symm))
      · have him := congrArg Complex.im hj; simp [sbS1] at him
      · exact htn1 (Complex.ofReal_inj.mp (by simpa [sbS1] using hj.symm))
    have hr_val : barycentricPolyQuot (activeSupport w) sbS1 w (sbFn ∘ sbS1) (t : ℂ) =
        (-2 * Complex.I * ((t : ℂ) ^ 2 - 1)) / Q₀.eval (t : ℂ) := by
      rw [barycentricPolyQuot_eq_barycentricQuot _ _
          (fun ⟨j, _, e⟩ ↦ hnot ⟨j, Finset.mem_univ j, e⟩),
        barycentricQuot_activeSupport, ← barycentricPolyQuot_eq_barycentricQuot _ _ hnot, hw_eq,
        barycentricPolyQuot_smul_weights _ _ hw1, barycentricPolyQuot_def, hP₀_eval]
    have hst : (starRingEnd ℂ) ((-2 * Complex.I * ((t : ℂ) ^ 2 - 1)) / Q₀.eval (t : ℂ)) =
        (-2 * Complex.I * ((t : ℂ) ^ 2 - 1)) / Q₀.eval (t : ℂ) := by
      rw [← hr_val]; simpa [Complex.conj_ofReal] using hsym (t : ℂ)
    rw [map_div₀, show (starRingEnd ℂ) (-2 * Complex.I * ((t : ℂ) ^ 2 - 1)) =
        2 * Complex.I * ((t : ℂ) ^ 2 - 1) by
      rw [map_mul, map_mul, map_neg, map_ofNat, Complex.conj_I, map_sub, map_pow,
        Complex.conj_ofReal, map_one]; ring,
      div_eq_div_iff (by simpa using hqt) hqt] at hst
    have hst_im : 2 * (t * t - 1) * (Q₀.eval (t : ℂ)).re =
        -(2 * (t * t - 1) * (Q₀.eval (t : ℂ)).re) := by
      simpa [Complex.conj_ofReal, Complex.mul_im, Complex.mul_re, pow_two] using
        congrArg Complex.im hst
    have ht2 : (t ^ 2 - 1 : ℝ) ≠ 0 := fun h ↦ by
      rcases mul_eq_zero.mp (show (t - 1) * (t + 1) = 0 by linear_combination h) with h' | h'
      · exact ht1 (sub_eq_zero.mp h')
      · exact htn1 (by linarith)
    rw [Polynomial.IsRoot.def, show R.eval t = (Q₀.eval (t : ℂ)).re by
      rw [hQ₀_eval]; simp [R, Complex.add_re, Complex.mul_re, ← Complex.ofReal_pow]]
    exact (mul_eq_zero.mp (show 4 * (t ^ 2 - 1) * (Q₀.eval (t : ℂ)).re = 0 by
      rw [pow_two]; linarith)).resolve_left (mul_ne_zero (by norm_num) ht2)
  have hbad_fin : ({(1 : ℝ), -1} ∪ {t : ℝ | Q₀.IsRoot (t : ℂ)}).Finite :=
    ((Set.finite_singleton 1).union (Set.finite_singleton (-1))).union
      ((Q₀.roots.finite_toSet.preimage Complex.ofReal_injective.injOn).subset
        fun t ht ↦ (Polynomial.mem_roots hQ₀_ne).mpr ht)
  have hR0 : R = 0 := Polynomial.eq_zero_of_infinite_isRoot R
    ((Set.infinite_univ.sdiff hbad_fin).mono fun t ht ↦ by
      simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or, true_and] at ht
      exact hR_root t ht.1.1 ht.1.2 ht.2)
  have hc2 := congrArg (·.coeff 2) hR0; have hc1 := congrArg (·.coeff 1) hR0
  have hc0 := congrArg (·.coeff 0) hR0
  simp only [R, Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.neg_re, Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im] at hc2 hc1 hc0
  norm_num at hc2 hc1 hc0
  refine ⟨2 * c₂.im + 1, ?_⟩; nth_rw 1 [hw_eq]; congr 1; funext j; fin_cases j
  · exact Complex.ext (by simp [w']; linarith) (by simp [w']; linarith)
  · rfl
  · exact Complex.ext (by simp [w']; linarith) (by simp [w'])

private lemma sb_loewner_param_ge (α : ℝ) :
    let v : Fin 3 → ℂ := ![(((α + 1) / 2 : ℝ) : ℂ) * (-1 + Complex.I), 1,
        (((α - 1) / 2 : ℝ) : ℂ) * (1 + Complex.I)]
    4 * ‖WithLp.toLp 2 v‖ ^ 2 ≤ ‖WithLp.toLp 2
      (barycentricLoewnerMatrix sbX1 (sbFn ∘ sbX1) sbS1 (sbFn ∘ sbS1) *ᵥ v)‖ ^ 2 := by
  intro v
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hv_sq : ‖WithLp.toLp 2 v‖ ^ 2 = α ^ 2 + 2 := by rw [norm_toLp_fin_three_sq]; simp [v]; ring
  rcases sbA_mulVec v with ⟨h0, h1, h2⟩
  have hsum_eq : ‖WithLp.toLp 2
      (barycentricLoewnerMatrix sbX1 (sbFn ∘ sbX1) sbS1 (sbFn ∘ sbS1) *ᵥ v)‖ ^ 2 =
      (4 + 2 * Real.sqrt 2) * (α ^ 2 + 4) := by
    rw [norm_toLp_fin_three_sq, h0, h1, h2]; simp [v, sbOmega]; ring_nf; rw [hs2]; ring
  rw [hv_sq, hsum_eq]; nlinarith [sq_nonneg α]

/-- **Genuine exact-arithmetic real-symmetry breaking witness** for `f z = z ^ 3 - z`:
starting from `![1, -1]` (`θ₀ = ![0, π]`), the maximal residual on `circleSampleGrid θ₀ 3` occurs
uniquely at `{I, -I}` (`‖f - r₀‖ = 2`), so greedy selection of `I` breaks support symmetry
(`θ₁ = ![0, π / 2, π]`, `-I ∉ range (circleNode θ₁)`), and on `s₁ = ![1, I, -1]` with `p = 1`
sample grid `x = circleSampleGrid θ₁ 1`, the exact Loewner minimizer `w₁` produces `r₁` with
`¬ IsRealSymmetric r₁`. -/
theorem exact_arithmetic_symmetry_breaking_witness :
    let f : ℂ → ℂ := fun z ↦ z ^ 3 - z
    let θ₀ : Fin 2 → ℝ := ![0, Real.pi]
    let r₀ : ℂ → ℂ := barycentricPolyQuot (activeSupport circleInitWeights) circleInitNodes
      circleInitWeights (f ∘ circleInitNodes)
    let θ₁ : Fin 3 → ℝ := ![0, Real.pi / 2, Real.pi]
    let s₁ : Fin 3 → ℂ := circleNode θ₁
    let x : Fin 3 → ℂ := fun i ↦ circleSampleGrid θ₁ 1 (i, 0)
    let w₁ : Fin 3 → ℂ := (barycentricLoewnerMinimizer x (f ∘ x) s₁ (f ∘ s₁)).ofLp
    let r₁ : ℂ → ℂ := barycentricPolyQuot (activeSupport w₁) s₁ w₁ (f ∘ s₁)
    IsRealSymmetric f ∧ StrictMono θ₀ ∧ 0 ≤ θ₀ 0 ∧ θ₀ (Fin.last 1) < 2 * Real.pi ∧
      circleNode θ₀ = circleInitNodes ∧ (∀ z : ℂ, r₀ z = 0) ∧
      (∀ ik : Fin 2 × Fin 3, ‖f (circleSampleGrid θ₀ 3 ik) - r₀ (circleSampleGrid θ₀ 3 ik)‖ ≤ 2) ∧
      (∀ ik : Fin 2 × Fin 3, ‖f (circleSampleGrid θ₀ 3 ik) - r₀ (circleSampleGrid θ₀ 3 ik)‖ = 2 ↔
        circleSampleGrid θ₀ 3 ik = Complex.I ∨ circleSampleGrid θ₀ 3 ik = -Complex.I) ∧
      circleSampleGrid θ₀ 3 (0, 1) = Complex.I ∧
      StrictMono θ₁ ∧ 0 ≤ θ₁ 0 ∧ θ₁ (Fin.last 2) < 2 * Real.pi ∧
      s₁ = ![1, Complex.I, (-1 : ℂ)] ∧ (-Complex.I) ∉ Set.range (circleNode θ₁) ∧
      minBarycentricLoewnerResidual x (f ∘ x) s₁ (f ∘ s₁) ^ 2 ≤ 30 / 11 ∧ ¬ IsRealSymmetric r₁ := by
  intro f θ₀ r₀ θ₁ s₁ x w₁ r₁
  have hθ₀ : StrictMono θ₀ := fun i j hij ↦ by
    rw [Fin.lt_def] at hij; fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;> try omega
    simpa [θ₀] using Real.pi_pos
  have hθ₁ : StrictMono θ₁ := fun i j hij ↦ by
    rw [Fin.lt_def] at hij; fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;> try omega
    all_goals simp [θ₁]; linarith [Real.pi_pos]
  have hs0 : circleNode θ₀ = circleInitNodes := by
    ext j; fin_cases j <;> simp [circleNode_def, circleInitNodes_def, θ₀, Complex.exp_pi_mul_I]
  have hr0_eq : ∀ z : ℂ, r₀ z = 0 := fun z ↦ by
    dsimp only [r₀]; rw [activeSupport_circleInitWeights, eval_circleInit]
    simp [f, circleInitNodes_def]; norm_num
  have hnot_negI : (-Complex.I) ∉ Set.range (circleNode θ₁) := by
    rintro ⟨j, hj⟩; change circleNode sbTheta1 j = -Complex.I at hj
    rw [circleNode_sbTheta1] at hj
    fin_cases j <;> have him := congrArg Complex.im hj <;> simp [sbS1] at him; linarith
  have hmin_le : minBarycentricLoewnerResidual x (f ∘ x) s₁ (f ∘ s₁) ^ 2 ≤ 30 / 11 := by
    change minBarycentricLoewnerResidual sbX1 (sbFn ∘ sbX1) (circleNode sbTheta1)
      (sbFn ∘ circleNode sbTheta1) ^ 2 ≤ 30 / 11
    rw [circleNode_sbTheta1]; exact sb_loewner_candidate_le
  have hnot_sym : ¬ IsRealSymmetric r₁ := fun hsym ↦ by
    have hw_sq : ‖WithLp.toLp 2 w₁‖ ^ 2 = 1 := by
      rw [show WithLp.toLp 2 w₁ = barycentricLoewnerMinimizer x (f ∘ x) s₁ (f ∘ s₁) from
        WithLp.toLp_ofLp 2 _, norm_barycentricLoewnerMinimizer, one_pow]
    have hAw_sq : ‖WithLp.toLp 2 (barycentricLoewnerMatrix x (f ∘ x) s₁ (f ∘ s₁) *ᵥ w₁)‖ ^ 2 ≤
        30 / 11 := by rwa [norm_toLp_barycentricLoewnerMatrix_mulVec_minimizer]
    have hfour_le : 4 ≤ ‖WithLp.toLp 2
        (barycentricLoewnerMatrix x (f ∘ x) s₁ (f ∘ s₁) *ᵥ w₁)‖ ^ 2 := by
      change 4 ≤ ‖WithLp.toLp 2 (barycentricLoewnerMatrix sbX1 (sbFn ∘ sbX1)
        (circleNode sbTheta1) (sbFn ∘ circleNode sbTheta1) *ᵥ w₁)‖ ^ 2
      rw [circleNode_sbTheta1]
      by_cases hw1_0 : w₁ 1 = 0
      · exact le_trans (by norm_num) (sb_loewner_zero_mid_ge (show ‖WithLp.toLp 2 w₁‖ = 1 by
          have := congrArg Real.sqrt hw_sq; simpa using this) hw1_0)
      · have hsym' : IsRealSymmetric (barycentricPolyQuot (activeSupport w₁) sbS1 w₁
            (sbFn ∘ sbS1)) := by
          change IsRealSymmetric (barycentricPolyQuot (activeSupport w₁) (circleNode sbTheta1) w₁
            (sbFn ∘ circleNode sbTheta1)) at hsym; rwa [circleNode_sbTheta1] at hsym
        obtain ⟨α, hparam⟩ := sb_isRealSymmetric_forces_param hw1_0 hsym'
        let v : Fin 3 → ℂ := ![(((α + 1) / 2 : ℝ) : ℂ) * (-1 + Complex.I), 1,
          (((α - 1) / 2 : ℝ) : ℂ) * (1 + Complex.I)]
        let A := barycentricLoewnerMatrix sbX1 (sbFn ∘ sbX1) sbS1 (sbFn ∘ sbS1)
        have hAv : A *ᵥ w₁ = w₁ 1 • (A *ᵥ v) := by conv_lhs => rw [hparam]; rw [Matrix.mulVec_smul]
        have h1_eq : ‖w₁ 1‖ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 = 1 := by
          rw [← mul_pow, ← norm_smul]; change ‖WithLp.toLp 2 (w₁ 1 • v)‖ ^ 2 = 1; rwa [← hparam]
        have hAw_eq : ‖WithLp.toLp 2 (A *ᵥ w₁)‖ ^ 2 =
            ‖w₁ 1‖ ^ 2 * ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 := by
          rw [hAv]; change ‖w₁ 1 • WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 = _; rw [norm_smul, mul_pow]
        have hge := sb_loewner_param_ge α; nlinarith [sq_nonneg ‖w₁ 1‖]
    linarith
  refine ⟨fun z ↦ by dsimp only [f]; change starRingEnd ℂ _ = _; simp, hθ₀, by simp [θ₀],
    by simp [θ₀, Real.pi_pos], hs0, hr0_eq, ?_, ?_, sb_greedy_residual.2.2, hθ₁, by simp [θ₁],
    by simp [θ₁, Real.pi_pos], circleNode_sbTheta1, hnot_negI, hmin_le, hnot_sym⟩
  · intro ik; rw [hr0_eq, sub_zero]; exact sb_greedy_residual.1 ik
  · intro ik; rw [hr0_eq, sub_zero]; exact sb_greedy_residual.2.1 ik

end RealSymmetryAndBreaking

end Papers.arxiv_2305_03677
