module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourav Arora, Rajesh Kumar, Youcef Mammeri,
   "Elzaki Transform Based Accelerated Homotopy Perturbation Method for Multi-dimensional
   Smoluchowski's Coagulation and Coupled Coagulation-fragmentation Equations",
   arXiv:2301.03215v1, https://arxiv.org/abs/2301.03215. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2301.03215/README.md.
-/

public import Papers.arxiv_2301_03215.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Coupled Coagulation--Fragmentation Benchmarks and Steady-State Moments (`arXiv:2301.03215v1`)

This module formalizes Section 6.2 of Gourav Arora, Rajesh Kumar, and Youcef Mammeri, *"Elzaki
Transform Based Accelerated Homotopy Perturbation Method for Multi-dimensional Smoluchowski's
Coagulation and Coupled Coagulation-fragmentation Equations"* (`arXiv:2301.03215v1`), under
standard Lean axioms: the analytical zeroth-moment evolution and steady-state criterion for
constant coagulation coupled with linear-selection uniform binary fragmentation, Beta convolution
and upper-tail polynomial-exponential integrals, and the explicit AHPETM iterates $v_0, v_1, v_2$
with steady-state zeroth- and first-moment conservation for both coupled benchmarks.

## Main declarations

- **Moment laws & integral identities**: `binaryBreakageKernel`,
  `integral_ccfeOp_const_binary_linear`, `integral_ccfeOp_eq_zero_of_steady_moment`,
  `setIntegral_sub_pow_mul_pow_Ioo`, `integrableOn_pow_mul_exp_neg_mul_Ioi_shift`,
  `integral_pow_mul_exp_neg_mul_Ioi_of_shift`.
- **First coupled benchmark ($S(x) = x / 2$, $u_0(x) = 4 x \mathrm{e}^{-2 x}$)**:
  `ccfeEx1Selection`, `ccfeEx1Init`, `ccfeTerm_ex1_zero`, `ccfeTerm_ex1_one`, `ccfeTerm_ex1_two`,
  `moment_zero_ccfeEx1Init`, `moment_one_ccfeEx1Init`, `integral_ccfeOp_ccfeEx1Init_eq_zero`,
  `moment_zero_ccfeTerm_ex1_one`, `moment_zero_ccfeTerm_ex1_two`,
  `moment_zero_psiCCFE_ex1_two`, `moment_one_psiCCFE_ex1_two`.
- **Second coupled benchmark ($S(x) = 2 x$, $u_0(x) = 32 x \mathrm{e}^{-4 x}$)**:
  `ccfeEx2Selection`, `ccfeEx2Init`, `ccfeTerm_ex2_zero`, `ccfeTerm_ex2_one`, `ccfeTerm_ex2_two`,
  `moment_zero_ccfeEx2Init`, `moment_one_ccfeEx2Init`, `integral_ccfeOp_ccfeEx2Init_eq_zero`,
  `moment_zero_ccfeTerm_ex2_one`, `moment_zero_ccfeTerm_ex2_two`,
  `moment_zero_psiCCFE_ex2_two`, `moment_one_psiCCFE_ex2_two`.

## Source correspondence

- `files/numerical_implimentation.tex` lines 157--204 (Section 6.2: Examples 6.4 and 6.5, AHPETM
  components $v_0, v_1, v_2$, and Lage steady-state zeroth-moment conservation).

-/

@[expose] public section

namespace Papers.arxiv_2301_03215

open Filter Function MeasureTheory Set

/-! ### 1. Binary Breakage, Analytical Steady-State Moment Law, and Integral Evaluations -/

section CoupledMomentLaws

/-- Uniform binary fragmentation daughter distribution $B(x, y) = 2 / y$. -/
noncomputable def binaryBreakageKernel : ℝ → ℝ → ℝ := fun _ y ↦ 2 / y

/-- Function-level unfolding of `binaryBreakageKernel`. -/
lemma binaryBreakageKernel_def : binaryBreakageKernel = fun _ y ↦ 2 / y := rfl

/-- Pointwise evaluation of `binaryBreakageKernel`. -/
@[simp, grind =]
lemma binaryBreakageKernel_apply (x y : ℝ) : binaryBreakageKernel x y = 2 / y := rfl

private def coupledShearSubEquiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  MeasurableEquiv.prodComm.trans
    ((MeasurableEquiv.shearSubRight ℝ).trans MeasurableEquiv.prodComm)

@[simp] private lemma coupledShearSubEquiv_apply (p : ℝ × ℝ) :
    coupledShearSubEquiv p = (p.1 - p.2, p.2) := rfl

private lemma integrableOn_smoluchowskiOp_constKernel_one {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) :
    IntegrableOn (Coagulation.smoluchowskiOp (Coagulation.constKernel 1) f) (Ioi 0) := by
  let Qpos : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd measurable_fst)
  have hmp : MeasurePreserving coupledShearSubEquiv volume volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]; exact measurePreserving_sub_prod volume volume
  have hpre : coupledShearSubEquiv ⁻¹' Qpos = S := by
    ext ⟨x, y⟩; simp only [Qpos, S, mem_preimage, coupledShearSubEquiv_apply, mem_prod, mem_Ioi,
      mem_ofPred]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1⟩⟩
  have hΦ : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 * f p.2) Qpos := by
    rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]; exact hf.mul_prod hf
  let Ψ : ℝ × ℝ → ℝ := (fun p : ℝ × ℝ ↦ f p.1 * f p.2) ∘ coupledShearSubEquiv
  have hInd : Integrable (S.indicator Ψ) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod ℝ ℝ, integrable_indicator_iff hS, ← hpre]
    exact (hmp.integrableOn_comp_preimage coupledShearSubEquiv.measurableEmbedding).mpr hΦ
  have hgain_eq : EqOn (Coagulation.gainOp (Coagulation.constKernel 1) f)
      (fun x ↦ (1 / 2) * ∫ y, S.indicator Ψ (x, y)) (Ioi 0) := fun x _ ↦ by
    dsimp only; rw [Coagulation.gainOp_apply, show (fun y : ℝ ↦ S.indicator Ψ (x, y)) =
        (Ioo 0 x).indicator (fun y ↦ f (x - y) * f y) from funext fun y ↦ by
      by_cases hy : y ∈ Ioo 0 x
      · have hm : (x, y) ∈ S := ⟨hy.1, hy.2⟩; simp [Ψ, hm, hy]
      · rw [indicator_of_notMem (fun h : (x, y) ∈ S ↦ hy ⟨h.1, h.2⟩), indicator_of_notMem hy],
      integral_indicator measurableSet_Ioo]
    simp
  refine (((hInd.integral_prod_left.const_mul (1 / 2)).integrableOn).congr_fun hgain_eq.symm
    measurableSet_Ioi).sub ?_
  rw [show Coagulation.lossOp (Coagulation.constKernel 1) f = fun x ↦ f x * moment 0 f from
    funext fun _ ↦ by simp [Coagulation.lossOp_apply, Coagulation.lossRate_apply]]
  exact hf.mul_const _

private lemma integrableOn_breakageOp_binary {S f : ℝ → ℝ}
    (hSf : IntegrableOn (fun y ↦ S y * f y) (Ioi 0)) :
    IntegrableOn (breakageOp binaryBreakageKernel S f) (Ioi 0) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let R : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  let K : ℝ × ℝ → ℝ := R.indicator fun p ↦ (2 / p.2) * (S p.2 * f p.2)
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) :=
    ((measurable_const.div measurable_snd).aestronglyMeasurable.mul
      hSf.aestronglyMeasurable.comp_snd).indicator (measurableSet_lt measurable_fst measurable_snd)
  have hK_int : Integrable K (μ.prod μ) := by
    rw [integrable_prod_iff' hK_meas]
    refine ⟨Eventually.of_forall fun y ↦ ?_, (hSf.norm.const_mul 2).congr ?_⟩
    · rw [show (fun x : ℝ ↦ K (x, y)) = (Iio y).indicator (fun _ ↦ (2 / y) * (S y * f y)) from
        funext fun x ↦ by by_cases hxy : x < y <;> simp [K, R, hxy],
        integrable_indicator_iff measurableSet_Iio]
      exact integrableOn_const
        (by rw [Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioi]; simp : μ (Iio y) < ⊤).ne
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [show (fun x : ℝ ↦ ‖K (x, y)‖) = (Iio y).indicator (fun _ ↦ (2 / y) * ‖S y * f y‖) from
        funext fun x ↦ by by_cases hxy : x < y <;> simp [K, R, hxy, abs_of_pos hy],
        integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        Iio_inter_Ioi, setIntegral_const, Real.volume_real_Ioo_of_le hy.le, sub_zero, smul_eq_mul]
      field_simp [hy.ne']
  have hgain_ae : (fun x ↦ ∫ y, K (x, y) ∂μ) =ᵐ[μ] breakageGainOp binaryBreakageKernel S f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [show (fun y : ℝ ↦ K (x, y)) = (Ioi x).indicator (fun y ↦ (2 / y) * S y * f y) from
      funext fun y ↦ by by_cases hxy : x < y <;> simp [K, R, hxy, mul_assoc],
      integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hx.le), breakageGainOp_apply, binaryBreakageKernel_def]
  exact (hK_int.integral_prod_left.congr hgain_ae).sub hSf

/-- Analytical zeroth-moment rate identity for constant coagulation ($K \equiv 1$) coupled with
uniform binary fragmentation ($B(x, y) = 2 / y$) and linear selection $S(x) = \alpha x$:
$\int_0^\infty (\mathcal{C} f)(x)\,\mathrm{d}x = -\frac{1}{2}\mu_0(f)^2 + \alpha \mu_1(f)$. -/
theorem integral_ccfeOp_const_binary_linear (α : ℝ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hxf : IntegrableOn (fun y ↦ y * f y) (Ioi 0)) :
    (∫ x in Ioi (0 : ℝ),
      ccfeOp (Coagulation.constKernel 1) binaryBreakageKernel (fun x ↦ α * x) f x) =
      -(1 / 2) * (moment 0 f) ^ 2 + α * moment 1 f := by
  have heq : (fun y : ℝ ↦ α * y * f y) = fun y ↦ α * (y * f y) := funext fun _ ↦ by ring
  have hSf : IntegrableOn (fun y ↦ α * y * f y) (Ioi 0) := heq ▸ hxf.const_mul α
  rw [ccfeOp_def, integral_add (integrableOn_smoluchowskiOp_constKernel_one hf)
    (integrableOn_breakageOp_binary hSf), integral_smoluchowskiOp_constKernel_one hf,
    binaryBreakageKernel_def, integral_breakageOp_binary hSf, heq, integral_const_mul,
    moment_one_eq]

/-- Steady-state zeroth-moment balance criterion for constant coagulation ($K \equiv 1$) and
linear-selection binary fragmentation ($B(x, y) = 2 / y$, $S(x) = \alpha x$): whenever
$\mu_0(f)^2 = 2 \alpha \mu_1(f)$, the net zeroth-moment rate vanishes identically. -/
theorem integral_ccfeOp_eq_zero_of_steady_moment {α : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hxf : IntegrableOn (fun y ↦ y * f y) (Ioi 0))
    (hsteady : (moment 0 f) ^ 2 = 2 * α * moment 1 f) :
    (∫ x in Ioi (0 : ℝ),
      ccfeOp (Coagulation.constKernel 1) binaryBreakageKernel (fun x ↦ α * x) f x) = 0 := by
  rw [integral_ccfeOp_const_binary_linear α hf hxf]; linarith

private lemma intervalIntegral_sub_pow_mul_pow (m : ℕ) :
    ∀ (n : ℕ) (x : ℝ), (∫ y in (0 : ℝ)..x, (x - y) ^ m * y ^ n) =
      (Nat.factorial m : ℝ) * (Nat.factorial n : ℝ) /
        (Nat.factorial (m + n + 1) : ℝ) * x ^ (m + n + 1) := by
  induction m with
  | zero =>
    intro n x
    simp only [pow_zero, one_mul, zero_add, Nat.factorial_zero, Nat.cast_one, integral_pow,
      zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]
    field_simp [(by positivity : ((n : ℝ) + 1) ≠ 0),
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (Nat.factorial n : ℝ) ≠ 0)]
  | succ m ih =>
    intro n x
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    let F : ℝ → ℝ := fun y ↦ (x - y) ^ (m + 1) * (y ^ (n + 1) / ((n : ℝ) + 1))
    let g₁ : ℝ → ℝ := fun y ↦ -((((m : ℝ) + 1) / ((n : ℝ) + 1)) * ((x - y) ^ m * y ^ (n + 1)))
    let g₂ : ℝ → ℝ := fun y ↦ (x - y) ^ (m + 1) * y ^ n
    have hderiv : ∀ y ∈ uIcc (0 : ℝ) x, HasDerivAt F (g₁ y + g₂ y) y := fun y _ ↦ by
      have hd1 := (hasDerivAt_pow (m + 1) (x - y)).comp y
        ((hasDerivAt_const y x).sub (hasDerivAt_id y))
      refine (hd1.mul ((hasDerivAt_pow (n + 1) y).div_const ((n : ℝ) + 1))).congr_deriv ?_
      simp only [g₁, g₂, Function.comp_apply, Nat.add_sub_cancel]
      push_cast; field_simp [hn1]; ring
    have hg₁ : IntervalIntegrable g₁ volume 0 x := Continuous.intervalIntegrable (by fun_prop) _ _
    have hg₂ : IntervalIntegrable g₂ volume 0 x := Continuous.intervalIntegrable (by fun_prop) _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg₁.add hg₂)
    rw [show F x = 0 by simp [F, zero_pow (Nat.succ_ne_zero m)],
      show F 0 = 0 by simp [F, zero_pow (Nat.succ_ne_zero n)], sub_zero,
      intervalIntegral.integral_add hg₁ hg₂] at hftc
    have hg₁_eval : (∫ y in (0 : ℝ)..x, g₁ y) = -((((m : ℝ) + 1) / ((n : ℝ) + 1)) *
        ∫ y in (0 : ℝ)..x, (x - y) ^ m * y ^ (n + 1)) := by
      simp only [g₁, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
    rw [show (∫ y in (0 : ℝ)..x, (x - y) ^ (m + 1) * y ^ n) =
        (((m : ℝ) + 1) / ((n : ℝ) + 1)) * ∫ y in (0 : ℝ)..x, (x - y) ^ m * y ^ (n + 1) by
      dsimp only [g₂] at hftc; linarith, ih (n + 1),
      show m + (n + 1) + 1 = m + 1 + n + 1 by omega, Nat.factorial_succ m, Nat.factorial_succ n]
    push_cast
    field_simp [hn1, (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1 + n + 1)) :
      (Nat.factorial (m + 1 + n + 1) : ℝ) ≠ 0)]

/-- Exact Beta polynomial convolution identity on $(0, x)$ for $x \ge 0$:
$\int_0^x (x - y)^m y^n\,\mathrm{d}y = \frac{m!\,n!}{(m + n + 1)!}\,x^{m + n + 1}$. -/
theorem setIntegral_sub_pow_mul_pow_Ioo (m n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∫ y in Ioo 0 x, (x - y) ^ m * y ^ n) =
      (Nat.factorial m : ℝ) * (Nat.factorial n : ℝ) /
        (Nat.factorial (m + n + 1) : ℝ) * x ^ (m + n + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx,
    intervalIntegral_sub_pow_mul_pow]

private lemma shift_pow_mul_exp_neg_mul (n : ℕ) (a x z : ℝ) :
    (z + x) ^ n * Real.exp (-(a * (z + x))) =
      Real.exp (-(a * x)) * ∑ r ∈ Finset.range (n + 1),
        ((Nat.choose n r : ℝ) * x ^ (n - r)) * (z ^ r * Real.exp (-(a * z))) := by
  rw [add_pow, show Real.exp (-(a * (z + x))) = Real.exp (-(a * x)) * Real.exp (-(a * z)) by
    rw [← Real.exp_add]; congr 1; ring, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Upper-tail integrability of $y \mapsto y^n \mathrm{e}^{-a y}$ on $(x, \infty)$ for $a > 0$. -/
theorem integrableOn_pow_mul_exp_neg_mul_Ioi_shift (n : ℕ) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦ y ^ n * Real.exp (-(a * y))) (Ioi x) := by
  rw [← (measurePreserving_add_right volume x).integrableOn_comp_preimage
    (MeasurableEquiv.addRight x).measurableEmbedding,
    show (fun z : ℝ ↦ z + x) ⁻¹' Ioi x = Ioi 0 by ext z; simp,
    show ((fun y : ℝ ↦ y ^ n * Real.exp (-(a * y))) ∘ fun z ↦ z + x) = _ from
      funext (shift_pow_mul_exp_neg_mul n a x)]
  exact (integrable_finsetSum (Finset.range (n + 1)) fun r _ ↦
    (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi r ha).const_mul _).const_mul _

/-- Upper-tail polynomial-exponential integral identity on $(x, \infty)$ for $a > 0$:
$\int_x^\infty y^n \mathrm{e}^{-a y}\,\mathrm{d}y = \mathrm{e}^{-a x}
\sum_{r=0}^n \binom{n}{r} x^{n - r} \frac{r!}{a^{r + 1}}$. -/
theorem integral_pow_mul_exp_neg_mul_Ioi_of_shift (n : ℕ) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (∫ y in Ioi x, y ^ n * Real.exp (-(a * y))) =
      Real.exp (-(a * x)) * ∑ r ∈ Finset.range (n + 1),
        (Nat.choose n r : ℝ) * x ^ (n - r) * (Nat.factorial r : ℝ) / a ^ (r + 1) := by
  rw [← (measurePreserving_add_right volume x).setIntegral_preimage_emb
    (MeasurableEquiv.addRight x).measurableEmbedding
    (fun y : ℝ ↦ y ^ n * Real.exp (-(a * y))) (Ioi x),
    show (fun z : ℝ ↦ z + x) ⁻¹' Ioi x = Ioi 0 by ext z; simp,
    show (fun z : ℝ ↦ (z + x) ^ n * Real.exp (-(a * (z + x)))) = _ from
      funext (shift_pow_mul_exp_neg_mul n a x),
    integral_const_mul, integral_finsetSum (Finset.range (n + 1)) fun r _ ↦
      (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi r ha).const_mul _]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi r ha]; ring

end CoupledMomentLaws

/-! ### Polynomial-Exponential Evaluation Helpers -/

section PolyExpEngine

private def poly8 (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℝ) : ℕ → ℝ
  | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃ | 4 => a₄ | 5 => a₅ | 6 => a₆ | 7 => a₇ | _ => 0

private noncomputable def polyExp (a : ℝ) (d : ℕ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  (∑ i ∈ Finset.range d, c i * x ^ i) * Real.exp (-(a * x))

private lemma pow_mul_polyExp_eq (j : ℕ) (a : ℝ) (d : ℕ) (c : ℕ → ℝ) :
    (fun x : ℝ ↦ x ^ j * polyExp a d c x) = fun x ↦
      ∑ i ∈ Finset.range d, c i * (x ^ (j + i) * Real.exp (-(a * x))) := funext fun x ↦ by
  simp only [polyExp, Finset.mul_sum, Finset.sum_mul, pow_add]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integrableOn_pow_mul_polyExp (j : ℕ) {a : ℝ} (ha : 0 < a) (d : ℕ) (c : ℕ → ℝ) :
    IntegrableOn (fun x ↦ x ^ j * polyExp a d c x) (Ioi 0) := by
  rw [pow_mul_polyExp_eq]
  exact integrable_finsetSum (Finset.range d) fun i _ ↦
    (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (j + i) ha).const_mul _

private lemma moment_polyExp (j : ℕ) {a : ℝ} (ha : 0 < a) (d : ℕ) (c : ℕ → ℝ) :
    moment j (polyExp a d c) =
      ∑ i ∈ Finset.range d, c i * (Nat.factorial (j + i) : ℝ) / a ^ (j + i + 1) := by
  rw [moment_apply, pow_mul_polyExp_eq, integral_finsetSum (Finset.range d) fun i _ ↦
    (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (j + i) ha).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi (j + i) ha]; ring

private lemma moment_eq_of_eqOn_polyExp (j : ℕ) (a : ℝ) (ha : 0 < a) (d : ℕ) (c : ℕ → ℝ)
    {f : ℝ → ℝ} (hf : EqOn f (polyExp a d c) (Ioi 0)) :
    moment j f = ∑ i ∈ Finset.range d, c i * (Nat.factorial (j + i) : ℝ) / a ^ (j + i + 1) := by
  rw [show moment j f = moment j (polyExp a d c) from
    setIntegral_congr_fun measurableSet_Ioi fun _ hx ↦ by rw [hf hx], moment_polyExp j ha d c]

private lemma smoluchowskiOp_congr_Ioi {K : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
    (h : EqOn f g (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    Coagulation.smoluchowskiOp K f x = Coagulation.smoluchowskiOp K g x := by
  simp only [Coagulation.smoluchowskiOp_apply, Coagulation.gainOp_apply,
    Coagulation.lossOp_apply, Coagulation.lossRate_apply]
  rw [setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ by rw [h (sub_pos.mpr hy.2), h hy.1],
    setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by rw [h hy], h hx]

private lemma breakageOp_congr_Ioi {B : ℝ → ℝ → ℝ} {S f g : ℝ → ℝ}
    (h : EqOn f g (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    breakageOp B S f x = breakageOp B S g x := by
  simp only [breakageOp_apply, breakageGainOp_apply, breakageLossOp_apply]
  rw [setIntegral_congr_fun measurableSet_Ioi fun y (hy : x < y) ↦ by rw [h (hx.trans hy)], h hx]

private lemma smoluchowskiOp_constKernel_one_polyExp {a : ℝ} (ha : 0 < a) (d : ℕ) (c : ℕ → ℝ)
    {x : ℝ} (hx : 0 ≤ x) :
    Coagulation.smoluchowskiOp (Coagulation.constKernel 1) (polyExp a d c) x =
      Real.exp (-(a * x)) *
        ((1 / 2) * (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
            c i * c j * ((Nat.factorial i : ℝ) * (Nat.factorial j : ℝ) /
              (Nat.factorial (i + j + 1) : ℝ)) * x ^ (i + j + 1)) -
          (∑ i ∈ Finset.range d, c i * x ^ i) *
            (∑ j ∈ Finset.range d, c j * (Nat.factorial j : ℝ) / a ^ (j + 1))) := by
  simp only [Coagulation.smoluchowskiOp_apply, Coagulation.gainOp_apply,
    Coagulation.lossOp_apply, Coagulation.lossRate_apply, Coagulation.constKernel_apply, one_mul]
  have hconv : (fun y : ℝ ↦ polyExp a d c (x - y) * polyExp a d c y) = fun y ↦
      Real.exp (-(a * x)) * ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
        (c i * c j) * ((x - y) ^ i * y ^ j) := funext fun y ↦ by
    simp only [polyExp]
    rw [show ((∑ i ∈ Finset.range d, c i * (x - y) ^ i) * Real.exp (-(a * (x - y)))) *
        ((∑ j ∈ Finset.range d, c j * y ^ j) * Real.exp (-(a * y))) =
        (Real.exp (-(a * (x - y))) * Real.exp (-(a * y))) *
          ((∑ i ∈ Finset.range d, c i * (x - y) ^ i) *
            (∑ j ∈ Finset.range d, c j * y ^ j)) by ring,
      show Real.exp (-(a * (x - y))) * Real.exp (-(a * y)) = Real.exp (-(a * x)) by
        rw [← Real.exp_add]; congr 1; ring, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hconv, integral_const_mul, integral_finsetSum (Finset.range d) fun i _ ↦
    ((by fun_prop : Continuous _).integrableOn_Icc).mono_set Ioo_subset_Icc_self,
    show (∫ y in Ioi (0 : ℝ), polyExp a d c y) =
      ∑ j ∈ Finset.range d, c j * (Nat.factorial j : ℝ) / a ^ (j + 1) by
      simpa [moment_zero_eq] using moment_polyExp 0 ha d c,
    show (∑ i ∈ Finset.range d, ∫ y in Ioo 0 x,
        ∑ j ∈ Finset.range d, (c i * c j) * ((x - y) ^ i * y ^ j)) =
      ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
        c i * c j * ((Nat.factorial i : ℝ) * (Nat.factorial j : ℝ) /
          (Nat.factorial (i + j + 1) : ℝ)) * x ^ (i + j + 1) by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum (Finset.range d) fun j _ ↦
        ((by fun_prop : Continuous _).integrableOn_Icc).mono_set Ioo_subset_Icc_self]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, setIntegral_sub_pow_mul_pow_Ioo i j hx]; ring]
  simp only [polyExp]; ring

private lemma breakageOp_binary_linear_polyExp (α : ℝ) {a : ℝ} (ha : 0 < a) (d : ℕ) (c : ℕ → ℝ)
    {x : ℝ} (hx : 0 < x) :
    breakageOp binaryBreakageKernel (fun y ↦ α * y) (polyExp a d c) x =
      Real.exp (-(a * x)) *
        ((2 * α) * (∑ i ∈ Finset.range d, c i * ∑ r ∈ Finset.range (i + 1),
            (Nat.choose i r : ℝ) * x ^ (i - r) * (Nat.factorial r : ℝ) / a ^ (r + 1)) -
          α * x * ∑ i ∈ Finset.range d, c i * x ^ i) := by
  simp only [breakageOp_apply, breakageGainOp_apply, breakageLossOp_apply,
    binaryBreakageKernel_apply]
  have hcongr : EqOn (fun y : ℝ ↦ 2 / y * (α * y) * polyExp a d c y)
      (fun y ↦ (2 * α) * ∑ i ∈ Finset.range d, c i * (y ^ i * Real.exp (-(a * y)))) (Ioi x) :=
    fun y (hy : x < y) ↦ by
      dsimp only; rw [show 2 / y * (α * y) = 2 * α by field_simp [(hx.trans hy).ne']]
      simp only [polyExp, Finset.sum_mul]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_finsetSum (Finset.range d) fun i _ ↦
      (integrableOn_pow_mul_exp_neg_mul_Ioi_shift i ha x).const_mul _,
    show (∑ i ∈ Finset.range d, ∫ y in Ioi x, c i * (y ^ i * Real.exp (-(a * y)))) =
      Real.exp (-(a * x)) * ∑ i ∈ Finset.range d, c i * ∑ r ∈ Finset.range (i + 1),
        (Nat.choose i r : ℝ) * x ^ (i - r) * (Nat.factorial r : ℝ) / a ^ (r + 1) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi_of_shift i ha x]; ring]
  simp only [polyExp]; ring

private lemma volterraIntegral_const (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ElzakiTransform.volterraIntegral (fun _ ↦ c) t = t * c := by
  rw [ElzakiTransform.volterraIntegral_eq_intervalIntegral _ ht,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]

private lemma volterraIntegral_linear_quad (a b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ElzakiTransform.volterraIntegral (fun s ↦ a * s + b * s ^ 2) t =
      a * (t ^ 2 / 2) + b * (t ^ 3 / 3) := by
  rw [ElzakiTransform.volterraIntegral_eq_intervalIntegral _ ht,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 t)
      (Continuous.intervalIntegrable (by fun_prop) 0 t),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow]
  norm_num

private lemma ccfeTerm_two_of_poly4 {S u₀ : ℝ → ℝ} {α a c₀ b₀ b₁ b₂ b₃ A B x t : ℝ}
    (hx : 0 < x) (ht : 0 ≤ t) (hsel : S = fun y ↦ α * y)
    (hu₀ : u₀ = polyExp a 2 (poly8 0 c₀ 0 0 0 0 0 0))
    (hv₁ : ∀ {s : ℝ}, 0 ≤ s → EqOn (fun y ↦ ccfeTerm (Coagulation.constKernel 1)
        binaryBreakageKernel S u₀ 1 y s)
      (polyExp a 4 (poly8 (b₀ * s) (b₁ * s) (b₂ * s) (b₃ * s) 0 0 0 0)) (Ioi 0))
    (hAB : ∀ s : ℝ, Coagulation.smoluchowskiOp (Coagulation.constKernel 1)
          (polyExp a 4 (poly8 (b₀ * s) (c₀ + b₁ * s) (b₂ * s) (b₃ * s) 0 0 0 0)) x -
        Coagulation.smoluchowskiOp (Coagulation.constKernel 1)
          (polyExp a 2 (poly8 0 c₀ 0 0 0 0 0 0)) x +
        breakageOp binaryBreakageKernel (fun y ↦ α * y)
          (polyExp a 4 (poly8 (b₀ * s) (b₁ * s) (b₂ * s) (b₃ * s) 0 0 0 0)) x =
      A * s + B * s ^ 2) :
    ccfeTerm (Coagulation.constKernel 1) binaryBreakageKernel S u₀ 2 x t =
      A * (t ^ 2 / 2) + B * (t ^ 3 / 3) := by
  rw [ccfeTerm_succ, accelHePoly_succ_eq_sub, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Pi.sub_apply, Pi.add_apply, ccfeTerm_zero]
  have h01 : ∀ {s : ℝ}, 0 ≤ s → EqOn (fun y ↦ u₀ y + ccfeTerm (Coagulation.constKernel 1)
      binaryBreakageKernel S u₀ 1 y s)
      (polyExp a 4 (poly8 (b₀ * s) (c₀ + b₁ * s) (b₂ * s) (b₃ * s) 0 0 0 0)) (Ioi 0) :=
    fun hs y hy ↦ by
      have hv : ccfeTerm (Coagulation.constKernel 1) binaryBreakageKernel S u₀ 1 y _ = _ :=
        hv₁ hs hy
      dsimp only; rw [hv, hu₀]
      simp only [polyExp, poly8, Finset.sum_range_succ, Finset.sum_range_zero]; ring
  rw [ElzakiTransform.volterraIntegral_apply]
  refine (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_).trans
    (volterraIntegral_linear_quad A B ht)
  rw [smoluchowskiOp_congr_Ioi (h01 hs.1.le) hx,
    smoluchowskiOp_congr_Ioi (fun _ _ ↦ congrFun hu₀ _) hx,
    breakageOp_congr_Ioi (hv₁ hs.1.le) hx, hsel, hAB s]

end PolyExpEngine

/-! ### 2. First Coupled Benchmark ($S(x) = x / 2$, $u_0(x) = 4 x \mathrm{e}^{-2 x}$) -/

section FirstCoupledBenchmark

/-- Linear breakage selection rate $S(x) = x / 2$ for the first coupled benchmark. -/
noncomputable def ccfeEx1Selection (x : ℝ) : ℝ := x / 2

/-- Function-level unfolding of `ccfeEx1Selection`. -/
lemma ccfeEx1Selection_def : ccfeEx1Selection = fun x ↦ x / 2 := rfl

/-- Pointwise evaluation of `ccfeEx1Selection`. -/
@[simp, grind =] lemma ccfeEx1Selection_apply (x : ℝ) : ccfeEx1Selection x = x / 2 := rfl

/-- Initial particle density $u_0(x) = 4 x \mathrm{e}^{-2 x}$ for the first coupled benchmark. -/
noncomputable def ccfeEx1Init (x : ℝ) : ℝ := 4 * x * Real.exp (-2 * x)

/-- Function-level unfolding of `ccfeEx1Init`. -/
lemma ccfeEx1Init_def : ccfeEx1Init = fun x ↦ 4 * x * Real.exp (-2 * x) := rfl

/-- Pointwise evaluation of `ccfeEx1Init`. -/
@[simp, grind =] lemma ccfeEx1Init_apply (x : ℝ) : ccfeEx1Init x = 4 * x * Real.exp (-2 * x) := rfl

private lemma ccfeEx1Init_eq_polyExp : ccfeEx1Init = polyExp 2 2 (poly8 0 4 0 0 0 0 0 0) := by
  ext x; simp only [ccfeEx1Init_apply, polyExp, poly8, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [show Real.exp (-(2 * x)) = Real.exp (-2 * x) from congrArg Real.exp (by ring)]; ring

/-- Zeroth AHPETM component $v_0(x, t) = 4 x \mathrm{e}^{-2 x}$ for the first coupled benchmark. -/
theorem ccfeTerm_ex1_zero (x t : ℝ) :
    ccfeTerm (Coagulation.constKernel 1) binaryBreakageKernel
      ccfeEx1Selection ccfeEx1Init 0 x t = 4 * x * Real.exp (-2 * x) := by simp

/-- First AHPETM component $v_1(x, t) = \frac{1}{3} t \mathrm{e}^{-2 x} (4 x^3 - 6 x^2 - 6 x + 3)$
for $x > 0$ and $t \ge 0$. -/
theorem ccfeTerm_ex1_one {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    ccfeTerm (Coagulation.constKernel 1) binaryBreakageKernel
      ccfeEx1Selection ccfeEx1Init 1 x t =
      (1 / 3) * t * Real.exp (-2 * x) * (4 * x ^ 3 - 6 * x ^ 2 - 6 * x + 3) := by
  have hsel : ccfeEx1Selection = fun y ↦ (1 / 2 : ℝ) * y := funext fun y ↦ by
    simp [ccfeEx1Selection_apply]; ring
  rw [ccfeTerm_succ, accelHePoly_zero]; simp only [ccfeTerm_zero, hsel, ccfeEx1Init_eq_polyExp]
  rw [smoluchowskiOp_constKernel_one_polyExp (by norm_num) 2 _ hx.le,
    breakageOp_binary_linear_polyExp (1 / 2) (by norm_num) 2 _ hx, volterraIntegral_const _ ht,
    show Real.exp (-(2 * x)) = Real.exp (-2 * x) from congrArg Real.exp (by ring)]
  simp only [poly8, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial, Nat.choose]; ring

private lemma ccfeTerm_ex1_one_eqOn {t : ℝ} (ht : 0 ≤ t) :
    EqOn (fun x ↦ ccfeTerm (Coagulation.constKernel 1) binaryBreakageKernel
      ccfeEx1Selection ccfeEx1Init 1 x t)
      (polyExp 2 4 (poly8 (1 * t) (-2 * t) (-2 * t) ((4 / 3) * t) 0 0 0 0)) (Ioi 0) :=
  fun x hx ↦ by
    dsimp only; rw [ccfeTerm_ex1_one hx ht, polyExp,
      show Real.exp (-(2 * x)) = Real.exp (-2 * x) from congrArg Real.exp (by ring)]
    simp only [poly8, Finset.sum_range_succ, Finset.sum_range_zero]; ring

/-- Second AHPETM component $v_2(x, t)$ for the first coupled benchmark on $x > 0$, $t \ge 0$. -/
theorem ccfeTerm_ex1_two {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    ccfeTerm (Coagulation.constKernel 1) binaryBreakageKernel
      ccfeEx1Selection ccfeEx1Init 2 x t =
      (1 / 3780) * (t ^ 2 * Real.exp (-2 * x) *
        (8 * t * x ^ 7 - 56 * t * x ^ 6 - 84 * t * x ^ 5 + 840 * t * x ^ 4 -
          420 * t * x ^ 3 - 1260 * t * x ^ 2 + 630 * t * x +
          504 * x ^ 5 - 2520 * x ^ 4 - 1890 * x ^ 3 + 9450 * x ^ 2 + 945 * x - 1890)) := by
  have hsel : ccfeEx1Selection = fun y ↦ (1 / 2 : ℝ) * y := funext fun y ↦ by
    simp [ccfeEx1Selection_apply]; ring
  rw [ccfeTerm_two_of_poly4 hx ht hsel ccfeEx1Init_eq_polyExp (fun hs ↦ ccfeTerm_ex1_one_eqOn hs)
    (A := Real.exp (-2 * x) * ((4 / 15) * x ^ 5 - (4 / 3) * x ^ 4 - x ^ 3 + 5 * x ^ 2 +
      (1 / 2) * x - 1))
    (B := Real.exp (-2 * x) * ((2 / 315) * x ^ 7 - (2 / 45) * x ^ 6 - (1 / 15) * x ^ 5 +
      (2 / 3) * x ^ 4 - (1 / 3) * x ^ 3 - x ^ 2 + (1 / 2) * x)) fun s ↦ by
      rw [smoluchowskiOp_constKernel_one_polyExp (by norm_num) 4 _ hx.le,
        smoluchowskiOp_constKernel_one_polyExp (by norm_num) 2 _ hx.le,
        breakageOp_binary_linear_polyExp (1 / 2) (by norm_num) 4 _ hx,
        show Real.exp (-(2 * x)) = Real.exp (-2 * x) from congrArg Real.exp (by ring)]
      simp only [poly8, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [Nat.factorial, Nat.choose]; ring]
  ring

/-- Exact initial total particle number $\mu_0(u_0) = 1$ for the first coupled benchmark. -/
theorem moment_zero_ccfeEx1Init : moment 0 ccfeEx1Init = 1 := by
  rw [ccfeEx1Init_eq_polyExp, moment_polyExp 0 (by norm_num)]
  simp only [poly8, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [Nat.factorial]

/-- Exact initial total mass $\mu_1(u_0) = 1$ for the first coupled benchmark. -/
theorem moment_one_ccfeEx1Init : moment 1 ccfeEx1Init = 1 := by
  rw [ccfeEx1Init_eq_polyExp, moment_polyExp 1 (by norm_num)]
  simp only [poly8, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [Nat.factorial]

/-- Net initial zeroth-moment rate $\int_0^\infty (\mathcal{C} u_0)(x)\,\mathrm{d}x = 0$ for the
first coupled benchmark. -/
theorem integral_ccfeOp_ccfeEx1Init_eq_zero :
    (∫ x in Ioi (0 : ℝ), ccfeOp (Coagulation.constKernel 1) binaryBreakageKernel
      ccfeEx1Selection ccfeEx1Init x) = 0 := by
  rw [show ccfeEx1Selection = fun x ↦ (1 / 2 : ℝ) * x from funext fun x ↦ by
    simp [ccfeEx1Selection_apply]; ring]
  refine integral_ccfeOp_eq_zero_of_steady_moment
    (by rw [ccfeEx1Init_eq_polyExp]; simpa using integrableOn_pow_mul_polyExp 0 (by norm_num) 2 _)
    (by rw [ccfeEx1Init_eq_polyExp]; simpa using integrableOn_pow_mul_polyExp 1 (by norm_num) 2 _)
    ?_
  rw [moment_zero_ccfeEx1Init, moment_one_ccfeEx1Init]; norm_num

private noncomputable def v2Ex1Coeffs (t : ℝ) : ℕ → ℝ :=
  poly8 (-(1890 / 3780) * t ^ 2) ((630 / 3780) * t ^ 3 + (945 / 3780) * t ^ 2)
    (-(1260 / 3780) * t ^ 3 + (9450 / 3780) * t ^ 2)
    (-(420 / 3780) * t ^ 3 - (1890 / 3780) * t ^ 2)
    ((840 / 3780) * t ^ 3 - (2520 / 3780) * t ^ 2)
    (-(84 / 3780) * t ^ 3 + (504 / 3780) * t ^ 2)
    (-(56 / 3780) * t ^ 3) ((8 / 3780) * t ^ 3)

/-- Vanishing zeroth moment $\mu_0(v_1(\cdot, t)) = 0$ for $t \ge 0$ in the first benchmark. -/
theorem moment_zero_ccfeTerm_ex1_one {t : ℝ} (ht : 0 ≤ t) :
    moment 0 (fun x ↦ ccfeTerm (Coagulation.constKernel 1) binaryBreakageKernel
      ccfeEx1Selection ccfeEx1Init 1 x t) = 0 := by
  rw [moment_eq_of_eqOn_polyExp 0 2 (by norm_num) 4 _ (ccfeTerm_ex1_one_eqOn ht)]
  simp only [poly8, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [Nat.factorial]; ring

/-- Vanishing zeroth moment $\mu_0(v_2(\cdot, t)) = 0$ for $t \ge 0$ in the first benchmark. -/
theorem moment_zero_ccfeTerm_ex1_two {t : ℝ} (ht : 0 ≤ t) :
    moment 0 (fun x ↦ ccfeTerm (Coagulation.constKernel 1) binaryBreakageKernel
      ccfeEx1Selection ccfeEx1Init 2 x t) = 0 := by
  rw [moment_eq_of_eqOn_polyExp 0 2 (by norm_num) 8 (v2Ex1Coeffs t) fun x hx ↦ by
    rw [ccfeTerm_ex1_two hx ht, polyExp,
      show Real.exp (-(2 * x)) = Real.exp (-2 * x) from congrArg Real.exp (by ring)]
    simp only [v2Ex1Coeffs, poly8, Finset.sum_range_succ, Finset.sum_range_zero]; ring]
  simp only [v2Ex1Coeffs, poly8, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]; ring

private lemma psiCCFE_ex1_two_eqOn {t : ℝ} (ht : 0 ≤ t) :
    EqOn (fun x ↦ psiCCFE (Coagulation.constKernel 1) binaryBreakageKernel
      ccfeEx1Selection ccfeEx1Init 2 x t)
      (polyExp 2 8 (poly8 (t + v2Ex1Coeffs t 0) (4 - 2 * t + v2Ex1Coeffs t 1)
        (-2 * t + v2Ex1Coeffs t 2) ((4 / 3) * t + v2Ex1Coeffs t 3) (v2Ex1Coeffs t 4)
        (v2Ex1Coeffs t 5) (v2Ex1Coeffs t 6) (v2Ex1Coeffs t 7))) (Ioi 0) := fun x hx ↦ by
  rw [psiCCFE_def]; dsimp only
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    ccfeTerm_ex1_zero, ccfeTerm_ex1_one hx ht, ccfeTerm_ex1_two hx ht, polyExp,
    show Real.exp (-(2 * x)) = Real.exp (-2 * x) from congrArg Real.exp (by ring)]
  simp only [v2Ex1Coeffs, poly8, Finset.sum_range_succ, Finset.sum_range_zero]; ring

/-- Steady-state zeroth moment $\mu_0(\Psi_2^{\mathrm{CCFE}}(\cdot, t)) = 1$ for $t \ge 0$ in the
first coupled benchmark. -/
theorem moment_zero_psiCCFE_ex1_two {t : ℝ} (ht : 0 ≤ t) :
    moment 0 (fun x ↦ psiCCFE (Coagulation.constKernel 1) binaryBreakageKernel
      ccfeEx1Selection ccfeEx1Init 2 x t) = 1 := by
  rw [moment_eq_of_eqOn_polyExp 0 2 (by norm_num) 8 _ (psiCCFE_ex1_two_eqOn ht)]
  simp only [v2Ex1Coeffs, poly8, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]; ring

/-- Steady-state first moment $\mu_1(\Psi_2^{\mathrm{CCFE}}(\cdot, t)) = 1$ for $t \ge 0$ in the
first coupled benchmark. -/
theorem moment_one_psiCCFE_ex1_two {t : ℝ} (ht : 0 ≤ t) :
    moment 1 (fun x ↦ psiCCFE (Coagulation.constKernel 1) binaryBreakageKernel
      ccfeEx1Selection ccfeEx1Init 2 x t) = 1 := by
  rw [moment_eq_of_eqOn_polyExp 1 2 (by norm_num) 8 _ (psiCCFE_ex1_two_eqOn ht)]
  simp only [v2Ex1Coeffs, poly8, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]; ring

end FirstCoupledBenchmark

/-! ### 3. Second Coupled Benchmark ($S(x) = 2 x$, $u_0(x) = 32 x \mathrm{e}^{-4 x}$) -/

section SecondCoupledBenchmark

/-- Linear breakage selection rate $S(x) = 2 x$ for the second coupled benchmark. -/
def ccfeEx2Selection (x : ℝ) : ℝ := 2 * x

/-- Function-level unfolding of `ccfeEx2Selection`. -/
lemma ccfeEx2Selection_def : ccfeEx2Selection = fun x ↦ 2 * x := rfl

/-- Pointwise evaluation of `ccfeEx2Selection`. -/
@[simp, grind =] lemma ccfeEx2Selection_apply (x : ℝ) : ccfeEx2Selection x = 2 * x := rfl

/-- Initial particle density $u_0(x) = 32 x \mathrm{e}^{-4 x}$ for the second coupled benchmark. -/
noncomputable def ccfeEx2Init (x : ℝ) : ℝ := 32 * x * Real.exp (-4 * x)

/-- Function-level unfolding of `ccfeEx2Init`. -/
lemma ccfeEx2Init_def : ccfeEx2Init = fun x ↦ 32 * x * Real.exp (-4 * x) := rfl

/-- Pointwise evaluation of `ccfeEx2Init`. -/
@[simp, grind =]
lemma ccfeEx2Init_apply (x : ℝ) : ccfeEx2Init x = 32 * x * Real.exp (-4 * x) := rfl

private lemma ccfeEx2Init_eq_polyExp : ccfeEx2Init = polyExp 4 2 (poly8 0 32 0 0 0 0 0 0) := by
  ext x; simp only [ccfeEx2Init_apply, polyExp, poly8, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [show Real.exp (-(4 * x)) = Real.exp (-4 * x) from congrArg Real.exp (by ring)]; ring

/-- Zeroth AHPETM component $v_0(x, t) = 32 x \mathrm{e}^{-4 x}$ for the second coupled
benchmark. -/
theorem ccfeTerm_ex2_zero (x t : ℝ) :
    ccfeTerm (Coagulation.constKernel 1) binaryBreakageKernel
      ccfeEx2Selection ccfeEx2Init 0 x t = 32 * x * Real.exp (-4 * x) := by simp

/-- First AHPETM component
$v_1(x, t) = \frac{8}{3} t \mathrm{e}^{-4 x} (32 x^3 - 24 x^2 - 12 x + 3)$ for $x > 0$ and
$t \ge 0$. -/
theorem ccfeTerm_ex2_one {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    ccfeTerm (Coagulation.constKernel 1) binaryBreakageKernel
      ccfeEx2Selection ccfeEx2Init 1 x t =
      (8 / 3) * t * Real.exp (-4 * x) * (32 * x ^ 3 - 24 * x ^ 2 - 12 * x + 3) := by
  rw [ccfeTerm_succ, accelHePoly_zero]
  simp only [ccfeTerm_zero, ccfeEx2Selection_def, ccfeEx2Init_eq_polyExp]
  rw [smoluchowskiOp_constKernel_one_polyExp (by norm_num) 2 _ hx.le,
    breakageOp_binary_linear_polyExp 2 (by norm_num) 2 _ hx, volterraIntegral_const _ ht,
    show Real.exp (-(4 * x)) = Real.exp (-4 * x) from congrArg Real.exp (by ring)]
  simp only [poly8, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial, Nat.choose]; ring

private lemma ccfeTerm_ex2_one_eqOn {t : ℝ} (ht : 0 ≤ t) :
    EqOn (fun x ↦ ccfeTerm (Coagulation.constKernel 1) binaryBreakageKernel
      ccfeEx2Selection ccfeEx2Init 1 x t)
      (polyExp 4 4 (poly8 (8 * t) (-32 * t) (-64 * t) ((256 / 3) * t) 0 0 0 0)) (Ioi 0) :=
  fun x hx ↦ by
    dsimp only; rw [ccfeTerm_ex2_one hx ht, polyExp,
      show Real.exp (-(4 * x)) = Real.exp (-4 * x) from congrArg Real.exp (by ring)]
    simp only [poly8, Finset.sum_range_succ, Finset.sum_range_zero]; ring

/-- Second AHPETM component $v_2(x, t)$ for the second coupled benchmark on $x > 0$, $t \ge 0$. -/
theorem ccfeTerm_ex2_two {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    ccfeTerm (Coagulation.constKernel 1) binaryBreakageKernel
      ccfeEx2Selection ccfeEx2Init 2 x t =
      (8 / 945) * t ^ 2 * Real.exp (-4 * x) *
        (1024 * t * x ^ 7 - 3584 * t * x ^ 6 - 2688 * t * x ^ 5 + 13440 * t * x ^ 4 -
          3360 * t * x ^ 3 - 5040 * t * x ^ 2 + 1260 * t * x +
          8064 * x ^ 5 - 20160 * x ^ 4 - 7560 * x ^ 3 + 18900 * x ^ 2 + 945 * x - 945) := by
  rw [ccfeTerm_two_of_poly4 hx ht ccfeEx2Selection_def ccfeEx2Init_eq_polyExp
    (fun hs ↦ ccfeTerm_ex2_one_eqOn hs)
    (A := Real.exp (-4 * x) * ((2048 / 15) * x ^ 5 - (1024 / 3) * x ^ 4 - 128 * x ^ 3 +
      320 * x ^ 2 + 16 * x - 16))
    (B := Real.exp (-4 * x) * ((8192 / 315) * x ^ 7 - (4096 / 45) * x ^ 6 - (1024 / 15) * x ^ 5 +
      (1024 / 3) * x ^ 4 - (256 / 3) * x ^ 3 - 128 * x ^ 2 + 32 * x)) fun s ↦ by
      rw [smoluchowskiOp_constKernel_one_polyExp (by norm_num) 4 _ hx.le,
        smoluchowskiOp_constKernel_one_polyExp (by norm_num) 2 _ hx.le,
        breakageOp_binary_linear_polyExp 2 (by norm_num) 4 _ hx,
        show Real.exp (-(4 * x)) = Real.exp (-4 * x) from congrArg Real.exp (by ring)]
      simp only [poly8, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [Nat.factorial, Nat.choose]; ring]
  ring

/-- Exact initial total particle number $\mu_0(u_0) = 2$ for the second coupled benchmark. -/
theorem moment_zero_ccfeEx2Init : moment 0 ccfeEx2Init = 2 := by
  rw [ccfeEx2Init_eq_polyExp, moment_polyExp 0 (by norm_num)]
  simp only [poly8, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [Nat.factorial]

/-- Exact initial total mass $\mu_1(u_0) = 1$ for the second coupled benchmark. -/
theorem moment_one_ccfeEx2Init : moment 1 ccfeEx2Init = 1 := by
  rw [ccfeEx2Init_eq_polyExp, moment_polyExp 1 (by norm_num)]
  simp only [poly8, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [Nat.factorial]

/-- Net initial zeroth-moment rate $\int_0^\infty (\mathcal{C} u_0)(x)\,\mathrm{d}x = 0$ for the
second coupled benchmark. -/
theorem integral_ccfeOp_ccfeEx2Init_eq_zero :
    (∫ x in Ioi (0 : ℝ), ccfeOp (Coagulation.constKernel 1) binaryBreakageKernel
      ccfeEx2Selection ccfeEx2Init x) = 0 := by
  rw [ccfeEx2Selection_def]
  refine integral_ccfeOp_eq_zero_of_steady_moment
    (by rw [ccfeEx2Init_eq_polyExp]; simpa using integrableOn_pow_mul_polyExp 0 (by norm_num) 2 _)
    (by rw [ccfeEx2Init_eq_polyExp]; simpa using integrableOn_pow_mul_polyExp 1 (by norm_num) 2 _)
    ?_
  rw [moment_zero_ccfeEx2Init, moment_one_ccfeEx2Init]; norm_num

private noncomputable def v2Ex2Coeffs (t : ℝ) : ℕ → ℝ :=
  poly8 (-(8 * 945 / 945) * t ^ 2) ((8 * 1260 / 945) * t ^ 3 + (8 * 945 / 945) * t ^ 2)
    (-(8 * 5040 / 945) * t ^ 3 + (8 * 18900 / 945) * t ^ 2)
    (-(8 * 3360 / 945) * t ^ 3 - (8 * 7560 / 945) * t ^ 2)
    ((8 * 13440 / 945) * t ^ 3 - (8 * 20160 / 945) * t ^ 2)
    (-(8 * 2688 / 945) * t ^ 3 + (8 * 8064 / 945) * t ^ 2)
    (-(8 * 3584 / 945) * t ^ 3) ((8 * 1024 / 945) * t ^ 3)

/-- Vanishing zeroth moment $\mu_0(v_1(\cdot, t)) = 0$ for $t \ge 0$ in the second benchmark. -/
theorem moment_zero_ccfeTerm_ex2_one {t : ℝ} (ht : 0 ≤ t) :
    moment 0 (fun x ↦ ccfeTerm (Coagulation.constKernel 1) binaryBreakageKernel
      ccfeEx2Selection ccfeEx2Init 1 x t) = 0 := by
  rw [moment_eq_of_eqOn_polyExp 0 4 (by norm_num) 4 _ (ccfeTerm_ex2_one_eqOn ht)]
  simp only [poly8, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [Nat.factorial]; ring

/-- Vanishing zeroth moment $\mu_0(v_2(\cdot, t)) = 0$ for $t \ge 0$ in the second benchmark. -/
theorem moment_zero_ccfeTerm_ex2_two {t : ℝ} (ht : 0 ≤ t) :
    moment 0 (fun x ↦ ccfeTerm (Coagulation.constKernel 1) binaryBreakageKernel
      ccfeEx2Selection ccfeEx2Init 2 x t) = 0 := by
  rw [moment_eq_of_eqOn_polyExp 0 4 (by norm_num) 8 (v2Ex2Coeffs t) fun x hx ↦ by
    rw [ccfeTerm_ex2_two hx ht, polyExp,
      show Real.exp (-(4 * x)) = Real.exp (-4 * x) from congrArg Real.exp (by ring)]
    simp only [v2Ex2Coeffs, poly8, Finset.sum_range_succ, Finset.sum_range_zero]; ring]
  simp only [v2Ex2Coeffs, poly8, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]; ring

private lemma psiCCFE_ex2_two_eqOn {t : ℝ} (ht : 0 ≤ t) :
    EqOn (fun x ↦ psiCCFE (Coagulation.constKernel 1) binaryBreakageKernel
      ccfeEx2Selection ccfeEx2Init 2 x t)
      (polyExp 4 8 (poly8 (8 * t + v2Ex2Coeffs t 0) (32 - 32 * t + v2Ex2Coeffs t 1)
        (-64 * t + v2Ex2Coeffs t 2) ((256 / 3) * t + v2Ex2Coeffs t 3) (v2Ex2Coeffs t 4)
        (v2Ex2Coeffs t 5) (v2Ex2Coeffs t 6) (v2Ex2Coeffs t 7))) (Ioi 0) := fun x hx ↦ by
  rw [psiCCFE_def]; dsimp only
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    ccfeTerm_ex2_zero, ccfeTerm_ex2_one hx ht, ccfeTerm_ex2_two hx ht, polyExp,
    show Real.exp (-(4 * x)) = Real.exp (-4 * x) from congrArg Real.exp (by ring)]
  simp only [v2Ex2Coeffs, poly8, Finset.sum_range_succ, Finset.sum_range_zero]; ring

/-- Steady-state zeroth moment $\mu_0(\Psi_2^{\mathrm{CCFE}}(\cdot, t)) = 2$ for $t \ge 0$ in the
second coupled benchmark. -/
theorem moment_zero_psiCCFE_ex2_two {t : ℝ} (ht : 0 ≤ t) :
    moment 0 (fun x ↦ psiCCFE (Coagulation.constKernel 1) binaryBreakageKernel
      ccfeEx2Selection ccfeEx2Init 2 x t) = 2 := by
  rw [moment_eq_of_eqOn_polyExp 0 4 (by norm_num) 8 _ (psiCCFE_ex2_two_eqOn ht)]
  simp only [v2Ex2Coeffs, poly8, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]; ring

/-- Steady-state first moment $\mu_1(\Psi_2^{\mathrm{CCFE}}(\cdot, t)) = 1$ for $t \ge 0$ in the
second coupled benchmark. -/
theorem moment_one_psiCCFE_ex2_two {t : ℝ} (ht : 0 ≤ t) :
    moment 1 (fun x ↦ psiCCFE (Coagulation.constKernel 1) binaryBreakageKernel
      ccfeEx2Selection ccfeEx2Init 2 x t) = 1 := by
  rw [moment_eq_of_eqOn_polyExp 1 4 (by norm_num) 8 _ (psiCCFE_ex2_two_eqOn ht)]
  simp only [v2Ex2Coeffs, poly8, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]; ring

end SecondCoupledBenchmark

end Papers.arxiv_2301_03215
