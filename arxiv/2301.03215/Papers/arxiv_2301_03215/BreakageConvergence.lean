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

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2301_03215.Defs
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! # Convergence Analysis for the Pure Breakage Equation (`arXiv:2301.03215v1`)

Banach-space convergence analysis for the pure breakage equation in Section 5.2 and Remark 5.1 of
Gourav Arora, Rajesh Kumar, and Youcef Mammeri (`arXiv:2301.03215v1`), under standard Lean axioms.

## Main declarations
- **Weighted $L^1(0, Y]$ & Banach carrier**: `feWeightedMeasure`, `integral_feWeightedMeasure`,
  `integrable_feWeightedMeasure_iff`, `norm_lp_feWeightedMeasure`, `FEBanach`, `feConst`.
- **Truncated breakage operator & bounds**: `feTruncBreakageOp`, `feTruncBreakageOp_eq_breakageOp`,
  `fe_b1_const_eq`, `integrable_feTruncBreakageOp`, `integral_feTruncBreakageOp_le`,
  `integral_feTruncBreakageOp_le_three`, `feLpCLM`, `norm_feLpCLM_le`, `feBanachCLM`,
  `norm_feBanachCLM_le`.
- **Volterra operator, ODE satisfaction & contraction**: `feExtendTime`, `feVolterra`,
  `norm_feVolterra_le`, `elzakiTransform_volterraIntegral_feExtendTime`, `feTildeL`, `feBanachTerm`,
  `feBanachTrunc`, `feBanachTerm_eq_unaccelerated`, `hasDerivAt_feExtendTime_of_fixedPoint`,
  `fe_ahpetm_convergence_explicit`, `fe_ahpetm_convergence`, `fe_ahpetm_convergence_theorem2`,
  `fe_ahpetm_convergence_theorem2_b4`, `fe_ahpetm_convergence_example`.
- **Errata counterexamples**: `fe_b3_unbounded_vacuous`, `fe_unbounded_selection_not_integrable`,
  `fe_unbounded_breakageOp_not_integrable`, `fe_ee_literal_vartheta_counterexample`.

## Source correspondence
- `files/convergence.tex` lines 71--121 (Section 5.2, Theorem 2 `\label{ee}`, B1--B4):
  `feWeightedMeasure`, `FEBanach`, `feTruncBreakageOp`, `fe_b1_const_eq`, `feLpCLM`, `feBanachCLM`,
  `feVolterra`, `feTildeL`, `hasDerivAt_feExtendTime_of_fixedPoint`, `fe_ahpetm_convergence`,
  `fe_ahpetm_convergence_theorem2`, `fe_ahpetm_convergence_example`.
- `files/convergence.tex` lines 200--202 (Remark 5.1): `feBanachTerm_eq_unaccelerated`.

## Formalization notes
1. **Unbounded half-line in B3 and $S(x) = x^k$ (`files/convergence.tex`, lines 72--75, 89--90)**:
   On $(0, \infty)$, B3 is vacuous (`fe_b3_unbounded_vacuous`), $S(x) = x^k$ ($k \ge 1$) fails to
   preserve $L^1((0, \infty), \mathrm{e}^{\lambda x}\,\mathrm{d}x)$
   (`fe_unbounded_selection_not_integrable`), and $\mathcal{B}$ fails to preserve
   $L^1((0, \infty), \mathrm{e}^{\lambda x}\,\mathrm{d}x)$
   (`fe_unbounded_breakageOp_not_integrable`); truncating to $(0, Y]$ restores boundedness.
2. **Literal $t_0^2$ vs. $t_0$ in B4 (`files/convergence.tex`, lines 83, 91, 95--103)**:
   On $(0, 1]$ with $\lambda = 1/2$, $r = k = 1$, $B(x, y) = 2/y$, $S(x) = x$, $u_0 \equiv 1$,
   $t_0 = 10^{-4}$, B1--B4 hold ($\vartheta_{\mathrm{lit}} = 4 t_0^2 < 1$) yet `\eqref{ee}` fails
   at $m = 1$ (`fe_ee_literal_vartheta_counterexample`). Contraction holds under
   $\vartheta_{\mathrm{FE}} = \frac{2r+1}{r} Y^k t_0 < 1$ (`fe_ahpetm_convergence`). -/

@[expose] public section
namespace Papers.arxiv_2301_03215
open Filter Function MeasureTheory Set Topology

/-! ### 1. Exponentially Weighted $L^1(0, Y]$ and Space-Time Banach Space -/

/-- Exponentially weighted Lebesgue measure $\mathrm{e}^{\lambda x}\,\mathrm{d}x$ on $(0, Y]$. -/
noncomputable def feWeightedMeasure (lam Y : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 Y)).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (lam * x)))
/-- Unfolding of `feWeightedMeasure`. -/
lemma feWeightedMeasure_def (lam Y : ℝ) : feWeightedMeasure lam Y =
    (volume.restrict (Ioc 0 Y)).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (lam * x))) := rfl
private lemma measurable_feDensity (lam : ℝ) :
    Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (lam * x))) :=
  ((measurable_const.mul measurable_id).exp).ennreal_ofReal
private lemma ae_eq_feWeightedMeasure_iff {α : Type*} {lam Y : ℝ} {f g : ℝ → α} :
    (f =ᵐ[feWeightedMeasure lam Y] g) ↔ (f =ᵐ[volume.restrict (Ioc 0 Y)] g) := by
  rw [EventuallyEq, EventuallyEq, feWeightedMeasure_def,
    ae_withDensity_iff (measurable_feDensity _)]
  exact eventually_congr (Eventually.of_forall fun _ ↦
    ⟨fun h ↦ h (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne', fun h _ ↦ h⟩)

/-- Scalar Bochner integral formula against `feWeightedMeasure lam Y`. -/
theorem integral_feWeightedMeasure (lam Y : ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂feWeightedMeasure lam Y) = ∫ x in Ioc 0 Y, Real.exp (lam * x) * f x := by
  rw [feWeightedMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_feDensity lam) (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]

/-- Scalar integrability characterization for `feWeightedMeasure lam Y`. -/
theorem integrable_feWeightedMeasure_iff (lam Y : ℝ) {f : ℝ → ℝ} :
    Integrable f (feWeightedMeasure lam Y) ↔
      IntegrableOn (fun x ↦ Real.exp (lam * x) * f x) (Ioc 0 Y) := by
  rw [feWeightedMeasure_def, integrable_withDensity_iff_integrable_smul'
    (measurable_feDensity lam) (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), IntegrableOn]
  exact integrable_congr (Eventually.of_forall fun _ ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul])

/-- Norm formula $\|u\| = \int_{(0, Y]} \mathrm{e}^{\lambda x} |u(x)|\,\mathrm{d}x$ on $L^1$. -/
theorem norm_lp_feWeightedMeasure (lam Y : ℝ) (u : Lp ℝ 1 (feWeightedMeasure lam Y)) :
    ‖u‖ = ∫ x in Ioc 0 Y, Real.exp (lam * x) * |u x| := by
  rw [L1.norm_eq_integral_norm, integral_feWeightedMeasure]; simp_rw [Real.norm_eq_abs]

/-- Space-time Banach space $C([0, t_0], L^1((0, Y], \mathrm{e}^{\lambda x}\,\mathrm{d}x))$. -/
abbrev FEBanach (lam Y t₀ : ℝ) : Type := C(Icc (0 : ℝ) t₀, Lp ℝ 1 (feWeightedMeasure lam Y))
/-- Time-constant embedding of $u_0$ into `FEBanach lam Y t₀`. -/
noncomputable def feConst (lam Y t₀ : ℝ) (u₀ : Lp ℝ 1 (feWeightedMeasure lam Y)) :
    FEBanach lam Y t₀ := ContinuousMap.const _ u₀
/-- Pointwise evaluation of `feConst`. -/
@[simp, grind =] lemma feConst_apply (lam Y t₀ : ℝ) (u₀ : Lp ℝ 1 (feWeightedMeasure lam Y))
    (t : Icc (0 : ℝ) t₀) : feConst lam Y t₀ u₀ t = u₀ := rfl

/-! ### 2. Truncated Spatial Breakage Operator, Mass Conservation, and Weighted $L^1$ Bounds -/

/-- Truncated pure fragmentation operator on $(0, Y]$. -/
noncomputable def feTruncBreakageOp (Y : ℝ) (B : ℝ → ℝ → ℝ) (S f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ y in Ioc x Y, B x y * S y * f y) - S x * f x
/-- Function-level unfolding of `feTruncBreakageOp`. -/
lemma feTruncBreakageOp_def (Y : ℝ) (B : ℝ → ℝ → ℝ) (S f : ℝ → ℝ) :
    feTruncBreakageOp Y B S f = fun x ↦ (∫ y in Ioc x Y, B x y * S y * f y) - S x * f x := rfl
/-- Pointwise evaluation of `feTruncBreakageOp`. -/
@[simp, grind =] lemma feTruncBreakageOp_apply (Y : ℝ) (B : ℝ → ℝ → ℝ) (S f : ℝ → ℝ) (x : ℝ) :
    feTruncBreakageOp Y B S f x = (∫ y in Ioc x Y, B x y * S y * f y) - S x * f x := rfl
/-- `feTruncBreakageOp` maps the zero density to zero. -/
theorem feTruncBreakageOp_zero (Y : ℝ) (B : ℝ → ℝ → ℝ) (S : ℝ → ℝ) (x : ℝ) :
    feTruncBreakageOp Y B S 0 x = 0 := by simp
/-- Real scalar homogeneity of `feTruncBreakageOp`. -/
theorem feTruncBreakageOp_smul (Y : ℝ) (B : ℝ → ℝ → ℝ) (S : ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    feTruncBreakageOp Y B S (c • f) x = c * feTruncBreakageOp Y B S f x := by
  simp only [feTruncBreakageOp_apply, Pi.smul_apply, smul_eq_mul]
  rw [show (fun y : ℝ ↦ B x y * S y * (c * f y)) = fun y ↦ c * (B x y * S y * f y) from
    funext fun _ ↦ by ring, integral_const_mul]; ring
/-- Additivity of `feTruncBreakageOp` under integrability on $(x, Y]$. -/
theorem feTruncBreakageOp_add {Y : ℝ} {B : ℝ → ℝ → ℝ} {S f g : ℝ → ℝ} {x : ℝ}
    (hf : IntegrableOn (fun y ↦ B x y * S y * f y) (Ioc x Y))
    (hg : IntegrableOn (fun y ↦ B x y * S y * g y) (Ioc x Y)) :
    feTruncBreakageOp Y B S (f + g) x =
      feTruncBreakageOp Y B S f x + feTruncBreakageOp Y B S g x := by
  simp only [feTruncBreakageOp_apply, Pi.add_apply]
  rw [show (fun y : ℝ ↦ B x y * S y * (f y + g y)) = fun y ↦ B x y * S y * f y + B x y * S y * g y
    from funext fun _ ↦ by ring, integral_add hf hg]; ring
/-- Subtraction linearity of `feTruncBreakageOp` under integrability on $(x, Y]$. -/
theorem feTruncBreakageOp_sub {Y : ℝ} {B : ℝ → ℝ → ℝ} {S f g : ℝ → ℝ} {x : ℝ}
    (hf : IntegrableOn (fun y ↦ B x y * S y * f y) (Ioc x Y))
    (hg : IntegrableOn (fun y ↦ B x y * S y * g y) (Ioc x Y)) :
    feTruncBreakageOp Y B S (f - g) x =
      feTruncBreakageOp Y B S f x - feTruncBreakageOp Y B S g x := by
  simp only [feTruncBreakageOp_apply, Pi.sub_apply]
  rw [show (fun y : ℝ ↦ B x y * S y * (f y - g y)) = fun y ↦ B x y * S y * f y - B x y * S y * g y
    from funext fun _ ↦ by ring, integral_sub hf hg]; ring

/-- When $f(y) = 0$ for all $y > Y$, `feTruncBreakageOp Y B S f` agrees with `breakageOp B S f`. -/
theorem feTruncBreakageOp_eq_breakageOp {Y : ℝ} (B : ℝ → ℝ → ℝ) (S : ℝ → ℝ) {f : ℝ → ℝ}
    (hf_supp : ∀ y > Y, f y = 0) (x : ℝ) : feTruncBreakageOp Y B S f x = breakageOp B S f x := by
  rw [feTruncBreakageOp_apply, breakageOp_apply, breakageGainOp_apply, breakageLossOp_apply]
  congr 1; rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  by_cases hxy : x < y
  · by_cases hyY : y ≤ Y
    · rw [indicator_of_mem (⟨hxy, hyY⟩ : y ∈ Ioc x Y), indicator_of_mem hxy]
    · rw [indicator_of_notMem (fun h : y ∈ Ioc x Y ↦ hyY h.2), indicator_of_mem hxy,
        hf_supp y (not_le.mp hyY), mul_zero]
  · rw [indicator_of_notMem (fun h : y ∈ Ioc x Y ↦ hxy h.1), indicator_of_notMem hxy]

private lemma integral_pow_Ioo_zero {m : ℕ} {y : ℝ} (hy : 0 < y) :
    (∫ x in Ioo 0 y, x ^ m) = y ^ (m + 1) / ((m : ℝ) + 1) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hy.le,
    integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]

/-- Mass conservation $\int_0^y x B(x, y)\,\mathrm{d}x = y$ ($\forall y > 0$) for
$B(x, y) = c x^{r-1} / y^r$ ($r \ge 1$) holds iff $c = r + 1$. -/
theorem fe_b1_const_eq {r : ℕ} {c : ℝ} {B : ℝ → ℝ → ℝ} (hr : 1 ≤ r)
    (hB : ∀ x y, B x y = c * x ^ (r - 1) / y ^ r) :
    (∀ y > 0, (∫ x in Ioo 0 y, x * B x y) = y) ↔ c = (r : ℝ) + 1 := by
  have hr_sub : r - 1 + 1 = r := Nat.sub_add_cancel hr
  have heval : ∀ y > (0 : ℝ), (∫ x in Ioo 0 y, x * B x y) = c / ((r : ℝ) + 1) * y := fun y hy ↦ by
    rw [show (fun x : ℝ ↦ x * B x y) = fun x ↦ (c / y ^ r) * x ^ r from funext fun x ↦ by
      rw [hB x y]; have hpow : x * x ^ (r - 1) = x ^ r := by rw [mul_comm, ← pow_succ, hr_sub]
      calc x * (c * x ^ (r - 1) / y ^ r) = (c / y ^ r) * (x * x ^ (r - 1)) := by ring
        _ = (c / y ^ r) * x ^ r := by rw [hpow],
      integral_const_mul, integral_pow_Ioo_zero hy, pow_succ]
    field_simp [pow_ne_zero r hy.ne', (by positivity : (r : ℝ) + 1 ≠ 0)]
  refine ⟨fun hmass ↦ ?_, fun hc y hy ↦ by rw [heval y hy, hc, div_self (by positivity), one_mul]⟩
  have h1 := hmass 1 one_pos
  rwa [heval 1 one_pos, mul_one, div_eq_one_iff_eq (by positivity)] at h1

private lemma ae_congr_feTruncBreakageOp {lam Y : ℝ} {B : ℝ → ℝ → ℝ} {S f₁ f₂ : ℝ → ℝ}
    (h : f₁ =ᵐ[feWeightedMeasure lam Y] f₂) :
    feTruncBreakageOp Y B S f₁ =ᵐ[feWeightedMeasure lam Y] feTruncBreakageOp Y B S f₂ := by
  rw [ae_eq_feWeightedMeasure_iff] at h ⊢
  filter_upwards [h, ae_restrict_mem measurableSet_Ioc] with x hx_eq hx_mem
  simp only [feTruncBreakageOp_apply, hx_eq, sub_left_inj]; refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left hx_mem.1.le) h]
    with y hy_eq using by rw [hy_eq]

section SpatialBreakageCLM
variable {lam Y : ℝ} {r k : ℕ} {B : ℝ → ℝ → ℝ} {S : ℝ → ℝ}
  (hlam : 0 < lam) (hr : 1 ≤ r) (hb1 : ∀ x y, B x y = ((r : ℝ) + 1) * x ^ (r - 1) / y ^ r)
  (hS_meas : Measurable S) (hb2 : ∀ x ∈ Ioc 0 Y, 0 ≤ S x ∧ S x ≤ x ^ k)
include hlam hr hb1 hS_meas hb2

private lemma feTruncBreakageOp_bound_core {f : ℝ → ℝ}
    (hf : Integrable f (feWeightedMeasure lam Y)) :
    Integrable (feTruncBreakageOp Y B S f) (feWeightedMeasure lam Y) ∧
      ((∫ x in Ioc 0 Y, Real.exp (lam * x) * |feTruncBreakageOp Y B S f x|) ≤
        ((2 * (r : ℝ) + 1) / (r : ℝ) * Y ^ k) * ∫ y in Ioc 0 Y, Real.exp (lam * y) * |f y|) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 Y), IntegrableOn (fun y ↦ B x y * S y * f y) (Ioc x Y) := by
  let μ₀ := volume.restrict (Ioc (0 : ℝ) Y)
  have hf_w := (integrable_feWeightedMeasure_iff lam Y).mp hf
  have hf_abs : Integrable (fun y ↦ Real.exp (lam * y) * |f y|) μ₀ := hf_w.norm.congr
    (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
  have hf_meas : AEStronglyMeasurable f μ₀ := by
    rw [show f = fun y ↦ Real.exp (-(lam * y)) * (Real.exp (lam * y) * f y) from funext fun y ↦ by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]]
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hf_w.aestronglyMeasurable
  have hS_le : ∀ y ∈ Ioc 0 Y, |S y| ≤ Y ^ k := fun y hy ↦ by
    rw [abs_of_nonneg (hb2 y hy).1]; exact (hb2 y hy).2.trans (pow_le_pow_left₀ hy.1.le hy.2 k)
  have hl_pt : ∀ᵐ x ∂μ₀, ‖Real.exp (lam * x) * (S x * f x)‖ ≤
    Y ^ k * (Real.exp (lam * x) * |f x|) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    linarith [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hS_le x hx) (abs_nonneg (f x))) (Real.exp_nonneg (lam * x))]
  have hl_int : Integrable (fun x ↦ Real.exp (lam * x) * (S x * f x)) μ₀ := by
    refine (hf_abs.const_mul (Y ^ k)).mono' ?_ hl_pt
    rw [show (fun x ↦ Real.exp (lam * x) * (S x * f x)) = fun x ↦ S x * (Real.exp (lam * x) * f x)
      from funext fun _ ↦ by ring]; exact hS_meas.aestronglyMeasurable.mul hf_w.aestronglyMeasurable
  have hl_bd := (integral_mono_ae hl_int.norm (hf_abs.const_mul (Y ^ k)) hl_pt).trans_eq
    (integral_const_mul _ _)
  let R : Set (ℝ × ℝ) := {p | p.1 < p.2}
  let K : ℝ × ℝ → ℝ := R.indicator fun p ↦ (Real.exp (lam * p.1) * (B p.1 p.2 * S p.2)) * f p.2
  have hB_meas : Measurable (Function.uncurry B) := by
    rw [show Function.uncurry B = fun p : ℝ × ℝ ↦ ((r : ℝ) + 1) * p.1 ^ (r - 1) / p.2 ^ r from
      funext fun ⟨x, y⟩ ↦ hb1 x y]
    exact (measurable_const.mul (measurable_fst.pow_const _)).div (measurable_snd.pow_const _)
  have hK_meas : AEStronglyMeasurable K (μ₀.prod μ₀) :=
    ((((measurable_id.const_mul lam).comp measurable_fst).exp.mul
      (hB_meas.mul (hS_meas.comp measurable_snd))).aestronglyMeasurable.mul
      hf_meas.comp_snd).indicator (measurableSet_lt measurable_fst measurable_snd)
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr; have hrs : r - 1 + 1 = r := Nat.sub_add_cancel hr
  have hy_bd : ∀ y ∈ Ioc 0 Y, (∫ x, ‖K (x, y)‖ ∂μ₀) ≤
      (((r : ℝ) + 1) / (r : ℝ) * Y ^ k) * (Real.exp (lam * y) * |f y|) := by
    rintro y ⟨hy0, hyY⟩; let cy : ℝ := (((r : ℝ) + 1) / y ^ r) * (|S y| * |f y|)
    have hcy : 0 ≤ cy := by positivity
    rw [setIntegral_congr_fun measurableSet_Ioc (g := (Iio y).indicator
      fun x ↦ Real.exp (lam * x) * x ^ (r - 1) * cy) fun x ⟨hx0, _⟩ ↦ by
        dsimp only [cy]; by_cases hxy : x < y
        · rw [show K (x, y) = _ from indicator_of_mem hxy _, indicator_of_mem hxy, hb1 x y,
            Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (by positivity : 0 ≤ ((r : ℝ) + 1) * x ^ (r - 1) / y ^ r)]; ring
        · rw [show K (x, y) = _ from indicator_of_notMem hxy _, norm_zero, indicator_of_notMem hxy],
      integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      show Iio y ∩ Ioc 0 Y = Ioo 0 y by
        ext x; exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hyY⟩⟩]
    calc (∫ x in Ioo 0 y, Real.exp (lam * x) * x ^ (r - 1) * cy)
        ≤ ∫ x in Ioo 0 y, Real.exp (lam * y) * cy * x ^ (r - 1) := setIntegral_mono_on
          ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self)
          ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self)
          measurableSet_Ioo fun x ⟨hx0, hxy⟩ ↦ by
            have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy.le hlam.le)
            nlinarith [mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hexp (pow_nonneg hx0.le (r - 1))) hcy]
      _ = (((r : ℝ) + 1) / (r : ℝ)) * |S y| * (Real.exp (lam * y) * |f y|) := by
        rw [integral_const_mul, integral_pow_Ioo_zero hy0, hrs,
          (by exact_mod_cast hrs : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ))]; dsimp only [cy]
        field_simp [pow_ne_zero r hy0.ne', hr0.ne']
      _ ≤ (((r : ℝ) + 1) / (r : ℝ) * Y ^ k) * (Real.exp (lam * y) * |f y|) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hS_le y ⟨hy0, hyY⟩) (by positivity)) (by positivity)
  have hK_int : Integrable K (μ₀.prod μ₀) := by
    rw [integrable_prod_iff' hK_meas]; refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y ⟨hy0, _⟩
      rw [show (fun x : ℝ ↦ K (x, y)) = (Iio y).indicator
        (fun x ↦ (Real.exp (lam * x) * (B x y * S y)) * f y) from
          funext fun x ↦ by by_cases hxy : x < y <;> simp [K, R, hxy],
        integrable_indicator_iff measurableSet_Iio]
      have hcont : Continuous (fun x : ℝ ↦ (Real.exp (lam * x) * (B x y * S y)) * f y) := by
        simp_rw [hb1 _ y]; fun_prop
      refine ((integrableOn_const
        (C := Real.exp (lam * Y) * (((r : ℝ) + 1) * Y ^ (r - 1) / y ^ r * |S y|) * |f y|)
        (hs := by simp)).mono' hcont.aestronglyMeasurable ?_).mono_measure Measure.restrict_le_self
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x ⟨hx0, hxY⟩
      have hexpY := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxY hlam.le)
      have hxpow : x ^ (r - 1) ≤ Y ^ (r - 1) := pow_le_pow_left₀ hx0.le hxY _
      rw [hb1 x y, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (by positivity : 0 ≤ ((r : ℝ) + 1) * x ^ (r - 1) / y ^ r)]; gcongr
    · refine (hf_abs.const_mul (((r : ℝ) + 1) / (r : ℝ) * Y ^ k)).mono'
        hK_meas.norm.prod_swap.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; exact hy_bd y hy
  have hx_eq : ∀ x : ℝ, (fun y : ℝ ↦ K (x, y)) =
      (Ioi x).indicator (fun y ↦ Real.exp (lam * x) * (B x y * S y * f y)) := fun x ↦
    funext fun y ↦ by
      by_cases hxy : x < y
      · rw [show K (x, y) = _ from indicator_of_mem hxy _, indicator_of_mem hxy]; ring
      · rw [show K (x, y) = _ from indicator_of_notMem hxy _, indicator_of_notMem hxy]
  have hinter_x : ∀ x ∈ Ioc 0 Y, Ioi x ∩ Ioc 0 Y = Ioc x Y := fun x hx ↦ by
    ext y; exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hx.1.trans h1, h2⟩⟩
  have hg_ae : (fun x ↦ ∫ y, K (x, y) ∂μ₀) =ᵐ[μ₀]
      fun x ↦ Real.exp (lam * x) * ∫ y in Ioc x Y, B x y * S y * f y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [hx_eq x, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, hinter_x x hx, integral_const_mul]
  have hx_ae : ∀ᵐ x ∂μ₀, IntegrableOn (fun y ↦ B x y * S y * f y) (Ioc x Y) := by
    filter_upwards [hK_int.prod_right_ae, ae_restrict_mem measurableSet_Ioc] with x hx_int hx
    rw [hx_eq x, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioi, hinter_x x hx] at hx_int
    refine (hx_int.const_mul (Real.exp (-(lam * x)))).congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hg_int := hK_int.integral_prod_left.congr hg_ae
  have hg_bd : (∫ x, ‖Real.exp (lam * x) * ∫ y in Ioc x Y, B x y * S y * f y‖ ∂μ₀) ≤
      (((r : ℝ) + 1) / (r : ℝ) * Y ^ k) * ∫ y in Ioc 0 Y, Real.exp (lam * y) * |f y| := by
    calc (∫ x, ‖Real.exp (lam * x) * ∫ y in Ioc x Y, B x y * S y * f y‖ ∂μ₀)
        = ∫ x, ‖∫ y, K (x, y) ∂μ₀‖ ∂μ₀ := integral_congr_ae (hg_ae.symm.fun_comp norm)
      _ ≤ ∫ y, (∫ x, ‖K (x, y)‖ ∂μ₀) ∂μ₀ :=
        (integral_mono hK_int.integral_prod_left.norm hK_int.norm.integral_prod_left
          fun _ ↦ norm_integral_le_integral_norm _).trans_eq
          (integral_integral_swap (f := fun x y ↦ ‖K (x, y)‖) hK_int.norm)
      _ ≤ (((r : ℝ) + 1) / (r : ℝ) * Y ^ k) * ∫ y in Ioc 0 Y, Real.exp (lam * y) * |f y| := by
        refine (integral_mono_ae hK_int.norm.integral_prod_right
          (hf_abs.const_mul (((r : ℝ) + 1) / (r : ℝ) * Y ^ k)) ?_).trans_eq (integral_const_mul _ _)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy using hy_bd y hy
  have hop_sub : (fun x ↦ Real.exp (lam * x) * feTruncBreakageOp Y B S f x) =
      (fun x ↦ Real.exp (lam * x) * ∫ y in Ioc x Y, B x y * S y * f y) -
      fun x ↦ Real.exp (lam * x) * (S x * f x) :=
    funext fun x ↦ by simp only [Pi.sub_apply, feTruncBreakageOp_apply]; ring
  have hop_w_int := hop_sub ▸ hg_int.sub hl_int
  refine ⟨(integrable_feWeightedMeasure_iff lam Y).mpr hop_w_int, ?_, hx_ae⟩
  rw [show (fun x ↦ Real.exp (lam * x) * |feTruncBreakageOp Y B S f x|) =
      fun x ↦ ‖Real.exp (lam * x) * feTruncBreakageOp Y B S f x‖ from funext fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]]
  calc (∫ x, ‖Real.exp (lam * x) * feTruncBreakageOp Y B S f x‖ ∂μ₀)
      ≤ (∫ x, ‖Real.exp (lam * x) * ∫ y in Ioc x Y, B x y * S y * f y‖ ∂μ₀) +
        ∫ x, ‖Real.exp (lam * x) * (S x * f x)‖ ∂μ₀ :=
      (integral_mono hop_w_int.norm (hg_int.norm.add hl_int.norm) fun x ↦ by
        rw [congr_fun hop_sub x, Pi.sub_apply]; exact norm_sub_le _ _).trans_eq
        (integral_add hg_int.norm hl_int.norm)
    _ ≤ (((r : ℝ) + 1) / (r : ℝ) * Y ^ k) * (∫ y in Ioc 0 Y, Real.exp (lam * y) * |f y|) +
        Y ^ k * ∫ y in Ioc 0 Y, Real.exp (lam * y) * |f y| := add_le_add hg_bd hl_bd
    _ = ((2 * (r : ℝ) + 1) / (r : ℝ) * Y ^ k) * ∫ y in Ioc 0 Y, Real.exp (lam * y) * |f y| := by
      field_simp [hr0.ne']; ring

/-- Weighted $L^1(0, Y]$ integrability of `feTruncBreakageOp Y B S f`. -/
theorem integrable_feTruncBreakageOp {f : ℝ → ℝ} (hf : Integrable f (feWeightedMeasure lam Y)) :
    Integrable (feTruncBreakageOp Y B S f) (feWeightedMeasure lam Y) :=
  (feTruncBreakageOp_bound_core hlam hr hb1 hS_meas hb2 hf).1
/-- Weighted $L^1(0, Y]$ operator bound with constant $\frac{2r + 1}{r} Y^k$. -/
theorem integral_feTruncBreakageOp_le {f : ℝ → ℝ} (hf : Integrable f (feWeightedMeasure lam Y)) :
    (∫ x in Ioc 0 Y, Real.exp (lam * x) * |feTruncBreakageOp Y B S f x|) ≤
      ((2 * (r : ℝ) + 1) / (r : ℝ) * Y ^ k) * ∫ y in Ioc 0 Y, Real.exp (lam * y) * |f y| :=
  (feTruncBreakageOp_bound_core hlam hr hb1 hS_meas hb2 hf).2.1
/-- Uniform $r$-independent weighted $L^1(0, Y]$ bound with constant $3 Y^k$. -/
theorem integral_feTruncBreakageOp_le_three (hY : 0 < Y) {f : ℝ → ℝ}
    (hf : Integrable f (feWeightedMeasure lam Y)) :
    (∫ x in Ioc 0 Y, Real.exp (lam * x) * |feTruncBreakageOp Y B S f x|) ≤
      (3 * Y ^ k) * ∫ y in Ioc 0 Y, Real.exp (lam * y) * |f y| := by
  refine (integral_feTruncBreakageOp_le hlam hr hb1 hS_meas hb2 hf).trans ?_
  have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
  have hcoef : (2 * (r : ℝ) + 1) / (r : ℝ) ≤ 3 := by rw [div_le_iff₀ (by positivity)]; linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (pow_nonneg hY.le k))
    (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))

/-- Continuous linear spatial pure breakage operator on `Lp ℝ 1 (feWeightedMeasure lam Y)`. -/
noncomputable def feLpCLM : Lp ℝ 1 (feWeightedMeasure lam Y) →L[ℝ] Lp ℝ 1 (feWeightedMeasure lam Y)
    :=
  let m (u : Lp ℝ 1 (feWeightedMeasure lam Y)) :
      MemLp (feTruncBreakageOp Y B S u) 1 (feWeightedMeasure lam Y) :=
    memLp_one_iff_integrable.mpr (integrable_feTruncBreakageOp hlam hr hb1 hS_meas hb2
      (memLp_one_iff_integrable.mp (Lp.memLp u)))
  LinearMap.mkContinuous
    { toFun := fun u ↦ (m u).toLp (feTruncBreakageOp Y B S u)
      map_add' := fun u v ↦ by
        have hu := (feTruncBreakageOp_bound_core hlam hr hb1 hS_meas hb2
          (memLp_one_iff_integrable.mp (Lp.memLp u))).2.2
        have hv := (feTruncBreakageOp_bound_core hlam hr hb1 hS_meas hb2
          (memLp_one_iff_integrable.mp (Lp.memLp v))).2.2
        apply Lp.ext; refine (m (u + v)).coeFn_toLp.trans <| (ae_congr_feTruncBreakageOp
          (Lp.coeFn_add u v)).trans <| Filter.EventuallyEq.trans ?_
          ((m u).coeFn_toLp.add (m v).coeFn_toLp).symm |>.trans
          (Lp.coeFn_add ((m u).toLp _) ((m v).toLp _)).symm
        rw [ae_eq_feWeightedMeasure_iff]
        filter_upwards [hu, hv] with x hxu hxv using feTruncBreakageOp_add hxu hxv
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply]; apply Lp.ext
        exact (m (c • u)).coeFn_toLp.trans <| (ae_congr_feTruncBreakageOp
          (Lp.coeFn_smul c u)).trans <| Filter.EventuallyEq.trans (Eventually.of_forall
          (feTruncBreakageOp_smul Y B S c u)) ((m u).coeFn_toLp.const_smul c).symm |>.trans
          (Lp.coeFn_smul c ((m u).toLp _)).symm }
    ((2 * (r : ℝ) + 1) / (r : ℝ) * Y ^ k) fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_lp_feWeightedMeasure, norm_lp_feWeightedMeasure, integral_congr_ae
        (g := fun x ↦ Real.exp (lam * x) * |feTruncBreakageOp Y B S u x|) (by
          filter_upwards [ae_eq_feWeightedMeasure_iff.mp (m u).coeFn_toLp] with x hx; rw [hx])]
      exact integral_feTruncBreakageOp_le hlam hr hb1 hS_meas hb2
        (memLp_one_iff_integrable.mp (Lp.memLp u))
/-- Almost-everywhere evaluation of `feLpCLM`. -/
theorem coeFn_feLpCLM_ae (u : Lp ℝ 1 (feWeightedMeasure lam Y)) :
    (feLpCLM hlam hr hb1 hS_meas hb2 u : ℝ → ℝ) =ᵐ[feWeightedMeasure lam Y]
      feTruncBreakageOp Y B S u := by
  simp only [feLpCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _
/-- Operator norm bound $\|L\| \le \frac{2r + 1}{r} Y^k$ for `feLpCLM`. -/
theorem norm_feLpCLM_le (hY : 0 < Y) :
    ‖feLpCLM hlam hr hb1 hS_meas hb2‖ ≤ (2 * (r : ℝ) + 1) / (r : ℝ) * Y ^ k := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr; rw [feLpCLM]
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Pointwise-in-time lift of `feLpCLM` to a continuous linear operator on `FEBanach lam Y t₀`. -/
noncomputable def feBanachCLM (t₀ : ℝ) (hY : 0 < Y) : FEBanach lam Y t₀ →L[ℝ] FEBanach lam Y t₀ :=
  let L := feLpCLM hlam hr hb1 hS_meas hb2
  LinearMap.mkContinuous
    { toFun := fun w ↦ ⟨fun t ↦ L (w t), L.continuous.comp w.continuous⟩
      map_add' := fun _ _ ↦ by apply ContinuousMap.ext; intro t; simp
      map_smul' := fun _ _ ↦ by apply ContinuousMap.ext; intro t; simp }
    ((2 * (r : ℝ) + 1) / (r : ℝ) * Y ^ k) fun w ↦ by
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
      exact (L.le_opNorm (w t)).trans (mul_le_mul (norm_feLpCLM_le hlam hr hb1 hS_meas hb2 hY)
        (ContinuousMap.norm_coe_le_norm w t) (norm_nonneg _) (by positivity))
end SpatialBreakageCLM

section BanachOperatorAPI
variable {lam Y t₀ : ℝ} {r k : ℕ} {B : ℝ → ℝ → ℝ} {S : ℝ → ℝ}
  (hlam : 0 < lam) (hY : 0 < Y) (hr : 1 ≤ r)
  (hb1 : ∀ x y, B x y = ((r : ℝ) + 1) * x ^ (r - 1) / y ^ r) (hS_meas : Measurable S)
  (hb2 : ∀ x ∈ Ioc 0 Y, 0 ≤ S x ∧ S x ≤ x ^ k) (ht₀ : 0 ≤ t₀)

/-- Time evaluation of `feBanachCLM`. -/
@[simp, grind =] lemma feBanachCLM_apply (w : FEBanach lam Y t₀) (t : Icc (0 : ℝ) t₀) :
    feBanachCLM hlam hr hb1 hS_meas hb2 t₀ hY w t = feLpCLM hlam hr hb1 hS_meas hb2 (w t) := rfl
/-- Operator norm bound for `feBanachCLM` on `FEBanach lam Y t₀`. -/
theorem norm_feBanachCLM_le :
    ‖feBanachCLM hlam hr hb1 hS_meas hb2 t₀ hY‖ ≤ (2 * (r : ℝ) + 1) / (r : ℝ) * Y ^ k := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr; rw [feBanachCLM]
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

/-! ### 3. Elzaki--Volterra Operator, Linear Collapse, and Repaired Convergence Theorem -/

/-- Bounded continuous extension of $w \in \mathrm{FEBanach}(\lambda, Y, t_0)$ to $\mathbb{R}$. -/
noncomputable def feExtendTime (w : FEBanach lam Y t₀) :
    ℝ → Lp ℝ 1 (feWeightedMeasure lam Y) := fun s ↦ w (Set.projIcc 0 t₀ ht₀ s)
/-- Pointwise evaluation of `feExtendTime`. -/
@[simp, grind =] lemma feExtendTime_apply (w : FEBanach lam Y t₀) (s : ℝ) :
    feExtendTime ht₀ w s = w (Set.projIcc 0 t₀ ht₀ s) := rfl
/-- Elzaki transform identity $\mathcal{E}[V \tilde{w}](v) = v \cdot \mathcal{E}[\tilde{w}](v)$ for
$\tilde{w} = \mathrm{feExtendTime}(w)$ at every scale $v > 0$. -/
theorem elzakiTransform_volterraIntegral_feExtendTime (w : FEBanach lam Y t₀) {v : ℝ} (hv : 0 < v) :
    ElzakiTransform.elzakiTransform (ElzakiTransform.volterraIntegral (feExtendTime ht₀ w)) v =
      v • ElzakiTransform.elzakiTransform (feExtendTime ht₀ w) v := by
  have hcont : Continuous (feExtendTime ht₀ w) := w.continuous.comp continuous_projIcc
  refine ElzakiTransform.elzakiTransform_volterraIntegral (M := ‖w‖) (k := v + 1)
    hcont.aestronglyMeasurable hv (by linarith) fun t ht ↦ ?_
  exact (ContinuousMap.norm_coe_le_norm w (Set.projIcc 0 t₀ ht₀ t)).trans
    (le_mul_of_one_le_right (norm_nonneg w) (Real.one_le_exp (by positivity)))

/-- Causal Volterra integral operator $J(w)(t) = \int_{(0, t]} w(s)\,\mathrm{d}s$. -/
noncomputable def feVolterra : FEBanach lam Y t₀ →+ FEBanach lam Y t₀ where
  toFun w := ⟨fun t ↦ ElzakiTransform.volterraIntegral (feExtendTime ht₀ w) t.1, by
    have hcont : Continuous (feExtendTime ht₀ w) := w.continuous.comp continuous_projIcc
    have hprim := intervalIntegral.continuous_primitive (μ := volume)
      (fun a b ↦ hcont.intervalIntegrable a b) 0
    rw [show (fun t : Icc (0 : ℝ) t₀ ↦ ElzakiTransform.volterraIntegral (feExtendTime ht₀ w) t.1) =
      fun t ↦ ∫ s in (0 : ℝ)..t.1, feExtendTime ht₀ w s from
        funext fun t ↦ ElzakiTransform.volterraIntegral_eq_intervalIntegral _ t.2.1]
    exact hprim.comp continuous_subtype_val⟩
  map_zero' := by apply ContinuousMap.ext; intro t; exact ElzakiTransform.volterraIntegral_zero t.1
  map_add' u v := by
    apply ContinuousMap.ext; intro t; exact ElzakiTransform.volterraIntegral_add
      (u.continuous.comp continuous_projIcc).integrableOn_Ioc
      (v.continuous.comp continuous_projIcc).integrableOn_Ioc
/-- Time evaluation of `feVolterra`. -/
@[simp, grind =] lemma feVolterra_apply (w : FEBanach lam Y t₀) (t : Icc (0 : ℝ) t₀) :
    feVolterra ht₀ w t = ElzakiTransform.volterraIntegral (feExtendTime ht₀ w) t.1 := rfl
/-- Norm bound $\|J(w)\| \le t_0 \|w\|$ for `feVolterra`. -/
theorem norm_feVolterra_le (w : FEBanach lam Y t₀) : ‖feVolterra ht₀ w‖ ≤ t₀ * ‖w‖ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg ht₀ (norm_nonneg w))).mpr fun t ↦ ?_
  rw [feVolterra_apply]; exact ((ElzakiTransform.norm_volterraIntegral_le t.2.1
    fun s _ ↦ ContinuousMap.norm_coe_le_norm w (Set.projIcc 0 t₀ ht₀ s)).trans
    (mul_le_mul_of_nonneg_left t.2.2 (norm_nonneg w))).trans_eq (mul_comm _ _)

/-- Fixed-point operator $\tilde{\mathcal{L}}(u) = u_0 + J(L u)$ on `FEBanach lam Y t₀`. -/
noncomputable def feTildeL (u₀ : Lp ℝ 1 (feWeightedMeasure lam Y)) (u : FEBanach lam Y t₀) :
    FEBanach lam Y t₀ :=
  feConst lam Y t₀ u₀ + feVolterra ht₀ (feBanachCLM hlam hr hb1 hS_meas hb2 t₀ hY u)
/-- Banach-space AHPETM series components $v_n \in \mathrm{FEBanach}(\lambda, Y, t_0)$. -/
noncomputable def feBanachTerm (u₀ : Lp ℝ 1 (feWeightedMeasure lam Y)) (n : ℕ) :
    FEBanach lam Y t₀ :=
  banachAhpetmTerm (feConst lam Y t₀ u₀) (feBanachCLM hlam hr hb1 hS_meas hb2 t₀ hY)
    (feVolterra ht₀) n
/-- $m$-term Banach-space AHPETM truncated series $\Psi_m^{\mathrm{FE}} = \sum_{j=0}^m v_j$. -/
noncomputable def feBanachTrunc (u₀ : Lp ℝ 1 (feWeightedMeasure lam Y)) (m : ℕ) :
    FEBanach lam Y t₀ :=
  banachAhpetmTrunc (feConst lam Y t₀ u₀) (feBanachCLM hlam hr hb1 hS_meas hb2 t₀ hY)
    (feVolterra ht₀) m
/-- Because `feBanachCLM` is additive, the accelerated He polynomial collapses at every order $n$,
so $v_{n+1} = J(L v_n)$ coincides identically with standard Picard/HPM/ADM/HAM/ODM iterates. -/
theorem feBanachTerm_eq_unaccelerated (u₀ : Lp ℝ 1 (feWeightedMeasure lam Y)) (n : ℕ) :
    feBanachTerm hlam hY hr hb1 hS_meas hb2 ht₀ u₀ (n + 1) =
      feVolterra ht₀ (feBanachCLM hlam hr hb1 hS_meas hb2 t₀ hY
        (feBanachTerm hlam hY hr hb1 hS_meas hb2 ht₀ u₀ n)) := by
  rw [feBanachTerm, banachAhpetmTerm_succ,
    accelHePoly_of_additive (feBanachCLM hlam hr hb1 hS_meas hb2 t₀ hY).map_add]; rfl

/-- Any fixed point $u = \tilde{\mathcal{L}}(u)$ satisfies the initial condition $u(0) = u_0$ and
solves the abstract linear fragmentation Cauchy problem $u'(t) = L u(t)$ for $t \in (0, t_0)$. -/
theorem hasDerivAt_feExtendTime_of_fixedPoint {u₀ : Lp ℝ 1 (feWeightedMeasure lam Y)}
    {u : FEBanach lam Y t₀} (hfix : feTildeL hlam hY hr hb1 hS_meas hb2 ht₀ u₀ u = u) :
    u ⟨0, left_mem_Icc.mpr ht₀⟩ = u₀ ∧
      ∀ t (ht : t ∈ Ioo 0 t₀), HasDerivAt (feExtendTime ht₀ u)
        (feLpCLM hlam hr hb1 hS_meas hb2 (u ⟨t, Ioo_subset_Icc_self ht⟩)) t := by
  let w : FEBanach lam Y t₀ := feBanachCLM hlam hr hb1 hS_meas hb2 t₀ hY u
  have hval : ∀ s : Icc (0 : ℝ) t₀,
      u s = u₀ + ElzakiTransform.volterraIntegral (feExtendTime ht₀ w) s.1 := fun s ↦ by
    simpa [feTildeL, w] using (DFunLike.congr_fun hfix s).symm
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rw [hval ⟨0, left_mem_Icc.mpr ht₀⟩,
    ElzakiTransform.volterraIntegral_eq_intervalIntegral _ le_rfl,
      intervalIntegral.integral_same, add_zero]
  · have hcont : Continuous (feExtendTime ht₀ w) := w.continuous.comp continuous_projIcc
    have hderiv_g := (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).const_add u₀
    have hev : feExtendTime ht₀ u =ᶠ[𝓝 t] fun s ↦ u₀ + ∫ r in (0 : ℝ)..s, feExtendTime ht₀ w r := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      rw [feExtendTime_apply, Set.projIcc_of_mem ht₀ (Ioo_subset_Icc_self hs), hval,
        ElzakiTransform.volterraIntegral_eq_intervalIntegral _ hs.1.le]
    have hpt : feExtendTime ht₀ w t =
        feLpCLM hlam hr hb1 hS_meas hb2 (u ⟨t, Ioo_subset_Icc_self ht⟩) := by
      rw [feExtendTime_apply, Set.projIcc_of_mem ht₀ (Ioo_subset_Icc_self ht)]; rfl
    exact hpt ▸ hderiv_g.congr_of_eventuallyEq hev

/-- Convergence, fixed-point uniqueness, and geometric error bound for $\tilde{\mathcal{L}}$. -/
abbrev FEConvergenceProp {lam Y t₀ : ℝ} {r k : ℕ} {B : ℝ → ℝ → ℝ} {S : ℝ → ℝ}
    (hlam : 0 < lam) (hY : 0 < Y) (hr : 1 ≤ r)
    (hb1 : ∀ x y, B x y = ((r : ℝ) + 1) * x ^ (r - 1) / y ^ r)
    (hS_meas : Measurable S) (hb2 : ∀ x ∈ Ioc 0 Y, 0 ≤ S x ∧ S x ≤ x ^ k)
    (ht₀ : 0 ≤ t₀) (u₀ : Lp ℝ 1 (feWeightedMeasure lam Y)) : Prop :=
  let ϑ := (2 * (r : ℝ) + 1) / (r : ℝ) * Y ^ k * t₀
  ∃ u : FEBanach lam Y t₀, feTildeL hlam hY hr hb1 hS_meas hb2 ht₀ u₀ u = u ∧
    (∀ w : FEBanach lam Y t₀, feTildeL hlam hY hr hb1 hS_meas hb2 ht₀ u₀ w = w → w = u) ∧
    Tendsto (feBanachTrunc hlam hY hr hb1 hS_meas hb2 ht₀ u₀) atTop (𝓝 u) ∧
    ∀ m : ℕ, ‖u - feBanachTrunc hlam hY hr hb1 hS_meas hb2 ht₀ u₀ m‖ ≤
      ϑ ^ m / (1 - ϑ) * ‖feBanachTerm hlam hY hr hb1 hS_meas hb2 ht₀ u₀ 1‖

/-- Global Banach contraction with explicit mass-conserving constant $c = r + 1$. -/
theorem fe_ahpetm_convergence_explicit (hϑ : (2 * (r : ℝ) + 1) / (r : ℝ) * Y ^ k * t₀ < 1)
    (u₀ : Lp ℝ 1 (feWeightedMeasure lam Y)) :
    FEConvergenceProp hlam hY hr hb1 hS_meas hb2 ht₀ u₀ := by
  let ϑ := (2 * (r : ℝ) + 1) / (r : ℝ) * Y ^ k * t₀
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  let L := feBanachCLM hlam hr hb1 hS_meas hb2 t₀ hY
  let J := feVolterra (lam := lam) (Y := Y) ht₀
  have hLip : ∀ u ∈ (univ : Set (FEBanach lam Y t₀)), ∀ w ∈ (univ : Set (FEBanach lam Y t₀)),
      ‖(feConst lam Y t₀ u₀ + J (L u)) - (feConst lam Y t₀ u₀ + J (L w))‖ ≤ ϑ * ‖u - w‖ := by
    intro u _ w _; rw [add_sub_add_left_eq_sub, ← map_sub, ← map_sub]
    calc ‖J (L (u - w))‖ ≤ t₀ * ‖L (u - w)‖ := norm_feVolterra_le ht₀ _
      _ ≤ t₀ * (((2 * (r : ℝ) + 1) / (r : ℝ) * Y ^ k) * ‖u - w‖) :=
        mul_le_mul_of_nonneg_left ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_right
          (norm_feBanachCLM_le hlam hY hr hb1 hS_meas hb2) (norm_nonneg _))) ht₀
      _ = ϑ * ‖u - w‖ := by ring
  obtain ⟨_, u, _, hfix, huniq, htend, herr⟩ := banachAhpetm_convergence_on_closed isClosed_univ
    (mem_univ (feConst lam Y t₀ u₀)) (mapsTo_univ _ _) (by positivity) hϑ hLip
  exact ⟨u, hfix, fun w hw ↦ huniq w (mem_univ w) hw, htend, herr⟩
end BanachOperatorAPI

/-- Global Banach contraction, unique fixed point, convergence of $\Psi_m^{\mathrm{FE}}$, and error
bound $\|u - \Psi_m^{\mathrm{FE}}\| \le \frac{\vartheta_{\mathrm{FE}}^m}
{1 - \vartheta_{\mathrm{FE}}} \|v_1\|$ under mass-conserving B1 and
$\vartheta_{\mathrm{FE}} = \frac{2r + 1}{r} Y^k t_0 < 1$. -/
theorem fe_ahpetm_convergence {lam Y t₀ c : ℝ} {r k : ℕ} {B : ℝ → ℝ → ℝ} {S : ℝ → ℝ}
    (hlam : 0 < lam) (hY : 0 < Y) (hr : 1 ≤ r) (hc : 0 < c)
    (hb1 : ∀ x y, B x y = c * x ^ (r - 1) / y ^ r)
    (hmass : ∀ y > 0, (∫ x in Ioo 0 y, x * B x y) = y)
    (hS_meas : Measurable S) (hb2 : ∀ x ∈ Ioc 0 Y, 0 ≤ S x ∧ S x ≤ x ^ k)
    (ht₀ : 0 ≤ t₀) (hϑ : (2 * (r : ℝ) + 1) / (r : ℝ) * Y ^ k * t₀ < 1)
    (u₀ : Lp ℝ 1 (feWeightedMeasure lam Y)) :
    have hb1' : ∀ x y, B x y = ((r : ℝ) + 1) * x ^ (r - 1) / y ^ r := fun x y ↦ by
      rw [hb1 x y, (fe_b1_const_eq hr hb1).mp hmass]
    FEConvergenceProp hlam hY hr hb1' hS_meas hb2 ht₀ u₀ := by
  have hc_eq : c = (r : ℝ) + 1 := by
    have h := (fe_b1_const_eq hr hb1).mp hmass; exact mul_right_cancel₀ hc.ne' (by rw [h])
  exact fe_ahpetm_convergence_explicit hlam hY hr (fun x y ↦ by rw [hb1 x y, hc_eq])
    hS_meas hb2 ht₀ hϑ u₀

/-- Full B1--B4 form of the repaired pure-fragmentation convergence theorem on $(0, Y]$, using
B3 ($\mathrm{e}^{\lambda Y} - 1 < 1 \implies \lambda Y < 1$) to eliminate $Y$ from the contraction
threshold $3\,k!\,t_0 / \lambda^k < 1$. -/
theorem fe_ahpetm_convergence_theorem2 {lam Y t₀ c : ℝ} {r k : ℕ} {B : ℝ → ℝ → ℝ} {S : ℝ → ℝ}
    (hlam : 0 < lam) (hY : 0 < Y) (hr : 1 ≤ r) (hk : 1 ≤ k) (hc : 0 < c)
    (hb1 : ∀ x y, B x y = c * x ^ (r - 1) / y ^ r)
    (hmass : ∀ y > 0, (∫ x in Ioo 0 y, x * B x y) = y)
    (hS_meas : Measurable S) (hb2 : ∀ x ∈ Ioc 0 Y, 0 ≤ S x ∧ S x ≤ x ^ k)
    (hb3 : ∀ y ∈ Ioc 0 Y, Real.exp (lam * y) - 1 < 1)
    (ht₀ : 0 ≤ t₀) (hϑ : 3 * (Nat.factorial k : ℝ) * t₀ / lam ^ k < 1)
    (u₀ : Lp ℝ 1 (feWeightedMeasure lam Y)) :
    have hb1' : ∀ x y, B x y = ((r : ℝ) + 1) * x ^ (r - 1) / y ^ r := fun x y ↦ by
      rw [hb1 x y, (fe_b1_const_eq hr hb1).mp hmass]
    FEConvergenceProp hlam hY hr hb1' hS_meas hb2 ht₀ u₀ := by
  have hb3_Y : Real.exp (lam * Y) < 2 := by linarith [hb3 Y ⟨hY, le_rfl⟩]
  have hlamY_lt : lam * Y < 1 := by linarith [Real.add_one_le_exp (lam * Y)]
  have hY_lt : Y < 1 / lam := (lt_div_iff₀' hlam).mpr hlamY_lt
  have hYk_lt : Y ^ k < 1 / lam ^ k :=
    (pow_lt_pow_left₀ hY_lt hY.le (by omega)).trans_eq (one_div_pow lam k)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr_bound : (2 * (r : ℝ) + 1) / (r : ℝ) ≤ 3 :=
    (div_le_iff₀ hr_pos).mpr (by have : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr; linarith)
  have hfact : (1 : ℝ) ≤ Nat.factorial k := Nat.one_le_cast.mpr (Nat.factorial_pos k)
  have hϑ' : (2 * (r : ℝ) + 1) / (r : ℝ) * Y ^ k * t₀ < 1 := by
    rcases eq_or_lt_of_le ht₀ with rfl | ht₀_pos
    · simp
    · calc (2 * (r : ℝ) + 1) / (r : ℝ) * Y ^ k * t₀
          ≤ 3 * Y ^ k * t₀ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hr_bound (pow_nonneg hY.le k)) ht₀_pos.le
        _ < 3 * (1 / lam ^ k) * t₀ :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hYk_lt (by norm_num)) ht₀_pos
        _ ≤ 3 * (Nat.factorial k : ℝ) * t₀ / lam ^ k := by
            have h2 : 3 * (1 / lam ^ k) * t₀ = (3 * 1 * t₀) / lam ^ k := by ring
            rw [h2]; gcongr
        _ < 1 := hϑ
  exact fe_ahpetm_convergence hlam hY hr hc hb1 hmass hS_meas hb2 ht₀ hϑ' u₀

/-- Corollary of `fe_ahpetm_convergence_theorem2` under $\lambda \le 1/3$ and the repaired
linear-in-$t_0$ B4 threshold $k!\,t_0 / \lambda^{k+1} < 1$. -/
theorem fe_ahpetm_convergence_theorem2_b4 {lam Y t₀ c : ℝ} {r k : ℕ} {B : ℝ → ℝ → ℝ} {S : ℝ → ℝ}
    (hlam : 0 < lam) (hlam_le : lam ≤ 1 / 3) (hY : 0 < Y) (hr : 1 ≤ r) (hk : 1 ≤ k) (hc : 0 < c)
    (hb1 : ∀ x y, B x y = c * x ^ (r - 1) / y ^ r)
    (hmass : ∀ y > 0, (∫ x in Ioo 0 y, x * B x y) = y)
    (hS_meas : Measurable S) (hb2 : ∀ x ∈ Ioc 0 Y, 0 ≤ S x ∧ S x ≤ x ^ k)
    (hb3 : ∀ y ∈ Ioc 0 Y, Real.exp (lam * y) - 1 < 1)
    (ht₀ : 0 ≤ t₀) (hϑ : (Nat.factorial k : ℝ) * t₀ / lam ^ (k + 1) < 1)
    (u₀ : Lp ℝ 1 (feWeightedMeasure lam Y)) :
    have hb1' : ∀ x y, B x y = ((r : ℝ) + 1) * x ^ (r - 1) / y ^ r := fun x y ↦ by
      rw [hb1 x y, (fe_b1_const_eq hr hb1).mp hmass]
    FEConvergenceProp hlam hY hr hb1' hS_meas hb2 ht₀ u₀ := by
  have hϑ' : 3 * (Nat.factorial k : ℝ) * t₀ / lam ^ k < 1 := by
    calc 3 * (Nat.factorial k : ℝ) * t₀ / lam ^ k
        = (3 * lam) * ((Nat.factorial k : ℝ) * t₀ / lam ^ (k + 1)) := by
          rw [pow_succ]; field_simp [hlam.ne']
      _ ≤ 1 * ((Nat.factorial k : ℝ) * t₀ / lam ^ (k + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ < 1 := by simpa using hϑ
  exact fe_ahpetm_convergence_theorem2 hlam hY hr hk hc hb1 hmass hS_meas hb2 hb3 ht₀ hϑ' u₀

/-! ### 4. Compiling Errata Counterexamples and Non-Vacuity Witness -/

/-- On $(0, \infty)$, no $\lambda > 0$ satisfies $\mathrm{e}^{\lambda y} - 1 < 1$ ($\forall y$). -/
theorem fe_b3_unbounded_vacuous :
    ¬ ∃ lam > (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ), Real.exp (lam * y) - 1 < 1 := by
  rintro ⟨lam, hlam, hb3⟩; have hlt := hb3 (1 / lam) (one_div_pos.mpr hlam)
  rw [mul_one_div_cancel hlam.ne'] at hlt; linarith [Real.add_one_le_exp (1 : ℝ)]

/-- Polynomial selection rates $S(x) = x^k$ ($k \ge 1$) do not preserve
$L^1((0, \infty), \mathrm{e}^{\lambda x}\,\mathrm{d}x)$ for any $\lambda > 0$. -/
theorem fe_unbounded_selection_not_integrable {lam : ℝ} {k : ℕ} (hlam : 0 < lam) (hk : 1 ≤ k) :
    let S : ℝ → ℝ := fun x ↦ x ^ k
    let f : ℝ → ℝ := (Ioi (1 : ℝ)).indicator (fun x ↦ Real.exp (-lam * x) * x ^ (-2 : ℝ))
    0 < lam ∧ (∀ x ∈ Ioi (0 : ℝ), 0 ≤ S x ∧ S x ≤ x ^ k) ∧ (∀ x, 0 ≤ f x) ∧
      IntegrableOn (fun x ↦ Real.exp (lam * x) * f x) (Ioi 0) ∧
      ¬ IntegrableOn (fun x ↦ Real.exp (lam * x) * (S x * f x)) (Ioi 0) := by
  intro S f; refine ⟨hlam, fun x hx ↦ ⟨pow_nonneg hx.le k, le_rfl⟩, fun x ↦ ?_, ?_, ?_⟩
  · dsimp only [f]; by_cases hx : x ∈ Ioi (1 : ℝ)
    · rw [indicator_of_mem hx]
      exact mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (by linarith [mem_Ioi.mp hx]) _)
    · rw [indicator_of_notMem hx]
  · rw [show (fun x ↦ Real.exp (lam * x) * f x) = (Ioi 1).indicator (fun x ↦ x ^ (-2 : ℝ)) from
      funext fun x ↦ by
        dsimp only [f]; by_cases hx : x ∈ Ioi (1 : ℝ)
        · rw [indicator_of_mem hx, indicator_of_mem hx, ← mul_assoc, ← Real.exp_add,
            show lam * x + -lam * x = 0 by ring, Real.exp_zero, one_mul]
        · simp [indicator_of_notMem hx],
      IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi zero_le_one)]
    exact integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  · rw [show (fun x ↦ Real.exp (lam * x) * (S x * f x)) =
        (Ioi 1).indicator (fun x ↦ x ^ ((k : ℝ) - 2)) from funext fun x ↦ by
      dsimp only [S, f]; by_cases hx : x ∈ Ioi (1 : ℝ)
      · have hx0 : 0 < x := zero_lt_one.trans hx
        rw [indicator_of_mem hx, indicator_of_mem hx, show
          Real.exp (lam * x) * (x ^ k * (Real.exp (-lam * x) * x ^ (-2 : ℝ))) =
          (Real.exp (lam * x) * Real.exp (-lam * x)) * (x ^ (k : ℝ) * x ^ (-2 : ℝ)) by
            rw [Real.rpow_natCast]; ring, ← Real.exp_add, ← Real.rpow_add hx0,
          show lam * x + -lam * x = 0 by ring, Real.exp_zero, one_mul, sub_eq_add_neg]
      · simp [indicator_of_notMem hx],
      IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi zero_le_one)]
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    exact not_integrableOn_Ioi_rpow_of_neg_one_le (by linarith)

/-- On $(0, \infty)$ with $\lambda = 4$, $B(x, y) = 2/y$, and $S(x) = x$, the full pure
fragmentation operator $\mathcal{B}$ fails to preserve
$L^1((0, \infty), \mathrm{e}^{\lambda x}\,\mathrm{d}x)$ even on densities satisfying B1 and B2. -/
theorem fe_unbounded_breakageOp_not_integrable :
    let lam : ℝ := 4; let B : ℝ → ℝ → ℝ := fun _ y ↦ 2 / y; let S : ℝ → ℝ := fun x ↦ x
    let f : ℝ → ℝ := (Ioi (1 : ℝ)).indicator (fun x ↦ Real.exp (-4 * x) * x ^ (-2 : ℝ))
    (∀ x y, B x y = ((1 : ℕ) + 1) * x ^ ((1 : ℕ) - 1) / y ^ (1 : ℕ)) ∧
    (∀ y > 0, (∫ x in Ioo 0 y, x * B x y) = y) ∧
    (∀ x ∈ Ioi (0 : ℝ), 0 ≤ S x ∧ S x ≤ x ^ (1 : ℕ)) ∧ (∀ x, 0 ≤ f x) ∧
    IntegrableOn (fun x ↦ Real.exp (lam * x) * f x) (Ioi 0) ∧
    ¬ IntegrableOn (fun x ↦ Real.exp (lam * x) * breakageOp B S f x) (Ioi 0) := by
  intro lam B S f
  have hb1 : ∀ x y, B x y = ((1 : ℕ) + 1) * x ^ ((1 : ℕ) - 1) / y ^ (1 : ℕ) :=
    fun _ _ ↦ by norm_num [B]
  have hsel := fe_unbounded_selection_not_integrable (lam := 4) (k := 1) (by norm_num) le_rfl
  refine ⟨hb1, (fe_b1_const_eq (c := 2) le_rfl (fun _ _ ↦ by norm_num [B])).mpr (by norm_num),
    fun x hx ↦ ⟨hx.le, by simp [S]⟩, hsel.2.2.1, hsel.2.2.2.1, fun hint ↦ ?_⟩
  have hint_norm : IntegrableOn (fun x ↦ Real.exp (4 * x) * |breakageOp B S f x|) (Ioi 1) :=
    (hint.mono_set (Ioi_subset_Ioi zero_le_one)).norm.congr (Eventually.of_forall fun x ↦ by
      simp [lam, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
  have hexp_int : ∀ x : ℝ, (∫ y in Ioi x, Real.exp (-4 * y)) = (1 / 4 : ℝ) * Real.exp (-4 * x) :=
    fun x ↦ by
      have htend : Tendsto (fun y : ℝ ↦ -(1 / 4 : ℝ) * Real.exp (-4 * y)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-4 : ℝ) < 0))).const_mul (-(1 / 4 : ℝ))
      have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
        (f := fun y : ℝ ↦ -(1 / 4 : ℝ) * Real.exp (-4 * y))
        (f' := fun y : ℝ ↦ Real.exp (-4 * y)) (a := x) (m := 0)
        (fun y _ ↦ by simpa [mul_comm, mul_left_comm, mul_assoc] using
          ((hasDerivAt_id y).const_mul (-4 : ℝ)).exp.const_mul (-(1 / 4 : ℝ)))
        (integrableOn_exp_mul_Ioi (by norm_num : (-4 : ℝ) < 0) x) htend
      linarith
  have hpt : ∀ x ∈ Ioi (1 : ℝ), (1 / 2 : ℝ) * x ^ (-1 : ℝ) ≤
    Real.exp (4 * x) * |breakageOp B S f x| := by
    intro x hx1; have hx0 : 0 < x := zero_lt_one.trans hx1
    have hpow_le : ∀ y ∈ Ioi x, y ^ (-2 : ℝ) ≤ x⁻¹ := fun y hxy ↦
      (Real.rpow_le_rpow_of_nonpos hx0 hxy.le (by norm_num)).trans
        ((Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)).trans_eq (Real.rpow_neg_one x))
    have hgain_eq : breakageGainOp B S f x =
      ∫ y in Ioi x, (2 * Real.exp (-4 * y)) * y ^ (-2 : ℝ) := by
      rw [breakageGainOp_apply]; refine setIntegral_congr_fun measurableSet_Ioi fun y hxy ↦ ?_
      dsimp only [B, S, f]; rw [indicator_of_mem (hx1.trans hxy)]; field_simp [(hx0.trans hxy).ne']
    have hcont : ContinuousOn (fun y : ℝ ↦ (2 * Real.exp (-4 * y)) * y ^ (-2 : ℝ)) (Ioi x) :=
      (by fun_prop : Continuous fun y : ℝ ↦ 2 * Real.exp (-4 * y)).continuousOn.mul
        (ContinuousOn.rpow_const continuousOn_id fun y hxy ↦ Or.inl (hx0.trans hxy).ne')
    have hgain_le : breakageGainOp B S f x ≤ (1 / 2 : ℝ) * Real.exp (-4 * x) * x⁻¹ := by
      rw [hgain_eq]
      calc (∫ y in Ioi x, (2 * Real.exp (-4 * y)) * y ^ (-2 : ℝ))
          ≤ ∫ y in Ioi x, (2 * x⁻¹) * Real.exp (-4 * y) := by
            have hdom : IntegrableOn (fun y : ℝ ↦ (2 * x⁻¹) * Real.exp (-4 * y)) (Ioi x) :=
              (integrableOn_exp_mul_Ioi (by norm_num : (-4 : ℝ) < 0) x).const_mul _
            refine setIntegral_mono_on (hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
              ?_) hdom measurableSet_Ioi fun y hxy ↦ by
                have := hpow_le y hxy; nlinarith [Real.exp_pos (-4 * y)]
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hxy
            have hy0 : 0 < y := hx0.trans hxy; have := hpow_le y hxy
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.rpow_nonneg hy0.le _)]
            nlinarith [Real.exp_pos (-4 * y)]
        _ = (1 / 2 : ℝ) * Real.exp (-4 * x) * x⁻¹ := by rw [integral_const_mul, hexp_int]; ring
    have hloss : breakageLossOp S f x = Real.exp (-4 * x) * x⁻¹ := by
      rw [breakageLossOp_apply]; dsimp only [S, f]; rw [indicator_of_mem hx1]
      have hx_pow : x * x ^ (-2 : ℝ) = x⁻¹ := by
        conv_lhs => arg 1; rw [← Real.rpow_one x]
        rw [← Real.rpow_add hx0, show (1 : ℝ) + -2 = -1 by norm_num, Real.rpow_neg_one]
      rw [show x * (Real.exp (-4 * x) * x ^ (-2 : ℝ)) = Real.exp (-4 * x) * (x * x ^ (-2 : ℝ)) by
        ring, hx_pow]
    have habs : (1 / 2 : ℝ) * Real.exp (-4 * x) * x⁻¹ ≤ |breakageOp B S f x| := by
      have hop_neg : breakageOp B S f x ≤ -(1 / 2 : ℝ) * Real.exp (-4 * x) * x⁻¹ := by
        rw [breakageOp_apply]; linarith
      have hnonpos : breakageOp B S f x ≤ 0 := by
        have := Real.exp_pos (-4 * x); have := inv_nonneg.mpr hx0.le; nlinarith
      rw [abs_of_nonpos hnonpos]; linarith
    calc (1 / 2 : ℝ) * x ^ (-1 : ℝ) =
      Real.exp (4 * x) * ((1 / 2 : ℝ) * Real.exp (-4 * x) * x⁻¹) := by
          rw [Real.rpow_neg_one, show Real.exp (4 * x) * ((1 / 2) * Real.exp (-4 * x) * x⁻¹) =
            (1 / 2) * (Real.exp (4 * x) * Real.exp (-4 * x)) * x⁻¹ by ring, ← Real.exp_add,
            show 4 * x + -4 * x = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ Real.exp (4 * x) * |breakageOp B S f x| :=
        mul_le_mul_of_nonneg_left habs (Real.exp_nonneg _)
  have hhalf : IntegrableOn (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ (-1 : ℝ)) (Ioi 1) := by
    have hcont_h : ContinuousOn (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ (-1 : ℝ)) (Ioi 1) :=
      continuousOn_const.mul
        (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (zero_lt_one.trans hx).ne')
    refine hint_norm.mono' (hcont_h.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (zero_lt_one.trans hx).le _))]
    exact hpt x hx
  exact not_integrableOn_Ioi_rpow_of_neg_one_le le_rfl
    (by simpa [IntegrableOn] using hhalf.const_mul 2)

private lemma exp_half_mul_sub_one_lt_one :
    ∀ y ∈ Ioc (0 : ℝ) 1, Real.exp ((1 / 2 : ℝ) * y) - 1 < 1 := by
  have hexp12 : Real.exp (1 / 2 : ℝ) < 2 := by
    have h14 : (3 / 4 : ℝ) ≤ (Real.exp (1 / 4 : ℝ))⁻¹ := by
      simpa [Real.exp_neg] using
        (by linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))] : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)))
    have hp := Real.exp_pos (1 / 4 : ℝ); have hm := mul_le_mul_of_nonneg_right h14 hp.le
    rw [inv_mul_cancel₀ hp.ne'] at hm; rw [show (1 / 2 : ℝ) =
      1 / 4 + 1 / 4 by norm_num, Real.exp_add]
    nlinarith
  intro y hy; have hle :=
    Real.exp_le_exp.mpr (by linarith [hy.2] : (1 / 2 : ℝ) * y ≤ 1 / 2); linarith

private noncomputable def feBenchmarkInit : Lp ℝ 1 (feWeightedMeasure (1 / 2) 1) :=
  (memLp_one_iff_integrable.mpr ((integrable_feWeightedMeasure_iff (1 / 2) 1).mpr
    ((Continuous.integrableOn_Icc (by fun_prop : Continuous fun x : ℝ ↦
      Real.exp ((1 / 2 : ℝ) * x) * 1)).mono_set Ioc_subset_Icc_self))).toLp _

private lemma feBenchmarkInit_ae :
    (feBenchmarkInit : ℝ → ℝ) =ᵐ[feWeightedMeasure (1 / 2) 1] fun _ ↦ 1 := MemLp.coeFn_toLp _

/-- Non-vacuity witness instantiating `fe_ahpetm_convergence_theorem2` on the benchmark parameters
$\lambda = 1/2$, $Y = 1$, $r = k = 1$, $c = 2$, $B(x, y) = 2/y$, $S(x) = x$, $t_0 = 1/10$, and
$u_0 \equiv 1$. -/
theorem fe_ahpetm_convergence_example :
    let lam : ℝ := 1 / 2; let Y : ℝ := 1; let t₀ : ℝ := 1 / 10; let r : ℕ := 1; let k : ℕ := 1
    let c : ℝ := 2; let B : ℝ → ℝ → ℝ := fun _ y ↦ 2 / y; let S : ℝ → ℝ := fun x ↦ x
    0 < c ∧ ∃ (u₀ : Lp ℝ 1 (feWeightedMeasure lam Y)) (u : FEBanach lam Y t₀), u₀ ≠ 0 ∧
      feTildeL (B := B) (S := S) (k := k) (by norm_num : 0 < lam) (by norm_num : 0 < Y) le_rfl
        (fun _ _ ↦ by norm_num [B, r]) measurable_id
        (fun x hx ↦ ⟨hx.1.le, by dsimp [S, k]; simp⟩) (by norm_num : 0 ≤ t₀) u₀ u = u ∧
      Tendsto (feBanachTrunc (B := B) (S := S) (k := k) (by norm_num : 0 < lam)
        (by norm_num : 0 < Y) le_rfl (fun _ _ ↦ by norm_num [B, r]) measurable_id
        (fun x hx ↦ ⟨hx.1.le, by dsimp [S, k]; simp⟩) (by norm_num : 0 ≤ t₀) u₀) atTop (𝓝 u) := by
  intro lam Y t₀ r k c B S
  have hb1 : ∀ x y, B x y = c * x ^ (r - 1) / y ^ r := fun _ _ ↦ by norm_num [B, c, r]
  have hϑ : 3 * (Nat.factorial k : ℝ) * t₀ / lam ^ k < 1 := by
    norm_num [Nat.factorial, k, t₀, lam]
  obtain ⟨u, hfix, _, htend, _⟩ := fe_ahpetm_convergence_theorem2
    (by norm_num : 0 < lam) (by norm_num : 0 < Y) le_rfl le_rfl (by norm_num [c]) hb1
    ((fe_b1_const_eq le_rfl hb1).mpr (by norm_num [c, r])) measurable_id
    (fun x hx ↦ ⟨hx.1.le, by dsimp [S, k]; simp⟩) exp_half_mul_sub_one_lt_one
    (by norm_num [t₀]) hϑ feBenchmarkInit
  refine ⟨by norm_num [c], feBenchmarkInit, u, fun hu0 ↦ ?_, hfix, htend⟩
  have hnorm0 : ‖feBenchmarkInit‖ = 0 := by rw [hu0, norm_zero]
  have hnorm_pos : (1 : ℝ) ≤ ‖feBenchmarkInit‖ := by
    rw [norm_lp_feWeightedMeasure, integral_congr_ae (g := fun x ↦ Real.exp (lam * x) * 1)
      (by filter_upwards [ae_eq_feWeightedMeasure_iff.mp feBenchmarkInit_ae] with x hx
          dsimp [lam, Y]; rw [hx]; norm_num)]
    calc (1 : ℝ) = ∫ _ in Ioc (0 : ℝ) Y, (1 : ℝ) := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num [Y])]; norm_num [Y]
      _ ≤ ∫ x in Ioc 0 Y, Real.exp (lam * x) * 1 := setIntegral_mono_on
          (integrableOn_const (C := (1 : ℝ)) (hs := by simp))
          ((Continuous.integrableOn_Icc (by fun_prop : Continuous fun x : ℝ ↦
            Real.exp (lam * x) * 1)).mono_set Ioc_subset_Icc_self)
          measurableSet_Ioc fun x hx ↦ by
            have := Real.one_le_exp (mul_nonneg (by norm_num [lam] : (0 : ℝ) ≤
              lam) hx.1.le); linarith
  linarith

/-- Counterexample to the literal $t_0^2$ contraction parameter
$\vartheta_{\mathrm{lit}} = k!\,t_0^2 / \lambda^{k+1}$ at $m = 1$ on $(0, 1]$. -/
theorem fe_ee_literal_vartheta_counterexample :
    let lam : ℝ := 1 / 2; let Y : ℝ := 1; let t₀ : ℝ := 1 / 10000; let r : ℕ := 1; let k : ℕ := 1
    let B : ℝ → ℝ → ℝ := fun _ y ↦ 2 / y; let S : ℝ → ℝ := fun x ↦ x
    let ϑ_lit : ℝ := (Nat.factorial k : ℝ) * t₀ ^ 2 / lam ^ (k + 1)
    0 < lam ∧ 0 < Y ∧ 1 ≤ r ∧ 1 ≤ k ∧ 0 ≤ t₀ ∧
    (∀ x y, B x y = ((r : ℝ) + 1) * x ^ (r - 1) / y ^ r) ∧
    (∀ y > 0, (∫ x in Ioo 0 y, x * B x y) = y) ∧ Measurable S ∧
    (∀ x ∈ Ioc 0 Y, 0 ≤ S x ∧ S x ≤ x ^ k) ∧
    (∀ y ∈ Ioc 0 Y, Real.exp (lam * y) - 1 < 1) ∧ ϑ_lit < 1 ∧
    ∃ (u₀ : Lp ℝ 1 (feWeightedMeasure lam Y)) (u : FEBanach lam Y t₀),
      feTildeL (B := B) (S := S) (k := k) (by norm_num : 0 < lam) (by norm_num : 0 < Y) le_rfl
        (fun _ _ ↦ by norm_num [B, r]) measurable_id
        (fun x hx ↦ ⟨hx.1.le, by dsimp [S, k]; simp⟩) (by norm_num : 0 ≤ t₀) u₀ u = u ∧
      (∀ w : FEBanach lam Y t₀, feTildeL (B := B) (S := S) (k := k) (by norm_num : 0 < lam)
        (by norm_num : 0 < Y) le_rfl (fun _ _ ↦ by norm_num [B, r]) measurable_id
        (fun x hx ↦ ⟨hx.1.le, by dsimp [S, k]; simp⟩) (by norm_num : 0 ≤ t₀) u₀ w = w → w = u) ∧
      Tendsto (feBanachTrunc (B := B) (S := S) (k := k) (by norm_num : 0 < lam)
        (by norm_num : 0 < Y) le_rfl (fun _ _ ↦ by norm_num [B, r]) measurable_id
        (fun x hx ↦ ⟨hx.1.le, by dsimp [S, k]; simp⟩) (by norm_num : 0 ≤ t₀) u₀) atTop (𝓝 u) ∧
      ϑ_lit ^ 1 / (1 - ϑ_lit) *
        ‖feBanachTerm (B := B) (S := S) (k := k) (by norm_num : 0 < lam)
          (by norm_num : 0 < Y) le_rfl (fun _ _ ↦ by norm_num [B, r]) measurable_id
          (fun x hx ↦ ⟨hx.1.le, by dsimp [S, k]; simp⟩) (by norm_num : 0 ≤ t₀) u₀ 1‖ <
        ‖u - feBanachTrunc (B := B) (S := S) (k := k) (by norm_num : 0 < lam)
          (by norm_num : 0 < Y) le_rfl (fun _ _ ↦ by norm_num [B, r]) measurable_id
          (fun x hx ↦ ⟨hx.1.le, by dsimp [S, k]; simp⟩) (by norm_num : 0 ≤ t₀) u₀ 1‖ := by
  intro lam Y t₀ r k B S ϑ_lit
  have hlam : 0 < lam := by norm_num [lam]
  have hY : 0 < Y := by norm_num [Y]
  have hr : 1 ≤ r := le_rfl; have hk : 1 ≤ k := le_rfl; have ht₀ : 0 ≤ t₀ := by norm_num [t₀]
  have hb1 : ∀ x y, B x y = ((r : ℝ) + 1) * x ^ (r - 1) / y ^ r := fun _ _ ↦ by norm_num [B, r]
  have hb2 : ∀ x ∈ Ioc 0 Y, 0 ≤ S x ∧ S x ≤ x ^ k := fun x hx ↦ ⟨hx.1.le, by simp [S, k]⟩
  have hmass : ∀ y > 0, (∫ x in Ioo 0 y, x * B x y) = y :=
    (fe_b1_const_eq (c := 2) hr fun _ _ ↦ by norm_num [B, r]).mpr (by norm_num [r])
  have hϑ_lit_val : ϑ_lit = 1 / 25000000 := by norm_num [ϑ_lit, k, t₀, lam]
  have hϑ_fe_val : (2 * (r : ℝ) + 1) / (r : ℝ) * Y ^ k * t₀ = 3 / 10000 := by norm_num [r, Y, k, t₀]
  obtain ⟨u, hfix, huniq, htend, herr⟩ :=
    fe_ahpetm_convergence_explicit hlam hY hr hb1 measurable_id
    hb2 ht₀ (by rw [hϑ_fe_val]; norm_num) feBenchmarkInit
  refine ⟨hlam, hY, hr, hk, ht₀, hb1, hmass, measurable_id, hb2, exp_half_mul_sub_one_lt_one,
    by rw [hϑ_lit_val]; norm_num, feBenchmarkInit, u, hfix, huniq, htend, ?_⟩
  let L := feLpCLM hlam hr hb1 measurable_id hb2
  let v₁ := feBanachTerm hlam hY hr hb1 measurable_id hb2 ht₀ feBenchmarkInit 1
  let v₂ := feBanachTerm hlam hY hr hb1 measurable_id hb2 ht₀ feBenchmarkInit 2
  let Ψ₁ := feBanachTrunc hlam hY hr hb1 measurable_id hb2 ht₀ feBenchmarkInit 1
  let Ψ₂ := feBanachTrunc hlam hY hr hb1 measurable_id hb2 ht₀ feBenchmarkInit 2
  have hg₁_ae : (L feBenchmarkInit : ℝ → ℝ) =ᵐ[feWeightedMeasure lam Y] fun x ↦ 2 - 3 * x := by
    refine (coeFn_feLpCLM_ae hlam hr hb1 measurable_id hb2 feBenchmarkInit).trans
      ((ae_congr_feTruncBreakageOp feBenchmarkInit_ae).trans ?_)
    rw [ae_eq_feWeightedMeasure_iff]; filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [feTruncBreakageOp_apply, setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ (2 : ℝ))
      fun y hy ↦ by have hy0 := (hx.1.trans hy.1).ne'; dsimp [B, S]; field_simp [hy0],
      setIntegral_const, Real.volume_real_Ioc_of_le hx.2, smul_eq_mul]; dsimp [S, Y]; ring
  have hg₂_ae : (L (L feBenchmarkInit) : ℝ → ℝ) =ᵐ[feWeightedMeasure lam Y]
      fun x ↦ 1 - 6 * x + 6 * x ^ 2 := by
    refine (coeFn_feLpCLM_ae hlam hr hb1 measurable_id hb2 (L feBenchmarkInit)).trans
      ((ae_congr_feTruncBreakageOp hg₁_ae).trans ?_)
    rw [ae_eq_feWeightedMeasure_iff]; filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [feTruncBreakageOp_apply, setIntegral_congr_fun measurableSet_Ioc (g := fun y ↦ 4 - 6 * y)
      fun y hy ↦ by have hy0 := (hx.1.trans hy.1).ne'; dsimp [B, S]; field_simp [hy0]; ring,
      ← intervalIntegral.integral_of_le hx.2, intervalIntegral.integral_sub intervalIntegrable_const
        ((by fun_prop : Continuous fun y : ℝ ↦ 6 * y).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
      smul_eq_mul]; dsimp [S, Y]; ring
  have hnorm_Lu₀ : ‖L feBenchmarkInit‖ ≤ 4 := by
    rw [norm_lp_feWeightedMeasure, integral_congr_ae (g := fun x ↦ Real.exp (lam * x) * |2 - 3 * x|)
      (by filter_upwards [ae_eq_feWeightedMeasure_iff.mp hg₁_ae] with x hx; rw [hx])]
    refine (setIntegral_mono_on
      ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self)
      (integrableOn_const (C := (4 : ℝ)) (hs := by simp)) measurableSet_Ioc fun x hx ↦ ?_).trans_eq
      (by rw [setIntegral_const, Real.volume_real_Ioc_of_le hY.le]; norm_num [Y])
    have hexp : Real.exp (lam * x) ≤ 2 := by linarith [exp_half_mul_sub_one_lt_one x hx]
    have habs : |2 - 3 * x| ≤ 2 :=
      abs_le.mpr ⟨by dsimp [Y] at hx; linarith [hx.2], by linarith [hx.1]⟩
    nlinarith [Real.exp_nonneg (lam * x), abs_nonneg (2 - 3 * x)]
  have hnorm_LLu₀ : 1 / 25 ≤ ‖L (L feBenchmarkInit)‖ := by
    rw [norm_lp_feWeightedMeasure, integral_congr_ae
      (g := fun x ↦ Real.exp (lam * x) * |1 - 6 * x + 6 * x ^ 2|)
      (by filter_upwards [ae_eq_feWeightedMeasure_iff.mp hg₂_ae] with x hx; rw [hx])]
    have hint : IntegrableOn (fun x ↦ Real.exp (lam * x) * |1 - 6 * x + 6 * x ^ 2|) (Ioc 0 Y) :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
    calc (1 / 25 : ℝ) = ∫ _ in Ioc (0 : ℝ) (1 / 10), (2 / 5 : ℝ) := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num)]; norm_num
      _ ≤ ∫ x in Ioc (0 : ℝ) (1 / 10), Real.exp (lam * x) * |1 - 6 * x + 6 * x ^ 2| := by
        refine setIntegral_mono_on (integrableOn_const (C := (2 / 5 : ℝ)) (hs := by simp))
          (hint.mono_set (Ioc_subset_Ioc_right (by norm_num [Y]))) measurableSet_Ioc fun x hx ↦ ?_
        have hexp : 1 ≤ Real.exp (lam * x) := Real.one_le_exp (by dsimp [lam]; linarith [hx.1])
        have hpoly : 2 / 5 ≤ |1 - 6 * x + 6 * x ^ 2| :=
          (by nlinarith [hx.1, hx.2] : (2 / 5 : ℝ) ≤ 1 - 6 * x + 6 * x ^ 2).trans (le_abs_self _)
        nlinarith
      _ ≤ ∫ x in Ioc 0 Y, Real.exp (lam * x) * |1 - 6 * x + 6 * x ^ 2| := setIntegral_mono_set hint
          (Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))
          (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioc_right (by norm_num [Y]) hx)
  have hv₁_eval : ∀ t : Icc (0 : ℝ) t₀, v₁ t = t.1 • L feBenchmarkInit := fun t ↦ by
    dsimp only [v₁]; rw [feBanachTerm, banachAhpetmTerm_one, feVolterra_apply,
      ElzakiTransform.volterraIntegral_apply, show feExtendTime ht₀
        (feBanachCLM hlam hr hb1 measurable_id hb2 t₀ hY (feConst lam Y t₀ feBenchmarkInit)) =
        fun _ ↦ L feBenchmarkInit from funext fun _ ↦ rfl, setIntegral_const,
      Real.volume_real_Ioc_of_le t.2.1, sub_zero]
  have hv₁_norm : ‖v₁‖ ≤ 4 * t₀ := (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ by
    rw [hv₁_eval t, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]; nlinarith [t.2.2,
      norm_nonneg (L feBenchmarkInit)]
  let t_end : Icc (0 : ℝ) t₀ := ⟨t₀, ⟨ht₀, le_rfl⟩⟩
  have hv₂_end : v₂ t_end = (t₀ ^ 2 / 2) • L (L feBenchmarkInit) := by
    dsimp only [v₂]; rw [feBanachTerm_eq_unaccelerated hlam hY hr hb1 measurable_id hb2 ht₀ _ 1,
      feVolterra_apply, ElzakiTransform.volterraIntegral_apply,
      setIntegral_congr_fun measurableSet_Ioc (g := fun s : ℝ ↦ s • L (L feBenchmarkInit))
        fun s hs ↦ by rw [feExtendTime_apply, Set.projIcc_of_mem ht₀ ⟨hs.1.le, hs.2⟩,
          feBanachCLM_apply, hv₁_eval, map_smul],
      integral_smul_const, ← intervalIntegral.integral_of_le ht₀, integral_id]; congr 1; ring
  have hv₂_norm : t₀ ^ 2 / 50 ≤ ‖v₂‖ := by
    have hle := ContinuousMap.norm_coe_le_norm v₂ t_end
    rw [hv₂_end, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hle; nlinarith
  have htri : ‖v₂‖ ≤ ‖u - Ψ₁‖ + ‖u - Ψ₂‖ := by
    have hdiff : Ψ₂ - Ψ₁ = v₂ := by
      dsimp only [Ψ₂, Ψ₁]; rw [feBanachTrunc, feBanachTrunc, banachAhpetmTrunc_succ _ _ _ 1,
        banachAhpetmTrunc_succ _ _ _ 0, banachAhpetmTrunc_zero, map_add, map_add, ← add_assoc,
          add_sub_cancel_left]
      dsimp only [v₂]; rw [feBanachTerm_eq_unaccelerated hlam hY hr hb1 measurable_id hb2 ht₀ _ 1,
        feBanachTerm, banachAhpetmTerm_one]
    rw [show v₂ = (u - Ψ₁) - (u - Ψ₂) by rw [sub_sub_sub_cancel_left, hdiff]]; exact norm_sub_le _ _
  have herr₂ : ‖u - Ψ₂‖ ≤ (3 / 10000 : ℝ) ^ 2 / (1 - 3 / 10000) * ‖v₁‖ := by
    have h2 := herr 2; rwa [hϑ_fe_val] at h2
  have hv₁_ub : ‖v₁‖ ≤ 4 / 10000 := by dsimp [t₀] at hv₁_norm; linarith
  have hv₂_lb : 1 / 5000000000 ≤ ‖v₂‖ := by dsimp [t₀] at hv₂_norm; linarith
  rw [hϑ_lit_val]; linarith [norm_nonneg v₁]

end Papers.arxiv_2301_03215
