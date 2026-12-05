module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Keddi, Aicha Nemsi, Abdelfeteh Fareh,
   "On the stability of a double porous elastic system with visco-porous dampings",
   arXiv:2307.12690, https://arxiv.org/abs/2307.12690. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.Spectral
public import Papers.arxiv_2307_12690.WellPosedness

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Multiplier Estimates, Lyapunov Functional, and Exponential Stability (Theorem 2)

This module constructs the antiderivative operator $L_*^2(0, \pi) \to H_0^1(0, \pi)$, defines
$F_1, F_2, F_3$, proves their differential inequalities
along strong solutions $U(t) = S(t) U_0$ (`U₀ ∈ D(𝒜)`), builds the Lyapunov functional
$\mathcal{L}$, and establishes uniform exponential stability and energy decay under both `χ₀ = 0
∧ χ₁ ≠ 0` (`IsStableRegime`) and the equal-wave-speed uncoupled
branch `β = 0 ∧ μ κ₁ / ρ = α ∧ μ κ₂ / ρ = γ` (`IsEqualWaveSpeedUncoupled`).

## Main declarations

* `antiderivL`: bounded linear antiderivative `L²_*(0, π) →L[ℝ] H¹₀(0, π)`.
* `F1`, `F1_hasDerivWithinAt_le`: first multiplier functional and Lemma 2.
* `F2`, `F2_hasDerivWithinAt_le`: second multiplier functional and Lemma 3.
* `F3`, `F3_hasDerivWithinAt_le`: third multiplier functional and Lemma 4.
* `lyapunov`, `doublePorousSemigroup_isUniformlyExponentiallyStable_of_stableOrUncoupled`,
  `doublePorousSemigroup_isUniformlyExponentiallyStable_of_isStableRegime`,
  `energy_exp_decay_of_stableOrUncoupled`, `energy_exp_decay_of_isStableRegime`: Lyapunov
  equivalence, exponential decay of `E(t)`, and Theorem 2.

## Source correspondence

* `main.tex` (`arXiv:2307.12690`):
  - Section 3 (`\label{4}`, lines 909–1000) — `F1`, `F1_hasDerivWithinAt_le`.
  - Section 3 (`\label{5}`, lines 1002–1049) — `F2`, `F2_hasDerivWithinAt_le`.
  - Section 3 (`\label{6}`, lines 1051–1069) — `F3`, `F3_hasDerivWithinAt_le`.
  - Section 3 (`\label{TH2}`, lines 851–905, 1071–1187) — `lyapunov`,
    `doublePorousSemigroup_isUniformlyExponentiallyStable_of_isStableRegime`,
    `energy_exp_decay_of_isStableRegime`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_12690

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval NNReal Real Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

local instance instIsFiniteMeasureOmegaPiExp :
    IsFiniteMeasure (volume.restrict (omegaPi : Set ℝ)) :=
  ⟨by simp⟩

/-! ### Section 1: Antiderivative `L²_*(0, π) → H¹₀(0, π)` -/

private lemma l2_integrableOn (f : L2Pi) : IntegrableOn f (Ioo 0 Real.pi) volume :=
  (Lp.memLp f).integrable one_le_two

private def antiderivFun (f : L2StarPi) (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, (f : L2Pi) s

private lemma antiderivFun_eLpNorm_le (f : L2StarPi) :
    eLpNorm (antiderivFun f) 2 (volume.restrict (omegaPi : Set ℝ)) ≤
      ENNReal.ofReal Real.pi * eLpNorm (f : L2Pi) 2 (volume.restrict (omegaPi : Set ℝ)) := by
  rw [show antiderivFun f = fun t ↦ ∫ s in (0 : ℝ)..t, (f : L2Pi) s from rfl]
  simpa only [sub_zero, Opens.coe_mk] using
    TauCeti.intervalIntegral.eLpNorm_primitive_le_mul_eLpNorm (p := (2 : ℝ≥0∞))
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) (l2_integrableOn _) (left_mem_Icc.2 Real.pi_pos.le)

private lemma antiderivFun_memLp (f : L2StarPi) :
    MemLp (antiderivFun f) 2 (volume.restrict (omegaPi : Set ℝ)) :=
  lt_of_le_of_lt (antiderivFun_eLpNorm_le f)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top (f : L2Pi)))

private lemma antideriv_hasWeakFDerivOn (f : L2StarPi) :
    TauCeti.HasWeakFDerivOn volume omegaPi (antiderivFun_memLp f).toLp
      (fun x ↦ innerSL ℝ ((f : L2Pi) x)) := by
  have hline1' := (TauCeti.hasWeakLineDerivOn_intervalIntegral_left (l2_integrableOn _)).congr_ae
    (antiderivFun_memLp f).coeFn_toLp.symm
  rw [TauCeti.hasWeakFDerivOn_iff]
  intro v
  have hlinev := hline1'.smul_direction v; rw [smul_eq_mul, mul_one] at hlinev
  refine hlinev.congr_ae_deriv (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, RCLike.inner_apply, conj_trivial]

private def antiderivH1 (f : L2StarPi) : H1Pi :=
  TauCeti.W1p.mk ((antiderivFun_memLp f).toLp) (f : L2Pi) (antideriv_hasWeakFDerivOn f)

private lemma antiderivH1_mem_w1p0 (f : L2StarPi) :
    antiderivH1 f ∈ TauCeti.w1p0Submodule volume omegaPi 2 := by
  rw [TauCeti.W1p.mem_w1p0Submodule_Ioo_iff (p := 2) ENNReal.coe_ne_top Real.pi_pos]
  exact ⟨by
      rw [antiderivH1, TauCeti.W1p.value_mk, TauCeti.W1p.gradient_mk]
      exact (antiderivFun_memLp f).coeFn_toLp,
    by rw [antiderivH1, TauCeti.W1p.gradient_mk]; exact (mem_l2StarSubmodule_iff _).mp f.2⟩

private lemma norm_antiderivFun_Lp_le (f : L2StarPi) :
    ‖(antiderivFun_memLp f).toLp‖ ≤ Real.pi * ‖(f : L2Pi)‖ := by
  have hlp : eLpNorm ((antiderivFun_memLp f).toLp : ℝ → ℝ) 2 (volume.restrict (omegaPi : Set ℝ)) =
      eLpNorm (antiderivFun f) 2 (volume.restrict (omegaPi : Set ℝ)) :=
    eLpNorm_congr_ae (antiderivFun_memLp f).coeFn_toLp
  have hle := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_lt_top (f : L2Pi)).ne)
    (antiderivFun_eLpNorm_le f)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal Real.pi_pos.le] at hle
  simpa only [Lp.norm_def, hlp] using hle

/-- Bounded linear antiderivative operator `f ↦ (x ↦ ∫₀^x f(s) ds)` mapping `L²_*(0, π)` into
`H¹₀(0, π)`. -/
def antiderivL : L2StarPi →L[ℝ] H10Pi :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨antiderivH1 f, antiderivH1_mem_w1p0 f⟩
      map_add' := fun f g ↦ by
        refine Subtype.ext (TauCeti.W1p.ext_value (Lp.ext ?_))
        dsimp only [antiderivH1]; rw [TauCeti.W1p.value_mk]
        refine ((antiderivFun_memLp (f + g)).coeFn_toLp.trans ?_).trans
          (TauCeti.W1p.value_add_ae (antiderivH1 f) (antiderivH1 g)).symm
        filter_upwards [ae_restrict_mem measurableSet_Ioo, (antiderivFun_memLp f).coeFn_toLp,
          (antiderivFun_memLp g).coeFn_toLp] with x hx hfx hgx
        have hsub : Ioo 0 x ⊆ Ioo 0 Real.pi := Ioo_subset_Ioo_right hx.2.le
        change antiderivFun (f + g) x =
          TauCeti.W1p.value (antiderivH1 f) x + TauCeti.W1p.value (antiderivH1 g) x
        dsimp only [antiderivH1]; rw [TauCeti.W1p.value_mk, TauCeti.W1p.value_mk, hfx, hgx]
        simp only [antiderivFun, intervalIntegral.integral_of_le hx.1.le,
          integral_Ioc_eq_integral_Ioo]
        rw [show ((f + g : L2StarPi) : L2Pi) = (f : L2Pi) + (g : L2Pi) from rfl,
          MeasureTheory.integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub
            (Lp.coeFn_add (f : L2Pi) (g : L2Pi)))]
        exact MeasureTheory.integral_add ((l2_integrableOn (f : L2Pi)).mono_set hsub)
          ((l2_integrableOn (g : L2Pi)).mono_set hsub)
      map_smul' := fun c f ↦ by
        refine Subtype.ext (TauCeti.W1p.ext_value (Lp.ext ?_))
        rw [RingHom.id_apply]; dsimp only [antiderivH1]; rw [TauCeti.W1p.value_mk]
        refine ((antiderivFun_memLp (c • f)).coeFn_toLp.trans ?_).trans
          (TauCeti.W1p.value_smul_ae c (antiderivH1 f)).symm
        filter_upwards [ae_restrict_mem measurableSet_Ioo, (antiderivFun_memLp f).coeFn_toLp]
          with x hx hfx
        have hsub : Ioo 0 x ⊆ Ioo 0 Real.pi := Ioo_subset_Ioo_right hx.2.le
        change antiderivFun (c • f) x = c * TauCeti.W1p.value (antiderivH1 f) x
        dsimp only [antiderivH1]; rw [TauCeti.W1p.value_mk, hfx]; dsimp only [antiderivFun]
        simp only [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
        rw [show ((c • f : L2StarPi) : L2Pi) = c • (f : L2Pi) from rfl,
          MeasureTheory.integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub
            (Lp.coeFn_smul c (f : L2Pi)))]
        simpa only [Pi.smul_apply, smul_eq_mul] using MeasureTheory.integral_const_mul c _ }
    (Real.pi + 1)
    (fun f ↦ by
      have hle := TauCeti.W1p.norm_le_norm_value_add_norm_gradient (antiderivH1 f)
      have hv : ‖TauCeti.W1p.value (antiderivH1 f)‖ ≤ Real.pi * ‖(f : L2Pi)‖ := by
        simpa only [antiderivH1, TauCeti.W1p.value_mk] using norm_antiderivFun_Lp_le f
      have hg : ‖TauCeti.W1p.gradient (antiderivH1 f)‖ = ‖(f : L2Pi)‖ := by
        rw [antiderivH1, TauCeti.W1p.gradient_mk]
      change ‖antiderivH1 f‖ ≤ (Real.pi + 1) * ‖(f : L2Pi)‖; linarith only [hle, hv, hg])

private lemma antiderivL_coe (f : L2StarPi) : (antiderivL f : H1Pi) = antiderivH1 f := rfl

theorem h10DerivL_antiderivL (f : L2StarPi) : h10DerivL (antiderivL f) = (f : L2Pi) := by
  rw [h10DerivL_apply, antiderivL_coe, h1DerivL_apply, antiderivH1, TauCeti.W1p.gradient_mk]

theorem norm_h10ValL_antiderivL_le (f : L2StarPi) :
    ‖h10ValL (antiderivL f)‖ ≤ Real.pi * ‖(f : L2Pi)‖ := by
  rw [h10ValL_apply, antiderivL_coe, h1ValL_apply, antiderivH1, TauCeti.W1p.value_mk]
  exact norm_antiderivFun_Lp_le f

/-! ### Section 2: Projections, calculus helpers, and integration by parts -/

private def toProdL (p : DoublePorousParams) : EnergyState p →L[ℝ] EnergyProd :=
  LinearMap.mkContinuous
    { toFun := EnergyState.toProd
      map_add' := EnergyState.toProd_add p
      map_smul' := fun r U ↦ by rw [EnergyState.toProd_smul, RingHom.id_apply] }
    (EnergyState.exists_norm_equiv p).choose
    fun U ↦ ((EnergyState.exists_norm_equiv p).choose_spec.choose_spec.2.2 U).1

private lemma toProdL_apply (p : DoublePorousParams) (U : EnergyState p) :
    toProdL p U = U.toProd := by
  dsimp only [toProdL]; rw [LinearMap.mkContinuous_apply]; rfl

private def proj2L (p : DoublePorousParams) := (ContinuousLinearMap.snd ℝ _ _).comp (toProdL p)
private def proj3L (p : DoublePorousParams) := (ContinuousLinearMap.snd ℝ _ _).comp (proj2L p)
private def proj4L (p : DoublePorousParams) := (ContinuousLinearMap.snd ℝ _ _).comp (proj3L p)
private def proj5L (p : DoublePorousParams) := (ContinuousLinearMap.snd ℝ _ _).comp (proj4L p)
private def projUL (p : DoublePorousParams) := (ContinuousLinearMap.fst ℝ _ _).comp (toProdL p)
private def projVL (p : DoublePorousParams) := (ContinuousLinearMap.fst ℝ _ _).comp (proj2L p)
private def projPhiH1L (p : DoublePorousParams) := (ContinuousLinearMap.fst ℝ _ _).comp (proj3L p)
private def projPhiVelL (p : DoublePorousParams) := (ContinuousLinearMap.fst ℝ _ _).comp (proj4L p)
private def projPsiH1L (p : DoublePorousParams) := (ContinuousLinearMap.fst ℝ _ _).comp (proj5L p)
private def projPsiVelL (p : DoublePorousParams) := (ContinuousLinearMap.snd ℝ _ _).comp (proj5L p)

private def l2StarValL : L2StarPi →L[ℝ] L2Pi := l2StarSubmodule.subtypeL
private def projUValL (p : DoublePorousParams) := h10ValL.comp (projUL p)
private def projUDerivL (p : DoublePorousParams) := h10DerivL.comp (projUL p)
private def projPhiStarL (p : DoublePorousParams) := h1StarValL.comp (projPhiH1L p)
private def projPhiDerivL (p : DoublePorousParams) := h1StarDerivL.comp (projPhiH1L p)
private def projPhiValL (p : DoublePorousParams) := l2StarValL.comp (projPhiStarL p)
private def projPhiVelL2L (p : DoublePorousParams) := l2StarValL.comp (projPhiVelL p)
private def projPsiStarL (p : DoublePorousParams) := h1StarValL.comp (projPsiH1L p)
private def projPsiDerivL (p : DoublePorousParams) := h1StarDerivL.comp (projPsiH1L p)
private def projPsiValL (p : DoublePorousParams) := l2StarValL.comp (projPsiStarL p)
private def projPsiVelL2L (p : DoublePorousParams) := l2StarValL.comp (projPsiVelL p)

private lemma projVL_apply (p : DoublePorousParams) (U : EnergyState p) :
    projVL p U = U.toProd.v := by change (toProdL p U).2.1 = _; rw [toProdL_apply, EnergyProd.v_def]
private lemma projUValL_apply (p : DoublePorousParams) (U : EnergyState p) :
    projUValL p U = h10ValL U.toProd.u := by
  change h10ValL (toProdL p U).1 = _; rw [toProdL_apply, EnergyProd.u_def]
private lemma projUDerivL_apply (p : DoublePorousParams) (U : EnergyState p) :
    projUDerivL p U = h10DerivL U.toProd.u := by
  change h10DerivL (toProdL p U).1 = _; rw [toProdL_apply, EnergyProd.u_def]
private lemma projPhiDerivL_apply (p : DoublePorousParams) (U : EnergyState p) :
    projPhiDerivL p U = h1DerivL (U.toProd.phi : H1Pi) := by
  change h1StarDerivL (toProdL p U).2.2.1 = _
  rw [toProdL_apply, h1StarDerivL_apply, EnergyProd.phi_def]
private lemma projPsiDerivL_apply (p : DoublePorousParams) (U : EnergyState p) :
    projPsiDerivL p U = h1DerivL (U.toProd.psi : H1Pi) := by
  change h1StarDerivL (toProdL p U).2.2.2.2.1 = _
  rw [toProdL_apply, h1StarDerivL_apply, EnergyProd.psi_def]
private lemma projPhiValL_apply (p : DoublePorousParams) (U : EnergyState p) :
    projPhiValL p U = h1ValL (U.toProd.phi : H1Pi) := by
  change (h1StarValL (toProdL p U).2.2.1 : L2Pi) = _
  rw [toProdL_apply, h1StarValL_coe, EnergyProd.phi_def]
private lemma projPsiValL_apply (p : DoublePorousParams) (U : EnergyState p) :
    projPsiValL p U = h1ValL (U.toProd.psi : H1Pi) := by
  change (h1StarValL (toProdL p U).2.2.2.2.1 : L2Pi) = _
  rw [toProdL_apply, h1StarValL_coe, EnergyProd.psi_def]
private lemma projPhiVelL2L_apply (p : DoublePorousParams) (U : EnergyState p) :
    projPhiVelL2L p U = (U.toProd.phiVel : L2Pi) := by
  change ((toProdL p U).2.2.2.1 : L2Pi) = _; rw [toProdL_apply, EnergyProd.phiVel_def]
private lemma projPsiVelL2L_apply (p : DoublePorousParams) (U : EnergyState p) :
    projPsiVelL2L p U = (U.toProd.psiVel : L2Pi) := by
  change ((toProdL p U).2.2.2.2.2 : L2Pi) = _; rw [toProdL_apply, EnergyProd.psiVel_def]

private lemma clm_inner_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : DoublePorousParams} (L₁ L₂ : EnergyState p →L[ℝ] E)
    {U : ℝ → EnergyState p} {U' : EnergyState p} {t : ℝ}
    (hU : HasDerivWithinAt U U' (Set.Ici 0) t) :
    HasDerivWithinAt (fun s ↦ ⟪L₁ (U s), L₂ (U s)⟫_ℝ)
      (⟪L₁ (U t), L₂ U'⟫_ℝ + ⟪L₁ U', L₂ (U t)⟫_ℝ) (Set.Ici 0) t :=
  (L₁.hasFDerivAt.comp_hasDerivWithinAt t hU).inner ℝ (L₂.hasFDerivAt.comp_hasDerivWithinAt t hU)

private lemma abs_mul_clm_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : DoublePorousParams} (c : ℝ) (L₁ L₂ : EnergyState p →L[ℝ] E) (U : EnergyState p) :
    |c * ⟪L₁ U, L₂ U⟫_ℝ| ≤ (|c| * (‖L₁‖ * ‖L₂‖)) * ‖U‖ ^ 2 := by
  have h1 : |⟪L₁ U, L₂ U⟫_ℝ| ≤ (‖L₁‖ * ‖L₂‖) * ‖U‖ ^ 2 :=
    (abs_real_inner_le_norm _ _).trans <|
      (mul_le_mul (L₁.le_opNorm U) (L₂.le_opNorm U) (norm_nonneg _) (by positivity)).trans_eq
        (by ring)
  rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

private lemma abs_mul_le_young {c eps : ℝ} (heps : 0 < eps) (x y : ℝ) :
    |c| * x * y ≤ eps * x ^ 2 + (c ^ 2 / (4 * eps)) * y ^ 2 := by
  have hsq : 0 ≤ (2 * eps * x - |c| * y) ^ 2 := sq_nonneg _
  have h4 : 4 * eps * (eps * x ^ 2 + (c ^ 2 / (4 * eps)) * y ^ 2 - |c| * x * y) =
      (2 * eps * x - |c| * y) ^ 2 := by have := heps.ne'; field_simp; rw [← sq_abs c]; ring
  nlinarith

private lemma sq_mul_le {a b : ℝ} (h : a ≤ b) (x : ℝ) : a * x ^ 2 ≤ b * x ^ 2 :=
  mul_le_mul_of_nonneg_right h (sq_nonneg x)

private lemma abs_inner_le_young {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c eps : ℝ} (heps : 0 < eps) (x y : E) :
    |c * ⟪x, y⟫_ℝ| ≤ eps * ‖x‖ ^ 2 + (c ^ 2 / (4 * eps)) * ‖y‖ ^ 2 := by
  have hcs : |c * ⟪x, y⟫_ℝ| ≤ |c| * ‖x‖ * ‖y‖ := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x y) (abs_nonneg _)
  exact hcs.trans (abs_mul_le_young heps ‖x‖ ‖y‖)

private lemma abs_inner_factor_le_young {c r eps : ℝ} (heps : 0 < eps) (x y : L2Pi) :
    |(c * r) * ⟪x, y⟫_ℝ| ≤ eps * c ^ 2 * ‖y‖ ^ 2 + (r ^ 2 / (4 * eps)) * ‖x‖ ^ 2 := by
  have hcs : |(c * r) * ⟪x, y⟫_ℝ| ≤ |r| * (|c| * ‖y‖) * ‖x‖ := by
    rw [abs_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x y) (by positivity)).trans_eq
      (by ring)
  have hy := abs_mul_le_young heps (|c| * ‖y‖) ‖x‖ (c := r)
  rw [mul_pow, sq_abs] at hy; linarith only [hcs, hy]

private lemma quad_2x2_inner_lower_bound {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (x y : L2Pi) :
    (1 / 2) * (a - b ^ 2 / c) * ‖x‖ ^ 2 + (1 / 2) * (c - b ^ 2 / a) * ‖y‖ ^ 2 ≤
      a * ‖x‖ ^ 2 + c * ‖y‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ := by
  have h1 : 0 ≤ (a / 2) * ‖x + (b / a) • y‖ ^ 2 := by positivity
  have h2 : 0 ≤ (c / 2) * ‖y + (b / c) • x‖ ^ 2 := by positivity
  rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1
  rw [norm_add_sq_real, inner_smul_right, real_inner_comm, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs] at h2
  have ha_ne := ha.ne'; have hc_ne := hc.ne'
  have hid : a * ‖x‖ ^ 2 + c * ‖y‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ -
      ((1 / 2) * (a - b ^ 2 / c) * ‖x‖ ^ 2 + (1 / 2) * (c - b ^ 2 / a) * ‖y‖ ^ 2) =
      (a / 2) * (‖x‖ ^ 2 + 2 * (b / a) * ⟪x, y⟫_ℝ + (b / a) ^ 2 * ‖y‖ ^ 2) +
        (c / 2) * (‖y‖ ^ 2 + 2 * (b / c) * ⟪x, y⟫_ℝ + (b / c) ^ 2 * ‖x‖ ^ 2) := by
    field_simp; ring
  linarith only [h1, h2, hid]

private lemma norm_h1ValL_sq_le_deriv_of_H1Star (φ : H1StarPi) :
    ‖h1ValL (φ : H1Pi)‖ ^ 2 ≤ ‖h1DerivL (φ : H1Pi)‖ ^ 2 := by
  rw [norm_L2Pi_sq_eq_integral, norm_L2Pi_sq_eq_integral]; exact integral_sq_le_deriv_sq_of_H1Star φ

private lemma ibp_h2Dirichlet_h10_exp (u2 : H2DirichletPi) (v : H10Pi) :
    ⟪h2Deriv2L (u2 : H2Pi), h10ValL v⟫_ℝ = -⟪h10DerivL (h2DirichletToH10L u2), h10DerivL v⟫_ℝ := by
  have hu2 : h10DerivL (h2DirichletToH10L u2) = h1DerivL (h2LowerL (u2 : H2Pi)) := by
    rw [h10DerivL_apply]; exact congrArg h1DerivL (h2DirichletToH10L_coe u2)
  rw [hu2, inner_L2Pi_eq_integral, inner_L2Pi_eq_integral,
    integral_H2_deriv2_mul_H10_eq_neg (u2 : H2Pi) v]

private lemma ibp_h1_h10Deriv_exp (φ : H1Pi) (v : H10Pi) :
    ⟪h1DerivL φ, h10ValL v⟫_ℝ = -⟪h1ValL φ, h10DerivL v⟫_ℝ := by
  rw [inner_L2Pi_eq_integral, inner_L2Pi_eq_integral]
  linarith only [integral_H1_mul_H10_deriv_eq_neg φ v]

private lemma ibp_h2Star_h1_exp (φ2 : H2StarPi) (v : H1Pi) :
    ⟪h2Deriv2L (φ2 : H2Pi), h1ValL v⟫_ℝ = -⟪h1DerivL (h2LowerL (φ2 : H2Pi)), h1DerivL v⟫_ℝ := by
  rw [inner_L2Pi_eq_integral, inner_L2Pi_eq_integral, integral_H2Star_deriv2_mul_H1_eq_neg φ2 v]

private lemma ibp_h2StarDeriv1_h2DirichletDeriv2 (φ2 : H2StarPi) (u2 : H2DirichletPi) :
    ⟪h1DerivL (h2LowerL (φ2 : H2Pi)), h2Deriv2L (u2 : H2Pi)⟫_ℝ =
      -⟪h2Deriv2L (φ2 : H2Pi), h10DerivL (h2DirichletToH10L u2)⟫_ℝ := by
  have hibp := integral_H2Star_deriv2_mul_H1_eq_neg φ2 (h2Deriv1W1pL (u2 : H2Pi))
  rw [h1ValL_h2Deriv1W1pL, ← h2Deriv2L_apply (u2 : H2Pi), ← h2DirichletToH10L_coe u2,
    ← h10DerivL_apply] at hibp
  rw [inner_L2Pi_eq_integral, inner_L2Pi_eq_integral]; linarith only [hibp]

private lemma neg_mul_inner_antideriv_young {r c δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    {v ant w : L2Pi} (hant : ‖ant‖ ≤ Real.pi * ‖w‖) :
    -(r * (c * ⟪v, ant⟫_ℝ)) ≤
      (δ / 2) * ‖v‖ ^ 2 + ((r * Real.pi * |c|) ^ 2 / (2 * δ)) * ‖w‖ ^ 2 := by
  have hcs : -(r * (c * ⟪v, ant⟫_ℝ)) ≤ (r * Real.pi * |c|) * ‖v‖ * ‖w‖ :=
    (neg_le_abs _).trans <| by
      rw [abs_mul, abs_mul, abs_of_nonneg hr]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hant (norm_nonneg _)))
        (abs_nonneg _)) hr).trans_eq (by ring)
  have hy := abs_mul_le_young (c := r * Real.pi * |c|) (eps := δ / 2) (by positivity) ‖v‖ ‖w‖
  rw [abs_of_nonneg (by positivity),
    show (r * Real.pi * |c|) ^ 2 / (4 * (δ / 2)) = (r * Real.pi * |c|) ^ 2 / (2 * δ) by ring] at hy
  linarith only [hcs, hy]

private lemma neg_mul_inner_le_young_quarter {c a : ℝ} (ha : 0 < a) (w phi : L2Pi) :
    -(c * ⟪w, phi⟫_ℝ) ≤ (a / 4) * ‖phi‖ ^ 2 + (c ^ 2 / a) * ‖w‖ ^ 2 := by
  have hy := abs_inner_le_young (c := c) (eps := a / 4) (by positivity) phi w
  rw [real_inner_comm, show c ^ 2 / (4 * (a / 4)) = c ^ 2 / a by have := ha.ne'; field_simp] at hy
  exact (neg_le_abs _).trans hy

private lemma half_sub_div_pos {a b c : ℝ} (hc : 0 < c) (h : 0 < a * c - b ^ 2) :
    0 < (1 / 2) * (a - b ^ 2 / c) := by
  rw [mul_pos_iff_of_pos_left (by norm_num), sub_pos, div_lt_iff₀ hc]; linarith only [h]

/-! ### Section 3: First multiplier `F1` and Lemma 2 -/

private lemma dl_v (p : DoublePorousParams) (d : OperatorDomainData) :
    (domainLift p d).toProd.v = h10ValL d.2.1 := domainLift_v p d
private lemma dl_uDeriv (p : DoublePorousParams) (d : OperatorDomainData) :
    h10DerivL (domainLift p d).toProd.u = h10DerivL (h2DirichletToH10L d.1) :=
  congrArg h10DerivL (domainLift_u p d)
private lemma dl_phiVal (p : DoublePorousParams) (d : OperatorDomainData) :
    h1ValL ((domainLift p d).toProd.phi : H1Pi) = h1ValL (h2LowerL (d.2.2.1 : H2Pi)) := by
  rw [domainLift_phi, h2StarToH1StarL_coe]
private lemma dl_phiDeriv (p : DoublePorousParams) (d : OperatorDomainData) :
    h1DerivL ((domainLift p d).toProd.phi : H1Pi) = h1DerivL (h2LowerL (d.2.2.1 : H2Pi)) := by
  rw [domainLift_phi, h2StarToH1StarL_coe]
private lemma dl_psiVal (p : DoublePorousParams) (d : OperatorDomainData) :
    h1ValL ((domainLift p d).toProd.psi : H1Pi) = h1ValL (h2LowerL (d.2.2.2.2.1 : H2Pi)) := by
  rw [domainLift_psi, h2StarToH1StarL_coe]
private lemma dl_psiDeriv (p : DoublePorousParams) (d : OperatorDomainData) :
    h1DerivL ((domainLift p d).toProd.psi : H1Pi) = h1DerivL (h2LowerL (d.2.2.2.2.1 : H2Pi)) := by
  rw [domainLift_psi, h2StarToH1StarL_coe]
private lemma dl_phiVel (p : DoublePorousParams) (d : OperatorDomainData) :
    ((domainLift p d).toProd.phiVel : L2Pi) = h1ValL (d.2.2.2.1 : H1Pi) := by
  rw [domainLift_phiVel, h1StarValL_coe]
private lemma dl_psiVel (p : DoublePorousParams) (d : OperatorDomainData) :
    ((domainLift p d).toProd.psiVel : L2Pi) = h1ValL (d.2.2.2.2.2 : H1Pi) := by
  rw [domainLift_psiVel, h1StarValL_coe]

private def F1Antideriv1L (p : DoublePorousParams) : EnergyState p →L[ℝ] L2Pi :=
  h10ValL.comp (antiderivL.comp (projPhiStarL p))

private def F1Antideriv2L (p : DoublePorousParams) : EnergyState p →L[ℝ] L2Pi :=
  h10ValL.comp (antiderivL.comp (projPsiStarL p))

private lemma F1Antideriv1L_apply (p : DoublePorousParams) (U : EnergyState p) :
    F1Antideriv1L p U = h10ValL (antiderivL (h1StarValL U.toProd.phi)) := by
  change h10ValL (antiderivL (h1StarValL (toProdL p U).2.2.1)) = _
  rw [toProdL_apply, EnergyProd.phi_def]

private lemma F1Antideriv2L_apply (p : DoublePorousParams) (U : EnergyState p) :
    F1Antideriv2L p U = h10ValL (antiderivL (h1StarValL U.toProd.psi)) := by
  change h10ValL (antiderivL (h1StarValL (toProdL p U).2.2.2.2.1)) = _
  rw [toProdL_apply, EnergyProd.psi_def]

/-- First multiplier functional `F₁(U)` of Section 3 (`\label{4}`, lines 914–919). -/
def F1 (p : DoublePorousParams) (U : EnergyState p) : ℝ :=
  p.kappa1 * ⟪(U.toProd.phiVel : L2Pi), h1ValL (U.toProd.phi : H1Pi)⟫_ℝ +
    p.kappa2 * ⟪(U.toProd.psiVel : L2Pi), h1ValL (U.toProd.psi : H1Pi)⟫_ℝ +
    (p.tau1 / 2) * ⟪h1ValL (U.toProd.phi : H1Pi), h1ValL (U.toProd.phi : H1Pi)⟫_ℝ +
    (p.tau4 / 2) * ⟪h1ValL (U.toProd.psi : H1Pi), h1ValL (U.toProd.psi : H1Pi)⟫_ℝ -
    (p.rho / p.mu) * ⟪U.toProd.v, h10ValL (antiderivL
      (p.b • h1StarValL U.toProd.phi + p.d • h1StarValL U.toProd.psi))⟫_ℝ

theorem F1_def (p : DoublePorousParams) (U : EnergyState p) :
    F1 p U = p.kappa1 * ⟪(U.toProd.phiVel : L2Pi), h1ValL (U.toProd.phi : H1Pi)⟫_ℝ +
      p.kappa2 * ⟪(U.toProd.psiVel : L2Pi), h1ValL (U.toProd.psi : H1Pi)⟫_ℝ +
      (p.tau1 / 2) * ⟪h1ValL (U.toProd.phi : H1Pi), h1ValL (U.toProd.phi : H1Pi)⟫_ℝ +
      (p.tau4 / 2) * ⟪h1ValL (U.toProd.psi : H1Pi), h1ValL (U.toProd.psi : H1Pi)⟫_ℝ -
      (p.rho / p.mu) * ⟪U.toProd.v, h10ValL (antiderivL
        (p.b • h1StarValL U.toProd.phi + p.d • h1StarValL U.toProd.psi))⟫_ℝ := by rfl

private lemma F1_eq_clms (p : DoublePorousParams) :
    F1 p = fun U ↦
      p.kappa1 * ⟪projPhiVelL2L p U, projPhiValL p U⟫_ℝ +
        p.kappa2 * ⟪projPsiVelL2L p U, projPsiValL p U⟫_ℝ +
        (p.tau1 / 2) * ⟪projPhiValL p U, projPhiValL p U⟫_ℝ +
        (p.tau4 / 2) * ⟪projPsiValL p U, projPsiValL p U⟫_ℝ -
        (p.rho / p.mu) * (p.b * ⟪projVL p U, F1Antideriv1L p U⟫_ℝ +
          p.d * ⟪projVL p U, F1Antideriv2L p U⟫_ℝ) := by
  ext U; simp only [F1_def, projPhiVelL2L_apply, projPhiValL_apply, projPsiVelL2L_apply,
    projPsiValL_apply, projVL_apply, F1Antideriv1L_apply, F1Antideriv2L_apply,
    map_add, map_smul, inner_add_right, inner_smul_right]

theorem continuous_F1 (p : DoublePorousParams) : Continuous (F1 p) := by
  rw [F1_eq_clms]; fun_prop

theorem exists_abs_F1_le (p : DoublePorousParams) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : EnergyState p, |F1 p U| ≤ C * ‖U‖ ^ 2 := by
  refine ⟨p.kappa1 * (‖projPhiVelL2L p‖ * ‖projPhiValL p‖) +
    p.kappa2 * (‖projPsiVelL2L p‖ * ‖projPsiValL p‖) +
    (p.tau1 / 2) * (‖projPhiValL p‖ * ‖projPhiValL p‖) +
    (p.tau4 / 2) * (‖projPsiValL p‖ * ‖projPsiValL p‖) +
    (p.rho / p.mu) * (|p.b| * (‖projVL p‖ * ‖F1Antideriv1L p‖) +
      |p.d| * (‖projVL p‖ * ‖F1Antideriv2L p‖)), ?_, fun U ↦ ?_⟩
  · have := p.kappa1_pos; have := p.kappa2_pos; have := p.tau1_pos; have := p.tau4_pos
    have := p.rho_pos; have := p.mu_pos; positivity
  · rw [F1_eq_clms]; dsimp only
    have t1 := abs_mul_clm_inner_le p.kappa1 (projPhiVelL2L p) (projPhiValL p) U
    have t2 := abs_mul_clm_inner_le p.kappa2 (projPsiVelL2L p) (projPsiValL p) U
    have t3 := abs_mul_clm_inner_le (p.tau1 / 2) (projPhiValL p) (projPhiValL p) U
    have t4 := abs_mul_clm_inner_le (p.tau4 / 2) (projPsiValL p) (projPsiValL p) U
    have t5 := abs_mul_clm_inner_le p.b (projVL p) (F1Antideriv1L p) U
    have t6 := abs_mul_clm_inner_le p.d (projVL p) (F1Antideriv2L p) U
    rw [abs_of_pos p.kappa1_pos] at t1; rw [abs_of_pos p.kappa2_pos] at t2
    rw [abs_of_pos (half_pos p.tau1_pos)] at t3; rw [abs_of_pos (half_pos p.tau4_pos)] at t4
    have hr : 0 ≤ p.rho / p.mu := (div_pos p.rho_pos p.mu_pos).le
    have h56 : |(p.rho / p.mu) * (p.b * ⟪projVL p U, F1Antideriv1L p U⟫_ℝ +
        p.d * ⟪projVL p U, F1Antideriv2L p U⟫_ℝ)| ≤
        (p.rho / p.mu) * (|p.b| * (‖projVL p‖ * ‖F1Antideriv1L p‖) +
          |p.d| * (‖projVL p‖ * ‖F1Antideriv2L p‖)) * ‖U‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg hr, mul_assoc]
      exact mul_le_mul_of_nonneg_left (((abs_add_le _ _).trans (add_le_add t5 t6)).trans_eq
        (by ring)) hr
    have h14 := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3)) t4)
    exact ((abs_sub _ _).trans (add_le_add h14 h56)).trans_eq (by ring)

private def F1DerivVal (p : DoublePorousParams) (U U' : EnergyState p) : ℝ :=
  p.kappa1 * (⟪(U.toProd.phiVel : L2Pi), h1ValL (U'.toProd.phi : H1Pi)⟫_ℝ +
      ⟪(U'.toProd.phiVel : L2Pi), h1ValL (U.toProd.phi : H1Pi)⟫_ℝ) +
    p.kappa2 * (⟪(U.toProd.psiVel : L2Pi), h1ValL (U'.toProd.psi : H1Pi)⟫_ℝ +
      ⟪(U'.toProd.psiVel : L2Pi), h1ValL (U.toProd.psi : H1Pi)⟫_ℝ) +
    (p.tau1 / 2) * (⟪h1ValL (U.toProd.phi : H1Pi), h1ValL (U'.toProd.phi : H1Pi)⟫_ℝ +
      ⟪h1ValL (U'.toProd.phi : H1Pi), h1ValL (U.toProd.phi : H1Pi)⟫_ℝ) +
    (p.tau4 / 2) * (⟪h1ValL (U.toProd.psi : H1Pi), h1ValL (U'.toProd.psi : H1Pi)⟫_ℝ +
      ⟪h1ValL (U'.toProd.psi : H1Pi), h1ValL (U.toProd.psi : H1Pi)⟫_ℝ) -
    (p.rho / p.mu) *
      (p.b * (⟪U.toProd.v, F1Antideriv1L p U'⟫_ℝ + ⟪U'.toProd.v, F1Antideriv1L p U⟫_ℝ) +
        p.d * (⟪U.toProd.v, F1Antideriv2L p U'⟫_ℝ + ⟪U'.toProd.v, F1Antideriv2L p U⟫_ℝ))

private lemma hasDerivWithinAt_F1 (p : DoublePorousParams)
    {U : ℝ → EnergyState p} {U' : EnergyState p} {t : ℝ}
    (hU : HasDerivWithinAt U U' (Set.Ici 0) t) :
    HasDerivWithinAt (fun s ↦ F1 p (U s)) (F1DerivVal p (U t) U') (Set.Ici 0) t := by
  have d1 := (clm_inner_hasDerivWithinAt (projPhiVelL2L p) (projPhiValL p) hU).const_mul p.kappa1
  have d2 := (clm_inner_hasDerivWithinAt (projPsiVelL2L p) (projPsiValL p) hU).const_mul p.kappa2
  have d3 := (clm_inner_hasDerivWithinAt (projPhiValL p) (projPhiValL p) hU).const_mul (p.tau1 / 2)
  have d4 := (clm_inner_hasDerivWithinAt (projPsiValL p) (projPsiValL p) hU).const_mul (p.tau4 / 2)
  have d5a := (clm_inner_hasDerivWithinAt (projVL p) (F1Antideriv1L p) hU).const_mul p.b
  have d5b := (clm_inner_hasDerivWithinAt (projVL p) (F1Antideriv2L p) hU).const_mul p.d
  rw [show (fun s ↦ F1 p (U s)) = _ from funext fun s ↦ congrFun (F1_eq_clms p) (U s)]
  convert (((d1.add d2).add d3).add d4).sub ((d5a.add d5b).const_mul (p.rho / p.mu)) using 1
  dsimp only [F1DerivVal]; simp only [projPhiVelL2L_apply, projPhiValL_apply,
    projPsiVelL2L_apply, projPsiValL_apply, projVL_apply]

private lemma F1DerivVal_abstract (p : DoublePorousParams)
    (v0 phiV psiV phiD psiD w1 w2 uD uDD phiDD psiDD v0' phiV' psiV' phiVel' psiVel'
      ant0_1 ant0_2 ant1_1 ant1_2 : L2Pi)
    (hv' : v0' = (1 / p.rho) • (p.mu • uDD + p.b • phiD + p.d • psiD))
    (hp' : phiV' = w1) (hs' : psiV' = w2)
    (hpv' : phiVel' = (1 / p.kappa1) • (p.alpha • phiDD + p.beta • psiDD - p.b • uD -
      p.alpha1 • phiV - p.alpha3 • psiV - p.tau1 • w1 - p.tau2 • w2))
    (hsv' : psiVel' = (1 / p.kappa2) • (p.beta • phiDD + p.gamma • psiDD - p.d • uD -
      p.alpha3 • phiV - p.alpha2 • psiV - p.tau3 • w1 - p.tau4 • w2))
    (hibp_pp : ⟪phiDD, phiV⟫_ℝ = -⟪phiD, phiD⟫_ℝ) (hibp_sp : ⟪psiDD, phiV⟫_ℝ = -⟪psiD, phiD⟫_ℝ)
    (hibp_ps : ⟪phiDD, psiV⟫_ℝ = -⟪phiD, psiD⟫_ℝ) (hibp_ss : ⟪psiDD, psiV⟫_ℝ = -⟪psiD, psiD⟫_ℝ)
    (hibp_au1 : ⟪uDD, ant0_1⟫_ℝ = -⟪uD, phiV⟫_ℝ) (hibp_au2 : ⟪uDD, ant0_2⟫_ℝ = -⟪uD, psiV⟫_ℝ)
    (hibp_ap1 : ⟪phiD, ant0_1⟫_ℝ = -⟪phiV, phiV⟫_ℝ) (hibp_ap2 : ⟪phiD, ant0_2⟫_ℝ = -⟪phiV, psiV⟫_ℝ)
    (hibp_as1 : ⟪psiD, ant0_1⟫_ℝ = -⟪psiV, phiV⟫_ℝ)
    (hibp_as2 : ⟪psiD, ant0_2⟫_ℝ = -⟪psiV, psiV⟫_ℝ) :
    p.kappa1 * (⟪w1, phiV'⟫_ℝ + ⟪phiVel', phiV⟫_ℝ) +
      p.kappa2 * (⟪w2, psiV'⟫_ℝ + ⟪psiVel', psiV⟫_ℝ) +
      (p.tau1 / 2) * (⟪phiV, phiV'⟫_ℝ + ⟪phiV', phiV⟫_ℝ) +
      (p.tau4 / 2) * (⟪psiV, psiV'⟫_ℝ + ⟪psiV', psiV⟫_ℝ) -
      (p.rho / p.mu) * (p.b * (⟪v0, ant1_1⟫_ℝ + ⟪v0', ant0_1⟫_ℝ) +
        p.d * (⟪v0, ant1_2⟫_ℝ + ⟪v0', ant0_2⟫_ℝ)) =
      -(p.alpha * ‖phiD‖ ^ 2 + p.gamma * ‖psiD‖ ^ 2 + 2 * p.beta * ⟪phiD, psiD⟫_ℝ) -
        ((p.alpha1 - p.b ^ 2 / p.mu) * ‖phiV‖ ^ 2 +
          (p.alpha2 - p.d ^ 2 / p.mu) * ‖psiV‖ ^ 2 +
          2 * (p.alpha3 - p.b * p.d / p.mu) * ⟪phiV, psiV⟫_ℝ) +
        p.kappa1 * ‖w1‖ ^ 2 + p.kappa2 * ‖w2‖ ^ 2 -
        p.tau2 * ⟪w2, phiV⟫_ℝ - p.tau3 * ⟪w1, psiV⟫_ℝ -
        (p.rho / p.mu) * (p.b * ⟪v0, ant1_1⟫_ℝ + p.d * ⟪v0, ant1_2⟫_ℝ) := by
  have hk1 := p.kappa1_pos.ne'; have hk2 := p.kappa2_pos.ne'
  have hrho := p.rho_pos.ne'; have hmu := p.mu_pos.ne'
  rw [hp', hpv', hs', hsv', hv']
  simp only [inner_smul_left, inner_sub_left, inner_add_left, RCLike.conj_to_real]
  rw [hibp_pp, hibp_sp, hibp_ps, hibp_ss, hibp_au1, hibp_au2, hibp_ap1, hibp_ap2, hibp_as1,
    hibp_as2, real_inner_comm psiD phiD, real_inner_comm psiV phiV, real_inner_comm phiV w1,
    real_inner_comm psiV w2]
  simp only [real_inner_self_eq_norm_sq]; field_simp; ring

private lemma h10DerivL_antiderivL_h2Star (φ : H2StarPi) :
    h10DerivL (antiderivL (h1StarValL (h2StarToH1StarL φ))) = h1ValL (h2LowerL (φ : H2Pi)) := by
  rw [h10DerivL_antiderivL, h1StarValL_coe]; exact congrArg h1ValL (h2StarToH1StarL_coe φ)

private lemma F1DerivVal_domainLift_eq (p : DoublePorousParams) (d : OperatorDomainData) :
    F1DerivVal p (domainLift p d) (operatorFormula p d) =
      -(p.alpha * ‖h1DerivL (h2LowerL (d.2.2.1 : H2Pi))‖ ^ 2 +
          p.gamma * ‖h1DerivL (h2LowerL (d.2.2.2.2.1 : H2Pi))‖ ^ 2 +
          2 * p.beta * ⟪h1DerivL (h2LowerL (d.2.2.1 : H2Pi)),
            h1DerivL (h2LowerL (d.2.2.2.2.1 : H2Pi))⟫_ℝ) -
        ((p.alpha1 - p.b ^ 2 / p.mu) * ‖h1ValL (h2LowerL (d.2.2.1 : H2Pi))‖ ^ 2 +
          (p.alpha2 - p.d ^ 2 / p.mu) * ‖h1ValL (h2LowerL (d.2.2.2.2.1 : H2Pi))‖ ^ 2 +
          2 * (p.alpha3 - p.b * p.d / p.mu) * ⟪h1ValL (h2LowerL (d.2.2.1 : H2Pi)),
            h1ValL (h2LowerL (d.2.2.2.2.1 : H2Pi))⟫_ℝ) +
        p.kappa1 * ‖h1ValL (d.2.2.2.1 : H1Pi)‖ ^ 2 +
        p.kappa2 * ‖h1ValL (d.2.2.2.2.2 : H1Pi)‖ ^ 2 -
        p.tau2 * ⟪h1ValL (d.2.2.2.2.2 : H1Pi), h1ValL (h2LowerL (d.2.2.1 : H2Pi))⟫_ℝ -
        p.tau3 * ⟪h1ValL (d.2.2.2.1 : H1Pi), h1ValL (h2LowerL (d.2.2.2.2.1 : H2Pi))⟫_ℝ -
        (p.rho / p.mu) *
          (p.b * ⟪h10ValL d.2.1, h10ValL (antiderivL (h1StarValL d.2.2.2.1))⟫_ℝ +
            p.d * ⟪h10ValL d.2.1, h10ValL (antiderivL (h1StarValL d.2.2.2.2.2))⟫_ℝ) := by
  conv_lhs =>
    dsimp only [F1DerivVal]
    simp only [F1Antideriv1L_apply, F1Antideriv2L_apply, dl_phiVel p d, dl_psiVel p d,
      dl_phiVal p d, dl_psiVal p d, dl_v p d, domainLift_phi p d, domainLift_psi p d,
      operatorFormula_phi p d, operatorFormula_psi p d, h2StarToH1StarL_coe d.2.2.1,
      h2StarToH1StarL_coe d.2.2.2.2.1]
  exact F1DerivVal_abstract p (h10ValL d.2.1) (h1ValL (h2LowerL (d.2.2.1 : H2Pi)))
    (h1ValL (h2LowerL (d.2.2.2.2.1 : H2Pi))) (h1DerivL (h2LowerL (d.2.2.1 : H2Pi)))
    (h1DerivL (h2LowerL (d.2.2.2.2.1 : H2Pi))) (h1ValL (d.2.2.2.1 : H1Pi))
    (h1ValL (d.2.2.2.2.2 : H1Pi)) (h10DerivL (h2DirichletToH10L d.1)) (h2Deriv2L (d.1 : H2Pi))
    (h2Deriv2L (d.2.2.1 : H2Pi)) (h2Deriv2L (d.2.2.2.2.1 : H2Pi))
    (operatorFormula p d).toProd.v (h1ValL (d.2.2.2.1 : H1Pi)) (h1ValL (d.2.2.2.2.2 : H1Pi))
    ((operatorFormula p d).toProd.phiVel : L2Pi) ((operatorFormula p d).toProd.psiVel : L2Pi)
    (h10ValL (antiderivL (h1StarValL (h2StarToH1StarL d.2.2.1))))
    (h10ValL (antiderivL (h1StarValL (h2StarToH1StarL d.2.2.2.2.1))))
    (h10ValL (antiderivL (h1StarValL d.2.2.2.1)))
    (h10ValL (antiderivL (h1StarValL d.2.2.2.2.2)))
    (operatorFormula_v p d) rfl rfl (operatorFormula_phiVel p d) (operatorFormula_psiVel p d)
    (ibp_h2Star_h1_exp d.2.2.1 (h2LowerL (d.2.2.1 : H2Pi)))
    (ibp_h2Star_h1_exp d.2.2.2.2.1 (h2LowerL (d.2.2.1 : H2Pi)))
    (ibp_h2Star_h1_exp d.2.2.1 (h2LowerL (d.2.2.2.2.1 : H2Pi)))
    (ibp_h2Star_h1_exp d.2.2.2.2.1 (h2LowerL (d.2.2.2.2.1 : H2Pi)))
    (by rw [ibp_h2Dirichlet_h10_exp d.1, h10DerivL_antiderivL_h2Star])
    (by rw [ibp_h2Dirichlet_h10_exp d.1, h10DerivL_antiderivL_h2Star])
    (by rw [ibp_h1_h10Deriv_exp (h2LowerL (d.2.2.1 : H2Pi)), h10DerivL_antiderivL_h2Star])
    (by rw [ibp_h1_h10Deriv_exp (h2LowerL (d.2.2.1 : H2Pi)), h10DerivL_antiderivL_h2Star])
    (by rw [ibp_h1_h10Deriv_exp (h2LowerL (d.2.2.2.2.1 : H2Pi)), h10DerivL_antiderivL_h2Star])
    (by rw [ibp_h1_h10Deriv_exp (h2LowerL (d.2.2.2.2.1 : H2Pi)), h10DerivL_antiderivL_h2Star])

private def f1Ah (p : DoublePorousParams) : ℝ := (1 / 2) * (p.alpha - p.beta ^ 2 / p.gamma)
private def f1Gh (p : DoublePorousParams) : ℝ := (1 / 2) * (p.gamma - p.beta ^ 2 / p.alpha)
private def f1Ah1 (p : DoublePorousParams) : ℝ :=
  (1 / 2) * ((p.alpha1 - p.b ^ 2 / p.mu) -
    (p.alpha3 - p.b * p.d / p.mu) ^ 2 / (p.alpha2 - p.d ^ 2 / p.mu))
private def f1Ah2 (p : DoublePorousParams) : ℝ :=
  (1 / 2) * ((p.alpha2 - p.d ^ 2 / p.mu) -
    (p.alpha3 - p.b * p.d / p.mu) ^ 2 / (p.alpha1 - p.b ^ 2 / p.mu))

private def f1M (p : DoublePorousParams) (δ : ℝ) : ℝ :=
  max (p.kappa1 + p.tau3 ^ 2 / f1Ah2 p + ((p.rho / p.mu) * Real.pi * |p.b|) ^ 2 / (2 * δ))
    (p.kappa2 + p.tau2 ^ 2 / f1Ah1 p + ((p.rho / p.mu) * Real.pi * |p.d|) ^ 2 / (2 * δ)) + 1

private lemma f1Ah_pos (p : DoublePorousParams) : 0 < f1Ah p :=
  half_sub_div_pos p.gamma_pos p.minor_alpha_gamma
private lemma f1Gh_pos (p : DoublePorousParams) : 0 < f1Gh p :=
  half_sub_div_pos p.alpha_pos (by linarith only [p.minor_alpha_gamma])
private lemma f1Ah1_pos (p : DoublePorousParams) : 0 < f1Ah1 p :=
  half_sub_div_pos p.schur2_pos p.minor_schur_pos
private lemma f1Ah2_pos (p : DoublePorousParams) : 0 < f1Ah2 p :=
  half_sub_div_pos p.schur1_pos (by linarith only [p.minor_schur_pos])

private lemma f1M_pos (p : DoublePorousParams) {δ : ℝ} (hδ : 0 < δ) : 0 < f1M p δ := by
  have := p.kappa1_pos; have := f1Ah2_pos p
  exact add_pos_of_nonneg_of_pos ((by positivity :
    0 ≤ p.kappa1 + p.tau3 ^ 2 / f1Ah2 p + ((p.rho / p.mu) * Real.pi * |p.b|) ^ 2 / (2 * δ)).trans
    (le_max_left _ _)) zero_lt_one

private lemma F1_bound_L2Pi (p : DoublePorousParams) {δ : ℝ} (hδ : 0 < δ)
    (v0 phiV psiV phiD psiD w1 w2 ant1 ant2 : L2Pi)
    (hant1 : ‖ant1‖ ≤ Real.pi * ‖w1‖) (hant2 : ‖ant2‖ ≤ Real.pi * ‖w2‖) :
    -(p.alpha * ‖phiD‖ ^ 2 + p.gamma * ‖psiD‖ ^ 2 + 2 * p.beta * ⟪phiD, psiD⟫_ℝ) -
        ((p.alpha1 - p.b ^ 2 / p.mu) * ‖phiV‖ ^ 2 +
          (p.alpha2 - p.d ^ 2 / p.mu) * ‖psiV‖ ^ 2 +
          2 * (p.alpha3 - p.b * p.d / p.mu) * ⟪phiV, psiV⟫_ℝ) +
        p.kappa1 * ‖w1‖ ^ 2 + p.kappa2 * ‖w2‖ ^ 2 -
        p.tau2 * ⟪w2, phiV⟫_ℝ - p.tau3 * ⟪w1, psiV⟫_ℝ -
        (p.rho / p.mu) * (p.b * ⟪v0, ant1⟫_ℝ + p.d * ⟪v0, ant2⟫_ℝ) ≤
      -f1Ah p * ‖phiD‖ ^ 2 - f1Gh p * ‖psiD‖ ^ 2 - (f1Ah1 p / 2) * ‖phiV‖ ^ 2 -
        (f1Ah2 p / 2) * ‖psiV‖ ^ 2 + δ * ‖v0‖ ^ 2 + f1M p δ * (‖w1‖ ^ 2 + ‖w2‖ ^ 2) := by
  have hah1 := f1Ah1_pos p; have hah2 := f1Ah2_pos p
  have hgrad : f1Ah p * ‖phiD‖ ^ 2 + f1Gh p * ‖psiD‖ ^ 2 ≤ _ :=
    quad_2x2_inner_lower_bound p.alpha_pos p.gamma_pos (b := p.beta) phiD psiD
  have hzero : f1Ah1 p * ‖phiV‖ ^ 2 + f1Ah2 p * ‖psiV‖ ^ 2 ≤ _ :=
    quad_2x2_inner_lower_bound p.schur1_pos p.schur2_pos
      (b := p.alpha3 - p.b * p.d / p.mu) phiV psiV
  have ht2 := neg_mul_inner_le_young_quarter (c := p.tau2) hah1 w2 phiV
  have ht3 := neg_mul_inner_le_young_quarter (c := p.tau3) hah2 w1 psiV
  have hrm : 0 ≤ p.rho / p.mu := (div_pos p.rho_pos p.mu_pos).le
  have ha1 := neg_mul_inner_antideriv_young (v := v0) (c := p.b) hrm hδ hant1
  have ha2 := neg_mul_inner_antideriv_young (v := v0) (c := p.d) hrm hδ hant2
  have hM1 : (p.kappa1 + p.tau3 ^ 2 / f1Ah2 p +
      ((p.rho / p.mu) * Real.pi * |p.b|) ^ 2 / (2 * δ)) * ‖w1‖ ^ 2 ≤ f1M p δ * ‖w1‖ ^ 2 :=
    sq_mul_le (le_add_of_le_of_nonneg (le_max_left _ _) zero_le_one) ‖w1‖
  have hM2 : (p.kappa2 + p.tau2 ^ 2 / f1Ah1 p +
      ((p.rho / p.mu) * Real.pi * |p.d|) ^ 2 / (2 * δ)) * ‖w2‖ ^ 2 ≤ f1M p δ * ‖w2‖ ^ 2 :=
    sq_mul_le (le_add_of_le_of_nonneg (le_max_right _ _) zero_le_one) ‖w2‖
  simp only [add_mul] at hM1 hM2
  have hphi : (f1Ah1 p / 4) * ‖phiV‖ ^ 2 - f1Ah1 p * ‖phiV‖ ^ 2 ≤
      -(f1Ah1 p / 2) * ‖phiV‖ ^ 2 := by nlinarith only [hah1, sq_nonneg ‖phiV‖]
  have hpsi : (f1Ah2 p / 4) * ‖psiV‖ ^ 2 - f1Ah2 p * ‖psiV‖ ^ 2 ≤
      -(f1Ah2 p / 2) * ‖psiV‖ ^ 2 := by nlinarith only [hah2, sq_nonneg ‖psiV‖]
  have hv0 : (δ / 2) * ‖v0‖ ^ 2 + (δ / 2) * ‖v0‖ ^ 2 = δ * ‖v0‖ ^ 2 := by ring
  rw [mul_add (f1M p δ)]
  linarith only [hgrad, hzero, ht2, ht3, ha1, ha2, hphi, hpsi, hv0, hM1, hM2]

private lemma F1_domainLift_le (p : DoublePorousParams) (d : OperatorDomainData)
    {δ : ℝ} (hδ : 0 < δ) :
    F1DerivVal p (domainLift p d) (operatorFormula p d) ≤
      -f1Ah p * ‖h1DerivL ((domainLift p d).toProd.phi : H1Pi)‖ ^ 2 -
        f1Gh p * ‖h1DerivL ((domainLift p d).toProd.psi : H1Pi)‖ ^ 2 -
        (f1Ah1 p / 2) * ‖h1ValL ((domainLift p d).toProd.phi : H1Pi)‖ ^ 2 -
        (f1Ah2 p / 2) * ‖h1ValL ((domainLift p d).toProd.psi : H1Pi)‖ ^ 2 +
        δ * ‖(domainLift p d).toProd.v‖ ^ 2 +
        f1M p δ * (‖((domainLift p d).toProd.phiVel : L2Pi)‖ ^ 2 +
          ‖((domainLift p d).toProd.psiVel : L2Pi)‖ ^ 2) := by
  have hb := F1_bound_L2Pi p hδ
    (h10ValL d.2.1) (h1ValL (h2LowerL (d.2.2.1 : H2Pi))) (h1ValL (h2LowerL (d.2.2.2.2.1 : H2Pi)))
    (h1DerivL (h2LowerL (d.2.2.1 : H2Pi))) (h1DerivL (h2LowerL (d.2.2.2.2.1 : H2Pi)))
    (h1ValL (d.2.2.2.1 : H1Pi)) (h1ValL (d.2.2.2.2.2 : H1Pi))
    (h10ValL (antiderivL (h1StarValL d.2.2.2.1)))
    (h10ValL (antiderivL (h1StarValL d.2.2.2.2.2)))
    ((norm_h10ValL_antiderivL_le (h1StarValL d.2.2.2.1)).trans_eq (by rw [h1StarValL_coe]))
    ((norm_h10ValL_antiderivL_le (h1StarValL d.2.2.2.2.2)).trans_eq (by rw [h1StarValL_coe]))
  refine (F1DerivVal_domainLift_eq p d).trans_le (hb.trans_eq ?_)
  simp only [dl_phiDeriv p d, dl_psiDeriv p d, dl_phiVal p d, dl_psiVal p d,
    dl_v p d, dl_phiVel p d, dl_psiVel p d]

private lemma strong_domain_lift (p : DoublePorousParams) (U₀ : (doublePorousOperator p).domain)
    {t : ℝ} (ht : 0 ≤ t) : ∃ d : OperatorDomainData,
    (doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator t (U₀ : EnergyState p) =
      domainLift p d ∧
    doublePorousOperator p ⟨(doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator t
      (U₀ : EnergyState p), (wellPosedness_strong p U₀).mem_domain ht⟩ = operatorFormula p d := by
  obtain ⟨d, hd⟩ := exists_operatorDomainMk_eq p ⟨_, (wellPosedness_strong p U₀).mem_domain ht⟩
  exact ⟨d, (congrArg Subtype.val hd).trans (operatorDomainMk_coe p d),
    (congrArg (doublePorousOperator p) hd).trans (doublePorousOperator_apply_domainLift p d)⟩

/-- **Lemma 2 (`\label{4}`, lines 909–1000)**: for every `δ > 0`, `F₁(S(t) U₀)` along strong
solutions `U₀ ∈ D(𝒜)` satisfies the coercive differential inequality with uniform constants
`ah, gh, ah1, ah2 > 0` depending only on `p` and `Mδ > 0` depending on `(p, δ)`. -/
theorem F1_hasDerivWithinAt_le (p : DoublePorousParams) :
    ∃ ah gh ah1 ah2 : ℝ, 0 < ah ∧ 0 < gh ∧ 0 < ah1 ∧ 0 < ah2 ∧
      ∀ (δ : ℝ), 0 < δ → ∃ Mδ : ℝ, 0 < Mδ ∧
        ∀ (U₀ : (doublePorousOperator p).domain) {t : ℝ}, 0 ≤ t →
          ∃ dF1 : ℝ, HasDerivWithinAt
            (fun s ↦ F1 p ((doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator
              s (U₀ : EnergyState p)))
            dF1 (Set.Ici 0) t ∧
            dF1 ≤ -ah * ‖h1DerivL
                (((doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator
                  t (U₀ : EnergyState p)).toProd.phi : H1Pi)‖ ^ 2 -
              gh * ‖h1DerivL
                (((doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator
                  t (U₀ : EnergyState p)).toProd.psi : H1Pi)‖ ^ 2 -
              (ah1 / 2) * ‖h1ValL
                (((doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator
                  t (U₀ : EnergyState p)).toProd.phi : H1Pi)‖ ^ 2 -
              (ah2 / 2) * ‖h1ValL
                (((doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator
                  t (U₀ : EnergyState p)).toProd.psi : H1Pi)‖ ^ 2 +
              δ * ‖((doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator
                t (U₀ : EnergyState p)).toProd.v‖ ^ 2 +
              Mδ * (‖(((doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator
                t (U₀ : EnergyState p)).toProd.phiVel : L2Pi)‖ ^ 2 +
                ‖(((doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator
                  t (U₀ : EnergyState p)).toProd.psiVel : L2Pi)‖ ^ 2) := by
  refine ⟨f1Ah p, f1Gh p, f1Ah1 p, f1Ah2 p, f1Ah_pos p, f1Gh_pos p, f1Ah1_pos p, f1Ah2_pos p,
    fun δ hδ ↦ ⟨f1M p δ, f1M_pos p hδ, fun U₀ t ht ↦ ?_⟩⟩
  obtain ⟨d, hUt, hAUt⟩ := strong_domain_lift p U₀ ht
  refine ⟨_, hasDerivWithinAt_F1 p ((wellPosedness_strong p U₀).hasDerivWithinAt ht), ?_⟩
  simpa only [← hUt, ← hAUt] using F1_domainLift_le p d hδ

/-! ### Section 4: Second multiplier `F2` and Lemma 3 -/

/-- Second multiplier functional `F₂(U)` of Section 3 (`\label{5}`, lines 1006–1010). -/
def F2 (p : DoublePorousParams) (sigma omega : ℝ) (U : EnergyState p) : ℝ :=
  p.rho * ⟪(sigma * p.alpha + omega * p.beta) • h1DerivL (U.toProd.phi : H1Pi) +
    (sigma * p.beta + omega * p.gamma) • h1DerivL (U.toProd.psi : H1Pi), U.toProd.v⟫_ℝ +
    p.mu * ⟪(sigma * p.kappa1) • (U.toProd.phiVel : L2Pi) +
      (omega * p.kappa2) • (U.toProd.psiVel : L2Pi), h10DerivL U.toProd.u⟫_ℝ

theorem F2_def (p : DoublePorousParams) (sigma omega : ℝ) (U : EnergyState p) :
    F2 p sigma omega U =
      p.rho * ⟪(sigma * p.alpha + omega * p.beta) • h1DerivL (U.toProd.phi : H1Pi) +
        (sigma * p.beta + omega * p.gamma) • h1DerivL (U.toProd.psi : H1Pi), U.toProd.v⟫_ℝ +
        p.mu * ⟪(sigma * p.kappa1) • (U.toProd.phiVel : L2Pi) +
          (omega * p.kappa2) • (U.toProd.psiVel : L2Pi), h10DerivL U.toProd.u⟫_ℝ := by rfl

private lemma F2_eq_clms (p : DoublePorousParams) (sigma omega : ℝ) :
    F2 p sigma omega = fun U ↦
      (p.rho * (sigma * p.alpha + omega * p.beta)) * ⟪projPhiDerivL p U, projVL p U⟫_ℝ +
        (p.rho * (sigma * p.beta + omega * p.gamma)) * ⟪projPsiDerivL p U, projVL p U⟫_ℝ +
        (p.mu * (sigma * p.kappa1)) * ⟪projPhiVelL2L p U, projUDerivL p U⟫_ℝ +
        (p.mu * (omega * p.kappa2)) * ⟪projPsiVelL2L p U, projUDerivL p U⟫_ℝ := by
  ext U; simp only [F2_def, projPhiDerivL_apply, projPsiDerivL_apply, projVL_apply,
    projPhiVelL2L_apply, projPsiVelL2L_apply, projUDerivL_apply,
    inner_add_left, inner_smul_left, RCLike.conj_to_real]
  ring

theorem continuous_F2 (p : DoublePorousParams) (sigma omega : ℝ) :
    Continuous (F2 p sigma omega) := by
  rw [F2_eq_clms]; fun_prop

theorem exists_abs_F2_le (p : DoublePorousParams) (sigma omega : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : EnergyState p, |F2 p sigma omega U| ≤ C * ‖U‖ ^ 2 := by
  refine ⟨|p.rho * (sigma * p.alpha + omega * p.beta)| * (‖projPhiDerivL p‖ * ‖projVL p‖) +
    |p.rho * (sigma * p.beta + omega * p.gamma)| * (‖projPsiDerivL p‖ * ‖projVL p‖) +
    |p.mu * (sigma * p.kappa1)| * (‖projPhiVelL2L p‖ * ‖projUDerivL p‖) +
    |p.mu * (omega * p.kappa2)| * (‖projPsiVelL2L p‖ * ‖projUDerivL p‖), by positivity, fun U ↦ ?_⟩
  rw [F2_eq_clms]; dsimp only
  have t1 := abs_mul_clm_inner_le (p.rho * (sigma * p.alpha + omega * p.beta))
    (projPhiDerivL p) (projVL p) U
  have t2 := abs_mul_clm_inner_le (p.rho * (sigma * p.beta + omega * p.gamma))
    (projPsiDerivL p) (projVL p) U
  have t3 := abs_mul_clm_inner_le (p.mu * (sigma * p.kappa1)) (projPhiVelL2L p) (projUDerivL p) U
  have t4 := abs_mul_clm_inner_le (p.mu * (omega * p.kappa2)) (projPsiVelL2L p) (projUDerivL p) U
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3)) t4)).trans_eq (by ring)

private def F2DerivVal (p : DoublePorousParams) (sigma omega : ℝ) (U U' : EnergyState p) : ℝ :=
  (p.rho * (sigma * p.alpha + omega * p.beta)) *
      (⟪h1DerivL (U.toProd.phi : H1Pi), U'.toProd.v⟫_ℝ +
        ⟪h1DerivL (U'.toProd.phi : H1Pi), U.toProd.v⟫_ℝ) +
    (p.rho * (sigma * p.beta + omega * p.gamma)) *
      (⟪h1DerivL (U.toProd.psi : H1Pi), U'.toProd.v⟫_ℝ +
        ⟪h1DerivL (U'.toProd.psi : H1Pi), U.toProd.v⟫_ℝ) +
    (p.mu * (sigma * p.kappa1)) *
      (⟪(U.toProd.phiVel : L2Pi), h10DerivL U'.toProd.u⟫_ℝ +
        ⟪(U'.toProd.phiVel : L2Pi), h10DerivL U.toProd.u⟫_ℝ) +
    (p.mu * (omega * p.kappa2)) *
      (⟪(U.toProd.psiVel : L2Pi), h10DerivL U'.toProd.u⟫_ℝ +
        ⟪(U'.toProd.psiVel : L2Pi), h10DerivL U.toProd.u⟫_ℝ)

private lemma hasDerivWithinAt_F2 (p : DoublePorousParams) (sigma omega : ℝ)
    {U : ℝ → EnergyState p} {U' : EnergyState p} {t : ℝ}
    (hU : HasDerivWithinAt U U' (Set.Ici 0) t) :
    HasDerivWithinAt (fun s ↦ F2 p sigma omega (U s))
      (F2DerivVal p sigma omega (U t) U') (Set.Ici 0) t := by
  have d1 := (clm_inner_hasDerivWithinAt (projPhiDerivL p) (projVL p) hU).const_mul
    (p.rho * (sigma * p.alpha + omega * p.beta))
  have d2 := (clm_inner_hasDerivWithinAt (projPsiDerivL p) (projVL p) hU).const_mul
    (p.rho * (sigma * p.beta + omega * p.gamma))
  have d3 := (clm_inner_hasDerivWithinAt (projPhiVelL2L p) (projUDerivL p) hU).const_mul
    (p.mu * (sigma * p.kappa1))
  have d4 := (clm_inner_hasDerivWithinAt (projPsiVelL2L p) (projUDerivL p) hU).const_mul
    (p.mu * (omega * p.kappa2))
  rw [show (fun s ↦ F2 p sigma omega (U s)) = _ from
    funext fun s ↦ congrFun (F2_eq_clms p sigma omega) (U s)]
  convert ((d1.add d2).add d3).add d4 using 1
  dsimp only [F2DerivVal]; simp only [projPhiDerivL_apply, projPsiDerivL_apply, projVL_apply,
    projPhiVelL2L_apply, projPsiVelL2L_apply, projUDerivL_apply]

private lemma F2DerivVal_abstract (p : DoublePorousParams) {sigma omega : ℝ}
    (hm1 : p.mu * sigma * p.kappa1 / p.rho = sigma * p.alpha + omega * p.beta)
    (hm2 : p.mu * omega * p.kappa2 / p.rho = sigma * p.beta + omega * p.gamma)
    (v0 phiV psiV phiD psiD w1 w2 uD vD w1D w2D uDD phiDD psiDD v0' phiVel' psiVel' : L2Pi)
    (hv' : v0' = (1 / p.rho) • (p.mu • uDD + p.b • phiD + p.d • psiD))
    (hpv' : phiVel' = (1 / p.kappa1) • (p.alpha • phiDD + p.beta • psiDD - p.b • uD -
      p.alpha1 • phiV - p.alpha3 • psiV - p.tau1 • w1 - p.tau2 • w2))
    (hsv' : psiVel' = (1 / p.kappa2) • (p.beta • phiDD + p.gamma • psiDD - p.d • uD -
      p.alpha3 • phiV - p.alpha2 • psiV - p.tau3 • w1 - p.tau4 • w2))
    (hibp_pu : ⟪phiD, uDD⟫_ℝ = -⟪phiDD, uD⟫_ℝ) (hibp_su : ⟪psiD, uDD⟫_ℝ = -⟪psiDD, uD⟫_ℝ)
    (hibp_wv1 : ⟪w1D, v0⟫_ℝ = -⟪w1, vD⟫_ℝ) (hibp_wv2 : ⟪w2D, v0⟫_ℝ = -⟪w2, vD⟫_ℝ) :
    (p.rho * (sigma * p.alpha + omega * p.beta)) * (⟪phiD, v0'⟫_ℝ + ⟪w1D, v0⟫_ℝ) +
      (p.rho * (sigma * p.beta + omega * p.gamma)) * (⟪psiD, v0'⟫_ℝ + ⟪w2D, v0⟫_ℝ) +
      (p.mu * (sigma * p.kappa1)) * (⟪w1, vD⟫_ℝ + ⟪phiVel', uD⟫_ℝ) +
      (p.mu * (omega * p.kappa2)) * (⟪w2, vD⟫_ℝ + ⟪psiVel', uD⟫_ℝ) =
      -(p.mu * (p.b * sigma + p.d * omega)) * ‖uD‖ ^ 2 +
        (p.b * (sigma * p.alpha + omega * p.beta)) * ‖phiD‖ ^ 2 +
        (p.d * (sigma * p.beta + omega * p.gamma)) * ‖psiD‖ ^ 2 +
        (p.d * (sigma * p.alpha + omega * p.beta) +
          p.b * (sigma * p.beta + omega * p.gamma)) * ⟪phiD, psiD⟫_ℝ -
        p.mu * (sigma * p.alpha1 + omega * p.alpha3) * ⟪phiV, uD⟫_ℝ -
        p.mu * (sigma * p.alpha3 + omega * p.alpha2) * ⟪psiV, uD⟫_ℝ -
        p.mu * (sigma * p.tau1 + omega * p.tau3) * ⟪w1, uD⟫_ℝ -
        p.mu * (sigma * p.tau2 + omega * p.tau4) * ⟪w2, uD⟫_ℝ := by
  have hrho := p.rho_pos.ne'; have hk1 := p.kappa1_pos.ne'; have hk2 := p.kappa2_pos.ne'
  have hm1' : p.rho * (sigma * p.alpha + omega * p.beta) = p.mu * (sigma * p.kappa1) := by
    rw [← hm1]; field_simp
  have hm2' : p.rho * (sigma * p.beta + omega * p.gamma) = p.mu * (omega * p.kappa2) := by
    rw [← hm2]; field_simp
  have hlhs : (p.rho * (sigma * p.alpha + omega * p.beta)) * (⟪phiD, v0'⟫_ℝ + ⟪w1D, v0⟫_ℝ) +
      (p.rho * (sigma * p.beta + omega * p.gamma)) * (⟪psiD, v0'⟫_ℝ + ⟪w2D, v0⟫_ℝ) +
      (p.mu * (sigma * p.kappa1)) * (⟪w1, vD⟫_ℝ + ⟪phiVel', uD⟫_ℝ) +
      (p.mu * (omega * p.kappa2)) * (⟪w2, vD⟫_ℝ + ⟪psiVel', uD⟫_ℝ) =
      (p.rho * (sigma * p.alpha + omega * p.beta)) * ⟪phiD, v0'⟫_ℝ +
      (p.rho * (sigma * p.beta + omega * p.gamma)) * ⟪psiD, v0'⟫_ℝ +
      (p.mu * (sigma * p.kappa1)) * ⟪phiVel', uD⟫_ℝ +
      (p.mu * (omega * p.kappa2)) * ⟪psiVel', uD⟫_ℝ := by
    rw [hibp_wv1, hibp_wv2]
    linear_combination (-⟪w1, vD⟫_ℝ) * hm1' + (-⟪w2, vD⟫_ℝ) * hm2'
  rw [hlhs, hv', hpv', hsv']
  simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_add_left,
    inner_add_right, RCLike.conj_to_real]
  rw [hibp_pu, hibp_su, real_inner_comm psiD phiD]
  simp only [real_inner_self_eq_norm_sq]; field_simp; ring

private lemma F2DerivVal_domainLift_eq (p : DoublePorousParams) {sigma omega : ℝ}
    (hm1 : p.mu * sigma * p.kappa1 / p.rho = sigma * p.alpha + omega * p.beta)
    (hm2 : p.mu * omega * p.kappa2 / p.rho = sigma * p.beta + omega * p.gamma)
    (d : OperatorDomainData) :
    F2DerivVal p sigma omega (domainLift p d) (operatorFormula p d) =
      -(p.mu * (p.b * sigma + p.d * omega)) * ‖h10DerivL (h2DirichletToH10L d.1)‖ ^ 2 +
        (p.b * (sigma * p.alpha + omega * p.beta)) *
          ‖h1DerivL (h2LowerL (d.2.2.1 : H2Pi))‖ ^ 2 +
        (p.d * (sigma * p.beta + omega * p.gamma)) *
          ‖h1DerivL (h2LowerL (d.2.2.2.2.1 : H2Pi))‖ ^ 2 +
        (p.d * (sigma * p.alpha + omega * p.beta) +
          p.b * (sigma * p.beta + omega * p.gamma)) *
          ⟪h1DerivL (h2LowerL (d.2.2.1 : H2Pi)),
            h1DerivL (h2LowerL (d.2.2.2.2.1 : H2Pi))⟫_ℝ -
        p.mu * (sigma * p.alpha1 + omega * p.alpha3) *
          ⟪h1ValL (h2LowerL (d.2.2.1 : H2Pi)), h10DerivL (h2DirichletToH10L d.1)⟫_ℝ -
        p.mu * (sigma * p.alpha3 + omega * p.alpha2) *
          ⟪h1ValL (h2LowerL (d.2.2.2.2.1 : H2Pi)), h10DerivL (h2DirichletToH10L d.1)⟫_ℝ -
        p.mu * (sigma * p.tau1 + omega * p.tau3) *
          ⟪h1ValL (d.2.2.2.1 : H1Pi), h10DerivL (h2DirichletToH10L d.1)⟫_ℝ -
        p.mu * (sigma * p.tau2 + omega * p.tau4) *
          ⟪h1ValL (d.2.2.2.2.2 : H1Pi), h10DerivL (h2DirichletToH10L d.1)⟫_ℝ := by
  conv_lhs =>
    dsimp only [F2DerivVal]
    simp only [dl_phiDeriv p d, dl_psiDeriv p d, dl_v p d, dl_phiVel p d, dl_psiVel p d,
      dl_uDeriv p d, operatorFormula_phi p d, operatorFormula_psi p d, operatorFormula_u p d]
  exact F2DerivVal_abstract p hm1 hm2 (h10ValL d.2.1)
    (h1ValL (h2LowerL (d.2.2.1 : H2Pi))) (h1ValL (h2LowerL (d.2.2.2.2.1 : H2Pi)))
    (h1DerivL (h2LowerL (d.2.2.1 : H2Pi))) (h1DerivL (h2LowerL (d.2.2.2.2.1 : H2Pi)))
    (h1ValL (d.2.2.2.1 : H1Pi)) (h1ValL (d.2.2.2.2.2 : H1Pi))
    (h10DerivL (h2DirichletToH10L d.1)) (h10DerivL d.2.1)
    (h1DerivL (d.2.2.2.1 : H1Pi)) (h1DerivL (d.2.2.2.2.2 : H1Pi))
    (h2Deriv2L (d.1 : H2Pi)) (h2Deriv2L (d.2.2.1 : H2Pi)) (h2Deriv2L (d.2.2.2.2.1 : H2Pi))
    (operatorFormula p d).toProd.v ((operatorFormula p d).toProd.phiVel : L2Pi)
    ((operatorFormula p d).toProd.psiVel : L2Pi)
    (operatorFormula_v p d) (operatorFormula_phiVel p d) (operatorFormula_psiVel p d)
    (ibp_h2StarDeriv1_h2DirichletDeriv2 d.2.2.1 d.1)
    (ibp_h2StarDeriv1_h2DirichletDeriv2 d.2.2.2.2.1 d.1)
    (ibp_h1_h10Deriv_exp (d.2.2.2.1 : H1Pi) d.2.1)
    (ibp_h1_h10Deriv_exp (d.2.2.2.2.2 : H1Pi) d.2.1)

private lemma neg_mul_inner_uD_young {mu : ℝ} (hmu : 0 < mu) (s r : ℝ) (x uD : L2Pi) :
    -(s * (r * ⟪x, uD⟫_ℝ)) ≤ (mu / 8) * s ^ 2 * ‖uD‖ ^ 2 + (2 * r ^ 2 / mu) * ‖x‖ ^ 2 := by
  have hy := abs_inner_factor_le_young (c := s) (r := r) (eps := mu / 8) (by positivity) x uD
  have := hmu.ne'; rw [show r ^ 2 / (4 * (mu / 8)) = 2 * r ^ 2 / mu by field_simp; ring] at hy
  have hneg : -(s * (r * ⟪x, uD⟫_ℝ)) ≤ |(s * r) * ⟪x, uD⟫_ℝ| := by
    rw [mul_assoc]; exact neg_le_abs _
  exact hneg.trans hy

private def f2M (p : DoublePorousParams) (sigma omega : ℝ) : ℝ :=
  let s := p.b * sigma + p.d * omega
  let c_phi := |s * (p.b * (sigma * p.alpha + omega * p.beta))| + 1 / 2 +
    2 * (p.mu * (sigma * p.alpha1 + omega * p.alpha3)) ^ 2 / p.mu
  let c_psi := |s * (p.d * (sigma * p.beta + omega * p.gamma))| +
    (s * (p.d * (sigma * p.alpha + omega * p.beta) +
      p.b * (sigma * p.beta + omega * p.gamma))) ^ 2 / 2 +
    2 * (p.mu * (sigma * p.alpha3 + omega * p.alpha2)) ^ 2 / p.mu
  let c_w1 := 2 * (p.mu * (sigma * p.tau1 + omega * p.tau3)) ^ 2 / p.mu
  let c_w2 := 2 * (p.mu * (sigma * p.tau2 + omega * p.tau4)) ^ 2 / p.mu
  max c_phi (max c_psi (max c_w1 c_w2)) + 1

private lemma f2M_pos (p : DoublePorousParams) (sigma omega : ℝ) : 0 < f2M p sigma omega := by
  dsimp only [f2M]
  exact add_pos_of_nonneg_of_pos ((by have := p.mu_pos; positivity :
    0 ≤ 2 * (p.mu * (sigma * p.tau1 + omega * p.tau3)) ^ 2 / p.mu).trans
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))) zero_lt_one

private lemma F2_bound_L2Pi (p : DoublePorousParams) (sigma omega : ℝ)
    (phiV psiV phiD psiD w1 w2 uD : L2Pi)
    (hphiV : ‖phiV‖ ^ 2 ≤ ‖phiD‖ ^ 2) (hpsiV : ‖psiV‖ ^ 2 ≤ ‖psiD‖ ^ 2) :
    (p.b * sigma + p.d * omega) *
        (-(p.mu * (p.b * sigma + p.d * omega)) * ‖uD‖ ^ 2 +
          (p.b * (sigma * p.alpha + omega * p.beta)) * ‖phiD‖ ^ 2 +
          (p.d * (sigma * p.beta + omega * p.gamma)) * ‖psiD‖ ^ 2 +
          (p.d * (sigma * p.alpha + omega * p.beta) +
            p.b * (sigma * p.beta + omega * p.gamma)) * ⟪phiD, psiD⟫_ℝ -
          p.mu * (sigma * p.alpha1 + omega * p.alpha3) * ⟪phiV, uD⟫_ℝ -
          p.mu * (sigma * p.alpha3 + omega * p.alpha2) * ⟪psiV, uD⟫_ℝ -
          p.mu * (sigma * p.tau1 + omega * p.tau3) * ⟪w1, uD⟫_ℝ -
          p.mu * (sigma * p.tau2 + omega * p.tau4) * ⟪w2, uD⟫_ℝ) ≤
      -(p.mu / 2) * (p.b * sigma + p.d * omega) ^ 2 * ‖uD‖ ^ 2 +
        f2M p sigma omega * (‖phiD‖ ^ 2 + ‖psiD‖ ^ 2 + ‖w1‖ ^ 2 + ‖w2‖ ^ 2) := by
  set s := p.b * sigma + p.d * omega; set a1 := p.b * (sigma * p.alpha + omega * p.beta)
  set a2 := p.d * (sigma * p.beta + omega * p.gamma)
  set a3 := p.d * (sigma * p.alpha + omega * p.beta) + p.b * (sigma * p.beta + omega * p.gamma)
  set r1 := p.mu * (sigma * p.alpha1 + omega * p.alpha3)
  set r2 := p.mu * (sigma * p.alpha3 + omega * p.alpha2)
  set r3 := p.mu * (sigma * p.tau1 + omega * p.tau3)
  set r4 := p.mu * (sigma * p.tau2 + omega * p.tau4)
  have hdist : s * (-(p.mu * s) * ‖uD‖ ^ 2 + a1 * ‖phiD‖ ^ 2 + a2 * ‖psiD‖ ^ 2 +
      a3 * ⟪phiD, psiD⟫_ℝ - r1 * ⟪phiV, uD⟫_ℝ - r2 * ⟪psiV, uD⟫_ℝ -
      r3 * ⟪w1, uD⟫_ℝ - r4 * ⟪w2, uD⟫_ℝ) =
      -(p.mu * s ^ 2 * ‖uD‖ ^ 2) + (s * a1) * ‖phiD‖ ^ 2 + (s * a2) * ‖psiD‖ ^ 2 +
        (s * a3) * ⟪phiD, psiD⟫_ℝ - s * (r1 * ⟪phiV, uD⟫_ℝ) - s * (r2 * ⟪psiV, uD⟫_ℝ) -
        s * (r3 * ⟪w1, uD⟫_ℝ) - s * (r4 * ⟪w2, uD⟫_ℝ) := by ring
  have hp := mul_le_mul_of_nonneg_right (le_abs_self (s * a1)) (sq_nonneg ‖phiD‖)
  have hs := mul_le_mul_of_nonneg_right (le_abs_self (s * a2)) (sq_nonneg ‖psiD‖)
  have hpp : (s * a3) * ⟪phiD, psiD⟫_ℝ ≤
      (1 / 2) * ‖phiD‖ ^ 2 + ((s * a3) ^ 2 / 2) * ‖psiD‖ ^ 2 := by
    have hy := abs_inner_le_young (c := s * a3) (eps := 1 / 2) (by norm_num) phiD psiD
    rw [show (4 * (1 / 2 : ℝ)) = 2 by norm_num] at hy; exact (le_abs_self _).trans hy
  have h1 := neg_mul_inner_uD_young p.mu_pos s r1 phiV uD
  have h2 := neg_mul_inner_uD_young p.mu_pos s r2 psiV uD
  have h3 := neg_mul_inner_uD_young p.mu_pos s r3 w1 uD
  have h4 := neg_mul_inner_uD_young p.mu_pos s r4 w2 uD
  have := p.mu_pos
  have h1p := mul_le_mul_of_nonneg_left hphiV (by positivity : 0 ≤ 2 * r1 ^ 2 / p.mu)
  have h2p := mul_le_mul_of_nonneg_left hpsiV (by positivity : 0 ≤ 2 * r2 ^ 2 / p.mu)
  have hm1 : (|s * a1| + 1 / 2 + 2 * r1 ^ 2 / p.mu) * ‖phiD‖ ^ 2 ≤
      f2M p sigma omega * ‖phiD‖ ^ 2 :=
    sq_mul_le (le_add_of_le_of_nonneg (le_max_left _ _) zero_le_one) ‖phiD‖
  have hm2 : (|s * a2| + (s * a3) ^ 2 / 2 + 2 * r2 ^ 2 / p.mu) * ‖psiD‖ ^ 2 ≤
      f2M p sigma omega * ‖psiD‖ ^ 2 :=
    sq_mul_le (le_add_of_le_of_nonneg ((le_max_left _ _).trans (le_max_right _ _)) zero_le_one)
      ‖psiD‖
  have hm3 : (2 * r3 ^ 2 / p.mu) * ‖w1‖ ^ 2 ≤ f2M p sigma omega * ‖w1‖ ^ 2 := sq_mul_le
    (le_add_of_le_of_nonneg (((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)) zero_le_one) ‖w1‖
  have hm4 : (2 * r4 ^ 2 / p.mu) * ‖w2‖ ^ 2 ≤ f2M p sigma omega * ‖w2‖ ^ 2 := sq_mul_le
    (le_add_of_le_of_nonneg (((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)) zero_le_one) ‖w2‖
  simp only [add_mul] at hm1 hm2
  have huD : -(p.mu * s ^ 2 * ‖uD‖ ^ 2) + 4 * ((p.mu / 8) * s ^ 2 * ‖uD‖ ^ 2) =
      -(p.mu / 2) * s ^ 2 * ‖uD‖ ^ 2 := by ring
  change s * _ ≤ _; rw [hdist, mul_add (f2M p sigma omega),
    mul_add (f2M p sigma omega), mul_add (f2M p sigma omega)]
  linarith only [hp, hs, hpp, h1, h2, h3, h4, h1p, h2p, hm1, hm2, hm3, hm4, huD]

private lemma norm_h2Star_val_le_deriv (φ : H2StarPi) :
    ‖h1ValL (h2LowerL (φ : H2Pi))‖ ^ 2 ≤ ‖h1DerivL (h2LowerL (φ : H2Pi))‖ ^ 2 := by
  rw [← h2StarToH1StarL_coe φ]; exact norm_h1ValL_sq_le_deriv_of_H1Star _

private lemma F2_domainLift_le (p : DoublePorousParams) {sigma omega : ℝ}
    (hm1 : p.mu * sigma * p.kappa1 / p.rho = sigma * p.alpha + omega * p.beta)
    (hm2 : p.mu * omega * p.kappa2 / p.rho = sigma * p.beta + omega * p.gamma)
    (d : OperatorDomainData) :
    (p.b * sigma + p.d * omega) * F2DerivVal p sigma omega (domainLift p d) (operatorFormula p d) ≤
      -(p.mu / 2) * (p.b * sigma + p.d * omega) ^ 2 * ‖h10DerivL (domainLift p d).toProd.u‖ ^ 2 +
        f2M p sigma omega * (‖h1DerivL ((domainLift p d).toProd.phi : H1Pi)‖ ^ 2 +
          ‖h1DerivL ((domainLift p d).toProd.psi : H1Pi)‖ ^ 2 +
          ‖((domainLift p d).toProd.phiVel : L2Pi)‖ ^ 2 +
          ‖((domainLift p d).toProd.psiVel : L2Pi)‖ ^ 2) := by
  have hb := F2_bound_L2Pi p sigma omega
    (h1ValL (h2LowerL (d.2.2.1 : H2Pi))) (h1ValL (h2LowerL (d.2.2.2.2.1 : H2Pi)))
    (h1DerivL (h2LowerL (d.2.2.1 : H2Pi))) (h1DerivL (h2LowerL (d.2.2.2.2.1 : H2Pi)))
    (h1ValL (d.2.2.2.1 : H1Pi)) (h1ValL (d.2.2.2.2.2 : H1Pi)) (h10DerivL (h2DirichletToH10L d.1))
    (norm_h2Star_val_le_deriv d.2.2.1) (norm_h2Star_val_le_deriv d.2.2.2.2.1)
  refine (congrArg ((p.b * sigma + p.d * omega) * ·)
    (F2DerivVal_domainLift_eq p hm1 hm2 d)).trans_le (hb.trans_eq ?_)
  simp only [dl_uDeriv p d, dl_phiDeriv p d, dl_psiDeriv p d, dl_phiVel p d, dl_psiVel p d]

/-- **Lemma 3 (`\label{5}`, lines 1002–1049)**: whenever `(sigma, omega)` satisfies the wave-speed
matching relations, there exists `M2 > 0` such that along strong solutions `U(t) = S(t) U₀`
(`U₀ ∈ D(𝒜)`), `(b σ + d ω) F₂(S(t) U₀)` satisfies the coercive `u_x`-dissipation estimate. -/
theorem F2_hasDerivWithinAt_le (p : DoublePorousParams) {sigma omega : ℝ}
    (hm1 : p.mu * sigma * p.kappa1 / p.rho = sigma * p.alpha + omega * p.beta)
    (hm2 : p.mu * omega * p.kappa2 / p.rho = sigma * p.beta + omega * p.gamma) :
    ∃ M2 : ℝ, 0 < M2 ∧ ∀ (U₀ : (doublePorousOperator p).domain) {t : ℝ}, 0 ≤ t →
      ∃ dF2 : ℝ, HasDerivWithinAt
        (fun s ↦ (p.b * sigma + p.d * omega) *
          F2 p sigma omega ((doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator
            s (U₀ : EnergyState p)))
        dF2 (Set.Ici 0) t ∧
        dF2 ≤ -(p.mu / 2) * (p.b * sigma + p.d * omega) ^ 2 *
            ‖h10DerivL ((doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator
              t (U₀ : EnergyState p)).toProd.u‖ ^ 2 +
          M2 * (‖h1DerivL (((doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator
              t (U₀ : EnergyState p)).toProd.phi : H1Pi)‖ ^ 2 +
            ‖h1DerivL (((doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator
              t (U₀ : EnergyState p)).toProd.psi : H1Pi)‖ ^ 2 +
            ‖(((doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator
              t (U₀ : EnergyState p)).toProd.phiVel : L2Pi)‖ ^ 2 +
            ‖(((doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator
              t (U₀ : EnergyState p)).toProd.psiVel : L2Pi)‖ ^ 2) := by
  refine ⟨f2M p sigma omega, f2M_pos p sigma omega, fun U₀ t ht ↦ ?_⟩
  obtain ⟨d, hUt, hAUt⟩ := strong_domain_lift p U₀ ht
  refine ⟨_, (hasDerivWithinAt_F2 p sigma omega
    ((wellPosedness_strong p U₀).hasDerivWithinAt ht)).const_mul _, ?_⟩
  simpa only [← hUt, ← hAUt] using F2_domainLift_le p hm1 hm2 d

/-! ### Section 5: Third multiplier `F3` and Lemma 4 -/

/-- Third multiplier functional `F₃(U) = -ρ ⟪v, u⟫` of Section 3 (`\label{6}`, line 1055). -/
def F3 (p : DoublePorousParams) (U : EnergyState p) : ℝ :=
  -p.rho * ⟪U.toProd.v, h10ValL U.toProd.u⟫_ℝ

theorem F3_def (p : DoublePorousParams) (U : EnergyState p) :
    F3 p U = -p.rho * ⟪U.toProd.v, h10ValL U.toProd.u⟫_ℝ := by rfl

private lemma F3_eq_clms (p : DoublePorousParams) :
    F3 p = fun U ↦ -p.rho * ⟪projVL p U, projUValL p U⟫_ℝ := by
  ext U; simp only [F3_def, projVL_apply, projUValL_apply]

theorem continuous_F3 (p : DoublePorousParams) : Continuous (F3 p) := by
  rw [F3_eq_clms]; fun_prop

theorem exists_abs_F3_le (p : DoublePorousParams) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : EnergyState p, |F3 p U| ≤ C * ‖U‖ ^ 2 := by
  refine ⟨p.rho * (‖projVL p‖ * ‖projUValL p‖), by have := p.rho_pos; positivity, fun U ↦ ?_⟩
  rw [F3_eq_clms]; simpa only [abs_neg, abs_of_pos p.rho_pos] using
    abs_mul_clm_inner_le (-p.rho) (projVL p) (projUValL p) U

private def F3DerivVal (p : DoublePorousParams) (U U' : EnergyState p) : ℝ :=
  -p.rho * (⟪U.toProd.v, h10ValL U'.toProd.u⟫_ℝ + ⟪U'.toProd.v, h10ValL U.toProd.u⟫_ℝ)

private lemma hasDerivWithinAt_F3 (p : DoublePorousParams)
    {U : ℝ → EnergyState p} {U' : EnergyState p} {t : ℝ}
    (hU : HasDerivWithinAt U U' (Set.Ici 0) t) :
    HasDerivWithinAt (fun s ↦ F3 p (U s)) (F3DerivVal p (U t) U') (Set.Ici 0) t := by
  rw [show (fun s ↦ F3 p (U s)) = _ from funext fun s ↦ congrFun (F3_eq_clms p) (U s)]
  convert (clm_inner_hasDerivWithinAt (projVL p) (projUValL p) hU).const_mul (-p.rho) using 1
  dsimp only [F3DerivVal]; simp only [projVL_apply, projUValL_apply]

private lemma F3DerivVal_abstract (p : DoublePorousParams)
    (v0 u0 uD phiV psiV phiD psiD uDD v0' u0' : L2Pi)
    (hv' : v0' = (1 / p.rho) • (p.mu • uDD + p.b • phiD + p.d • psiD)) (hu' : u0' = v0)
    (hibp_u : ⟪uDD, u0⟫_ℝ = -⟪uD, uD⟫_ℝ) (hibp_p : ⟪phiD, u0⟫_ℝ = -⟪phiV, uD⟫_ℝ)
    (hibp_s : ⟪psiD, u0⟫_ℝ = -⟪psiV, uD⟫_ℝ) :
    -p.rho * (⟪v0, u0'⟫_ℝ + ⟪v0', u0⟫_ℝ) =
      -p.rho * ‖v0‖ ^ 2 + p.mu * ‖uD‖ ^ 2 + p.b * ⟪uD, phiV⟫_ℝ + p.d * ⟪uD, psiV⟫_ℝ := by
  have hrho := p.rho_pos.ne'
  rw [hu', hv']; simp only [inner_smul_left, inner_add_left, RCLike.conj_to_real]
  rw [hibp_u, hibp_p, hibp_s, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm phiV uD, real_inner_comm psiV uD]
  field_simp; ring

private lemma F3_domainLift_le (p : DoublePorousParams) (d : OperatorDomainData) :
    F3DerivVal p (domainLift p d) (operatorFormula p d) ≤
      -p.rho * ‖(domainLift p d).toProd.v‖ ^ 2 +
        2 * p.mu * ‖h10DerivL (domainLift p d).toProd.u‖ ^ 2 +
        (p.b ^ 2 / (2 * p.mu)) * ‖h1ValL ((domainLift p d).toProd.phi : H1Pi)‖ ^ 2 +
        (p.d ^ 2 / (2 * p.mu)) * ‖h1ValL ((domainLift p d).toProd.psi : H1Pi)‖ ^ 2 := by
  have hcalc : F3DerivVal p (domainLift p d) (operatorFormula p d) =
      -p.rho * ‖h10ValL d.2.1‖ ^ 2 + p.mu * ‖h10DerivL (h2DirichletToH10L d.1)‖ ^ 2 +
        p.b * ⟪h10DerivL (h2DirichletToH10L d.1), h1ValL (h2LowerL (d.2.2.1 : H2Pi))⟫_ℝ +
        p.d * ⟪h10DerivL (h2DirichletToH10L d.1), h1ValL (h2LowerL (d.2.2.2.2.1 : H2Pi))⟫_ℝ := by
    conv_lhs =>
      dsimp only [F3DerivVal]; simp only [dl_v p d, domainLift_u p d, operatorFormula_u p d]
    exact F3DerivVal_abstract p (h10ValL d.2.1) (h10ValL (h2DirichletToH10L d.1))
      (h10DerivL (h2DirichletToH10L d.1)) (h1ValL (h2LowerL (d.2.2.1 : H2Pi)))
      (h1ValL (h2LowerL (d.2.2.2.2.1 : H2Pi))) (h1DerivL (h2LowerL (d.2.2.1 : H2Pi)))
      (h1DerivL (h2LowerL (d.2.2.2.2.1 : H2Pi))) (h2Deriv2L (d.1 : H2Pi))
      (operatorFormula p d).toProd.v (h10ValL d.2.1) (operatorFormula_v p d) rfl
      (ibp_h2Dirichlet_h10_exp d.1 (h2DirichletToH10L d.1))
      (ibp_h1_h10Deriv_exp (h2LowerL (d.2.2.1 : H2Pi)) (h2DirichletToH10L d.1))
      (ibp_h1_h10Deriv_exp (h2LowerL (d.2.2.2.2.1 : H2Pi)) (h2DirichletToH10L d.1))
  have hb := (le_abs_self _).trans (abs_inner_le_young (c := p.b) (eps := p.mu / 2)
    (half_pos p.mu_pos) (h10DerivL (h2DirichletToH10L d.1)) (h1ValL (h2LowerL (d.2.2.1 : H2Pi))))
  have hd := (le_abs_self _).trans (abs_inner_le_young (c := p.d) (eps := p.mu / 2)
    (half_pos p.mu_pos) (h10DerivL (h2DirichletToH10L d.1))
    (h1ValL (h2LowerL (d.2.2.2.2.1 : H2Pi))))
  rw [show 4 * (p.mu / 2) = 2 * p.mu by ring] at hb hd
  refine hcalc.trans_le ?_
  simp only [dl_v p d, dl_uDeriv p d, dl_phiVal p d, dl_psiVal p d]
  linarith only [hb, hd]

/-- **Lemma 4 (`\label{6}`, lines 1051–1069)**: along strong solutions `U(t) = S(t) U₀`
(`U₀ ∈ D(𝒜)`), `F₃(S(t) U₀)` satisfies
`F₃'(t) ≤ -ρ ‖v‖² + 2 μ ‖u_x‖² + (b² / (2 μ)) ‖φ‖² + (d² / (2 μ)) ‖ψ‖²`. -/
theorem F3_hasDerivWithinAt_le (p : DoublePorousParams)
    (U₀ : (doublePorousOperator p).domain) {t : ℝ} (ht : 0 ≤ t) :
    ∃ dF3 : ℝ, HasDerivWithinAt
      (fun s ↦ F3 p ((doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator
        s (U₀ : EnergyState p)))
      dF3 (Set.Ici 0) t ∧
      dF3 ≤ -p.rho * ‖((doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator
          t (U₀ : EnergyState p)).toProd.v‖ ^ 2 +
        2 * p.mu * ‖h10DerivL ((doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator
          t (U₀ : EnergyState p)).toProd.u‖ ^ 2 +
        (p.b ^ 2 / (2 * p.mu)) * ‖h1ValL
          (((doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator
            t (U₀ : EnergyState p)).toProd.phi : H1Pi)‖ ^ 2 +
        (p.d ^ 2 / (2 * p.mu)) * ‖h1ValL
          (((doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator
            t (U₀ : EnergyState p)).toProd.psi : H1Pi)‖ ^ 2 := by
  obtain ⟨d, hUt, hAUt⟩ := strong_domain_lift p U₀ ht
  refine ⟨_, hasDerivWithinAt_F3 p ((wellPosedness_strong p U₀).hasDerivWithinAt ht), ?_⟩
  simpa only [← hUt, ← hAUt] using F3_domainLift_le p d

/-! ### Section 6: Lyapunov functional and Theorem 2 -/

/-- Equivalent Lyapunov functional `ℒ(U)` of Section 3 (`main.tex:1071–1187`). -/
def lyapunov (p : DoublePorousParams) (sigma omega N N1 N2 : ℝ) (U : EnergyState p) : ℝ :=
  N * energy p U.toProd + N1 * F1 p U +
    N2 * (p.b * sigma + p.d * omega) * F2 p sigma omega U + F3 p U

theorem lyapunov_def (p : DoublePorousParams) (sigma omega N N1 N2 : ℝ) (U : EnergyState p) :
    lyapunov p sigma omega N N1 N2 U = N * energy p U.toProd + N1 * F1 p U +
      N2 * (p.b * sigma + p.d * omega) * F2 p sigma omega U + F3 p U := by rfl

theorem continuous_lyapunov (p : DoublePorousParams) (sigma omega N N1 N2 : ℝ) :
    Continuous (lyapunov p sigma omega N N1 N2) := by
  have he : Continuous (fun U : EnergyState p ↦ energy p U.toProd) := by
    rw [show (fun U : EnergyState p ↦ energy p U.toProd) = fun U ↦ (1 / 2 : ℝ) * ‖U‖ ^ 2 by
      ext U; rw [EnergyState.norm_sq_eq]; ring]
    fun_prop
  have h1 := continuous_F1 p; have h2 := continuous_F2 p sigma omega; have h3 := continuous_F3 p
  change Continuous fun U : EnergyState p ↦ N * energy p U.toProd + N1 * F1 p U +
    N2 * (p.b * sigma + p.d * omega) * F2 p sigma omega U + F3 p U
  fun_prop

private lemma two_mul_inner_le_sum_sq {c : ℝ} (x y : L2Pi) :
    c * (⟪x, y⟫_ℝ + ⟪y, x⟫_ℝ) ≤ |c| * ‖x‖ ^ 2 + |c| * ‖y‖ ^ 2 := by
  rw [real_inner_comm x y, show c * (⟪x, y⟫_ℝ + ⟪x, y⟫_ℝ) = (2 * c) * ⟪x, y⟫_ℝ by ring]
  have h : (2 * c) * ⟪x, y⟫_ℝ ≤ 2 * |c| * ‖x‖ * ‖y‖ := (le_abs_self _).trans <| by
    rw [abs_mul, abs_mul, abs_two]
    exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x y) (by positivity)).trans_eq
      (by ring)
  nlinarith only [h, abs_nonneg c, sq_nonneg (‖x‖ - ‖y‖)]

private def sumSq8 {p : DoublePorousParams} (U : EnergyState p) : ℝ :=
  ‖U.toProd.v‖ ^ 2 + ‖(U.toProd.phiVel : L2Pi)‖ ^ 2 + ‖(U.toProd.psiVel : L2Pi)‖ ^ 2 +
    ‖h10DerivL U.toProd.u‖ ^ 2 + ‖h1DerivL (U.toProd.phi : H1Pi)‖ ^ 2 +
    ‖h1DerivL (U.toProd.psi : H1Pi)‖ ^ 2 + ‖h1ValL (U.toProd.phi : H1Pi)‖ ^ 2 +
    ‖h1ValL (U.toProd.psi : H1Pi)‖ ^ 2

private def enerBoundCoeff (p : DoublePorousParams) : ℝ :=
  p.rho + p.kappa1 + p.kappa2 + p.mu + p.alpha + p.gamma + p.alpha1 + p.alpha2 +
    |p.beta| + |p.b| + |p.d| + |p.alpha3| + 1

private lemma enerBoundCoeff_pos (p : DoublePorousParams) : 0 < enerBoundCoeff p := by
  have := p.rho_pos; have := p.kappa1_pos; have := p.kappa2_pos; have := p.mu_pos
  have := p.alpha_pos; have := p.gamma_pos; have := p.alpha1_pos; have := p.alpha2_pos
  dsimp only [enerBoundCoeff]; positivity

private lemma energyInner_le_sum8 (p : DoublePorousParams) (U : EnergyState p) :
    ‖U‖ ^ 2 ≤ enerBoundCoeff p * sumSq8 U := by
  set C := enerBoundCoeff p
  have := p.rho_pos; have := p.kappa1_pos; have := p.kappa2_pos; have := p.mu_pos
  have := p.alpha_pos; have := p.gamma_pos; have := p.alpha1_pos; have := p.alpha2_pos
  have := abs_nonneg p.beta; have := abs_nonneg p.b
  have := abs_nonneg p.d; have := abs_nonneg p.alpha3
  rw [← real_inner_self_eq_norm_sq, EnergyState.inner_eq, energyInner_def, kineticInner_def,
    potentialInner_def]
  simp only [real_inner_self_eq_norm_sq]
  have hb1 := two_mul_inner_le_sum_sq (c := p.beta)
    (h1DerivL (U.toProd.phi : H1Pi)) (h1DerivL (U.toProd.psi : H1Pi))
  have hb2 := two_mul_inner_le_sum_sq (c := p.b)
    (h10DerivL U.toProd.u) (h1ValL (U.toProd.phi : H1Pi))
  have hb3 := two_mul_inner_le_sum_sq (c := p.d)
    (h10DerivL U.toProd.u) (h1ValL (U.toProd.psi : H1Pi))
  have hb4 := two_mul_inner_le_sum_sq (c := p.alpha3)
    (h1ValL (U.toProd.phi : H1Pi)) (h1ValL (U.toProd.psi : H1Pi))
  have hc : p.rho ≤ C ∧ p.kappa1 ≤ C ∧ p.kappa2 ≤ C ∧ p.mu + |p.b| + |p.d| ≤ C ∧
      p.alpha + |p.beta| ≤ C ∧ p.gamma + |p.beta| ≤ C ∧
      p.alpha1 + |p.b| + |p.alpha3| ≤ C ∧ p.alpha2 + |p.d| + |p.alpha3| ≤ C := by
    dsimp only [C, enerBoundCoeff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have b1 := sq_mul_le hc.1 ‖U.toProd.v‖
  have b2 := sq_mul_le hc.2.1 ‖(U.toProd.phiVel : L2Pi)‖
  have b3 := sq_mul_le hc.2.2.1 ‖(U.toProd.psiVel : L2Pi)‖
  have b4 := sq_mul_le hc.2.2.2.1 ‖h10DerivL U.toProd.u‖
  have b5 := sq_mul_le hc.2.2.2.2.1 ‖h1DerivL (U.toProd.phi : H1Pi)‖
  have b6 := sq_mul_le hc.2.2.2.2.2.1 ‖h1DerivL (U.toProd.psi : H1Pi)‖
  have b7 := sq_mul_le hc.2.2.2.2.2.2.1 ‖h1ValL (U.toProd.phi : H1Pi)‖
  have b8 := sq_mul_le hc.2.2.2.2.2.2.2 ‖h1ValL (U.toProd.psi : H1Pi)‖
  simp only [add_mul] at b4 b5 b6 b7 b8
  dsimp only [sumSq8]; simp only [mul_add]
  linarith only [hb1, hb2, hb3, hb4, b1, b2, b3, b4, b5, b6, b7, b8]

private lemma lyap_div_le {A B C c : ℝ} (hC : 0 < C) (hc : c ≤ 1)
    (hdiv : (B + 1) / C ≤ A) : A * (-C) + B ≤ -c := by
  have := (div_le_iff₀ hC).mp hdiv; linarith only [this, hc]

private lemma lyapunov_norm_equiv (p : DoublePorousParams) {sigma omega N N1 N2 C1 C2 C3 : ℝ}
    (hN1 : 0 ≤ N1) (hN2 : 0 ≤ N2) (hF1 : ∀ V : EnergyState p, |F1 p V| ≤ C1 * ‖V‖ ^ 2)
    (hF2 : ∀ V : EnergyState p, |F2 p sigma omega V| ≤ C2 * ‖V‖ ^ 2)
    (hF3 : ∀ V : EnergyState p, |F3 p V| ≤ C3 * ‖V‖ ^ 2)
    (hN : 2 * (N1 * C1 + N2 * |p.b * sigma + p.d * omega| * C2 + C3) + 2 ≤ N)
    (V : EnergyState p) :
    ‖V‖ ^ 2 ≤ lyapunov p sigma omega N N1 N2 V ∧
      lyapunov p sigma omega N N1 N2 V ≤
        (N / 2 + (N1 * C1 + N2 * |p.b * sigma + p.d * omega| * C2 + C3)) * ‖V‖ ^ 2 := by
  set s := p.b * sigma + p.d * omega
  set Cp := N1 * C1 + N2 * |s| * C2 + C3
  have h1 : |N1 * F1 p V| ≤ (N1 * C1) * ‖V‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg hN1, mul_assoc]; exact mul_le_mul_of_nonneg_left (hF1 V) hN1
  have h2 : |N2 * s * F2 p sigma omega V| ≤ (N2 * |s| * C2) * ‖V‖ ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hN2, mul_assoc, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hF2 V) (abs_nonneg s))
      hN2).trans_eq (by ring)
  have hp : |N1 * F1 p V + N2 * s * F2 p sigma omega V + F3 p V| ≤ Cp * ‖V‖ ^ 2 := by
    have ha := (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) (hF3 V))
    have hcp : Cp * ‖V‖ ^ 2 = (N1 * C1) * ‖V‖ ^ 2 + (N2 * |s| * C2) * ‖V‖ ^ 2 + C3 * ‖V‖ ^ 2 := by
      dsimp only [Cp]; ring
    linarith only [ha, hcp]
  obtain ⟨hl, hr⟩ := abs_le.mp hp
  have hlow := mul_le_mul_of_nonneg_right
    (show (1 : ℝ) ≤ N / 2 - Cp by dsimp only [Cp]; linarith only [hN]) (sq_nonneg ‖V‖)
  have hL : lyapunov p sigma omega N N1 N2 V =
      (N / 2) * ‖V‖ ^ 2 + (N1 * F1 p V + N2 * s * F2 p sigma omega V + F3 p V) := by
    rw [lyapunov_def,
      show energy p V.toProd = (1 / 2) * ‖V‖ ^ 2 by rw [EnergyState.norm_sq_eq]; ring]
    dsimp only [s]; ring
  rw [hL]; constructor <;> nlinarith only [hl, hr, hlow]

private abbrev dpS (p : DoublePorousParams) :=
  (doublePorousSemigroup p).toStronglyContinuousSemigroup

private lemma lyapunov_hasDerivWithinAt (p : DoublePorousParams) (sigma omega N N1 N2 : ℝ)
    (U₀ : (doublePorousOperator p).domain) {r : ℝ} (hr : 0 ≤ r) {dF1 dF2 dF3 : ℝ}
    (hF1d : HasDerivWithinAt (fun q ↦ F1 p ((dpS p).realOperator q (U₀ : EnergyState p)))
      dF1 (Set.Ici 0) r)
    (hF2d : HasDerivWithinAt (fun q ↦ (p.b * sigma + p.d * omega) *
      F2 p sigma omega ((dpS p).realOperator q (U₀ : EnergyState p))) dF2 (Set.Ici 0) r)
    (hF3d : HasDerivWithinAt (fun q ↦ F3 p ((dpS p).realOperator q (U₀ : EnergyState p)))
      dF3 (Set.Ici 0) r) :
    HasDerivWithinAt (fun q ↦ lyapunov p sigma omega N N1 N2
      ((dpS p).realOperator q (U₀ : EnergyState p)))
      (N * ⟪doublePorousOperator p ⟨(dpS p).realOperator r (U₀ : EnergyState p),
        (wellPosedness_strong p U₀).mem_domain hr⟩,
        (dpS p).realOperator r (U₀ : EnergyState p)⟫_ℝ + N1 * dF1 + N2 * dF2 + dF3)
      (Set.Ici 0) r := by
  rw [show (fun q ↦ lyapunov p sigma omega N N1 N2 ((dpS p).realOperator q (U₀ : EnergyState p))) =
      fun q ↦ N * energy p ((dpS p).realOperator q (U₀ : EnergyState p)).toProd +
        N1 * F1 p ((dpS p).realOperator q (U₀ : EnergyState p)) +
        N2 * ((p.b * sigma + p.d * omega) * F2 p sigma omega
          ((dpS p).realOperator q (U₀ : EnergyState p))) +
        F3 p ((dpS p).realOperator q (U₀ : EnergyState p)) by ext q; rw [lyapunov_def]; ring]
  exact ((((energy_hasDerivWithinAt_eq p U₀ hr).const_mul N).add (hF1d.const_mul N1)).add
    (hF2d.const_mul N2)).add hF3d

private lemma lyapunov_dL_le_neg_mul_sum8
    {N N1 N2 c_diss cTau ah gh ah1 ah2 M2 Mδ δ mu rho b d s : ℝ}
    {dE dF1 dF2 dF3 v w1 w2 uD phiD psiD phiV psiV : ℝ}
    (hN : 0 ≤ N) (hN1 : 0 ≤ N1) (hN2 : 0 ≤ N2) (hEd : dE ≤ -cTau * (w1 ^ 2 + w2 ^ 2))
    (h1b : dF1 ≤ -ah * phiD ^ 2 - gh * psiD ^ 2 - (ah1 / 2) * phiV ^ 2 -
      (ah2 / 2) * psiV ^ 2 + δ * v ^ 2 + Mδ * (w1 ^ 2 + w2 ^ 2))
    (h2b : dF2 ≤ -(mu / 2) * s ^ 2 * uD ^ 2 + M2 * (phiD ^ 2 + psiD ^ 2 + w1 ^ 2 + w2 ^ 2))
    (h3b : dF3 ≤ -rho * v ^ 2 + 2 * mu * uD ^ 2 +
      (b ^ 2 / (2 * mu)) * phiV ^ 2 + (d ^ 2 / (2 * mu)) * psiV ^ 2)
    (hc_u : N2 * (-(mu / 2) * s ^ 2) + 2 * mu ≤ -c_diss) (hc_v : N1 * δ + (-rho) ≤ -c_diss)
    (hc_phiD : N1 * (-ah) + N2 * M2 ≤ -c_diss) (hc_psiD : N1 * (-gh) + N2 * M2 ≤ -c_diss)
    (hc_phiV : N1 * (-(ah1 / 2)) + b ^ 2 / (2 * mu) ≤ -c_diss)
    (hc_psiV : N1 * (-(ah2 / 2)) + d ^ 2 / (2 * mu) ≤ -c_diss)
    (hc_w : N * (-cTau) + N1 * Mδ + N2 * M2 ≤ -c_diss) :
    N * dE + N1 * dF1 + N2 * dF2 + dF3 ≤
      -c_diss * (v ^ 2 + w1 ^ 2 + w2 ^ 2 + uD ^ 2 + phiD ^ 2 + psiD ^ 2 +
        phiV ^ 2 + psiV ^ 2) := by
  have hEm := mul_le_mul_of_nonneg_left hEd hN; have h1m := mul_le_mul_of_nonneg_left h1b hN1
  have h2m := mul_le_mul_of_nonneg_left h2b hN2
  have hbu := sq_mul_le hc_u uD; have hbv := sq_mul_le hc_v v
  have hbpD := sq_mul_le hc_phiD phiD; have hbsD := sq_mul_le hc_psiD psiD
  have hbpV := sq_mul_le hc_phiV phiV; have hbsV := sq_mul_le hc_psiV psiV
  have hbw1 := sq_mul_le hc_w w1; have hbw2 := sq_mul_le hc_w w2
  simp only [add_mul, mul_assoc] at hbu hbv hbpD hbsD hbpV hbsV hbw1 hbw2
  simp only [mul_add, mul_sub] at hEm h1m h2m ⊢
  linarith only [hEm, h1m, h2m, h3b, hbu, hbv, hbpD, hbsD, hbpV, hbsV, hbw1, hbw2]

private lemma lyapunov_exp_decay_of_deriv_nonpos (p : DoublePorousParams)
    {sigma omega N N1 N2 c_high om0 : ℝ} (hc_high : 0 < c_high)
    (hL_equiv : ∀ V : EnergyState p, ‖V‖ ^ 2 ≤ lyapunov p sigma omega N N1 N2 V ∧
      lyapunov p sigma omega N N1 N2 V ≤ c_high * ‖V‖ ^ 2)
    (U₀ : (doublePorousOperator p).domain)
    (hderiv : ∀ r ∈ interior (Set.Ici (0 : ℝ)), ∃ dr : ℝ,
      HasDerivWithinAt (fun q ↦ Real.exp (om0 * q) * lyapunov p sigma omega N N1 N2
        ((dpS p).realOperator q (U₀ : EnergyState p))) dr (interior (Set.Ici (0 : ℝ))) r ∧ dr ≤ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖(dpS p).realOperator t (U₀ : EnergyState p)‖ ≤
      Real.sqrt c_high * Real.exp (-(om0 / 2) * t) * ‖(U₀ : EnergyState p)‖ := by
  classical
  let U : ℝ → EnergyState p := fun r ↦ (dpS p).realOperator r (U₀ : EnergyState p)
  have hgt := (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      ((Continuous.continuousOn (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
        ((continuous_lyapunov p sigma omega N N1 N2).comp_continuousOn
          ((dpS p).realOperator_continuousOn_Ici (U₀ : EnergyState p))))
      (f' := fun r ↦ if hr : r ∈ interior (Set.Ici (0 : ℝ)) then (hderiv r hr).choose else 0)
      (fun r hr ↦ by rw [dite_eq_left hr]; exact (hderiv r hr).choose_spec.1)
      (fun r hr ↦ by rw [dite_eq_left hr]; exact (hderiv r hr).choose_spec.2))
    (Set.mem_Ici.mpr le_rfl) ht ht
  change Real.exp (om0 * t) * lyapunov p sigma omega N N1 N2 (U t) ≤
    Real.exp (om0 * 0) * lyapunov p sigma omega N N1 N2 (U 0) at hgt
  rw [mul_zero, Real.exp_zero, one_mul, show U 0 = (U₀ : EnergyState p) from
    (dpS p).realOperator_zero_apply _] at hgt
  have hL_decay := mul_le_mul_of_nonneg_left hgt (Real.exp_pos (-om0 * t)).le
  rw [← mul_assoc, ← Real.exp_add, show -om0 * t + om0 * t = 0 by ring, Real.exp_zero,
    one_mul] at hL_decay
  have h0 := (hL_equiv (U t)).1.trans (hL_decay.trans
    (mul_le_mul_of_nonneg_left (hL_equiv _).2 (Real.exp_pos _).le))
  have hsq_eq : (Real.sqrt c_high * Real.exp (-(om0 / 2) * t) * ‖(U₀ : EnergyState p)‖) ^ 2 =
      Real.exp (-om0 * t) * (c_high * ‖(U₀ : EnergyState p)‖ ^ 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hc_high.le, ← Real.exp_nat_mul,
      show (2 : ℕ) * (-(om0 / 2) * t) = -om0 * t by push_cast; ring]; ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (h0.trans_eq hsq_eq.symm)

private lemma exists_lyapunov_decay_bound (p : DoublePorousParams)
    (h : p.IsStableRegime ∨ p.IsEqualWaveSpeedUncoupled) :
    ∃ M rate : ℝ, 1 ≤ M ∧ 0 < rate ∧ ∀ t : ℝ, 0 ≤ t →
      ‖(dpS p).realOperator t‖ ≤ M * Real.exp (-rate * t) := by
  obtain ⟨sigma, omega, hs_ne, hm1, hm2⟩ :=
    p.isStableRegime_or_equalWaveSpeed_iff_exists_multipliers.mp h
  set s : ℝ := p.b * sigma + p.d * omega
  obtain ⟨cTau, hcTau, hdiss⟩ := inner_doublePorousOperator_self_le_zero p
  obtain ⟨ah, gh, ah1, ah2, hah, hgh, hah1, hah2, hF1⟩ := F1_hasDerivWithinAt_le p
  obtain ⟨M2, hM2, hF2⟩ := F2_hasDerivWithinAt_le p hm1 hm2
  obtain ⟨C1, hC1, hF1_abs⟩ := exists_abs_F1_le p
  obtain ⟨C2, hC2, hF2_abs⟩ := exists_abs_F2_le p sigma omega
  obtain ⟨C3, hC3, hF3_abs⟩ := exists_abs_F3_le p
  set N2 : ℝ := 6 / s ^ 2; have hN2 : 0 < N2 := by dsimp only [N2]; positivity
  set m1 := (N2 * M2 + 1) / ah; set m2 := (N2 * M2 + 1) / gh
  set m3 := (p.b ^ 2 / (2 * p.mu) + 1) / (ah1 / 2)
  set m4 := (p.d ^ 2 / (2 * p.mu) + 1) / (ah2 / 2)
  set N1 : ℝ := max (max m1 m2) (max m3 m4) + 1
  have hN1 : 0 < N1 := lt_of_le_of_lt (by dsimp only [m1]; positivity)
    (((le_max_left m1 m2).trans (le_max_left _ _)).trans_lt (lt_add_one _))
  set δ : ℝ := p.rho / (2 * N1); have hδ : 0 < δ := div_pos p.rho_pos (mul_pos two_pos hN1)
  obtain ⟨Mδ, hMδ, hF1δ⟩ := hF1 δ hδ
  set C_pert : ℝ := N1 * C1 + N2 * |s| * C2 + C3
  have hC_pert : 0 ≤ C_pert := by dsimp only [C_pert]; positivity
  set N : ℝ := max (2 * C_pert + 2) ((N1 * Mδ + N2 * M2 + 1) / cTau)
  have hN_pert : 2 * C_pert + 2 ≤ N := le_max_left _ _
  have hN_diss : (N1 * Mδ + N2 * M2 + 1) / cTau ≤ N := le_max_right _ _
  have hN : 0 < N := by linarith only [hC_pert, hN_pert]
  set c_high : ℝ := N / 2 + C_pert; have hc_high : 1 ≤ c_high := by dsimp only [c_high]; linarith
  have hc_high_pos : 0 < c_high := by linarith only [hc_high]
  have hL_equiv := lyapunov_norm_equiv p hN1.le hN2.le hF1_abs hF2_abs hF3_abs hN_pert
  set C_ener : ℝ := enerBoundCoeff p; have hC_ener : 0 < C_ener := enerBoundCoeff_pos p
  set c_diss : ℝ := min p.mu (min (p.rho / 2) 1)
  have hc_diss : 0 < c_diss := lt_min p.mu_pos (lt_min (half_pos p.rho_pos) zero_lt_one)
  set om0 : ℝ := c_diss / (C_ener * c_high)
  have hom0 : 0 < om0 := div_pos hc_diss (mul_pos hC_ener hc_high_pos)
  have hc_u : N2 * (-(p.mu / 2) * s ^ 2) + 2 * p.mu ≤ -c_diss := by
    have h1 : N2 * (-(p.mu / 2) * s ^ 2) + 2 * p.mu = -p.mu := by dsimp only [N2]; field_simp; ring
    linarith only [h1, min_le_left p.mu (min (p.rho / 2) 1)]
  have hc_v : N1 * δ + (-p.rho) ≤ -c_diss := by
    have h1 : N1 * δ + (-p.rho) = -(p.rho / 2) := by
      have := hN1.ne'; dsimp only [δ]; field_simp; ring
    linarith only [h1, (min_le_right p.mu _).trans (min_le_left (p.rho / 2) 1)]
  have hc1 : c_diss ≤ 1 := (min_le_right p.mu _).trans (min_le_right (p.rho / 2) 1)
  have hc_phiD : N1 * (-ah) + N2 * M2 ≤ -c_diss := lyap_div_le hah hc1
    (((le_max_left m1 m2).trans (le_max_left _ _)).trans (le_add_of_nonneg_right zero_le_one))
  have hc_psiD : N1 * (-gh) + N2 * M2 ≤ -c_diss := lyap_div_le hgh hc1
    (((le_max_right m1 m2).trans (le_max_left _ _)).trans (le_add_of_nonneg_right zero_le_one))
  have hc_phiV : N1 * (-(ah1 / 2)) + p.b ^ 2 / (2 * p.mu) ≤ -c_diss :=
    lyap_div_le (half_pos hah1) hc1
      (((le_max_left m3 m4).trans (le_max_right _ _)).trans (le_add_of_nonneg_right zero_le_one))
  have hc_psiV : N1 * (-(ah2 / 2)) + p.d ^ 2 / (2 * p.mu) ≤ -c_diss :=
    lyap_div_le (half_pos hah2) hc1
      (((le_max_right m3 m4).trans (le_max_right _ _)).trans (le_add_of_nonneg_right zero_le_one))
  have hc_w : N * (-cTau) + N1 * Mδ + N2 * M2 ≤ -c_diss := by
    have := lyap_div_le hcTau hc1 hN_diss; linarith only [this]
  have hdom_bound : ∀ (U₀ : (doublePorousOperator p).domain) {t : ℝ}, 0 ≤ t →
      ‖(dpS p).realOperator t (U₀ : EnergyState p)‖ ≤
        Real.sqrt c_high * Real.exp (-(om0 / 2) * t) * ‖(U₀ : EnergyState p)‖ := by
    intro U₀ t ht
    refine lyapunov_exp_decay_of_deriv_nonpos p hc_high_pos hL_equiv U₀ (fun r hr ↦ ?_) ht
    rw [interior_Ici] at hr ⊢; have hr0 : 0 ≤ r := hr.le
    let U : ℝ → EnergyState p := fun q ↦ (dpS p).realOperator q (U₀ : EnergyState p)
    have hEd := hdiss ⟨U r, (wellPosedness_strong p U₀).mem_domain hr0⟩
    obtain ⟨dF1, hF1d, hF1b⟩ := hF1δ U₀ hr0
    obtain ⟨dF2, hF2d, hF2b⟩ := hF2 U₀ hr0
    obtain ⟨dF3, hF3d, hF3b⟩ := F3_hasDerivWithinAt_le p U₀ hr0
    let dL : ℝ := N * ⟪doublePorousOperator p
        ⟨U r, (wellPosedness_strong p U₀).mem_domain hr0⟩, U r⟫_ℝ + N1 * dF1 + N2 * dF2 + dF3
    have hdL_sum8 : dL ≤ -c_diss * sumSq8 (U r) :=
      lyapunov_dL_le_neg_mul_sum8 hN.le hN1.le hN2.le hEd hF1b hF2b hF3b
        hc_u hc_v hc_phiD hc_psiD hc_phiV hc_psiV hc_w
    have hs8 := mul_le_mul_of_nonneg_left (energyInner_le_sum8 p (U r))
      (div_pos hc_diss hC_ener).le
    have hL2 : om0 * lyapunov p sigma omega N N1 N2 (U r) ≤ om0 * (c_high * ‖U r‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hL_equiv (U r)).2 hom0.le
    have hdL_L : dL + om0 * lyapunov p sigma omega N N1 N2 (U r) ≤ 0 := by
      have hid1 : (c_diss / C_ener) * (enerBoundCoeff p * sumSq8 (U r)) =
          c_diss * sumSq8 (U r) := by
        dsimp only [C_ener]; have := (enerBoundCoeff_pos p).ne'; field_simp
      have hid2 : om0 * (c_high * ‖U r‖ ^ 2) = (c_diss / C_ener) * ‖U r‖ ^ 2 := by
        have := hc_high_pos.ne'; dsimp only [om0]; field_simp
      linarith only [hdL_sum8, hs8, hL2, hid1, hid2]
    refine ⟨_, (((hasDerivAt_id r).const_mul om0).exp.hasDerivWithinAt).mul
        ((lyapunov_hasDerivWithinAt p sigma omega N N1 N2 U₀ hr0 hF1d hF2d hF3d).mono
          Set.Ioi_subset_Ici_self), ?_⟩
    refine le_trans (le_of_eq ?_)
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (om0 * r)).le hdL_L)
    change Real.exp (om0 * r) * (om0 * 1) * lyapunov p sigma omega N N1 N2 (U r) +
      Real.exp (om0 * r) * dL = _; ring
  refine ⟨Real.sqrt c_high, om0 / 2, Real.one_le_sqrt.mpr hc_high, half_pos hom0, fun t ht ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  exact (isClosed_le ((dpS p).realOperator t).continuous.norm
      (continuous_const.mul continuous_norm)).closure_subset_iff.mpr
    (fun y hy ↦ hdom_bound ⟨y, hy⟩ ht) (by rw [(dense_operatorDomain p).closure_eq]; trivial)

/-- **Theorem 2 (`\label{TH2}`, uniform exponential stability under wave-speed matching)**:
if `p.IsStableRegime ∨ p.IsEqualWaveSpeedUncoupled`, then `doublePorousSemigroup p` is
uniformly exponentially stable on `EnergyState p`. -/
theorem doublePorousSemigroup_isUniformlyExponentiallyStable_of_stableOrUncoupled
    (p : DoublePorousParams) (h : p.IsStableRegime ∨ p.IsEqualWaveSpeedUncoupled) :
    (doublePorousSemigroup p).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable := by
  obtain ⟨M, rate, hM, hrate, hb⟩ := exists_lyapunov_decay_bound p h
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff]
  exact ⟨rate, hrate, M,
    TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_bound hM hb⟩

/-- **Theorem 2**: under `χ₀ = 0 ∧ χ₁ ≠ 0`, `doublePorousSemigroup p` is
uniformly exponentially stable on `EnergyState p`. -/
theorem doublePorousSemigroup_isUniformlyExponentiallyStable_of_isStableRegime
    (p : DoublePorousParams) (h : p.IsStableRegime) :
    (doublePorousSemigroup p).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable :=
  doublePorousSemigroup_isUniformlyExponentiallyStable_of_stableOrUncoupled p (Or.inl h)

/-- Exponential energy decay under `IsStableRegime ∨ IsEqualWaveSpeedUncoupled`:
there exist uniform `C, ξ > 0` such that `E(S(t) U₀) ≤ C E(U₀) e^{-ξ t}` for all `U₀ ∈ ℋ`
and `t ≥ 0`. -/
theorem energy_exp_decay_of_stableOrUncoupled (p : DoublePorousParams)
    (h : p.IsStableRegime ∨ p.IsEqualWaveSpeedUncoupled) :
    ∃ C xi : ℝ, 0 < C ∧ 0 < xi ∧ ∀ (U₀ : EnergyState p) (t : ℝ), 0 ≤ t →
      energy p
        (((doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator t U₀).toProd) ≤
          C * energy p U₀.toProd * Real.exp (-xi * t) := by
  obtain ⟨M, rate, _, hrate, hb⟩ := exists_lyapunov_decay_bound p h
  refine ⟨M ^ 2, 2 * rate, by positivity, by positivity, fun U₀ t ht ↦ ?_⟩
  have h1 := (((dpS p).realOperator t).le_opNorm U₀).trans
    (mul_le_mul_of_nonneg_right (hb t ht) (norm_nonneg _))
  have h2 : ‖(dpS p).realOperator t U₀‖ ^ 2 ≤
      M ^ 2 * ‖U₀‖ ^ 2 * Real.exp (-(2 * rate) * t) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq ?_
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * (-rate * t) = -(2 * rate) * t by push_cast; ring]
    ring
  rw [show energy p ((dpS p).realOperator t U₀).toProd = (1 / 2) * ‖(dpS p).realOperator t U₀‖ ^ 2
      by rw [EnergyState.norm_sq_eq]; ring,
    show energy p U₀.toProd = (1 / 2) * ‖U₀‖ ^ 2 by rw [EnergyState.norm_sq_eq]; ring]
  calc (1 / 2 : ℝ) * ‖(dpS p).realOperator t U₀‖ ^ 2 ≤
        (1 / 2 : ℝ) * (M ^ 2 * ‖U₀‖ ^ 2 * Real.exp (-(2 * rate) * t)) :=
      mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = M ^ 2 * ((1 / 2 : ℝ) * ‖U₀‖ ^ 2) * Real.exp (-(2 * rate) * t) := by ring

/-- **Theorem 2 (`\label{TH2}`, lines 865–877)**: under `χ₀ = 0 ∧ χ₁ ≠ 0`, there
exist uniform `C, ξ > 0` such that `E(S(t) U₀) ≤ C E(U₀) e^{-ξ t}` for all `U₀ ∈ ℋ`, `t ≥ 0`. -/
theorem energy_exp_decay_of_isStableRegime (p : DoublePorousParams) (h : p.IsStableRegime) :
    ∃ C xi : ℝ, 0 < C ∧ 0 < xi ∧ ∀ (U₀ : EnergyState p) (t : ℝ), 0 ≤ t →
      energy p
        (((doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator t U₀).toProd) ≤
          C * energy p U₀.toProd * Real.exp (-xi * t) :=
  energy_exp_decay_of_stableOrUncoupled p (Or.inl h)

/-- Constant-bound form of `\label{02}`: for every `U₀ ∈ ℋ` under `IsStableRegime`, there
exist `λ, ξ > 0` such that `E(S(t) U₀) ≤ λ e^{-ξ t}` for all `t ≥ 0`. -/
theorem energy_exp_decay_const_of_isStableRegime (p : DoublePorousParams) (h : p.IsStableRegime)
    (U₀ : EnergyState p) :
    ∃ lam xi : ℝ, 0 < lam ∧ 0 < xi ∧ ∀ t : ℝ, 0 ≤ t →
      energy p
        (((doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator t U₀).toProd) ≤
          lam * Real.exp (-xi * t) := by
  obtain ⟨C, xi, _, hxi, hdec⟩ := energy_exp_decay_of_isStableRegime p h
  exact ⟨max (C * energy p U₀.toProd) 1, xi, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hxi,
    fun t ht ↦ (hdec U₀ t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.exp_pos _).le)⟩

end Papers.arxiv_2307_12690

end
