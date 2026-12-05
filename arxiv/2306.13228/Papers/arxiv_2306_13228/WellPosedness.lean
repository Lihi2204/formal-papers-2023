module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexander Domoshnitsky,
   John Ioannis Stavroulakis, "Semicycles and correlated asymptotics of oscillatory solutions to
   second-order delay differential equations", arXiv:2306.13228 (v1),
   https://arxiv.org/abs/2306.13228, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127875. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Wronskian
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Papers.arxiv_2306_13228.Defs

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Bielecki Volterra Well-Posedness, Global Continuation, and Azbelev Fundamental System

Global Carathéodory existence, continuation, and Cauchy uniqueness for
$x''(t) + p(t) x(t - \tau(t)) = 0$ via Bielecki weighted contraction on $[a, B]$, together with
Azbelev's zero-history fundamental system $(z, y)$ and Wronskian $W(t)$ at $L^1_{\mathrm{loc}}$
generality under standard Lean axioms.

## Source correspondence (`main.tex`, `arXiv:2306.13228v1`)
- `main.tex:117–123`, `\label{2.41}`: `existsUnique_volterraDelaySolOnIcc`,
  `IsDelayEqSolOnIcc.exists_isDelayEqSolFrom_eqOn`, `IsDelayEqSolFrom.eqOn_of_eqOn_init`.
- `main.tex:190–211`, `main.tex:1193–1208`, `main.tex:1250–1253`, `\label{3.57}`: `IsAzbelevSol`,
  `azbelevZ`, `azbelevY`, `IsAzbelevSol.eq_linear_comb`, `azbelevWronskian`.
-/

public section

namespace Papers.arxiv_2306_13228

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Bielecki contraction and uniqueness on `[a, B]` -/

section BieleckiVolterra

private def ValidHist (τ φ : ℝ → ℝ) (a B : ℝ) : Prop :=
  AEStronglyMeasurable (fun r ↦ if r - τ r < a then φ (r - τ r) else 0)
    (volume.restrict (Icc a B)) ∧
  ∃ M, ∀ᵐ r ∂volume.restrict (Icc a B), r - τ r < a → |φ (r - τ r)| ≤ M

private lemma validHist_zero (τ : ℝ → ℝ) (a B : ℝ) : ValidHist τ (fun _ ↦ 0) a B :=
  ⟨by simpa only [ite_self] using aestronglyMeasurable_const, 0, .of_forall fun _ _ ↦ by simp⟩

private lemma validHist_of_continuousOn {τ x : ℝ → ℝ} {s₀ c B : ℝ} (hs0c : s₀ ≤ c)
    (hτ_aem : AEMeasurable τ volume) (hx_cont : ContinuousOn x (Icc s₀ c))
    (hae_mem : ∀ᵐ r ∂volume.restrict (Icc c B), r - τ r < c → r - τ r ∈ Icc s₀ c) :
    ValidHist τ x c B := by
  let xc : C(Icc s₀ c, ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hx_cont⟩
  have hm : AEStronglyMeasurable ((Iio c).indicator (IccExtend hs0c xc) ∘ fun r ↦ r - τ r)
      (volume.restrict (Icc c B)) :=
    (Measurable.comp_aemeasurable
      ((xc.continuous.Icc_extend' (h := hs0c)).measurable.indicator (measurableSet_Iio (a := c)))
      (aemeasurable_id.sub (hτ_aem.restrict (s := Icc c B)))).aestronglyMeasurable
  refine ⟨hm.congr ?_, ‖xc‖, hae_mem.mono fun r hr hlt ↦ by
    simpa only [xc, ContinuousMap.coe_mk, domRestrict_apply, Real.norm_eq_abs] using
      ContinuousMap.norm_coe_le_norm xc ⟨_, hr hlt⟩⟩
  filter_upwards [hae_mem] with r hr
  simp only [Function.comp_apply, Set.indicator_apply, mem_Iio]
  split_ifs with hlt
  · exact IccExtend_of_mem hs0c xc (hr hlt)
  · rfl

private lemma continuousOn_prim {f : ℝ → ℝ} {a B : ℝ} (hab : a ≤ B)
    (hf : IntegrableOn f (Icc a B) volume) :
    ContinuousOn (fun t ↦ ∫ r in a..t, f r) (Icc a B) := by
  have h := intervalIntegral.continuousOn_primitive_interval (by rwa [uIcc_of_le hab])
  rwa [uIcc_of_le hab] at h

private lemma volterra_ibp_identity {v F : ℝ → ℝ} {a B : ℝ} (hab : a ≤ B)
    (hv_ac : AbsolutelyContinuousOnInterval v a B)
    (hv_ae : ∀ᵐ r ∂volume.restrict (Icc a B), HasDerivAt v (-F r) r) :
    ∀ t ∈ Icc a B, v a * (t - a) - ∫ r in a..t, (t - r) * F r = ∫ r in a..t, v r := fun t ht ↦ by
  have hf_ac : AbsolutelyContinuousOnInterval (fun r ↦ t - r) a t :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun q₁ q₂ ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
        show t - q₁ - (t - q₂) = -(q₁ - q₂) by ring, abs_neg]).lipschitzOnWith
      |>.absolutelyContinuousOnInterval
  have hv_ac_t := hv_ac.mono
    (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2)
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    (f' := fun _ ↦ -1) hf_ac hv_ac_t
    (.of_forall fun r _ ↦ ((hasDerivAt_const r t).sub (hasDerivAt_id r)).congr_deriv (by ring))
    (by filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hv_ae] with r hr hrm
        exact hr ⟨(uIoc_of_le ht.1 ▸ hrm).1.le, (uIoc_of_le ht.1 ▸ hrm).2.trans ht.2⟩)
  have hlhs : (∫ r in a..t, (t - r) * -F r) = -(∫ r in a..t, (t - r) * F r) := by
    rw [← intervalIntegral.integral_neg]; congr 1; ext r; ring
  rw [hlhs, show (∫ r in a..t, (-1 : ℝ) * v r) = -(∫ r in a..t, v r) by
    simp [intervalIntegral.integral_neg], sub_self, zero_mul] at hibp; linarith

private lemma continuousOn_Ici_of_ac {g : ℝ → ℝ} {a : ℝ}
    (hg : ∀ b ≥ a, AbsolutelyContinuousOnInterval g a b) : ContinuousOn g (Ici a) := fun t ht ↦ by
  have hb : a ≤ t + 1 := ht.trans (lt_add_one t).le
  have hc : ContinuousOn g (Icc a (t + 1)) := by
    simpa [uIcc_of_le hb] using (hg (t + 1) hb).continuousOn
  exact (hc t ⟨ht, (lt_add_one t).le⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, lt_add_one t, fun _ h ↦ ⟨h.2, h.1.le⟩⟩)

private lemma eq_add_integral_derivWithin_of_ac {x : ℝ → ℝ} {a : ℝ}
    (hx : ∀ b ≥ a, AbsolutelyContinuousOnInterval x a b) {t : ℝ} (ht : a ≤ t) :
    x t = x a + ∫ r in a..t, derivWithin x (Ici a) r := by
  have hsub := (hx t ht).integral_deriv_eq_sub
  have hcongr : ∀ᵐ r, r ∈ uIoc a t → deriv x r = derivWithin x (Ici a) r := .of_forall fun r hr ↦
    (derivWithin_of_mem_nhds (Ici_mem_nhds (uIoc_of_le ht ▸ hr).1)).symm
  rw [intervalIntegral.integral_congr_ae hcongr] at hsub; linarith

private lemma hasDerivWithinAt_of_eq_add_integral {u v : ℝ → ℝ} {a x₀ : ℝ}
    (hv : ContinuousOn v (Ici a)) (hu : ∀ t ≥ a, u t = x₀ + ∫ r in a..t, v r) :
    ∀ t ≥ a, HasDerivWithinAt u (v t) (Ici a) t := fun t ht ↦ by
  have hb : a ≤ t + 1 := ht.trans (lt_add_one t).le
  let vc : C(Icc a (t + 1), ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp
    (hv.mono Icc_subset_Ici_self)⟩
  have hc : Continuous (IccExtend hb vc) := vc.continuous.Icc_extend'
  have heq : ∀ s ∈ Icc a (t + 1), u s = x₀ + ∫ r in a..s, IccExtend hb vc r := fun s hs ↦ by
    rw [hu s hs.1]; refine congrArg (x₀ + ·) (intervalIntegral.integral_congr fun r hr ↦ ?_)
    exact (IccExtend_of_mem hb vc ⟨(uIcc_of_le hs.1 ▸ hr).1,
      (uIcc_of_le hs.1 ▸ hr).2.trans hs.2⟩).symm
  have hd := (intervalIntegral.integral_hasStrictDerivAt_right (hc.intervalIntegrable a t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).hasDerivAt.const_add x₀
  have htm : t ∈ Icc a (t + 1) := ⟨ht, (lt_add_one t).le⟩
  exact ((IccExtend_of_mem hb vc htm ▸ hd.hasDerivWithinAt).congr heq
    (heq t htm)).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, lt_add_one t, fun _ h ↦ ⟨h.2, h.1.le⟩⟩)

private lemma bieleckiWeight_mono {k : ℝ → ℝ} {a B r₁ r₂ : ℝ} (hab : a ≤ B)
    (hk : IntegrableOn k (Icc a B) volume) (hk_nn : ∀ r, 0 ≤ k r)
    (hr₁ : r₁ ∈ Icc a B) (hr₂ : r₂ ∈ Icc a B) (h12 : r₁ ≤ r₂) :
    (∫ s in a..r₁, k s) ≤ ∫ s in a..r₂, k s := by
  have hint {c d : ℝ} (hc : c ∈ Icc a B) (hd : d ∈ Icc a B) (hcd : c ≤ d) :
      IntervalIntegrable k volume c d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr (hk.mono_set (Icc_subset_Icc hc.1 hd.2))
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hint ⟨le_rfl, hab⟩ hr₁ hr₁.1) (hint hr₁ hr₂ h12)
  linarith [intervalIntegral.integral_nonneg (μ := volume) h12 fun s _ ↦ hk_nn s]

private lemma integral_mul_exp_two_mul_bielecki {k : ℝ → ℝ} {a B t : ℝ} (hab : a ≤ B)
    (hk : IntegrableOn k (Icc a B) volume) (ht : t ∈ Icc a B) :
    (∫ r in a..t, k r * Real.exp (2 * ∫ s in a..r, k s)) =
      (Real.exp (2 * ∫ s in a..t, k s) - 1) / 2 := by
  let K : ℝ → ℝ := fun r ↦ ∫ s in a..r, k s
  have hK_char := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := K) hab hk).mpr fun r _ ↦ by simp [K]
  let Ψ : ℝ → ℝ := fun r ↦ Real.exp (2 * K r) / 2
  have hΨ_ac : AbsolutelyContinuousOnInterval Ψ a t :=
    ((hK_char.1.const_mul 2).comp_of_contDiffAt (φ := fun r ↦ Real.exp r / 2)
      fun _ _ ↦ (Real.contDiff_exp.div_const 2).contDiffAt).mono
      (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2)
  have hcongr : ∀ᵐ r, r ∈ uIoc a t → k r * Real.exp (2 * K r) = deriv Ψ r := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hK_char.2] with r hr hrt
    rw [uIoc_of_le ht.1] at hrt
    exact (((((hr ⟨hrt.1.le, hrt.2.trans ht.2⟩).const_mul 2).exp).div_const 2).congr_deriv
      (by ring)).deriv.symm
  rw [intervalIntegral.integral_congr_ae hcongr, hΨ_ac.integral_deriv_eq_sub]
  simp only [Ψ, K, intervalIntegral.integral_same, mul_zero, Real.exp_zero]; ring

private lemma bieleckiIntegrable {p : ℝ → ℝ} {a B : ℝ} (hp : IntegrableOn p (Icc a B) volume) :
    IntegrableOn (fun r ↦ (B - a + 1) * |p r|) (Icc a B) volume :=
  hp.norm.const_mul (B - a + 1)

private noncomputable def bieleckiScaleMap {k : ℝ → ℝ} {a B : ℝ} (hab : a ≤ B)
    (hk : IntegrableOn k (Icc a B) volume) (c : ℝ) (u : C(Icc a B, ℝ)) : C(Icc a B, ℝ) :=
  ⟨fun t ↦ Real.exp (c * ∫ r in a..(t : ℝ), k r) * u t,
    (Real.continuous_exp.comp (continuous_const.mul
      ((continuousOn_prim hab hk).comp_continuous continuous_subtype_val Subtype.prop))).mul
      u.continuous⟩

private lemma bieleckiScaleMap_comp_cancel {k : ℝ → ℝ} {a B : ℝ} (hab : a ≤ B)
    (hk : IntegrableOn k (Icc a B) volume) (c₁ c₂ : ℝ) (hc : c₁ + c₂ = 0)
    (u : C(Icc a B, ℝ)) :
    bieleckiScaleMap hab hk c₁ (bieleckiScaleMap hab hk c₂ u) = u := by
  ext t; simp only [bieleckiScaleMap, ContinuousMap.coe_mk, ← mul_assoc, ← Real.exp_add]
  rw [show c₁ * (∫ r in a..(t : ℝ), k r) + c₂ * (∫ r in a..(t : ℝ), k r) =
    (c₁ + c₂) * (∫ r in a..(t : ℝ), k r) by ring, hc, zero_mul, Real.exp_zero, one_mul]

private lemma integrableOn_volterraTerm {p τ φ : ℝ → ℝ} {a B : ℝ} (hab : a ≤ B)
    (hp : IntegrableOn p (Icc a B) volume) (hτ : AEMeasurable τ volume)
    (hφ : ValidHist τ φ a B) (u : C(Icc a B, ℝ)) :
    IntegrableOn (fun r ↦ p r * (if r - τ r < a then φ (r - τ r) else IccExtend hab u (r - τ r)))
      (Icc a B) volume := by
  obtain ⟨hφ_meas, Mφ, hMφ⟩ := hφ
  have hpart2 : AEStronglyMeasurable ((Ici a).indicator (IccExtend hab u) ∘ fun r ↦ r - τ r)
      (volume.restrict (Icc a B)) :=
    (Measurable.comp_aemeasurable
      ((u.continuous.Icc_extend' (h := hab)).measurable.indicator (measurableSet_Ici (a := a)))
      (aemeasurable_id.sub (hτ.restrict (s := Icc a B)))).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable
      (fun r ↦ p r * (if r - τ r < a then φ (r - τ r) else IccExtend hab u (r - τ r)))
      (volume.restrict (Icc a B)) := by
    refine (hp.aestronglyMeasurable.mul (hφ_meas.add hpart2)).congr (.of_forall fun r ↦ ?_)
    simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply, Set.indicator_apply, mem_Ici]
    by_cases hr : r - τ r < a
    · simp [hr, not_le.mpr hr]
    · simp [hr, not_lt.mp hr]
  refine (hp.norm.mul_const (max Mφ 0 + ‖u‖)).mono' hmeas ?_
  filter_upwards [hMφ] with r hrφ; rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _); split_ifs with hlt
  · exact (hrφ hlt).trans ((le_max_left _ _).trans (le_add_of_nonneg_right (norm_nonneg u)))
  · obtain ⟨y, hy⟩ := (IccExtend_range hab u ▸ mem_range_self (r - τ r) : _ ∈ range u)
    exact (hy ▸ ContinuousMap.norm_coe_le_norm u y).trans
      (le_add_of_nonneg_left (le_max_right _ _))

private lemma continuousOn_volterraIntegral {F : ℝ → ℝ} {a B : ℝ} (hab : a ≤ B)
    (hF : IntegrableOn F (Icc a B) volume) :
    ContinuousOn (fun t ↦ ∫ r in a..t, (t - r) * F r) (Icc a B) := by
  have hrF : IntegrableOn (fun r ↦ r * F r) (Icc a B) volume :=
    (hF.mul_continuousOn continuousOn_id isCompact_Icc).congr_fun
      (fun _ _ ↦ mul_comm _ _) measurableSet_Icc
  refine ((continuousOn_id.mul (continuousOn_prim hab hF)).sub (continuousOn_prim hab hrF)).congr
    fun t ht ↦ ?_
  have hF_i := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (hF.mono_set (Icc_subset_Icc_right ht.2))
  have hrF_i := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (hrF.mono_set (Icc_subset_Icc_right ht.2))
  dsimp; rw [show (fun r ↦ (t - r) * F r) = fun r ↦ t * F r - r * F r by ext r; ring,
    intervalIntegral.integral_sub (hF_i.const_mul t) hrF_i, intervalIntegral.integral_const_mul]

private noncomputable def volterraPicard {p τ φ : ℝ → ℝ} {a B : ℝ} (hab : a ≤ B)
    (hp : IntegrableOn p (Icc a B) volume) (hτ : AEMeasurable τ volume)
    (hφ : ValidHist τ φ a B) (x₀ v₀ : ℝ) (u : C(Icc a B, ℝ)) : C(Icc a B, ℝ) :=
  ⟨fun t ↦ x₀ + v₀ * ((t : ℝ) - a) -
      ∫ r in a..(t : ℝ), ((t : ℝ) - r) * p r *
        (if r - τ r < a then φ (r - τ r) else IccExtend hab u (r - τ r)), by
    have hc := continuousOn_volterraIntegral hab (integrableOn_volterraTerm hab hp hτ hφ u)
    have hint : Continuous fun t : Icc a B ↦ ∫ r in a..(t : ℝ), ((t : ℝ) - r) * p r *
        (if r - τ r < a then φ (r - τ r) else IccExtend hab u (r - τ r)) := by
      simpa only [Function.comp_def, mul_assoc] using
        hc.comp_continuous continuous_subtype_val Subtype.prop
    exact (continuous_const.add (continuous_const.mul
      (continuous_subtype_val.sub continuous_const))).sub hint⟩

private noncomputable def volterraContraction {p τ φ : ℝ → ℝ} {a B : ℝ} (hab : a ≤ B)
    (hp : IntegrableOn p (Icc a B) volume) (hτ : AEMeasurable τ volume)
    (hφ : ValidHist τ φ a B) (x₀ v₀ : ℝ) (w : C(Icc a B, ℝ)) : C(Icc a B, ℝ) :=
  bieleckiScaleMap hab (bieleckiIntegrable hp) (-2)
    (volterraPicard hab hp hτ hφ x₀ v₀ (bieleckiScaleMap hab (bieleckiIntegrable hp) 2 w))

private lemma contractingWith_volterraContraction {p τ φ : ℝ → ℝ} {a B : ℝ} (hab : a ≤ B)
    (hp : IntegrableOn p (Icc a B) volume) (hτ : AEMeasurable τ volume) (hτ_nn : ∀ t, 0 ≤ τ t)
    (hφ : ValidHist τ φ a B) (x₀ v₀ : ℝ) :
    ContractingWith (1 / 2 : ℝ≥0) (volterraContraction hab hp hτ hφ x₀ v₀) := by
  let hk := bieleckiIntegrable hp; let k : ℝ → ℝ := fun r ↦ (B - a + 1) * |p r|
  have hk_nn : ∀ r, 0 ≤ k r := fun _ ↦ mul_nonneg (by linarith) (abs_nonneg _)
  let K : ℝ → ℝ := fun r ↦ ∫ s in a..r, k s
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, ContinuousMap.dist_le (by positivity)]
  intro t
  let u₁ := bieleckiScaleMap hab hk 2 w₁; let u₂ := bieleckiScaleMap hab hk 2 w₂
  have hi (u : C(Icc a B, ℝ)) : IntervalIntegrable
      (fun r ↦ ((t : ℝ) - r) * p r *
        (if r - τ r < a then φ (r - τ r) else IccExtend hab u (r - τ r))) volume a t :=
    (((intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
      ((integrableOn_volterraTerm hab hp hτ hφ u).mono_set (Icc_subset_Icc_right t.2.2)))
      |>.mul_continuousOn ((continuousOn_const (c := (t : ℝ))).sub continuousOn_id)).congr
      fun _ _ ↦ by dsimp; ring
  have hdom_int : IntervalIntegrable (fun r ↦ k r * Real.exp (2 * K r) * dist w₁ w₂) volume a t :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr (hk.mono_set
      (Icc_subset_Icc_right t.2.2))).mul_continuousOn (by
        rw [uIcc_of_le t.2.1]
        exact ((Real.continuous_exp.comp_continuousOn (((continuousOn_const (c := (2 : ℝ))).mul
          (continuousOn_prim hab hk)).mono (Icc_subset_Icc_right t.2.2))).mul
          (continuousOn_const (c := dist w₁ w₂))))
      |>.congr fun _ _ ↦ by dsimp; ring
  have hpt : ∀ᵐ r, r ∈ Ioc a (t : ℝ) →
      ‖((t : ℝ) - r) * p r *
          (if r - τ r < a then φ (r - τ r) else IccExtend hab u₁ (r - τ r)) -
        ((t : ℝ) - r) * p r *
          (if r - τ r < a then φ (r - τ r) else IccExtend hab u₂ (r - τ r))‖ ≤
        k r * Real.exp (2 * K r) * dist w₁ w₂ := .of_forall fun r hrt ↦ by
    have hr_mem : r ∈ Icc a B := ⟨hrt.1.le, hrt.2.trans t.2.2⟩
    have htr_le : |(t : ℝ) - r| * |p r| ≤ k r := by
      rw [abs_of_nonneg (sub_nonneg.mpr hrt.2)]
      exact mul_le_mul_of_nonneg_right (by linarith [t.2.2, hrt.1]) (abs_nonneg _)
    split_ifs with hlt
    · rw [sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg (hk_nn r) (Real.exp_nonneg _)) dist_nonneg
    · have hdel : r - τ r ∈ Icc a B := ⟨not_lt.mp hlt, by linarith [hτ_nn r, hr_mem.2]⟩
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_mul,
        IccExtend_of_mem hab u₁ hdel, IccExtend_of_mem hab u₂ hdel]
      have hexp_le : Real.exp (2 * K (r - τ r)) ≤ Real.exp (2 * K r) := Real.exp_le_exp.mpr
        (by linarith [bieleckiWeight_mono hab hk hk_nn hdel hr_mem (by linarith [hτ_nn r])])
      have hu_diff : |u₁ ⟨r - τ r, hdel⟩ - u₂ ⟨r - τ r, hdel⟩| ≤
          Real.exp (2 * K r) * dist w₁ w₂ := by
        change |Real.exp (2 * K (r - τ r)) * w₁ ⟨r - τ r, hdel⟩ -
          Real.exp (2 * K (r - τ r)) * w₂ ⟨r - τ r, hdel⟩| ≤ _
        rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), ← Real.dist_eq]
        exact mul_le_mul hexp_le (ContinuousMap.dist_apply_le_dist (⟨r - τ r, hdel⟩ : Icc a B))
          dist_nonneg (Real.exp_nonneg _)
      exact (mul_le_mul htr_le hu_diff (abs_nonneg _) (hk_nn r)).trans_eq (by ring)
  have hP_diff : |volterraPicard hab hp hτ hφ x₀ v₀ u₁ t -
      volterraPicard hab hp hτ hφ x₀ v₀ u₂ t| ≤ (Real.exp (2 * K t) / 2) * dist w₁ w₂ := by
    have hsub_eq : volterraPicard hab hp hτ hφ x₀ v₀ u₁ t -
        volterraPicard hab hp hτ hφ x₀ v₀ u₂ t =
        -(∫ r in a..(t : ℝ), (((t : ℝ) - r) * p r *
            (if r - τ r < a then φ (r - τ r) else IccExtend hab u₁ (r - τ r)) -
          ((t : ℝ) - r) * p r *
            (if r - τ r < a then φ (r - τ r) else IccExtend hab u₂ (r - τ r)))) := by
      simp only [volterraPicard, ContinuousMap.coe_mk]
      rw [intervalIntegral.integral_sub (hi u₁) (hi u₂)]; ring
    rw [hsub_eq, abs_neg, ← Real.norm_eq_abs]
    exact (intervalIntegral.norm_integral_le_of_norm_le t.2.1 hpt hdom_int).trans
      (by rw [intervalIntegral.integral_mul_const, integral_mul_exp_two_mul_bielecki hab hk t.2]
          exact mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
  rw [Real.dist_eq]
  change |Real.exp (-2 * K t) * volterraPicard hab hp hτ hφ x₀ v₀ u₁ t -
    Real.exp (-2 * K t) * volterraPicard hab hp hτ hφ x₀ v₀ u₂ t| ≤ _
  rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left hP_diff (Real.exp_nonneg _)).trans_eq (by
    rw [show Real.exp (-2 * K t) * (Real.exp (2 * K t) / 2 * dist w₁ w₂) =
      (Real.exp (-2 * K t) * Real.exp (2 * K t)) * (1 / 2 * dist w₁ w₂) by ring,
      ← Real.exp_add, show -2 * K t + 2 * K t = 0 by ring, Real.exp_zero, one_mul])

private noncomputable def volterraSolMap {p τ φ : ℝ → ℝ} {a B : ℝ} (hab : a ≤ B)
    (hp : IntegrableOn p (Icc a B) volume) (hτ : AEMeasurable τ volume) (hτ_nn : ∀ t, 0 ≤ τ t)
    (hφ : ValidHist τ φ a B) (x₀ v₀ : ℝ) : C(Icc a B, ℝ) :=
  bieleckiScaleMap hab (bieleckiIntegrable hp) 2
    ((contractingWith_volterraContraction hab hp hτ hτ_nn hφ x₀ v₀).fixedPoint
      (volterraContraction hab hp hτ hφ x₀ v₀))

private lemma volterraSolMap_apply {p τ φ : ℝ → ℝ} {a B : ℝ} (hab : a ≤ B)
    (hp : IntegrableOn p (Icc a B) volume) (hτ : AEMeasurable τ volume) (hτ_nn : ∀ t, 0 ≤ τ t)
    (hφ : ValidHist τ φ a B) (x₀ v₀ : ℝ) {t : ℝ} (ht : t ∈ Icc a B) :
    volterraSolMap hab hp hτ hτ_nn hφ x₀ v₀ ⟨t, ht⟩ = x₀ + v₀ * (t - a) -
      ∫ r in a..t, (t - r) * p r * (if r - τ r < a then φ (r - τ r)
        else IccExtend hab (volterraSolMap hab hp hτ hτ_nn hφ x₀ v₀) (r - τ r)) := by
  have h1 := congrArg (bieleckiScaleMap hab (bieleckiIntegrable hp) 2)
    (contractingWith_volterraContraction hab hp hτ hτ_nn hφ x₀ v₀).fixedPoint_isFixedPt
  dsimp only [volterraContraction] at h1
  rw [bieleckiScaleMap_comp_cancel hab (bieleckiIntegrable hp) 2 (-2) (by norm_num)] at h1
  change (volterraPicard hab hp hτ hφ x₀ v₀ (volterraSolMap hab hp hτ hτ_nn hφ x₀ v₀) =
    volterraSolMap hab hp hτ hτ_nn hφ x₀ v₀) at h1
  simpa only [volterraPicard, ContinuousMap.coe_mk] using
    congrArg (fun m : C(Icc a B, ℝ) ↦ m ⟨t, ht⟩) h1.symm

private lemma eq_volterraSolMap_of_eq {p τ φ u : ℝ → ℝ} {a B x₀ v₀ : ℝ} (hab : a ≤ B)
    (hp : IntegrableOn p (Icc a B) volume) (hτ : AEMeasurable τ volume) (hτ_nn : ∀ t, 0 ≤ τ t)
    (hφ : ValidHist τ φ a B) (hu_c : ContinuousOn u (Icc a B))
    (hu_e : ∀ t ∈ Icc a B, u t = x₀ + v₀ * (t - a) -
      ∫ r in a..t, (t - r) * p r * (if r - τ r < a then φ (r - τ r) else u (r - τ r))) :
    ∀ t (ht : t ∈ Icc a B), u t = volterraSolMap hab hp hτ hτ_nn hφ x₀ v₀ ⟨t, ht⟩ := by
  let um : C(Icc a B, ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hu_c⟩
  have hfix_P : volterraPicard hab hp hτ hφ x₀ v₀ um = um := by
    ext t; simp only [volterraPicard, ContinuousMap.coe_mk]; change _ = u t.1
    rw [hu_e t.1 t.2]; congr 1; refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le t.2.1] at hr; split_ifs with hlt; · rfl
    rw [IccExtend_of_mem hab um ⟨not_lt.mp hlt, by linarith [hτ_nn r, hr.2, t.2.2]⟩]; rfl
  let hk := bieleckiIntegrable hp; let wm := bieleckiScaleMap hab hk (-2) um
  have hfix_C : volterraContraction hab hp hτ hφ x₀ v₀ wm = wm := by
    dsimp only [volterraContraction, wm]
    rw [bieleckiScaleMap_comp_cancel hab hk 2 (-2) (by norm_num), hfix_P]
  have hu_eq := congrArg (bieleckiScaleMap hab hk 2)
    ((contractingWith_volterraContraction hab hp hτ hτ_nn hφ x₀ v₀).fixedPoint_unique hfix_C)
  dsimp only [wm] at hu_eq
  rw [bieleckiScaleMap_comp_cancel hab hk 2 (-2) (by norm_num)] at hu_eq
  exact fun t ht ↦ congrArg (fun m : C(Icc a B, ℝ) ↦ m ⟨t, ht⟩) hu_eq

/-- **Uniqueness of continuous solutions to the delayed Volterra equation on $[a, B]$**: any two
continuous solutions $u_1, u_2$ on $[a, B]$ with identical initial data and history agree. -/
theorem eqOn_of_volterraDelayOnIcc {p τ φ u₁ u₂ : ℝ → ℝ} {a B x₀ v₀ : ℝ} (hab : a ≤ B)
    (hp : IntegrableOn p (Icc a B) volume) (hτ : AEMeasurable τ volume) (hτ_nn : ∀ t, 0 ≤ τ t)
    (hφ_meas : AEStronglyMeasurable (fun r ↦ if r - τ r < a then φ (r - τ r) else 0)
      (volume.restrict (Icc a B)))
    (hφ_bdd : ∃ M, ∀ᵐ r ∂volume.restrict (Icc a B), r - τ r < a → |φ (r - τ r)| ≤ M)
    (hu₁_cont : ContinuousOn u₁ (Icc a B))
    (hu₁_eq : ∀ t ∈ Icc a B, u₁ t = x₀ + v₀ * (t - a) -
      ∫ r in a..t, (t - r) * p r * (if r - τ r < a then φ (r - τ r) else u₁ (r - τ r)))
    (hu₂_cont : ContinuousOn u₂ (Icc a B))
    (hu₂_eq : ∀ t ∈ Icc a B, u₂ t = x₀ + v₀ * (t - a) -
      ∫ r in a..t, (t - r) * p r * (if r - τ r < a then φ (r - τ r) else u₂ (r - τ r))) :
    EqOn u₁ u₂ (Icc a B) := fun t ht ↦
  (eq_volterraSolMap_of_eq hab hp hτ hτ_nn ⟨hφ_meas, hφ_bdd⟩ hu₁_cont hu₁_eq t ht).trans
    (eq_volterraSolMap_of_eq hab hp hτ hτ_nn ⟨hφ_meas, hφ_bdd⟩ hu₂_cont hu₂_eq t ht).symm

/-- **Bielecki Volterra existence and uniqueness on $[a, B]$**: under $p \in L^1([a, B])$,
$\tau \ge 0$ measurable, and essentially bounded measurable history $\varphi$, there exists a
continuous solution $u$ on $[a, B]$ to the delayed Volterra equation, unique on $[a, B]$. -/
theorem existsUnique_volterraDelaySolOnIcc {p τ φ : ℝ → ℝ} {a B : ℝ} (hab : a ≤ B)
    (hp : IntegrableOn p (Icc a B) volume) (hτ : AEMeasurable τ volume) (hτ_nn : ∀ t, 0 ≤ τ t)
    (hφ_meas : AEStronglyMeasurable (fun r ↦ if r - τ r < a then φ (r - τ r) else 0)
      (volume.restrict (Icc a B)))
    (hφ_bdd : ∃ M, ∀ᵐ r ∂volume.restrict (Icc a B), r - τ r < a → |φ (r - τ r)| ≤ M)
    (x₀ v₀ : ℝ) :
    ∃ u : ℝ → ℝ, ContinuousOn u (Icc a B) ∧
      (∀ t ∈ Icc a B, u t = x₀ + v₀ * (t - a) -
        ∫ r in a..t, (t - r) * p r * (if r - τ r < a then φ (r - τ r) else u (r - τ r))) ∧
      ∀ u' : ℝ → ℝ, ContinuousOn u' (Icc a B) →
        (∀ t ∈ Icc a B, u' t = x₀ + v₀ * (t - a) -
          ∫ r in a..t, (t - r) * p r * (if r - τ r < a then φ (r - τ r) else u' (r - τ r))) →
        EqOn u' u (Icc a B) := by
  let um := volterraSolMap hab hp hτ hτ_nn ⟨hφ_meas, hφ_bdd⟩ x₀ v₀
  have hu_c : ContinuousOn (IccExtend hab um) (Icc a B) := um.continuous.Icc_extend'.continuousOn
  have hu_e : ∀ t ∈ Icc a B, IccExtend hab um t = x₀ + v₀ * (t - a) -
      ∫ r in a..t, (t - r) * p r * (if r - τ r < a then φ (r - τ r)
        else IccExtend hab um (r - τ r)) := fun t ht ↦ by
    simpa only [IccExtend_of_mem hab um ht] using
      volterraSolMap_apply hab hp hτ hτ_nn ⟨hφ_meas, hφ_bdd⟩ x₀ v₀ ht
  exact ⟨IccExtend hab um, hu_c, hu_e, fun u' hc' he' ↦
    eqOn_of_volterraDelayOnIcc hab hp hτ hτ_nn hφ_meas hφ_bdd hc' he' hu_c hu_e⟩

/-! ### Global forward gluing and Carathéodory regularity -/

private noncomputable def globalVolterraForward {p τ φ : ℝ → ℝ} (a : ℝ)
    (hp : LocallyIntegrable p volume) (hτ : AEMeasurable τ volume) (hτ_nn : ∀ t, 0 ≤ τ t)
    (hφ : ∀ B ≥ a, ValidHist τ φ a B) (x₀ v₀ : ℝ) (t : ℝ) : ℝ :=
  if hlt : t < a then φ t else
    let haB : a ≤ t + 1 := (not_lt.mp hlt).trans (lt_add_one t).le
    volterraSolMap haB (hp.integrableOn_isCompact isCompact_Icc) hτ hτ_nn
      (hφ (t + 1) haB) x₀ v₀ ⟨t, not_lt.mp hlt, (lt_add_one t).le⟩

private lemma globalVolterraForward_eq_on_Icc {p τ φ : ℝ → ℝ} {a B : ℝ} (hab : a ≤ B)
    (hp : LocallyIntegrable p volume) (hτ : AEMeasurable τ volume) (hτ_nn : ∀ t, 0 ≤ τ t)
    (hφ : ∀ B' ≥ a, ValidHist τ φ a B') (x₀ v₀ : ℝ) {t : ℝ} (ht : t ∈ Icc a B) :
    globalVolterraForward a hp hτ hτ_nn hφ x₀ v₀ t =
      volterraSolMap hab (hp.integrableOn_isCompact isCompact_Icc) hτ hτ_nn
        (hφ B hab) x₀ v₀ ⟨t, ht⟩ := by
  have hres {B₁ B₂ : ℝ} (ha₁ : a ≤ B₁) (h₁₂ : B₁ ≤ B₂) (s : ℝ) (hs : s ∈ Icc a B₁) :
      volterraSolMap (ha₁.trans h₁₂) (hp.integrableOn_isCompact isCompact_Icc) hτ hτ_nn
        (hφ B₂ (ha₁.trans h₁₂)) x₀ v₀ ⟨s, hs.1, hs.2.trans h₁₂⟩ =
      volterraSolMap ha₁ (hp.integrableOn_isCompact isCompact_Icc) hτ hτ_nn
        (hφ B₁ ha₁) x₀ v₀ ⟨s, hs⟩ := by
    let um₂ := volterraSolMap (ha₁.trans h₁₂) (hp.integrableOn_isCompact isCompact_Icc) hτ hτ_nn
      (hφ B₂ (ha₁.trans h₁₂)) x₀ v₀
    simpa only [IccExtend_of_mem (ha₁.trans h₁₂) um₂ ⟨hs.1, hs.2.trans h₁₂⟩] using
      eq_volterraSolMap_of_eq ha₁ (hp.integrableOn_isCompact isCompact_Icc) hτ hτ_nn (hφ B₁ ha₁)
        (um₂.continuous.Icc_extend'.continuousOn.mono (Icc_subset_Icc_right h₁₂))
        (fun q hq ↦ by simpa only [IccExtend_of_mem (ha₁.trans h₁₂) um₂ ⟨hq.1, hq.2.trans h₁₂⟩]
          using volterraSolMap_apply (ha₁.trans h₁₂) _ hτ hτ_nn _ x₀ v₀ ⟨hq.1, hq.2.trans h₁₂⟩) s hs
  simp only [globalVolterraForward, not_lt.mpr ht.1, ↓reduceDIte]
  exact (hres (ht.1.trans (lt_add_one t).le) (le_max_right B (t + 1)) t
    ⟨ht.1, (lt_add_one t).le⟩).symm.trans (hres hab (le_max_left B (t + 1)) t ht)

private lemma globalVolterraForward_props {p τ φ : ℝ → ℝ} {a : ℝ}
    (hp : LocallyIntegrable p volume) (hτ : AEMeasurable τ volume) (hτ_nn : ∀ t, 0 ≤ τ t)
    (hφ : ∀ B ≥ a, ValidHist τ φ a B) (x₀ v₀ : ℝ) :
    let u := globalVolterraForward a hp hτ hτ_nn hφ x₀ v₀
    (∀ t < a, u t = φ t) ∧ u a = x₀ ∧ derivWithin u (Ici a) a = v₀ ∧
    (∀ t ≥ a, HasDerivWithinAt u (derivWithin u (Ici a) t) (Ici a) t) ∧
    (∀ B ≥ a, AbsolutelyContinuousOnInterval u a B ∧
      AbsolutelyContinuousOnInterval (derivWithin u (Ici a)) a B) ∧
    ∀ᵐ t ∂volume.restrict (Ici a), HasDerivAt (derivWithin u (Ici a)) (-p t * u (t - τ t)) t := by
  let u := globalVolterraForward a hp hτ hτ_nn hφ x₀ v₀
  have hu_lt : ∀ t < a, u t = φ t := fun t ht ↦ by simp [u, globalVolterraForward, ht]
  have h_term {B : ℝ} (hab : a ≤ B) {r : ℝ} (hr : r ∈ Icc a B) :
      (if r - τ r < a then φ (r - τ r) else IccExtend hab
        (volterraSolMap hab (hp.integrableOn_isCompact isCompact_Icc) hτ hτ_nn (hφ B hab) x₀ v₀)
        (r - τ r)) = u (r - τ r) := by
    split_ifs with hlt; · exact (hu_lt _ hlt).symm
    have hmem : r - τ r ∈ Icc a B := ⟨not_lt.mp hlt, by linarith [hτ_nn r, hr.2]⟩
    rw [IccExtend_of_mem hab _ hmem]
    exact (globalVolterraForward_eq_on_Icc hab hp hτ hτ_nn hφ x₀ v₀ hmem).symm
  have hu_int : ∀ B (hab : a ≤ B), IntegrableOn (fun r ↦ p r * u (r - τ r)) (Icc a B) volume :=
    fun B hab ↦ (integrableOn_volterraTerm hab (hp.integrableOn_isCompact isCompact_Icc) hτ
      (hφ B hab) _).congr_fun (fun r hr ↦ congrArg (p r * ·) (h_term hab hr)) measurableSet_Icc
  have hu_vol : ∀ B (hab : a ≤ B), ∀ t ∈ Icc a B,
      u t = x₀ + v₀ * (t - a) - ∫ r in a..t, (t - r) * p r * u (r - τ r) := fun B hab t ht ↦ by
    dsimp only [u]
    rw [globalVolterraForward_eq_on_Icc hab hp hτ hτ_nn hφ x₀ v₀ ht,
      volterraSolMap_apply hab _ hτ hτ_nn _ x₀ v₀ ht]; congr 1
    exact intervalIntegral.integral_congr fun r hr ↦
      congrArg (_ * ·) (h_term hab ⟨(uIcc_of_le ht.1 ▸ hr).1, (uIcc_of_le ht.1 ▸ hr).2.trans ht.2⟩)
  let v : ℝ → ℝ := fun t ↦ v₀ - ∫ r in a..t, p r * u (r - τ r)
  have hv_props : ∀ B (hab : a ≤ B), AbsolutelyContinuousOnInterval v a B ∧
      (∀ᵐ t ∂volume.restrict (Icc a B), HasDerivAt v (-p t * u (t - τ t)) t) ∧
      (∀ t ∈ Icc a B, u t = x₀ + ∫ r in a..t, v r) ∧ AbsolutelyContinuousOnInterval u a B := by
    intro B hab
    have hv_char :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (x := v) hab (hu_int B hab).neg).mpr fun t _ ↦ by simp [v, sub_eq_add_neg]
    have hu_from_v : ∀ t ∈ Icc a B, u t = x₀ + ∫ r in a..t, v r := fun t ht ↦ by
      have hibp := volterra_ibp_identity hab hv_char.1 hv_char.2 t ht
      have hconv : (∫ r in a..t, (t - r) * (p r * u (r - τ r))) =
          ∫ r in a..t, (t - r) * p r * u (r - τ r) :=
        intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [show v a = v₀ by simp [v], hconv] at hibp; linarith [hu_vol B hab t ht]
    have hv_cont : ContinuousOn v (Icc a B) := by
      simpa [uIcc_of_le hab] using hv_char.1.continuousOn
    have hu_ac : AbsolutelyContinuousOnInterval u a B :=
      (((LipschitzWith.const x₀).lipschitzOnWith.absolutelyContinuousOnInterval).add
        ((hv_cont.intervalIntegrable_of_Icc hab).absolutelyContinuousOnInterval_intervalIntegral'
          left_mem_uIcc)).congr fun t ht ↦ (hu_from_v t (uIcc_of_le hab ▸ ht)).symm
    exact ⟨hv_char.1, hv_char.2.mono fun _ hr ↦ by simpa [neg_mul] using hr, hu_from_v, hu_ac⟩
  have hu_deriv_v : ∀ t ≥ a, HasDerivWithinAt u (v t) (Ici a) t :=
    hasDerivWithinAt_of_eq_add_integral (continuousOn_Ici_of_ac fun B hB ↦ (hv_props B hB).1)
      fun t ht ↦ (hv_props t ht).2.2.1 t ⟨ht, le_rfl⟩
  have hderiv_eq_v : ∀ t ∈ Ici a, derivWithin u (Ici a) t = v t := fun t ht ↦
    (hu_deriv_v t ht).derivWithin (uniqueDiffOn_Ici a t ht)
  refine ⟨hu_lt, by simpa using hu_vol a le_rfl a ⟨le_rfl, le_rfl⟩,
    by rw [hderiv_eq_v a self_mem_Ici]; simp [v],
    fun t ht ↦ hderiv_eq_v t ht ▸ hu_deriv_v t ht, fun B hab ↦ ?_, ?_⟩
  · obtain ⟨hv_ac, _, _, hu_ac⟩ := hv_props B hab
    exact ⟨hu_ac, hv_ac.congr fun t ht ↦ (hderiv_eq_v t (uIcc_of_le hab ▸ ht).1).symm⟩
  · let u' := derivWithin u (Ici a)
    change ∀ᵐ t ∂volume.restrict (Ici a), HasDerivAt u' (-p t * u (t - τ t)) t
    have hcov : Ici a = ⋃ n : ℕ, Icc a (a + (n : ℝ) + 1) := by
      ext t; simp only [mem_Ici, mem_iUnion, mem_Icc]
      exact ⟨fun ht ↦ let ⟨n, hn⟩ := exists_nat_gt (t - a); ⟨n, ht, by linarith⟩, fun ⟨_, h, _⟩ ↦ h⟩
    rw [hcov, ae_restrict_iUnion_iff]; intro n
    obtain ⟨_, hv_ae, _, _⟩ := hv_props (a + n + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (by simp [ae_iff, measure_singleton] : ∀ᵐ t : ℝ, t ≠ a), hv_ae]
      with t ht hta hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (ht.1.lt_of_ne' hta)] with s hs
    exact hderiv_eq_v s (mem_Ioi.mp hs).le

end BieleckiVolterra

/-! ### Global extension and Cauchy uniqueness for `IsDelayEqSolFrom` -/

/-- **Global continuation of compact-interval solutions**: every `IsDelayEqSolOnIcc p τ x s b`
extends to a global solution `x_ext` on $[s, +\infty)$ agreeing with `x` and its derivative on
$[s - \tau_m(s), b]$. -/
theorem IsDelayEqSolOnIcc.exists_isDelayEqSolFrom_eqOn {p τ x : ℝ → ℝ} {s b : ℝ}
    (hx : IsDelayEqSolOnIcc p τ x s b) :
    ∃ x_ext : ℝ → ℝ, IsDelayEqSolFrom p τ x_ext s ∧ EqOn x_ext x (Icc (s - maxDelay τ s) b) ∧
      EqOn (derivWithin x_ext (Ici (s - maxDelay τ s)))
        (derivWithin x (Ici (s - maxDelay τ s))) (Icc (s - maxDelay τ s) b) := by
  let s₀ := s - maxDelay τ s
  have hp_loc : LocallyIntegrable p volume := hx.memLp_p.locallyIntegrable le_top
  have hτ_aem : AEMeasurable τ volume := hx.memLp_delay.aestronglyMeasurable.aemeasurable
  have hφ : ∀ B ≥ b, ValidHist τ x b B := fun B _ ↦
    validHist_of_continuousOn hx.init_le_right hτ_aem hx.continuousOn <| by
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae_restrict_of_subset (fun r (hr : r ∈ Icc b B) ↦ hx.le.trans hr.1)
          (ae_le_maxDelay hx.memLp_delay s)] with r hr hτr hlt
      exact ⟨by linarith [hx.le, hr.1], hlt.le⟩
  let v₀ := derivWithin x (Ici s₀) b
  let x_ext := globalVolterraForward b hp_loc hτ_aem hx.delay_nonneg hφ (x b) v₀
  obtain ⟨hext_lt, hext_b, hderiv_b, hderiv_ge, hac_ge, hae_ge⟩ :=
    globalVolterraForward_props hp_loc hτ_aem hx.delay_nonneg hφ (x b) v₀
  have heq_on : EqOn x_ext x (Icc s₀ b) := fun t ht ↦
    ht.2.eq_or_lt.elim (· ▸ hext_b) (hext_lt t)
  let g : ℝ → ℝ := fun t ↦ if t < b then derivWithin x (Ici s₀) t else derivWithin x_ext (Ici b) t
  have hg_left : ∀ t ∈ Icc s₀ b, g t = derivWithin x (Ici s₀) t := fun t ht ↦ by
    rcases ht.2.eq_or_lt with rfl | hlt
    · simp [g, x_ext, hderiv_b, v₀]
    · simp [g, hlt]
  have hg_right : ∀ t ≥ b, g t = derivWithin x_ext (Ici b) t := fun t ht ↦ by
    simp [g, not_lt.mpr ht]
  have hhd_ext : ∀ t ∈ Ici s₀, HasDerivWithinAt x_ext (g t) (Ici s₀) t := fun t ht ↦ by
    rcases lt_trichotomy t b with hlt | rfl | hgt
    · rw [hg_left t ⟨ht, hlt.le⟩]
      exact ((hx.hasDerivWithinAt ⟨ht, hlt.le⟩).congr heq_on
        (heq_on ⟨ht, hlt.le⟩)).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
          ⟨Iio b, isOpen_Iio, hlt, fun _ ⟨h1, h2⟩ ↦ ⟨h2, (mem_Iio.mp h1).le⟩⟩)
    · rw [hg_left t ⟨hx.init_le_right, le_rfl⟩]
      have hunion := ((hx.hasDerivWithinAt ⟨hx.init_le_right, le_rfl⟩).congr heq_on
        (heq_on ⟨hx.init_le_right, le_rfl⟩)).union (hderiv_b ▸ hderiv_ge t le_rfl)
      rwa [Icc_union_Ici_eq_Ici hx.init_le_right] at hunion
    · rw [hg_right t hgt.le]
      exact (hderiv_ge t hgt.le).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
        ⟨Ioi b, isOpen_Ioi, hgt, fun _ ⟨h1, _⟩ ↦ (mem_Ioi.mp h1).le⟩)
  have hderiv_ext : ∀ t ∈ Ici s₀, derivWithin x_ext (Ici s₀) t = g t := fun t ht ↦
    (hhd_ext t ht).derivWithin (uniqueDiffOn_Ici s₀ t ht)
  have hderiv_on : EqOn (derivWithin x_ext (Ici s₀)) (derivWithin x (Ici s₀)) (Icc s₀ b) :=
    fun t ht ↦ (hderiv_ext t ht.1).trans (hg_left t ht)
  have hac_ext_left : AbsolutelyContinuousOnInterval x_ext s₀ b :=
    hx.ac.congr (uIcc_of_le hx.init_le_right ▸ heq_on.symm)
  have hac_d_left : AbsolutelyContinuousOnInterval (derivWithin x_ext (Ici s₀)) s₀ b :=
    hx.ac_deriv.congr (uIcc_of_le hx.init_le_right ▸ hderiv_on.symm)
  refine ⟨x_ext, (isDelayEqSolFrom_iff p τ x_ext s).mpr ⟨hx.memLp_p, hx.memLp_delay,
    hx.delay_nonneg, fun B hB ↦ ?_, ?_⟩, heq_on, hderiv_on⟩
  · by_cases hBb : B ≤ b
    · have hsub : uIcc s₀ B ⊆ uIcc s₀ b := by
        rw [uIcc_of_le hB, uIcc_of_le hx.init_le_right]; exact Icc_subset_Icc_right hBb
      exact ⟨hac_ext_left.mono hsub, hac_d_left.mono hsub⟩
    · have hbB : b ≤ B := le_of_not_ge hBb
      obtain ⟨hac_u, hac_du⟩ := hac_ge B hbB
      exact ⟨hac_ext_left.trans hac_u, hac_d_left.trans (hac_du.congr fun t ht ↦ by
        have htb : b ≤ t := (uIcc_of_le hbB ▸ ht).1
        exact ((hderiv_ext t (hx.init_le_right.trans htb)).trans (hg_right t htb)).symm)⟩
  · have hae_left : ∀ᵐ t ∂volume.restrict (Icc s b),
        HasDerivAt (derivWithin x_ext (Ici s₀)) (-p t * x_ext (t - τ t)) t := by
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae ((by simp [ae_iff, measure_singleton] : ∀ᵐ t : ℝ, t ≠ s).and
          (by simp [ae_iff, measure_singleton] : ∀ᵐ t : ℝ, t ≠ b)),
        ae_restrict_of_ae_restrict_of_subset (Icc_subset_Ici_self : Icc s b ⊆ Ici s)
          (ae_le_maxDelay hx.memLp_delay s), hx.ae_hasDerivAt] with t ht ⟨hts, htb⟩ hτt hd
      have hs0_t : s₀ < t := (sub_le_self s (maxDelay_nonneg hx.memLp_delay hx.delay_nonneg s))
        |>.trans_lt (ht.1.lt_of_ne' hts)
      rw [heq_on ⟨by linarith [ht.1], by linarith [ht.2, hx.delay_nonneg t]⟩]
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs0_t (ht.2.lt_of_ne htb)] with q hq
      exact hderiv_on (Ioo_subset_Icc_self hq)
    have hae_right : ∀ᵐ t ∂volume.restrict (Ici b),
        HasDerivAt (derivWithin x_ext (Ici s₀)) (-p t * x_ext (t - τ t)) t := by
      filter_upwards [ae_restrict_mem measurableSet_Ici,
        ae_restrict_of_ae (by simp [ae_iff, measure_singleton] : ∀ᵐ t : ℝ, t ≠ b), hae_ge]
        with t ht htb hd
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (ht.lt_of_ne' htb)] with q hq
      exact (hderiv_ext q (hx.init_le_right.trans (mem_Ioi.mp hq).le)).trans
        (hg_right q (mem_Ioi.mp hq).le)
    let x_ext' := derivWithin x_ext (Ici s₀)
    change ∀ᵐ t ∂volume.restrict (Ici s), HasDerivAt x_ext' (-p t * x_ext (t - τ t)) t
    rw [← Icc_union_Ici_eq_Ici hx.le, ae_restrict_union_iff]; exact ⟨hae_left, hae_right⟩

/-- **Cauchy uniqueness for `IsDelayEqSolFrom`**: two solutions agreeing on $[s - \tau_m(s), s]$
with equal right-derivatives at $s$ coincide everywhere on $[s - \tau_m(s), +\infty)$. -/
theorem IsDelayEqSolFrom.eqOn_of_eqOn_init {p τ x₁ x₂ : ℝ → ℝ} {s : ℝ}
    (hx₁ : IsDelayEqSolFrom p τ x₁ s) (hx₂ : IsDelayEqSolFrom p τ x₂ s)
    (h_init : EqOn x₁ x₂ (Icc (s - maxDelay τ s) s))
    (h_deriv : derivWithin x₁ (Ici (s - maxDelay τ s)) s =
      derivWithin x₂ (Ici (s - maxDelay τ s)) s) :
    EqOn x₁ x₂ (Ici (s - maxDelay τ s)) := by
  let s₀ := s - maxDelay τ s
  have hs0s : s₀ ≤ s := sub_le_self s (maxDelay_nonneg hx₁.memLp_delay hx₁.delay_nonneg s)
  intro t ht; rcases le_or_gt t s with hts | hst
  · exact h_init ⟨ht, hts⟩
  · let B := t + 1; have hsB : s ≤ B := hst.le.trans (lt_add_one t).le
    have hτ_aem : AEMeasurable τ volume := hx₁.memLp_delay.aestronglyMeasurable.aemeasurable
    have hae_mem : ∀ᵐ r ∂volume.restrict (Icc s B), r - τ r < s → r - τ r ∈ Icc s₀ s := by
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae_restrict_of_subset (Icc_subset_Ici_self : Icc s B ⊆ Ici s)
          (ae_le_maxDelay hx₁.memLp_delay s)] with r hr hτr hlt
      exact ⟨by linarith [hr.1], hlt.le⟩
    have hφ := validHist_of_continuousOn hs0s hτ_aem (hx₁.continuousOn.mono Icc_subset_Ici_self)
      hae_mem
    have hvol₁ : ∀ q ∈ Icc s B, x₁ q = x₁ s + derivWithin x₁ (Ici s₀) s * (q - s) -
        ∫ r in s..q, (q - r) * p r * (if r - τ r < s then x₁ (r - τ r) else x₁ (r - τ r)) :=
      fun q hq ↦ by simpa only [ite_self] using hx₁.eq_add_mul_sub_integral hq.1
    have hvol₂ : ∀ q ∈ Icc s B, x₂ q = x₁ s + derivWithin x₁ (Ici s₀) s * (q - s) -
        ∫ r in s..q, (q - r) * p r * (if r - τ r < s then x₁ (r - τ r) else x₂ (r - τ r)) :=
      fun q hq ↦ by
        rw [h_init ⟨hs0s, le_rfl⟩, h_deriv, hx₂.eq_add_mul_sub_integral hq.1]; congr 1
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae_mem] with r hr hrm
        rw [uIoc_of_le hq.1] at hrm; congr 1; split_ifs with hlt
        · exact (h_init (hr ⟨hrm.1.le, hrm.2.trans hq.2⟩ hlt)).symm
        · rfl
    exact eqOn_of_volterraDelayOnIcc hsB
      ((hx₁.memLp_p.locallyIntegrable le_top).integrableOn_isCompact isCompact_Icc) hτ_aem
      hx₁.delay_nonneg hφ.1 hφ.2
      (hx₁.continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs0s))) hvol₁
      (hx₂.continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs0s))) hvol₂
      ⟨hst.le, (lt_add_one t).le⟩

/-! ### Azbelev zero-history fundamental system and Wronskian -/

/-- Azbelev zero-history solution of $x''(t) + p(t) x(t - \tau(t)) = 0$ on $[0, +\infty)$ with
$x(t) = 0$ for $t < 0$, allowing jump discontinuity at $t = 0$, at $L^1_{\mathrm{loc}}$
generality. -/
def IsAzbelevSol (p τ x : ℝ → ℝ) : Prop :=
  MeasureTheory.LocallyIntegrable p MeasureTheory.volume ∧
  AEMeasurable τ MeasureTheory.volume ∧ (∀ t, 0 ≤ τ t) ∧ (∀ t < 0, x t = 0) ∧
  (∀ b ≥ 0, AbsolutelyContinuousOnInterval x 0 b ∧
    AbsolutelyContinuousOnInterval (derivWithin x (Set.Ici 0)) 0 b) ∧
  ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici 0),
    HasDerivAt (derivWithin x (Set.Ici 0)) (-p t * x (t - τ t)) t

/-- Explicit definition of `IsAzbelevSol`. -/
theorem isAzbelevSol_def (p τ x : ℝ → ℝ) :
    IsAzbelevSol p τ x = (LocallyIntegrable p volume ∧ AEMeasurable τ volume ∧ (∀ t, 0 ≤ τ t) ∧
      (∀ t < 0, x t = 0) ∧ (∀ b ≥ 0, AbsolutelyContinuousOnInterval x 0 b ∧
        AbsolutelyContinuousOnInterval (derivWithin x (Ici 0)) 0 b) ∧
      ∀ᵐ t ∂volume.restrict (Ici 0),
        HasDerivAt (derivWithin x (Ici 0)) (-p t * x (t - τ t)) t) := by rfl
/-- Simp characterization of `IsAzbelevSol`. -/
@[simp, grind =]
theorem isAzbelevSol_iff (p τ x : ℝ → ℝ) :
    IsAzbelevSol p τ x ↔ LocallyIntegrable p volume ∧ AEMeasurable τ volume ∧ (∀ t, 0 ≤ τ t) ∧
      (∀ t < 0, x t = 0) ∧ (∀ b ≥ 0, AbsolutelyContinuousOnInterval x 0 b ∧
        AbsolutelyContinuousOnInterval (derivWithin x (Ici 0)) 0 b) ∧
      ∀ᵐ t ∂volume.restrict (Ici 0),
        HasDerivAt (derivWithin x (Ici 0)) (-p t * x (t - τ t)) t := by rfl

section AzbelevAPI
variable {p τ x y : ℝ → ℝ}
/-- Accessor for `LocallyIntegrable p volume` from `IsAzbelevSol`. -/
theorem IsAzbelevSol.locallyIntegrable_p (h : IsAzbelevSol p τ x) : LocallyIntegrable p volume :=
  h.1
/-- Accessor for `AEMeasurable τ volume` from `IsAzbelevSol`. -/
theorem IsAzbelevSol.aemeasurable_delay (h : IsAzbelevSol p τ x) : AEMeasurable τ volume := h.2.1
/-- Accessor for `∀ t, 0 ≤ τ t` from `IsAzbelevSol`. -/
theorem IsAzbelevSol.delay_nonneg (h : IsAzbelevSol p τ x) : ∀ t, 0 ≤ τ t := h.2.2.1
/-- Zero-history condition $x(t) = 0$ for $t < 0$. -/
theorem IsAzbelevSol.eq_zero_of_lt_zero (h : IsAzbelevSol p τ x) {t : ℝ} (ht : t < 0) : x t = 0 :=
  h.2.2.2.1 t ht
/-- Local absolute continuity of `x` on $[0, b]$ from `IsAzbelevSol`. -/
theorem IsAzbelevSol.ac (h : IsAzbelevSol p τ x) {b : ℝ} (hb : 0 ≤ b) :
    AbsolutelyContinuousOnInterval x 0 b := (h.2.2.2.2.1 b hb).1
/-- Local absolute continuity of `derivWithin x (Ici 0)` on $[0, b]$ from `IsAzbelevSol`. -/
theorem IsAzbelevSol.ac_deriv (h : IsAzbelevSol p τ x) {b : ℝ} (hb : 0 ≤ b) :
    AbsolutelyContinuousOnInterval (derivWithin x (Ici 0)) 0 b := (h.2.2.2.2.1 b hb).2
/-- Almost-everywhere delay differential equation on $[0, +\infty)$ from `IsAzbelevSol`. -/
theorem IsAzbelevSol.ae_hasDerivAt (h : IsAzbelevSol p τ x) :
    ∀ᵐ t ∂volume.restrict (Ici 0),
      HasDerivAt (derivWithin x (Ici 0)) (-p t * x (t - τ t)) t := h.2.2.2.2.2
/-- Continuity of an Azbelev solution on $[0, +\infty)$. -/
theorem IsAzbelevSol.continuousOn (h : IsAzbelevSol p τ x) : ContinuousOn x (Ici 0) :=
  continuousOn_Ici_of_ac fun _ ↦ h.ac
/-- Continuity of `derivWithin x (Ici 0)` on $[0, +\infty)$ for `IsAzbelevSol`. -/
theorem IsAzbelevSol.continuousOn_derivWithin (h : IsAzbelevSol p τ x) :
    ContinuousOn (derivWithin x (Ici 0)) (Ici 0) :=
  continuousOn_Ici_of_ac fun _ ↦ h.ac_deriv
/-- Right-ray differentiability `HasDerivWithinAt x (derivWithin x (Ici 0) t) (Ici 0) t` for
$t \ge 0$. -/
theorem IsAzbelevSol.hasDerivWithinAt {t : ℝ} (h : IsAzbelevSol p τ x) (ht : 0 ≤ t) :
    HasDerivWithinAt x (derivWithin x (Ici 0) t) (Ici 0) t :=
  hasDerivWithinAt_of_eq_add_integral h.continuousOn_derivWithin
    (fun _ ↦ eq_add_integral_derivWithin_of_ac fun _ ↦ h.ac) t ht
/-- Integrability of $r \mapsto p(r) x(r - \tau(r))$ on $[0, b]$ for any `IsAzbelevSol`. -/
theorem IsAzbelevSol.integrableOn_mul_delay {b : ℝ} (h : IsAzbelevSol p τ x) (hb : 0 ≤ b) :
    IntegrableOn (fun r ↦ p r * x (r - τ r)) (Icc 0 b) volume := by
  let xc : C(Icc 0 b, ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp
    (h.continuousOn.mono Icc_subset_Ici_self)⟩
  refine (integrableOn_volterraTerm hb (h.locallyIntegrable_p.integrableOn_isCompact isCompact_Icc)
    h.aemeasurable_delay (validHist_zero τ 0 b) xc).congr_fun (fun r hr ↦ ?_) measurableSet_Icc
  dsimp only; congr 1; split_ifs with hlt; · exact (h.eq_zero_of_lt_zero hlt).symm
  rw [IccExtend_of_mem hb xc ⟨not_lt.mp hlt, by linarith [h.delay_nonneg r, hr.2]⟩]; rfl
/-- First-derivative integral equation on $[0, b]$ for `IsAzbelevSol`. -/
theorem IsAzbelevSol.derivWithin_eq_sub_integral {b t : ℝ} (h : IsAzbelevSol p τ x)
    (hb : 0 ≤ b) (ht : t ∈ Icc 0 b) :
    derivWithin x (Ici 0) t = derivWithin x (Ici 0) 0 - ∫ r in (0 : ℝ)..t, p r * x (r - τ r) := by
  have heq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hb (h.integrableOn_mul_delay hb).neg).mp
    ⟨h.ac_deriv hb, (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self h.ae_hasDerivAt).mono
      fun _ hr ↦ by simpa [neg_mul] using hr⟩ t ht
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at heq; linarith
/-- Position Volterra integral equation on $[0, b]$ for `IsAzbelevSol`. -/
theorem IsAzbelevSol.eq_add_mul_sub_integral {b t : ℝ} (h : IsAzbelevSol p τ x)
    (hb : 0 ≤ b) (ht : t ∈ Icc 0 b) :
    x t = x 0 + derivWithin x (Ici 0) 0 * t -
      ∫ r in (0 : ℝ)..t, (t - r) * p r * x (r - τ r) := by
  have hibp := volterra_ibp_identity (F := fun r ↦ p r * x (r - τ r)) hb (h.ac_deriv hb)
    ((ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self h.ae_hasDerivAt).mono
      fun _ hr ↦ by simpa [neg_mul] using hr) t ht
  have hconv : (∫ r in (0 : ℝ)..t, (t - r) * (p r * x (r - τ r))) =
      ∫ r in (0 : ℝ)..t, (t - r) * p r * x (r - τ r) :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  linarith [eq_add_integral_derivWithin_of_ac (fun _ ↦ h.ac) ht.1]

private lemma isAzbelevSol_of_derivWithin {x' : ℝ → ℝ} (hp : LocallyIntegrable p volume)
    (hτ : AEMeasurable τ volume) (hτ_nn : ∀ t, 0 ≤ τ t) (hx0 : ∀ t < 0, x t = 0)
    (hd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (x' t) (Ici 0) t)
    (hac : ∀ b ≥ 0, AbsolutelyContinuousOnInterval x 0 b ∧ AbsolutelyContinuousOnInterval x' 0 b)
    (hae : ∀ᵐ t ∂volume.restrict (Ici 0), HasDerivAt x' (-p t * x (t - τ t)) t) :
    IsAzbelevSol p τ x := by
  have hderiv : ∀ t ∈ Ici (0 : ℝ), derivWithin x (Ici 0) t = x' t := fun t ht ↦
    (hd t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
  refine ⟨hp, hτ, hτ_nn, hx0, fun b hb ↦ ⟨(hac b hb).1,
    (hac b hb).2.congr fun u hu ↦ (hderiv u (uIcc_of_le hb ▸ hu).1).symm⟩, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ici,
    ae_restrict_of_ae (by simp [ae_iff, measure_singleton] : ∀ᵐ t : ℝ, t ≠ 0), hae]
    with t ht ht0 hdt
  refine hdt.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (ht.lt_of_ne' ht0)] with u hu using hderiv u (mem_Ioi.mp hu).le

/-- Scalar multiplication of an Azbelev solution by $c \in \mathbb{R}$. -/
theorem IsAzbelevSol.const_mul (hx : IsAzbelevSol p τ x) (c : ℝ) :
    IsAzbelevSol p τ (fun t ↦ c * x t) :=
  isAzbelevSol_of_derivWithin hx.locallyIntegrable_p hx.aemeasurable_delay hx.delay_nonneg
    (fun _ ht ↦ by simp [hx.eq_zero_of_lt_zero ht])
    (fun _ ht ↦ (hx.hasDerivWithinAt ht).const_mul c)
    (fun _ hb ↦ ⟨(hx.ac hb).const_mul c, (hx.ac_deriv hb).const_mul c⟩)
    (hx.ae_hasDerivAt.mono fun _ hd ↦ (hd.const_mul c).congr_deriv (by ring))
/-- Negation of an Azbelev solution. -/
theorem IsAzbelevSol.neg (hx : IsAzbelevSol p τ x) : IsAzbelevSol p τ (fun t ↦ -x t) := by
  simpa using hx.const_mul (-1)
/-- Pointwise sum of two Azbelev solutions of the same equation. -/
theorem IsAzbelevSol.add (hx : IsAzbelevSol p τ x) (hy : IsAzbelevSol p τ y) :
    IsAzbelevSol p τ (fun t ↦ x t + y t) :=
  isAzbelevSol_of_derivWithin hx.locallyIntegrable_p hx.aemeasurable_delay hx.delay_nonneg
    (fun _ ht ↦ by simp [hx.eq_zero_of_lt_zero ht, hy.eq_zero_of_lt_zero ht])
    (fun _ ht ↦ (hx.hasDerivWithinAt ht).add (hy.hasDerivWithinAt ht))
    (fun _ hb ↦ ⟨(hx.ac hb).add (hy.ac hb), (hx.ac_deriv hb).add (hy.ac_deriv hb)⟩)
    ((hx.ae_hasDerivAt.and hy.ae_hasDerivAt).mono fun _ ⟨hdx, hdy⟩ ↦
      (hdx.add hdy).congr_deriv (by ring))
/-- Pointwise difference of two Azbelev solutions of the same equation. -/
theorem IsAzbelevSol.sub (hx : IsAzbelevSol p τ x) (hy : IsAzbelevSol p τ y) :
    IsAzbelevSol p τ (fun t ↦ x t - y t) := by simpa [sub_eq_add_neg] using hx.add hy.neg
end AzbelevAPI

/-- Canonical zero-history Azbelev solution of $x''(t) + p(t) x(t - \tau(t)) = 0$ on
$[0, +\infty)$ with $x(t) = 0$ for $t < 0$, $x(0) = x_0$, and right-derivative $x'(0^+) = v_0$. -/
noncomputable def azbelevSol (p τ : ℝ → ℝ) (x₀ v₀ : ℝ) : ℝ → ℝ := by
  classical
  exact if h : LocallyIntegrable p volume ∧ AEMeasurable τ volume ∧ ∀ t, 0 ≤ τ t then
    globalVolterraForward 0 h.1 h.2.1 h.2.2 (fun B _ ↦ validHist_zero τ 0 B) x₀ v₀
  else fun t ↦ if t < 0 then 0 else x₀ + v₀ * t
/-- First canonical Azbelev fundamental solution $z$ ($z(0) = 1$, $z'(0^+) = 0$). -/
noncomputable def azbelevZ (p τ : ℝ → ℝ) : ℝ → ℝ := azbelevSol p τ 1 0
/-- Explicit definition of `azbelevZ` in terms of `azbelevSol`. -/
theorem azbelevZ_def (p τ : ℝ → ℝ) : azbelevZ p τ = azbelevSol p τ 1 0 := by rfl
/-- Second canonical Azbelev fundamental solution $y$ ($y(0) = 0$, $y'(0^+) = 1$). -/
noncomputable def azbelevY (p τ : ℝ → ℝ) : ℝ → ℝ := azbelevSol p τ 0 1
/-- Explicit definition of `azbelevY` in terms of `azbelevSol`. -/
theorem azbelevY_def (p τ : ℝ → ℝ) : azbelevY p τ = azbelevSol p τ 0 1 := by rfl

/-- For every $t < 0$, `azbelevSol p τ x₀ v₀ t = 0`. -/
@[simp, grind =]
theorem azbelevSol_of_lt_zero (p τ : ℝ → ℝ) (x₀ v₀ : ℝ) {t : ℝ} (ht : t < 0) :
    azbelevSol p τ x₀ v₀ t = 0 := by
  classical
  dsimp [azbelevSol]; split_ifs with h
  · exact (globalVolterraForward_props h.1 h.2.1 h.2.2 _ x₀ v₀).1 t ht
  · simp [ht]
/-- At $t = 0$, `azbelevSol p τ x₀ v₀ 0 = x₀`. -/
@[simp, grind =]
theorem azbelevSol_zero (p τ : ℝ → ℝ) (x₀ v₀ : ℝ) : azbelevSol p τ x₀ v₀ 0 = x₀ := by
  classical
  dsimp [azbelevSol]; split_ifs with h
  · exact (globalVolterraForward_props h.1 h.2.1 h.2.2 _ x₀ v₀).2.1
  · simp
/-- Right-derivative of `azbelevSol p τ x₀ v₀` at $t = 0$ within $[0, +\infty)$ equals $v_0$. -/
@[simp, grind =]
theorem derivWithin_azbelevSol_zero (p τ : ℝ → ℝ) (x₀ v₀ : ℝ) :
    derivWithin (azbelevSol p τ x₀ v₀) (Ici 0) 0 = v₀ := by
  classical
  by_cases h : LocallyIntegrable p volume ∧ AEMeasurable τ volume ∧ ∀ t, 0 ≤ τ t
  · have heq : azbelevSol p τ x₀ v₀ =
        globalVolterraForward 0 h.1 h.2.1 h.2.2 (fun B _ ↦ validHist_zero τ 0 B) x₀ v₀ := by
      dsimp [azbelevSol]; exact dite_eq_left_of_eq_true (eq_true h)
    rw [heq]
    exact (globalVolterraForward_props h.1 h.2.1 h.2.2 _ x₀ v₀).2.2.1
  · have heq : azbelevSol p τ x₀ v₀ = fun t ↦ if t < 0 then 0 else x₀ + v₀ * t := by
      dsimp [azbelevSol]; exact dite_eq_right_of_eq_false (eq_false h)
    rw [heq]
    have hd : HasDerivWithinAt (fun t : ℝ ↦ x₀ + v₀ * t) v₀ (Ici 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul v₀).const_add x₀).hasDerivWithinAt
    exact (hd.congr (fun _ ht ↦ by simp [not_lt.mpr (mem_Ici.mp ht)])
      (by simp)).derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)

/-- `azbelevSol p τ x₀ v₀` is an Azbelev solution under $p \in L^1_{\mathrm{loc}}$ and
$\tau \ge 0$. -/
theorem isAzbelevSol_azbelevSol {p τ : ℝ → ℝ} (hp : LocallyIntegrable p volume)
    (hτ : AEMeasurable τ volume) (hτ_nn : ∀ t, 0 ≤ τ t) (x₀ v₀ : ℝ) :
    IsAzbelevSol p τ (azbelevSol p τ x₀ v₀) := by
  classical
  have h : LocallyIntegrable p volume ∧ AEMeasurable τ volume ∧ ∀ t, 0 ≤ τ t := ⟨hp, hτ, hτ_nn⟩
  have heq : azbelevSol p τ x₀ v₀ =
      globalVolterraForward 0 h.1 h.2.1 h.2.2 (fun B _ ↦ validHist_zero τ 0 B) x₀ v₀ := by
    dsimp [azbelevSol]; exact dite_eq_left_of_eq_true (eq_true h)
  rw [heq]
  obtain ⟨hlt, _, _, _, hac, hae⟩ := globalVolterraForward_props h.1 h.2.1 h.2.2
    (fun B _ ↦ validHist_zero τ 0 B) x₀ v₀
  exact ⟨hp, hτ, hτ_nn, hlt, hac, hae⟩
/-- `azbelevZ p τ` is an Azbelev solution under $p \in L^1_{\mathrm{loc}}$ and $\tau \ge 0$. -/
theorem isAzbelevSol_azbelevZ {p τ : ℝ → ℝ} (hp : LocallyIntegrable p volume)
    (hτ : AEMeasurable τ volume) (hτ_nn : ∀ t, 0 ≤ τ t) : IsAzbelevSol p τ (azbelevZ p τ) :=
  isAzbelevSol_azbelevSol hp hτ hτ_nn 1 0
/-- `azbelevY p τ` is an Azbelev solution under $p \in L^1_{\mathrm{loc}}$ and $\tau \ge 0$. -/
theorem isAzbelevSol_azbelevY {p τ : ℝ → ℝ} (hp : LocallyIntegrable p volume)
    (hτ : AEMeasurable τ volume) (hτ_nn : ∀ t, 0 ≤ τ t) : IsAzbelevSol p τ (azbelevY p τ) :=
  isAzbelevSol_azbelevSol hp hτ hτ_nn 0 1

/-- Zero-history property of `azbelevZ` for $t < 0$. -/
@[simp, grind =]
theorem azbelevZ_of_lt_zero (p τ : ℝ → ℝ) {t : ℝ} (ht : t < 0) : azbelevZ p τ t = 0 :=
  azbelevSol_of_lt_zero p τ 1 0 ht
/-- Initial value `azbelevZ p τ 0 = 1`. -/
@[simp, grind =]
theorem azbelevZ_zero (p τ : ℝ → ℝ) : azbelevZ p τ 0 = 1 := azbelevSol_zero p τ 1 0
/-- Initial right-derivative `derivWithin (azbelevZ p τ) (Ici 0) 0 = 0`. -/
@[simp, grind =]
theorem derivWithin_azbelevZ_zero (p τ : ℝ → ℝ) : derivWithin (azbelevZ p τ) (Ici 0) 0 = 0 :=
  derivWithin_azbelevSol_zero p τ 1 0
/-- Zero-history property of `azbelevY` for $t < 0$. -/
@[simp, grind =]
theorem azbelevY_of_lt_zero (p τ : ℝ → ℝ) {t : ℝ} (ht : t < 0) : azbelevY p τ t = 0 :=
  azbelevSol_of_lt_zero p τ 0 1 ht
/-- Initial value `azbelevY p τ 0 = 0`. -/
@[simp, grind =]
theorem azbelevY_zero (p τ : ℝ → ℝ) : azbelevY p τ 0 = 0 := azbelevSol_zero p τ 0 1
/-- Initial right-derivative `derivWithin (azbelevY p τ) (Ici 0) 0 = 1`. -/
@[simp, grind =]
theorem derivWithin_azbelevY_zero (p τ : ℝ → ℝ) : derivWithin (azbelevY p τ) (Ici 0) 0 = 1 :=
  derivWithin_azbelevSol_zero p τ 0 1

/-- **Azbelev two-dimensional fundamental representation**: every zero-history solution
`IsAzbelevSol p τ x` equals $x(0) z(t) + x'(0^+) y(t)$ for all $t \in \mathbb{R}$, with matching
right-ray derivative for all $t \ge 0$. -/
theorem IsAzbelevSol.eq_linear_comb {p τ x : ℝ → ℝ} (hx : IsAzbelevSol p τ x) :
    (∀ t, x t = x 0 * azbelevZ p τ t + derivWithin x (Ici 0) 0 * azbelevY p τ t) ∧
    (∀ t ≥ 0, derivWithin x (Ici 0) t =
      x 0 * derivWithin (azbelevZ p τ) (Ici 0) t +
        derivWithin x (Ici 0) 0 * derivWithin (azbelevY p τ) (Ici 0) t) := by
  let c₁ := x 0; let c₂ := derivWithin x (Ici 0) 0
  have hz := isAzbelevSol_azbelevZ hx.locallyIntegrable_p hx.aemeasurable_delay hx.delay_nonneg
  have hy := isAzbelevSol_azbelevY hx.locallyIntegrable_p hx.aemeasurable_delay hx.delay_nonneg
  let w : ℝ → ℝ := fun t ↦ c₁ * azbelevZ p τ t + c₂ * azbelevY p τ t
  have hw : IsAzbelevSol p τ w := (hz.const_mul c₁).add (hy.const_mul c₂)
  have hw_deriv : ∀ t ≥ 0, derivWithin w (Ici 0) t =
      c₁ * derivWithin (azbelevZ p τ) (Ici 0) t +
        c₂ * derivWithin (azbelevY p τ) (Ici 0) t := fun t ht ↦
    (((hz.hasDerivWithinAt ht).const_mul c₁).add
      ((hy.hasDerivWithinAt ht).const_mul c₂)).derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hx_eq_w : ∀ t, x t = w t := fun t ↦ by
    rcases lt_or_ge t 0 with ht | ht
    · simp [w, hx.eq_zero_of_lt_zero ht, azbelevZ_of_lt_zero _ _ ht, azbelevY_of_lt_zero _ _ ht]
    · have hb : 0 ≤ t + 1 := ht.trans (lt_add_one t).le
      have hvol (f : ℝ → ℝ) (hf : IsAzbelevSol p τ f)
          (hf0 : f 0 = c₁) (hfd0 : derivWithin f (Ici 0) 0 = c₂) :
          ∀ q ∈ Icc 0 (t + 1), f q = c₁ + c₂ * (q - 0) -
            ∫ r in (0 : ℝ)..q, (q - r) * p r *
              (if r - τ r < 0 then 0 else f (r - τ r)) := fun q hq ↦ by
        rw [sub_zero, ← hf0, ← hfd0, hf.eq_add_mul_sub_integral hb hq]; congr 1
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        congr 1; split_ifs with hlt; · exact hf.eq_zero_of_lt_zero hlt
        rfl
      exact eqOn_of_volterraDelayOnIcc (φ := fun _ ↦ 0) hb
        (hx.locallyIntegrable_p.integrableOn_isCompact isCompact_Icc)
        hx.aemeasurable_delay hx.delay_nonneg (validHist_zero τ 0 (t + 1)).1
        (validHist_zero τ 0 (t + 1)).2
        (hx.continuousOn.mono Icc_subset_Ici_self) (hvol x hx rfl rfl)
        (hw.continuousOn.mono Icc_subset_Ici_self)
        (hvol w hw (by simp [w, c₁]) (by rw [hw_deriv 0 le_rfl]; simp [c₂]))
        ⟨ht, (lt_add_one t).le⟩
  refine ⟨hx_eq_w, fun t ht ↦ ?_⟩
  change derivWithin x (Ici 0) t = c₁ * _ + c₂ * _
  rw [show x = w from funext hx_eq_w, hw_deriv t ht]

/-- Wronskian $W(t) = z(t) y'(t) - z'(t) y(t)$ of the Azbelev fundamental system $(z, y)$, formed
via `TauCeti.scalarWronskian`. -/
noncomputable def azbelevWronskian (p τ : ℝ → ℝ) : ℝ → ℝ :=
  TauCeti.scalarWronskian (azbelevZ p τ) (derivWithin (azbelevZ p τ) (Set.Ici 0))
    (azbelevY p τ) (derivWithin (azbelevY p τ) (Set.Ici 0))
/-- Function-level unfolding of `azbelevWronskian`. -/
theorem azbelevWronskian_def (p τ : ℝ → ℝ) :
    azbelevWronskian p τ =
      TauCeti.scalarWronskian (azbelevZ p τ) (derivWithin (azbelevZ p τ) (Ici 0))
        (azbelevY p τ) (derivWithin (azbelevY p τ) (Ici 0)) := by rfl
/-- Pointwise evaluation of `azbelevWronskian`. -/
@[simp, grind =]
theorem azbelevWronskian_apply (p τ : ℝ → ℝ) (t : ℝ) :
    azbelevWronskian p τ t =
      azbelevZ p τ t * derivWithin (azbelevY p τ) (Ici 0) t -
        derivWithin (azbelevZ p τ) (Ici 0) t * azbelevY p τ t := by
  simp [azbelevWronskian_def]
/-- At $t = 0$, the Azbelev Wronskian evaluates to $1$. -/
theorem azbelevWronskian_zero (p τ : ℝ → ℝ) : azbelevWronskian p τ 0 = 1 := by
  simp [azbelevWronskian_apply]
/-- Continuity of `azbelevWronskian p τ` on $[0, +\infty)$ under $p \in L^1_{\mathrm{loc}}$. -/
theorem continuousOn_azbelevWronskian {p τ : ℝ → ℝ} (hp : LocallyIntegrable p volume)
    (hτ : AEMeasurable τ volume) (hτ_nn : ∀ t, 0 ≤ τ t) :
    ContinuousOn (azbelevWronskian p τ) (Ici 0) := by
  have hz := isAzbelevSol_azbelevZ hp hτ hτ_nn; have hy := isAzbelevSol_azbelevY hp hτ hτ_nn
  rw [azbelevWronskian_def, TauCeti.scalarWronskian_def]
  exact (hz.continuousOn.mul hy.continuousOn_derivWithin).sub
    (hz.continuousOn_derivWithin.mul hy.continuousOn)
/-- Local absolute continuity of `azbelevWronskian p τ` on $[0, b]$ ($b \ge 0$). -/
theorem absolutelyContinuousOnInterval_azbelevWronskian {p τ : ℝ → ℝ}
    (hp : LocallyIntegrable p volume) (hτ : AEMeasurable τ volume) (hτ_nn : ∀ t, 0 ≤ τ t)
    {b : ℝ} (hb : 0 ≤ b) :
    AbsolutelyContinuousOnInterval (azbelevWronskian p τ) 0 b := by
  have hz := isAzbelevSol_azbelevZ hp hτ hτ_nn; have hy := isAzbelevSol_azbelevY hp hτ hτ_nn
  rw [azbelevWronskian_def, TauCeti.scalarWronskian_def]
  exact ((hz.ac hb).mul (hy.ac_deriv hb)).sub ((hz.ac_deriv hb).mul (hy.ac hb))

end Papers.arxiv_2306_13228
