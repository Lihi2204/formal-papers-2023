module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen and Sina Ober-Blöbaum, "Learning discrete Lagrangians for variational PDEs from
data and detection of travelling waves", arXiv:2302.08232 (arXiv:2302.08232),
https://arxiv.org/abs/2302.08232, DOI: 10.1007/978-3-031-38271-0_57. Original paper copyright
(c) 2023 Christian Offen and Sina Ober-Blöbaum, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2302_08232.PalaisVariational

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Palais Variational Principle for General $C^1$ Discrete Lagrangians on $H^1(X_c, \mathbb{R})$

Formalizes Remark 5 (`\label{rem:Palais}`, `LDensityLearning.tex`
lines 327–332), extending `Papers.arxiv_2302_08232.PalaisVariational` to arbitrary $C^1$
discrete Lagrangians $L_d : \mathbb{R}^3 \to \mathbb{R}$ with globally bounded Fréchet derivative
on the periodic Hilbert Sobolev space `SpaceTimeH1 l c`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2302_08232

/-! ### Section 1: Lifting Periodic Profiles and Test Functions into `SpaceTimeH1` -/

section SobolevLifts

private lemma integral_torus_derivT_eq_zero {l c : ℝ} [Fact (0 < l / |c|)] [Fact (0 < l)]
    {h dt_h : ℝ × ℝ → ℝ} (h1 : ∀ t x, h (t + l / |c|, x) = h (t, x))
    (hd1 : ∀ t x, dt_h (t + l / |c|, x) = dt_h (t, x)) (hd2 : ∀ t x, dt_h (t, x + l) = dt_h (t, x))
    (hcont : Continuous dt_h) (hderiv : ∀ t x, HasDerivAt (fun s ↦ h (s, x)) (dt_h (t, x)) t) :
    ∫ p : SpaceTimeTorus l c, liftTorusFun l c dt_h hd1 hd2 p ∂spaceTimeHaar l c = 0 := by
  let G := liftTorusFun l c dt_h hd1 hd2
  have hG : Integrable G (spaceTimeHaar l c) :=
    (continuous_liftTorusFun hd1 hd2 hcont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [spaceTimeHaar_def, MeasureTheory.integral_prod_symm G hG]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x₀ ↦ ?_)
  dsimp only; rw [Pi.zero_apply]
  induction x₀ using QuotientAddGroup.induction_on with | H x₀ =>
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (l / |c|) 0]
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 0 + l / |c|)
    (fun s _ ↦ hderiv s x₀)
    ((hcont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 (0 + l / |c|))
  rw [show ∫ s in (0 : ℝ)..0 + l / |c|, G (↑s, ↑x₀) = h (0 + l / |c|, x₀) - h (0, x₀) from hsub,
    h1 0 x₀, sub_self, smul_zero]

private lemma integral_torus_derivX_eq_zero {l c : ℝ} [Fact (0 < l / |c|)] [Fact (0 < l)]
    {h dx_h : ℝ × ℝ → ℝ} (h2 : ∀ t x, h (t, x + l) = h (t, x))
    (hd1 : ∀ t x, dx_h (t + l / |c|, x) = dx_h (t, x)) (hd2 : ∀ t x, dx_h (t, x + l) = dx_h (t, x))
    (hcont : Continuous dx_h) (hderiv : ∀ t x, HasDerivAt (fun y ↦ h (t, y)) (dx_h (t, x)) x) :
    ∫ p : SpaceTimeTorus l c, liftTorusFun l c dx_h hd1 hd2 p ∂spaceTimeHaar l c = 0 := by
  let G := liftTorusFun l c dx_h hd1 hd2
  have hG : Integrable G (spaceTimeHaar l c) :=
    (continuous_liftTorusFun hd1 hd2 hcont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [spaceTimeHaar_def, MeasureTheory.integral_prod G hG]
  refine integral_eq_zero_of_ae (ae_of_all _ fun t₀ ↦ ?_)
  dsimp only; rw [Pi.zero_apply]
  induction t₀ using QuotientAddGroup.induction_on with | H t₀ =>
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage l 0]
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 0 + l)
    (fun y _ ↦ hderiv t₀ y)
    ((hcont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (0 + l))
  rw [show ∫ y in (0 : ℝ)..0 + l, G (↑t₀, ↑y) = h (t₀, 0 + l) - h (t₀, 0) from hsub,
    h2 t₀ 0, sub_self, smul_zero]

private lemma inner_add_inner_eq_torus_integral {l c : ℝ} [Fact (0 < l / |c|)] [Fact (0 < l)]
    {a b c1 c2 : ℝ × ℝ → ℝ}
    (ha1 : ∀ t x, a (t + l / |c|, x) = a (t, x)) (ha2 : ∀ t x, a (t, x + l) = a (t, x))
    (hb1 : ∀ t x, b (t + l / |c|, x) = b (t, x)) (hb2 : ∀ t x, b (t, x + l) = b (t, x))
    (hc11 : ∀ t x, c1 (t + l / |c|, x) = c1 (t, x)) (hc12 : ∀ t x, c1 (t, x + l) = c1 (t, x))
    (hc21 : ∀ t x, c2 (t + l / |c|, x) = c2 (t, x)) (hc22 : ∀ t x, c2 (t, x + l) = c2 (t, x))
    {u v w1 w2 : Lp ℝ 2 (spaceTimeHaar l c)}
    (hu : (u : SpaceTimeTorus l c → ℝ) =ᵐ[spaceTimeHaar l c] liftTorusFun l c a ha1 ha2)
    (hv : (v : SpaceTimeTorus l c → ℝ) =ᵐ[spaceTimeHaar l c] liftTorusFun l c b hb1 hb2)
    (hw1 : (w1 : SpaceTimeTorus l c → ℝ) =ᵐ[spaceTimeHaar l c] liftTorusFun l c c1 hc11 hc12)
    (hw2 : (w2 : SpaceTimeTorus l c → ℝ) =ᵐ[spaceTimeHaar l c] liftTorusFun l c c2 hc21 hc22)
    (hd1 : ∀ t x, b (t + l / |c|, x) * c1 (t + l / |c|, x) +
      a (t + l / |c|, x) * c2 (t + l / |c|, x) = b (t, x) * c1 (t, x) + a (t, x) * c2 (t, x))
    (hd2 : ∀ t x, b (t, x + l) * c1 (t, x + l) + a (t, x + l) * c2 (t, x + l) =
      b (t, x) * c1 (t, x) + a (t, x) * c2 (t, x)) :
    ⟪u, w2⟫_ℝ + ⟪v, w1⟫_ℝ =
      ∫ p, liftTorusFun l c (fun p ↦ b p * c1 p + a p * c2 p) hd1 hd2 p ∂spaceTimeHaar l c := by
  rw [L2.inner_def, L2.inner_def, ← integral_add (L2.integrable_inner _ _)
    (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [hu, hv, hw1, hw2] with ⟨t, x⟩ h1 h2 h3 h4
  induction t using QuotientAddGroup.induction_on with | H t =>
  induction x using QuotientAddGroup.induction_on with | H x =>
    have h1' : u (↑t, ↑x) = _ := h1; have h2' : v (↑t, ↑x) = _ := h2
    have h3' : w1 (↑t, ↑x) = _ := h3; have h4' : w2 (↑t, ↑x) = _ := h4
    simp only [RCLike.inner_apply, conj_trivial, h1', h2', h3', h4', liftTorusFun_mk]; ring

private lemma mem_spaceTimeH1Submodule_of_smooth_torus {l c : ℝ} [Fact (0 < l / |c|)] [Fact (0 < l)]
    {g0 gt gx : ℝ × ℝ → ℝ}
    (hg0_1 : ∀ t x, g0 (t + l / |c|, x) = g0 (t, x)) (hg0_2 : ∀ t x, g0 (t, x + l) = g0 (t, x))
    (hgt_1 : ∀ t x, gt (t + l / |c|, x) = gt (t, x)) (hgt_2 : ∀ t x, gt (t, x + l) = gt (t, x))
    (hgx_1 : ∀ t x, gx (t + l / |c|, x) = gx (t, x)) (hgx_2 : ∀ t x, gx (t, x + l) = gx (t, x))
    (hc0 : Continuous g0) (hct : Continuous gt) (hcx : Continuous gx)
    (hdt : ∀ t x, HasDerivAt (fun s ↦ g0 (s, x)) (gt (t, x)) t)
    (hdx : ∀ t x, HasDerivAt (fun y ↦ g0 (t, y)) (gx (t, x)) x)
    {u0 ut ux : Lp ℝ 2 (spaceTimeHaar l c)}
    (hu0 : (u0 : SpaceTimeTorus l c → ℝ) =ᵐ[spaceTimeHaar l c] liftTorusFun l c g0 hg0_1 hg0_2)
    (hut : (ut : SpaceTimeTorus l c → ℝ) =ᵐ[spaceTimeHaar l c] liftTorusFun l c gt hgt_1 hgt_2)
    (hux : (ux : SpaceTimeTorus l c → ℝ) =ᵐ[spaceTimeHaar l c] liftTorusFun l c gx hgx_1 hgx_2) :
    (WithLp.toLp 2 (u0, WithLp.toLp 2 (ut, ux)) : SpaceTimeJetL2 l c) ∈
      spaceTimeH1Submodule l c := by
  rw [mem_spaceTimeH1Submodule_iff]
  intro φ
  have hφc := φ.contDiff.continuous
  have hφtc : Continuous φ.derivT :=
    (φ.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hφxc : Continuous φ.derivX :=
    (φ.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const
  let dt_h : ℝ × ℝ → ℝ := fun p ↦ gt p * φ.toFun p + g0 p * φ.derivT p
  let dx_h : ℝ × ℝ → ℝ := fun p ↦ gx p * φ.toFun p + g0 p * φ.derivX p
  have hdt1 : ∀ t x, dt_h (t + l / |c|, x) = dt_h (t, x) := fun t x ↦ by
    simp only [dt_h, hgt_1, hg0_1, φ.periodic_fst, φ.periodic_fst_derivT]
  have hdt2 : ∀ t x, dt_h (t, x + l) = dt_h (t, x) := fun t x ↦ by
    simp only [dt_h, hgt_2, hg0_2, φ.periodic_snd, φ.periodic_snd_derivT]
  have hdx1 : ∀ t x, dx_h (t + l / |c|, x) = dx_h (t, x) := fun t x ↦ by
    simp only [dx_h, hgx_1, hg0_1, φ.periodic_fst, φ.periodic_fst_derivX]
  have hdx2 : ∀ t x, dx_h (t, x + l) = dx_h (t, x) := fun t x ↦ by
    simp only [dx_h, hgx_2, hg0_2, φ.periodic_snd, φ.periodic_snd_derivX]
  have hint_t0 := integral_torus_derivT_eq_zero (h := fun p ↦ g0 p * φ.toFun p)
    (fun t x ↦ by simp only [hg0_1, φ.periodic_fst]) hdt1 hdt2 (by fun_prop) fun t x ↦ by
      have hφ_d : HasDerivAt (fun s ↦ φ.toFun (s, x)) (φ.derivT (t, x)) t :=
        (((φ.contDiff.differentiable one_ne_zero) (t, x)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      exact ((hdt t x).mul hφ_d).congr_deriv (by simp only [dt_h])
  have hint_x0 := integral_torus_derivX_eq_zero (h := fun p ↦ g0 p * φ.toFun p)
    (fun t x ↦ by simp only [hg0_2, φ.periodic_snd]) hdx1 hdx2 (by fun_prop) fun t x ↦ by
      have hφ_d : HasDerivAt (fun y ↦ φ.toFun (t, y)) (φ.derivX (t, x)) x :=
        (((φ.contDiff.differentiable one_ne_zero) (t, x)).hasFDerivAt.comp_hasDerivAt x
          ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      exact ((hdx t x).mul hφ_d).congr_deriv (by simp only [dx_h])
  exact ⟨(inner_add_inner_eq_torus_integral hg0_1 hg0_2 hgt_1 hgt_2 φ.periodic_fst φ.periodic_snd
      φ.periodic_fst_derivT φ.periodic_snd_derivT hu0 hut (φ.coeFn_valL2 l c)
      (φ.coeFn_derivTL2 l c) hdt1 hdt2).trans hint_t0,
    (inner_add_inner_eq_torus_integral hg0_1 hg0_2 hgx_1 hgx_2 φ.periodic_fst φ.periodic_snd
      φ.periodic_fst_derivX φ.periodic_snd_derivX hu0 hux (φ.coeFn_valL2 l c)
      (φ.coeFn_derivXL2 l c) hdx1 hdx2).trans hint_x0⟩

/-- Periodicity of `deriv f` for any $C^1$ $l$-periodic function `f : ℝ → ℝ`. -/
theorem periodic_deriv {l : ℝ} {f : ℝ → ℝ} (hf : Function.Periodic f l) (hf1 : ContDiff ℝ 1 f) :
    Function.Periodic (deriv f) l := fun ξ ↦ by
  have h1 : HasDerivAt (fun y ↦ f (y + l)) (deriv f (ξ + l)) ξ := by
    have ha : HasDerivAt (fun y : ℝ ↦ y + l) 1 ξ := (hasDerivAt_id ξ).add_const l
    simpa [Function.comp_def] using ((hf1.differentiable one_ne_zero (ξ + l)).hasDerivAt).comp ξ ha
  rw [show (fun y ↦ f (y + l)) = f from funext hf] at h1
  exact h1.unique (hf1.differentiable one_ne_zero ξ).hasDerivAt

private lemma hasDerivAt_wave_t (c : ℝ) {g : ℝ → ℝ} (hg1 : ContDiff ℝ 1 g) (t x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ g (x - c * s)) (-c * deriv g (x - c * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ x - c * s) (-c) t :=
    (((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul c)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  exact (((hg1.differentiable one_ne_zero (x - c * t)).hasDerivAt).comp t hlin).congr_deriv
    (by ring)

private lemma hasDerivAt_wave_x (c : ℝ) {g : ℝ → ℝ} (hg1 : ContDiff ℝ 1 g) (t x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ g (y - c * t)) (deriv g (x - c * t)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ y - c * t) 1 x :=
    ((hasDerivAt_id x).sub_const (c * t)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  exact (((hg1.differentiable one_ne_zero (x - c * t)).hasDerivAt).comp x hlin).congr_deriv
    (by ring)

private lemma travellingWave_periodic_t {l c : ℝ} (hc : c ≠ 0) {g : ℝ → ℝ}
    (hg : Function.Periodic g l) (t x : ℝ) :
    g (x - c * (t + l / |c|)) = g (x - c * t) := by
  have hmk : (((t + l / |c| : ℝ) : AddCircle (l / |c|)), (x : AddCircle l)) =
      ((t : AddCircle (l / |c|)), (x : AddCircle l)) :=
    Prod.ext (AddCircle.coe_add_period (l / |c|) t) rfl
  simpa only [liftedTravellingWave_mk] using congrArg (liftedTravellingWave l c hc hg) hmk

private lemma travellingWave_periodic_x {l c : ℝ} {g : ℝ → ℝ}
    (hg : Function.Periodic g l) (t x : ℝ) :
    g ((x + l) - c * t) = g (x - c * t) := by
  rw [show (x + l) - c * t = (x - c * t) + l by ring]; exact hg (x - c * t)

/-- Square-integrable travelling wave `(t, x) ↦ g(x - c t)` in `L^2(SpaceTimeTorus l c)` for any
continuous `l`-periodic profile `g : ℝ → ℝ`. -/
noncomputable def travellingWaveL2 (l c : ℝ) (hc : c ≠ 0) [Fact (0 < l)] [Fact (0 < l / |c|)]
    {g : ℝ → ℝ} (hg : Function.Periodic g l) (hgcont : Continuous g) :
    Lp ℝ 2 (spaceTimeHaar l c) :=
  (memLp_of_continuous_torus l c (continuous_liftedTravellingWave l c hc hg hgcont)).toLp _

/-- Almost-everywhere evaluation formula for `travellingWaveL2`. -/
theorem coeFn_travellingWaveL2 (l c : ℝ) (hc : c ≠ 0) [Fact (0 < l)] [Fact (0 < l / |c|)]
    {g : ℝ → ℝ} (hg : Function.Periodic g l) (hgcont : Continuous g) :
    (travellingWaveL2 l c hc hg hgcont : SpaceTimeTorus l c → ℝ) =ᵐ[spaceTimeHaar l c]
      liftedTravellingWave l c hc hg :=
  MemLp.coeFn_toLp _

/-- Every continuous periodic travelling wave `travellingWaveL2` lies in `twFixedSubspace l c`. -/
theorem travellingWaveL2_mem_twFixedSubspace (l c : ℝ) (hc : c ≠ 0) [Fact (0 < l)]
    [Fact (0 < l / |c|)] {g : ℝ → ℝ} (hg : Function.Periodic g l) (hgcont : Continuous g) :
    travellingWaveL2 l c hc hg hgcont ∈ twFixedSubspace l c := fun s ↦ Lp.ext <| by
  have hmp := measurePreserving_twTranslate l c s
  have hcoe := coeFn_travellingWaveL2 l c hc hg hgcont
  filter_upwards [Lp.coeFn_compMeasurePreserving (travellingWaveL2 l c hc hg hgcont) hmp,
    hmp.quasiMeasurePreserving.ae hcoe, hcoe] with p hp1 hp2 hp3
  rw [twShiftL2_def, hp1, Function.comp_apply, hp2, liftedTravellingWave_twTranslate, hp3]

/-- Any $C^1$ $l$-periodic profile `f` with weak derivatives `u_t(t, x) = -c f'(x - c t)` and
`u_x(t, x) = f'(x - c t)` satisfies the weak integration-by-parts conditions for
`spaceTimeH1Submodule l c`. -/
theorem travellingWave_mem_spaceTimeH1Submodule (l c : ℝ) (hc : c ≠ 0) [Fact (0 < l)]
    [Fact (0 < l / |c|)] {f : ℝ → ℝ} (hf : Function.Periodic f l) (hf1 : ContDiff ℝ 1 f) :
    let u0 := travellingWaveL2 l c hc hf hf1.continuous
    let ut := travellingWaveL2 l c hc (fun ξ ↦ show -c * deriv f (ξ + l) = -c * deriv f ξ by
        rw [periodic_deriv hf hf1 ξ]) (continuous_const.mul (hf1.continuous_deriv le_rfl))
    let ux := travellingWaveL2 l c hc (periodic_deriv hf hf1) (hf1.continuous_deriv le_rfl)
    (WithLp.toLp 2 (u0, WithLp.toLp 2 (ut, ux)) : SpaceTimeJetL2 l c) ∈
      spaceTimeH1Submodule l c := by
  have hper_df := periodic_deriv hf hf1
  have hper_cdf : Function.Periodic (fun ξ ↦ -c * deriv f ξ) l := fun ξ ↦
    show -c * deriv f (ξ + l) = -c * deriv f ξ by rw [hper_df ξ]
  have hdf := hf1.continuous_deriv le_rfl
  exact mem_spaceTimeH1Submodule_of_smooth_torus
    (g0 := fun p ↦ f (p.2 - c * p.1))
    (gt := fun p ↦ -c * deriv f (p.2 - c * p.1))
    (gx := fun p ↦ deriv f (p.2 - c * p.1))
    (travellingWave_periodic_t hc hf) (travellingWave_periodic_x hf)
    (travellingWave_periodic_t hc hper_cdf) (travellingWave_periodic_x hper_cdf)
    (travellingWave_periodic_t hc hper_df) (travellingWave_periodic_x hper_df)
    (by have := hf1.continuous; fun_prop) (by fun_prop) (by fun_prop)
    (fun t x ↦ hasDerivAt_wave_t c hf1 t x) (fun t x ↦ hasDerivAt_wave_x c hf1 t x)
    (coeFn_travellingWaveL2 l c hc hf hf1.continuous)
    (coeFn_travellingWaveL2 l c hc hper_cdf (continuous_const.mul hdf))
    (coeFn_travellingWaveL2 l c hc hper_df hdf)

/-- Lift of any $C^1$ $l$-periodic profile `f : ℝ → ℝ` into the periodic Sobolev space
`SpaceTimeH1 l c` with weak derivatives `u_t(t, x) = -c f'(x - c t)` and
`u_x(t, x) = f'(x - c t)`. -/
noncomputable def uTorusH1 (l c : ℝ) (hc : c ≠ 0) [Fact (0 < l)] [Fact (0 < l / |c|)]
    {f : ℝ → ℝ} (hf : Function.Periodic f l) (hf1 : ContDiff ℝ 1 f) : SpaceTimeH1 l c :=
  ⟨WithLp.toLp 2 (travellingWaveL2 l c hc hf hf1.continuous,
      WithLp.toLp 2 (travellingWaveL2 l c hc
          (fun ξ ↦ show -c * deriv f (ξ + l) = -c * deriv f ξ by rw [periodic_deriv hf hf1 ξ])
          (continuous_const.mul (hf1.continuous_deriv le_rfl)),
        travellingWaveL2 l c hc (periodic_deriv hf hf1) (hf1.continuous_deriv le_rfl))),
    travellingWave_mem_spaceTimeH1Submodule l c hc hf hf1⟩

/-- The `L^2` value projection of `uTorusH1 l c hc hf hf1` equals `travellingWaveL2`. -/
@[simp]
theorem h1ValCLM_uTorusH1 (l c : ℝ) (hc : c ≠ 0) [Fact (0 < l)] [Fact (0 < l / |c|)]
    {f : ℝ → ℝ} (hf : Function.Periodic f l) (hf1 : ContDiff ℝ 1 f) :
    h1ValCLM l c (uTorusH1 l c hc hf hf1) = travellingWaveL2 l c hc hf hf1.continuous := by
  rw [h1ValCLM_def, jetValCLM_def]
  rfl

/-- Every lifted $C^1$ periodic travelling wave `uTorusH1` belongs to `twFixedSubspaceH1 l c`. -/
theorem uTorusH1_mem_twFixedSubspaceH1 (l c : ℝ) (hc : c ≠ 0) [Fact (0 < l)] [Fact (0 < l / |c|)]
    {f : ℝ → ℝ} (hf : Function.Periodic f l) (hf1 : ContDiff ℝ 1 f) :
    uTorusH1 l c hc hf hf1 ∈ twFixedSubspaceH1 l c := fun s ↦ by
  apply Subtype.ext; rw [twShiftH1_def, twShiftJet_def]; apply WithLp.ofLp_injective 2
  dsimp only [uTorusH1]
  refine Prod.ext (travellingWaveL2_mem_twFixedSubspace l c hc hf hf1.continuous s) ?_
  apply WithLp.ofLp_injective 2
  exact Prod.ext
    (travellingWaveL2_mem_twFixedSubspace l c hc _
      (continuous_const.mul (hf1.continuous_deriv le_rfl)) s)
    (travellingWaveL2_mem_twFixedSubspace l c hc _ (hf1.continuous_deriv le_rfl) s)

namespace TorusTestFun

/-- Any doubly-periodic $C^1$ test function `φ : TorusTestFun l c` satisfies the weak
integration-by-parts conditions for `spaceTimeH1Submodule l c` with weak derivatives
`φ.derivTL2 l c` and `φ.derivXL2 l c`. -/
theorem mem_spaceTimeH1Submodule (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    (φ : TorusTestFun l c) :
    (WithLp.toLp 2 (φ.valL2 l c, WithLp.toLp 2 (φ.derivTL2 l c, φ.derivXL2 l c)) :
      SpaceTimeJetL2 l c) ∈ spaceTimeH1Submodule l c :=
  mem_spaceTimeH1Submodule_of_smooth_torus
    φ.periodic_fst φ.periodic_snd φ.periodic_fst_derivT φ.periodic_snd_derivT
    φ.periodic_fst_derivX φ.periodic_snd_derivX φ.contDiff.continuous
    ((φ.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    ((φ.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    (fun t x ↦ (((φ.contDiff.differentiable one_ne_zero) (t, x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl))
    (fun t x ↦ (((φ.contDiff.differentiable one_ne_zero) (t, x)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl))
    (φ.coeFn_valL2 l c) (φ.coeFn_derivTL2 l c) (φ.coeFn_derivXL2 l c)

/-- Embedding of any `φ : TorusTestFun l c` into the periodic Sobolev space `SpaceTimeH1 l c`. -/
noncomputable def toSpaceTimeH1 (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    (φ : TorusTestFun l c) : SpaceTimeH1 l c :=
  ⟨WithLp.toLp 2 (φ.valL2 l c, WithLp.toLp 2 (φ.derivTL2 l c, φ.derivXL2 l c)),
    φ.mem_spaceTimeH1Submodule l c⟩

/-- The `L^2` value projection of `φ.toSpaceTimeH1 l c` equals `φ.valL2 l c`. -/
@[simp]
theorem h1ValCLM_toSpaceTimeH1 (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    (φ : TorusTestFun l c) :
    h1ValCLM l c (φ.toSpaceTimeH1 l c) = φ.valL2 l c := by
  rw [h1ValCLM_def, jetValCLM_def]
  rfl

/-- Lift of any $C^1$ $l$-periodic 1D function `ψ : ℝ → ℝ` to a doubly-periodic test function
`(t, x) ↦ ψ(x - c t)` in `TorusTestFun l c`. -/
noncomputable def ofPeriodic1D (l c : ℝ) (hc : c ≠ 0) {ψ : ℝ → ℝ}
    (hψ : Function.Periodic ψ l) (hψ1 : ContDiff ℝ 1 ψ) : TorusTestFun l c where
  toFun p := ψ (p.2 - c * p.1)
  contDiff := hψ1.comp (contDiff_snd.sub (contDiff_const.mul contDiff_fst))
  periodic_fst t x := travellingWave_periodic_t hc hψ t x
  periodic_snd t x := travellingWave_periodic_x hψ t x

/-- The Sobolev lift `(TorusTestFun.ofPeriodic1D l c hc hψ hψ1).toSpaceTimeH1 l c` agrees with
`uTorusH1 l c hc hψ hψ1`. -/
theorem ofPeriodic1D_toSpaceTimeH1_eq_uTorusH1 (l c : ℝ) (hc : c ≠ 0) [Fact (0 < l)]
    [Fact (0 < l / |c|)] {ψ : ℝ → ℝ} (hψ : Function.Periodic ψ l) (hψ1 : ContDiff ℝ 1 ψ) :
    (ofPeriodic1D l c hc hψ hψ1).toSpaceTimeH1 l c = uTorusH1 l c hc hψ hψ1 := by
  let φ := ofPeriodic1D l c hc hψ hψ1
  have hval : φ.valL2 l c = travellingWaveL2 l c hc hψ hψ1.continuous := Lp.ext <| by
    filter_upwards [φ.coeFn_valL2 l c, coeFn_travellingWaveL2 l c hc hψ hψ1.continuous]
      with ⟨t, x⟩ h1 h2
    induction t using QuotientAddGroup.induction_on with | H t =>
    induction x using QuotientAddGroup.induction_on with | H x => exact h1.trans h2.symm
  have hdt : φ.derivTL2 l c =
      travellingWaveL2 l c hc (fun ξ ↦ show -c * deriv ψ (ξ + l) = -c * deriv ψ ξ by
        rw [periodic_deriv hψ hψ1 ξ]) (continuous_const.mul (hψ1.continuous_deriv le_rfl)) :=
    Lp.ext <| by
      filter_upwards [φ.coeFn_derivTL2 l c,
        coeFn_travellingWaveL2 l c hc
          (fun ξ ↦ show -c * deriv ψ (ξ + l) = -c * deriv ψ ξ by rw [periodic_deriv hψ hψ1 ξ])
          (continuous_const.mul (hψ1.continuous_deriv le_rfl))] with ⟨t, x⟩ h1 h2
      induction t using QuotientAddGroup.induction_on with | H t =>
      induction x using QuotientAddGroup.induction_on with | H x =>
        rw [h1, h2]; change φ.derivT (t, x) = -c * deriv ψ (x - c * t)
        have hd' : HasDerivAt (fun s ↦ φ.toFun (s, x)) (φ.derivT (t, x)) t :=
          (((φ.contDiff.differentiable one_ne_zero) (t, x)).hasFDerivAt.comp_hasDerivAt t
            ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)
        exact hd'.unique (hasDerivAt_wave_t c hψ1 t x)
  have hdx : φ.derivXL2 l c =
      travellingWaveL2 l c hc (periodic_deriv hψ hψ1) (hψ1.continuous_deriv le_rfl) :=
    Lp.ext <| by
      filter_upwards [φ.coeFn_derivXL2 l c,
        coeFn_travellingWaveL2 l c hc (periodic_deriv hψ hψ1) (hψ1.continuous_deriv le_rfl)]
        with ⟨t, x⟩ h1 h2
      induction t using QuotientAddGroup.induction_on with | H t =>
      induction x using QuotientAddGroup.induction_on with | H x =>
        rw [h1, h2]; change φ.derivX (t, x) = deriv ψ (x - c * t)
        have hd' : HasDerivAt (fun y ↦ φ.toFun (t, y)) (φ.derivX (t, x)) x :=
          (((φ.contDiff.differentiable one_ne_zero) (t, x)).hasFDerivAt.comp_hasDerivAt x
            ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)
        exact hd'.unique (hasDerivAt_wave_x c hψ1 t x)
  apply Subtype.ext; apply WithLp.ofLp_injective 2
  dsimp only [toSpaceTimeH1, uTorusH1, φ]
  refine Prod.ext hval ?_
  exact WithLp.ofLp_injective 2 (Prod.ext hdt hdx)

/-- The Sobolev lift `(TorusTestFun.ofPeriodic1D l c hc hψ hψ1).toSpaceTimeH1 l c` belongs to
`twFixedSubspaceH1 l c`. -/
theorem ofPeriodic1D_toSpaceTimeH1_mem_twFixedSubspaceH1 (l c : ℝ) (hc : c ≠ 0)
    [Fact (0 < l)] [Fact (0 < l / |c|)] {ψ : ℝ → ℝ} (hψ : Function.Periodic ψ l)
    (hψ1 : ContDiff ℝ 1 ψ) :
    (ofPeriodic1D l c hc hψ hψ1).toSpaceTimeH1 l c ∈ twFixedSubspaceH1 l c := by
  rw [ofPeriodic1D_toSpaceTimeH1_eq_uTorusH1]; exact uTorusH1_mem_twFixedSubspaceH1 l c hc hψ hψ1

/-- The `L^2` value projection of `(TorusTestFun.ofPeriodic1D l c hc hψ hψ1).toSpaceTimeH1 l c`
agrees almost everywhere with `liftedTravellingWave l c hc hψ`. -/
theorem coeFn_h1ValCLM_ofPeriodic1D (l c : ℝ) (hc : c ≠ 0) [Fact (0 < l)]
    [Fact (0 < l / |c|)] {ψ : ℝ → ℝ} (hψ : Function.Periodic ψ l) (hψ1 : ContDiff ℝ 1 ψ) :
    (h1ValCLM l c ((ofPeriodic1D l c hc hψ hψ1).toSpaceTimeH1 l c) : SpaceTimeTorus l c → ℝ)
      =ᵐ[spaceTimeHaar l c] liftedTravellingWave l c hc hψ := by
  rw [ofPeriodic1D_toSpaceTimeH1_eq_uTorusH1, h1ValCLM_uTorusH1]
  exact coeFn_travellingWaveL2 l c hc hψ hψ1.continuous

end TorusTestFun

end SobolevLifts

/-! ### Section 2: Global Fréchet Differentiability on `L^2(X_c)` and `SpaceTimeH1` -/

section GeneralFDeriv

private lemma integral_norm_le_norm_Lp2 {l c : ℝ} [Fact (0 < l / |c|)] [Fact (0 < l)]
    (w : Lp ℝ 2 (spaceTimeHaar l c)) :
    ∫ p, ‖w p‖ ∂spaceTimeHaar l c ≤ ‖w‖ := by
  have he1 : ∫ p, ‖w p‖ ∂spaceTimeHaar l c =
      (eLpNorm (w : SpaceTimeTorus l c → ℝ) 1 (spaceTimeHaar l c)).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable w)]
    exact integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable w)
  rw [he1, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top w).ne
    (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

private lemma integral_mul_norm_le_sqrt_mul_norm_Lp2 {l c : ℝ} [Fact (0 < l / |c|)] [Fact (0 < l)]
    {ω : SpaceTimeTorus l c → ℝ} {B : ℝ}
    (hω_meas : AEStronglyMeasurable ω (spaceTimeHaar l c))
    (hω_nonneg : ∀ p, 0 ≤ ω p) (hω_le : ∀ p, ω p ≤ B)
    (w : Lp ℝ 2 (spaceTimeHaar l c)) :
    ∫ p, ω p * ‖w p‖ ∂spaceTimeHaar l c ≤ √(∫ p, ω p ^ 2 ∂spaceTimeHaar l c) * ‖w‖ := by
  have hω_mem2 : MemLp ω (ENNReal.ofReal 2) (spaceTimeHaar l c) := by
    simpa only [ENNReal.ofReal_ofNat] using MemLp.of_bound hω_meas B
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hω_nonneg p)]; exact hω_le p)
  have hw_norm2 : MemLp (fun p : SpaceTimeTorus l c ↦ ‖w p‖) (ENNReal.ofReal 2)
      (spaceTimeHaar l c) := by
    simpa only [ENNReal.ofReal_ofNat] using (Lp.memLp w).norm
  have hhold := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    Real.HolderConjugate.two_two (ae_of_all _ hω_nonneg) (ae_of_all _ fun _ ↦ norm_nonneg _)
    hω_mem2 hw_norm2
  have hsq_w : (∫ p, ‖w p‖ ^ (2 : ℝ) ∂spaceTimeHaar l c) ^ (1 / (2 : ℝ)) = ‖w‖ := by
    have h1 : (∫ p, ‖w p‖ ^ (2 : ℝ) ∂spaceTimeHaar l c) = ‖w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun p ↦ by simp [sq])
    rw [h1, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg w)]
  rw [Real.sqrt_eq_rpow, ← hsq_w]
  simpa only [Real.rpow_two] using hhold

private noncomputable def modContSup (L_d : ℝ × ℝ × ℝ → ℝ) (x y : ℝ × ℝ × ℝ) : ℝ :=
  ⨆ q : ℚ, if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 then
    ‖fderiv ℝ L_d (x + (q : ℝ) • y) - fderiv ℝ L_d x‖ else 0

private lemma modContSup_bddAbove {L_d : ℝ × ℝ × ℝ → ℝ}
    (hL_bd : ∃ C : ℝ, ∀ p, ‖fderiv ℝ L_d p‖ ≤ C) (x y : ℝ × ℝ × ℝ) :
    BddAbove (Set.range fun q : ℚ ↦ if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 then
      ‖fderiv ℝ L_d (x + (q : ℝ) • y) - fderiv ℝ L_d x‖ else 0) := by
  obtain ⟨C, hC⟩ := hL_bd
  refine ⟨max (2 * C) 0, ?_⟩
  rintro _ ⟨q, rfl⟩
  dsimp only; split_ifs
  · exact ((norm_sub_le _ _).trans (add_le_add (hC _) (hC _))).trans
      (by linarith [le_max_left (2 * C) 0])
  · exact le_max_right _ _

private lemma modContSup_nonneg {L_d : ℝ × ℝ × ℝ → ℝ}
    (hL_bd : ∃ C : ℝ, ∀ p, ‖fderiv ℝ L_d p‖ ≤ C) (x y : ℝ × ℝ × ℝ) :
    0 ≤ modContSup L_d x y := by
  have h0 : (if 0 ≤ ((0 : ℚ) : ℝ) ∧ ((0 : ℚ) : ℝ) ≤ 1 then
      ‖fderiv ℝ L_d (x + ((0 : ℚ) : ℝ) • y) - fderiv ℝ L_d x‖ else 0) = 0 := by simp
  rw [← h0]; exact le_ciSup (modContSup_bddAbove hL_bd x y) (0 : ℚ)

private lemma modContSup_le_bound {L_d : ℝ × ℝ × ℝ → ℝ} {C : ℝ}
    (hC : ∀ p, ‖fderiv ℝ L_d p‖ ≤ C) (x y : ℝ × ℝ × ℝ) :
    modContSup L_d x y ≤ max (2 * C) 0 := by
  refine ciSup_le fun q ↦ ?_
  split_ifs
  · exact ((norm_sub_le _ _).trans (add_le_add (hC _) (hC _))).trans
      (by linarith [le_max_left (2 * C) 0])
  · exact le_max_right _ _

private lemma norm_fderiv_sub_le_modContSup {L_d : ℝ × ℝ × ℝ → ℝ} (hL : ContDiff ℝ 1 L_d)
    (hL_bd : ∃ C : ℝ, ∀ p, ‖fderiv ℝ L_d p‖ ≤ C) (x y : ℝ × ℝ × ℝ) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖fderiv ℝ L_d (x + s • y) - fderiv ℝ L_d x‖ ≤ modContSup L_d x y := by
  rcases eq_or_lt_of_le hs.1 with rfl | hspos
  · simp [modContSup_nonneg hL_bd x y]
  have hrat : ∀ n : ℕ, ∃ q : ℚ, s * (1 - 1 / ((n : ℝ) + 2)) < (q : ℝ) ∧ (q : ℝ) < s := fun n ↦ by
    refine exists_rat_btwn ?_
    have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlt1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have : 0 < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one hpos2; linarith
    nlinarith
  choose q hq_lo hq_hi using hrat
  have htend_q : Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n : ℕ ↦ s * (1 - 1 / ((n : ℝ) + 2))) (h := fun _ ↦ s) ?_ tendsto_const_nhds
      (fun n ↦ (hq_lo n).le) (fun n ↦ (hq_hi n).le)
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ by dsimp only [Function.comp_apply]; push_cast; ring
    have h1 : Tendsto (fun n : ℕ ↦ s * (1 - (1 : ℝ) / ((n : ℝ) + 2))) atTop (𝓝 (s * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub h0)
    simpa only [sub_zero, mul_one] using h1
  have hcont_t : Continuous fun t : ℝ ↦ ‖fderiv ℝ L_d (x + t • y) - fderiv ℝ L_d x‖ :=
    (((hL.continuous_fderiv one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))).sub continuous_const).norm
  refine le_of_tendsto' (hcont_t.continuousAt.tendsto.comp htend_q) fun n ↦ ?_
  have hq_mem : 0 ≤ (q n : ℝ) ∧ (q n : ℝ) ≤ 1 := by
    have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hnonneg1 : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by rw [sub_nonneg, div_le_one hpos2]; linarith
    exact ⟨le_trans (mul_nonneg hspos.le hnonneg1) (hq_lo n).le, (hq_hi n).le.trans hs.2⟩
  have hle := le_ciSup (modContSup_bddAbove hL_bd x y) (q n)
  rwa [ite_eq_left_iff.mpr fun h ↦ absurd hq_mem h] at hle

private lemma mvt_fderiv_remainder_bound {L_d : ℝ × ℝ × ℝ → ℝ} (hL : ContDiff ℝ 1 L_d)
    (hL_bd : ∃ C : ℝ, ∀ p, ‖fderiv ℝ L_d p‖ ≤ C) (x y : ℝ × ℝ × ℝ) :
    ‖L_d (x + y) - L_d x - fderiv ℝ L_d x y‖ ≤ modContSup L_d x y * ‖y‖ := by
  let ψ : ℝ → ℝ := fun s ↦ L_d (x + s • y) - s * fderiv ℝ L_d x y
  have hψ : ∀ s : ℝ, HasDerivAt ψ (fderiv ℝ L_d (x + s • y) y - fderiv ℝ L_d x y) s := fun s ↦ by
    have hseg : HasDerivAt (fun t : ℝ ↦ x + t • y) y s :=
      ((hasDerivAt_const s x).add (((hasDerivAt_id s).smul_const y).congr_deriv
        (one_smul ℝ y))).congr_deriv (zero_add y)
    exact (((hL.differentiable one_ne_zero (x + s • y)).hasFDerivAt).comp_hasDerivAt s hseg).sub
      (((hasDerivAt_id s).mul_const (fderiv ℝ L_d x y)).congr_deriv (one_mul _))
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hψ s).hasDerivWithinAt)
    (fun s hs ↦ by
      rw [← sub_apply]
      exact ((fderiv ℝ L_d (x + s • y) - fderiv ℝ L_d x).le_opNorm y).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_sub_le_modContSup hL hL_bd x y hs)
          (norm_nonneg y)))
    (convex_Icc (0 : ℝ) 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hdiff : ψ 1 - ψ 0 = L_d (x + y) - L_d x - fderiv ℝ L_d x y := by simp [ψ]; ring
  rwa [hdiff, sub_zero, norm_one, mul_one] at hmvt

private lemma tendsto_modContSup_zero {L_d : ℝ × ℝ × ℝ → ℝ} (hL : ContDiff ℝ 1 L_d)
    (hL_bd : ∃ C : ℝ, ∀ p, ‖fderiv ℝ L_d p‖ ≤ C) (x₀ : ℝ × ℝ × ℝ) {y : ℕ → ℝ × ℝ × ℝ}
    (hy : Tendsto y atTop (𝓝 0)) :
    Tendsto (fun n ↦ modContSup L_d x₀ (y n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp
    ((hL.continuous_fderiv one_ne_zero).continuousAt.eventually
      (Metric.ball_mem_nhds _ (half_pos hε)))
  filter_upwards [Metric.tendsto_nhds.mp hy δ hδpos] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (modContSup_nonneg hL_bd x₀ (y n))]
  refine lt_of_le_of_lt (ciSup_le fun q ↦ ?_) (half_lt_self hε)
  split_ifs with hq
  · have hdist : dist (x₀ + (q : ℝ) • y n) x₀ < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have habs : |(q : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [hq.1], hq.2⟩
      have hyn : ‖y n‖ < δ := by simpa [Real.dist_eq] using hn
      nlinarith [norm_nonneg (y n)]
    have hlt := hδ hdist; rw [dist_eq_norm] at hlt; exact hlt.le
  · exact (half_pos hε).le

private noncomputable def jetTriple {l c : ℝ} [Fact (0 < l / |c|)] [Fact (0 < l)]
    (dt dx : ℝ) (w : Lp ℝ 2 (spaceTimeHaar l c)) (p : SpaceTimeTorus l c) : ℝ × ℝ × ℝ :=
  (w p, (timeShiftCLM l c dt w) p, (spaceShiftCLM l c dx w) p)

private lemma jetTriple_add_ae {l c : ℝ} [Fact (0 < l / |c|)] [Fact (0 < l)]
    (dt dx : ℝ) (u v : Lp ℝ 2 (spaceTimeHaar l c)) :
    (fun p ↦ jetTriple dt dx (u + v) p) =ᵐ[spaceTimeHaar l c]
      fun p ↦ jetTriple dt dx u p + jetTriple dt dx v p := by
  filter_upwards [Lp.coeFn_add u v, Lp.coeFn_add (timeShiftCLM l c dt u) (timeShiftCLM l c dt v),
    Lp.coeFn_add (spaceShiftCLM l c dx u) (spaceShiftCLM l c dx v)] with p hp1 hp2 hp3
  have h1' : (u + v) p = u p + v p := hp1
  have h2' : (timeShiftCLM l c dt (u + v)) p =
      (timeShiftCLM l c dt u) p + (timeShiftCLM l c dt v) p := by rw [map_add]; exact hp2
  have h3' : (spaceShiftCLM l c dx (u + v)) p =
      (spaceShiftCLM l c dx u) p + (spaceShiftCLM l c dx v) p := by rw [map_add]; exact hp3
  exact Prod.ext h1' (Prod.ext h2' h3')

private lemma aestronglyMeasurable_jetTriple {l c : ℝ} [Fact (0 < l / |c|)] [Fact (0 < l)]
    (dt dx : ℝ) (w : Lp ℝ 2 (spaceTimeHaar l c)) :
    AEStronglyMeasurable (jetTriple dt dx w) (spaceTimeHaar l c) :=
  (Lp.aestronglyMeasurable w).prodMk ((Lp.aestronglyMeasurable (timeShiftCLM l c dt w)).prodMk
    (Lp.aestronglyMeasurable (spaceShiftCLM l c dx w)))

private lemma norm_jetTriple_le {l c : ℝ} [Fact (0 < l / |c|)] [Fact (0 < l)]
    (dt dx : ℝ) (w : Lp ℝ 2 (spaceTimeHaar l c)) (p : SpaceTimeTorus l c) :
    ‖jetTriple dt dx w p‖ ≤ ‖w p‖ + ‖(timeShiftCLM l c dt w) p‖ + ‖(spaceShiftCLM l c dx w) p‖ := by
  simp only [jetTriple, Prod.norm_def]
  have h1 := norm_nonneg (w p)
  have h2 := norm_nonneg ((timeShiftCLM l c dt w) p)
  have h3 := norm_nonneg ((spaceShiftCLM l c dx w) p)
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

private lemma integrable_norm_jetTriple {l c : ℝ} [Fact (0 < l / |c|)] [Fact (0 < l)]
    (dt dx : ℝ) (w : Lp ℝ 2 (spaceTimeHaar l c)) :
    Integrable (fun p ↦ ‖jetTriple dt dx w p‖) (spaceTimeHaar l c) :=
  ((((Lp.memLp w).integrable one_le_two).norm.add
    ((Lp.memLp (timeShiftCLM l c dt w)).integrable one_le_two).norm).add
    ((Lp.memLp (spaceShiftCLM l c dx w)).integrable one_le_two).norm).mono'
    (aestronglyMeasurable_jetTriple dt dx w).norm
    (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs, abs_norm]; exact norm_jetTriple_le dt dx w p)

private lemma integral_norm_jetTriple_le {l c : ℝ} [Fact (0 < l / |c|)] [Fact (0 < l)]
    (dt dx : ℝ) (w : Lp ℝ 2 (spaceTimeHaar l c)) :
    ∫ p, ‖jetTriple dt dx w p‖ ∂spaceTimeHaar l c ≤ 3 * ‖w‖ := by
  have hi1 := ((Lp.memLp w).integrable one_le_two).norm
  have hi2 := ((Lp.memLp (timeShiftCLM l c dt w)).integrable one_le_two).norm
  have hi3 := ((Lp.memLp (spaceShiftCLM l c dx w)).integrable one_le_two).norm
  have hn2 : ∫ p, ‖(timeShiftCLM l c dt w) p‖ ∂spaceTimeHaar l c ≤ ‖w‖ := by
    simpa only [norm_timeShiftCLM] using integral_norm_le_norm_Lp2 (timeShiftCLM l c dt w)
  have hn3 : ∫ p, ‖(spaceShiftCLM l c dx w) p‖ ∂spaceTimeHaar l c ≤ ‖w‖ := by
    simpa only [norm_spaceShiftCLM] using integral_norm_le_norm_Lp2 (spaceShiftCLM l c dx w)
  have hle := integral_mono (integrable_norm_jetTriple dt dx w) ((hi1.add hi2).add hi3)
    (norm_jetTriple_le dt dx w)
  have ha1 := integral_add (hi1.add hi2) hi3
  have ha2 := integral_add hi1 hi2
  simp only [Pi.add_apply] at ha1 ha2 hle
  linarith [integral_norm_le_norm_Lp2 w]

private lemma integrable_fderiv_jetTriple {l c : ℝ} [Fact (0 < l / |c|)] [Fact (0 < l)]
    {L_d : ℝ × ℝ × ℝ → ℝ} (hL : ContDiff ℝ 1 L_d)
    (hL_bd : ∃ C : ℝ, ∀ p, ‖fderiv ℝ L_d p‖ ≤ C) (dt dx : ℝ)
    (u h : Lp ℝ 2 (spaceTimeHaar l c)) :
    Integrable (fun p ↦ fderiv ℝ L_d (jetTriple dt dx u p) (jetTriple dt dx h p))
      (spaceTimeHaar l c) := by
  obtain ⟨C, hC⟩ := hL_bd
  have hmeas := (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
    (((hL.continuous_fderiv one_ne_zero).comp_aestronglyMeasurable
      (aestronglyMeasurable_jetTriple dt dx u)).prodMk (aestronglyMeasurable_jetTriple dt dx h))
  refine ((integrable_norm_jetTriple dt dx h).const_mul (max C 0)).mono' hmeas
    (ae_of_all _ fun p ↦ ((fderiv ℝ L_d (jetTriple dt dx u p)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((hC _).trans (le_max_left C 0)) (norm_nonneg _)))

/-- The explicit Fréchet derivative of `shiftedActionL2 l c L_d dt dx` at
`u : Lp ℝ 2 (spaceTimeHaar l c)` for any $C^1$ discrete Lagrangian `L_d` with globally bounded
Fréchet derivative. -/
noncomputable def shiftedActionL2FDeriv (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    {L_d : ℝ × ℝ × ℝ → ℝ} (hL : ContDiff ℝ 1 L_d)
    (hL_bd : ∃ C : ℝ, ∀ p, ‖fderiv ℝ L_d p‖ ≤ C) (dt dx : ℝ)
    (u : Lp ℝ 2 (spaceTimeHaar l c)) : Lp ℝ 2 (spaceTimeHaar l c) →L[ℝ] ℝ :=
  let C : ℝ := max (Classical.choose hL_bd) 0
  LinearMap.mkContinuous
    { toFun := fun h ↦ ∫ p : SpaceTimeTorus l c,
        fderiv ℝ L_d (jetTriple dt dx u p) (jetTriple dt dx h p) ∂spaceTimeHaar l c
      map_add' := fun h₁ h₂ ↦ by
        have hae : (fun p ↦ fderiv ℝ L_d (jetTriple dt dx u p) (jetTriple dt dx (h₁ + h₂) p))
            =ᵐ[spaceTimeHaar l c] fun p ↦
              fderiv ℝ L_d (jetTriple dt dx u p) (jetTriple dt dx h₁ p) +
                fderiv ℝ L_d (jetTriple dt dx u p) (jetTriple dt dx h₂ p) := by
          filter_upwards [jetTriple_add_ae dt dx h₁ h₂] with p hj; rw [hj, map_add]
        rw [integral_congr_ae hae, integral_add (integrable_fderiv_jetTriple hL hL_bd dt dx u h₁)
          (integrable_fderiv_jetTriple hL hL_bd dt dx u h₂)]
      map_smul' := fun r h ↦ by
        have hae : (fun p ↦ fderiv ℝ L_d (jetTriple dt dx u p) (jetTriple dt dx (r • h) p))
            =ᵐ[spaceTimeHaar l c] fun p ↦
              r * fderiv ℝ L_d (jetTriple dt dx u p) (jetTriple dt dx h p) := by
          filter_upwards [Lp.coeFn_smul r h, Lp.coeFn_smul r (timeShiftCLM l c dt h),
            Lp.coeFn_smul r (spaceShiftCLM l c dx h)] with p hp1 hp2 hp3
          have h1' : (r • h) p = r * h p := hp1
          have h2' : (timeShiftCLM l c dt (r • h)) p = r * (timeShiftCLM l c dt h) p := by
            rw [map_smul]; exact hp2
          have h3' : (spaceShiftCLM l c dx (r • h)) p = r * (spaceShiftCLM l c dx h) p := by
            rw [map_smul]; exact hp3
          rw [show jetTriple dt dx (r • h) p = r • jetTriple dt dx h p from
            Prod.ext h1' (Prod.ext h2' h3'), map_smul, smul_eq_mul]
        rw [integral_congr_ae hae, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
    (3 * C) fun h ↦ by
      have hC : ∀ p, ‖fderiv ℝ L_d p‖ ≤ C := fun p ↦
        (Classical.choose_spec hL_bd p).trans (le_max_left _ 0)
      calc ‖∫ p, fderiv ℝ L_d (jetTriple dt dx u p) (jetTriple dt dx h p) ∂spaceTimeHaar l c‖
          ≤ ∫ p, C * ‖jetTriple dt dx h p‖ ∂spaceTimeHaar l c :=
            norm_integral_le_of_norm_le ((integrable_norm_jetTriple dt dx h).const_mul C)
              (ae_of_all _ fun p ↦ ((fderiv ℝ L_d (jetTriple dt dx u p)).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)))
        _ = C * ∫ p, ‖jetTriple dt dx h p‖ ∂spaceTimeHaar l c := integral_const_mul C _
        _ ≤ C * (3 * ‖h‖) :=
            mul_le_mul_of_nonneg_left (integral_norm_jetTriple_le dt dx h) (le_max_right _ 0)
        _ = (3 * C) * ‖h‖ := by ring

/-- Explicit integral formula for `shiftedActionL2FDeriv`. -/
@[simp]
theorem shiftedActionL2FDeriv_apply (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    {L_d : ℝ × ℝ × ℝ → ℝ} (hL : ContDiff ℝ 1 L_d)
    (hL_bd : ∃ C : ℝ, ∀ p, ‖fderiv ℝ L_d p‖ ≤ C) (dt dx : ℝ)
    (u h : Lp ℝ 2 (spaceTimeHaar l c)) :
    shiftedActionL2FDeriv l c hL hL_bd dt dx u h =
      ∫ p : SpaceTimeTorus l c,
        fderiv ℝ L_d (u p, (timeShiftCLM l c dt u) p, (spaceShiftCLM l c dx u) p)
          (h p, (timeShiftCLM l c dt h) p, (spaceShiftCLM l c dx h) p) ∂spaceTimeHaar l c := by
  simp only [shiftedActionL2FDeriv, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk, jetTriple]

private lemma integrable_L_d_jetTriple {l c : ℝ} [Fact (0 < l / |c|)] [Fact (0 < l)]
    {L_d : ℝ × ℝ × ℝ → ℝ} (hL : ContDiff ℝ 1 L_d)
    (hL_bd : ∃ C : ℝ, ∀ p, ‖fderiv ℝ L_d p‖ ≤ C) (dt dx : ℝ)
    (w : Lp ℝ 2 (spaceTimeHaar l c)) :
    Integrable (fun p ↦ L_d (jetTriple dt dx w p)) (spaceTimeHaar l c) := by
  obtain ⟨C, hC⟩ := hL_bd
  let B : ℝ := max C 0
  have hlip : ∀ y : ℝ × ℝ × ℝ, ‖L_d y - L_d 0‖ ≤ B * ‖y‖ := fun y ↦ by
    simpa [sub_zero] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hL.differentiable one_ne_zero z)
      (fun z _ ↦ (hC z).trans (le_max_left C 0)) (Set.mem_univ 0) (Set.mem_univ y)
  refine ((integrable_const ‖L_d 0‖).add ((integrable_norm_jetTriple dt dx w).const_mul B)).mono'
    (hL.continuous.comp_aestronglyMeasurable (aestronglyMeasurable_jetTriple dt dx w))
    (ae_of_all _ fun p ↦ ?_)
  calc ‖L_d (jetTriple dt dx w p)‖
      ≤ ‖L_d 0‖ + ‖L_d (jetTriple dt dx w p) - L_d 0‖ := by
        simpa [add_sub_cancel] using norm_add_le (L_d 0) (L_d (jetTriple dt dx w p) - L_d 0)
    _ ≤ ‖L_d 0‖ + B * ‖jetTriple dt dx w p‖ := by gcongr; exact hlip _

private lemma aestronglyMeasurable_modContSup_jet {l c : ℝ} [Fact (0 < l / |c|)] [Fact (0 < l)]
    {L_d : ℝ × ℝ × ℝ → ℝ} (hL : ContDiff ℝ 1 L_d) (dt dx : ℝ)
    (u h : Lp ℝ 2 (spaceTimeHaar l c)) :
    AEStronglyMeasurable (fun p ↦ modContSup L_d (jetTriple dt dx u p) (jetTriple dt dx h p))
      (spaceTimeHaar l c) := by
  refine AEMeasurable.aestronglyMeasurable (AEMeasurable.iSup fun q ↦ ?_)
  by_cases hq : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1
  · simp only [ite_eq_left_iff.mpr fun h ↦ absurd hq h]
    exact (((hL.continuous_fderiv one_ne_zero).comp_aestronglyMeasurable
      ((aestronglyMeasurable_jetTriple dt dx u).add
        ((aestronglyMeasurable_jetTriple dt dx h).const_smul (q : ℝ)))).sub
      ((hL.continuous_fderiv one_ne_zero).comp_aestronglyMeasurable
        (aestronglyMeasurable_jetTriple dt dx u))).norm.aemeasurable
  · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hq]
    exact aemeasurable_const

/-- **Global Fréchet Differentiability of `shiftedActionL2` on `L^2(X_c)`.** For every $C^1$
discrete Lagrangian `L_d` with globally bounded Fréchet derivative, `shiftedActionL2 l c L_d dt dx`
is Fréchet differentiable everywhere on `Lp ℝ 2 (spaceTimeHaar l c)`. -/
theorem hasFDerivAt_shiftedActionL2 (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    {L_d : ℝ × ℝ × ℝ → ℝ} (hL : ContDiff ℝ 1 L_d)
    (hL_bd : ∃ C : ℝ, ∀ p, ‖fderiv ℝ L_d p‖ ≤ C) (dt dx : ℝ)
    (u : Lp ℝ 2 (spaceTimeHaar l c)) :
    HasFDerivAt (shiftedActionL2 l c L_d dt dx)
      (shiftedActionL2FDeriv l c hL hL_bd dt dx u) u := by
  obtain ⟨C, hC⟩ := hL_bd
  let B : ℝ := max (2 * C) 0
  rw [hasFDerivAt_iff_tendsto, tendsto_iff_seq_tendsto]
  intro h hhu
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  let d' : ℕ → Lp ℝ 2 (spaceTimeHaar l c) := fun k ↦ h (ns k) - u
  have hd'0 : Tendsto d' atTop (𝓝 0) := by simpa [d'] using (hhu.comp hns).sub_const u
  have ht0 : Tendsto (fun k ↦ timeShiftCLM l c dt (d' k)) atTop (𝓝 0) :=
    ((timeShiftCLM l c dt).continuous.continuousAt.tendsto.comp hd'0).congr fun _ ↦ rfl
  have hx0 : Tendsto (fun k ↦ spaceShiftCLM l c dx (d' k)) atTop (𝓝 0) :=
    ((spaceShiftCLM l c dx).continuous.continuousAt.tendsto.comp hd'0).congr fun _ ↦ rfl
  obtain ⟨φ₁, hφ₁, hae₁⟩ := (tendstoInMeasure_of_tendsto_Lp hd'0).exists_seq_tendsto_ae
  obtain ⟨φ₂, hφ₂, hae₂⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (ht0.comp hφ₁.tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨φ₃, hφ₃, hae₃⟩ :=
    (tendstoInMeasure_of_tendsto_Lp
      ((hx0.comp hφ₁.tendsto_atTop).comp hφ₂.tendsto_atTop)).exists_seq_tendsto_ae
  let ms : ℕ → ℕ := fun k ↦ φ₁ (φ₂ (φ₃ k))
  let g : ℕ → Lp ℝ 2 (spaceTimeHaar l c) := fun k ↦ d' (ms k)
  refine ⟨ms, ?_⟩
  let ω : ℕ → SpaceTimeTorus l c → ℝ := fun k p ↦
    modContSup L_d (jetTriple dt dx u p) (jetTriple dt dx (g k) p)
  have hae_ω : ∀ᵐ p ∂spaceTimeHaar l c, Tendsto (fun k ↦ ω k p ^ 2) atTop (𝓝 0) := by
    filter_upwards [hae₁, hae₂, hae₃, Lp.coeFn_zero ℝ 2 (spaceTimeHaar l c)] with p hp1 hp2 hp3 hp0
    have hz : (0 : Lp ℝ 2 (spaceTimeHaar l c)) p = 0 := hp0
    have hp1' : Tendsto (fun k ↦ (g k) p) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ (g k) p) atTop (𝓝 ((0 : Lp ℝ 2 (spaceTimeHaar l c)) p)) :=
        hp1.comp (hφ₂.comp hφ₃).tendsto_atTop
      simpa only [hz] using h1
    have hp2' : Tendsto (fun k ↦ (timeShiftCLM l c dt (g k)) p) atTop (𝓝 0) := by
      have h2 : Tendsto (fun k ↦ (timeShiftCLM l c dt (g k)) p) atTop
          (𝓝 ((0 : Lp ℝ 2 (spaceTimeHaar l c)) p)) :=
        hp2.comp hφ₃.tendsto_atTop
      simpa only [hz] using h2
    have hp3' : Tendsto (fun k ↦ (spaceShiftCLM l c dx (g k)) p) atTop (𝓝 0) := by
      have h3 : Tendsto (fun k ↦ (spaceShiftCLM l c dx (g k)) p) atTop
          (𝓝 ((0 : Lp ℝ 2 (spaceTimeHaar l c)) p)) := hp3
      simpa only [hz] using h3
    have hjet0 : Tendsto (fun k ↦ jetTriple dt dx (g k) p) atTop (𝓝 (0 : ℝ × ℝ × ℝ)) := by
      rw [show (0 : ℝ × ℝ × ℝ) = (0, (0, 0)) from rfl, nhds_prod_eq, nhds_prod_eq]
      exact hp1'.prodMk (hp2'.prodMk hp3')
    simpa using (tendsto_modContSup_zero hL ⟨C, hC⟩ (jetTriple dt dx u p) hjet0).pow 2
  have hdom_ω : Tendsto (fun k ↦ ∫ p, ω k p ^ 2 ∂spaceTimeHaar l c) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (μ := spaceTimeHaar l c) (fun _ ↦ B ^ 2)
      (fun k ↦ (aestronglyMeasurable_modContSup_jet hL dt dx u (g k)).pow 2) (integrable_const _)
      (fun k ↦ ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg (modContSup_nonneg ⟨C, hC⟩ _ _), abs_of_nonneg (le_max_right _ 0)]
          exact modContSup_le_bound hC _ _))
      hae_ω
  have hupper : Tendsto (fun k ↦ 3 * √(∫ p, ω k p ^ 2 ∂spaceTimeHaar l c)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (3 : ℝ))).mul hdom_ω.sqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun k ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) fun k ↦ ?_
  have hadd_eq : h (ns (ms k)) = u + g k := by simp [g, d']
  change ‖h (ns (ms k)) - u‖⁻¹ *
      ‖shiftedActionL2 l c L_d dt dx (h (ns (ms k))) - shiftedActionL2 l c L_d dt dx u -
        shiftedActionL2FDeriv l c hL ⟨C, hC⟩ dt dx u (h (ns (ms k)) - u)‖ ≤ _
  rw [show h (ns (ms k)) - u = g k from rfl, hadd_eq]
  have hae_add : (fun p ↦ L_d (jetTriple dt dx (u + g k) p)) =ᵐ[spaceTimeHaar l c]
      fun p ↦ L_d (jetTriple dt dx u p + jetTriple dt dx (g k) p) := by
    filter_upwards [jetTriple_add_ae dt dx u (g k)] with p hj; rw [hj]
  have hi1 : Integrable (fun p ↦ L_d (jetTriple dt dx u p + jetTriple dt dx (g k) p))
      (spaceTimeHaar l c) :=
    (integrable_L_d_jetTriple hL ⟨C, hC⟩ dt dx (u + g k)).congr hae_add
  have hi2 := integrable_L_d_jetTriple hL ⟨C, hC⟩ dt dx u
  have hi3 := integrable_fderiv_jetTriple hL ⟨C, hC⟩ dt dx u (g k)
  have hrem_eq : shiftedActionL2 l c L_d dt dx (u + g k) - shiftedActionL2 l c L_d dt dx u -
      shiftedActionL2FDeriv l c hL ⟨C, hC⟩ dt dx u (g k) =
      ∫ p, (L_d (jetTriple dt dx u p + jetTriple dt dx (g k) p) - L_d (jetTriple dt dx u p) -
        fderiv ℝ L_d (jetTriple dt dx u p) (jetTriple dt dx (g k) p)) ∂spaceTimeHaar l c := by
    change ∫ p, L_d (jetTriple dt dx (u + g k) p) ∂spaceTimeHaar l c -
        ∫ p, L_d (jetTriple dt dx u p) ∂spaceTimeHaar l c -
        ∫ p, fderiv ℝ L_d (jetTriple dt dx u p) (jetTriple dt dx (g k) p) ∂spaceTimeHaar l c = _
    rw [integral_congr_ae hae_add, ← integral_sub hi1 hi2]
    exact (integral_sub (hi1.sub hi2) hi3).symm
  have hint_prod : ∀ w : Lp ℝ 2 (spaceTimeHaar l c),
      Integrable (fun p ↦ ω k p * ‖w p‖) (spaceTimeHaar l c) := fun w ↦
    (((Lp.memLp w).integrable one_le_two).norm.const_mul B).mono'
      ((aestronglyMeasurable_modContSup_jet hL dt dx u (g k)).mul
        (Lp.aestronglyMeasurable w).norm)
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (modContSup_nonneg ⟨C, hC⟩ _ _), abs_norm]
        exact mul_le_mul_of_nonneg_right (modContSup_le_bound hC _ _) (norm_nonneg _))
  have hcs1 := integral_mul_norm_le_sqrt_mul_norm_Lp2
    (aestronglyMeasurable_modContSup_jet hL dt dx u (g k))
    (fun p ↦ modContSup_nonneg ⟨C, hC⟩ _ _) (fun p ↦ modContSup_le_bound hC _ _) (g k)
  have hcs2 := integral_mul_norm_le_sqrt_mul_norm_Lp2
    (aestronglyMeasurable_modContSup_jet hL dt dx u (g k))
    (fun p ↦ modContSup_nonneg ⟨C, hC⟩ _ _) (fun p ↦ modContSup_le_bound hC _ _)
    (timeShiftCLM l c dt (g k))
  have hcs3 := integral_mul_norm_le_sqrt_mul_norm_Lp2
    (aestronglyMeasurable_modContSup_jet hL dt dx u (g k))
    (fun p ↦ modContSup_nonneg ⟨C, hC⟩ _ _) (fun p ↦ modContSup_le_bound hC _ _)
    (spaceShiftCLM l c dx (g k))
  have hnorm_t : ‖timeShiftCLM l c dt (g k)‖ = ‖g k‖ := norm_timeShiftCLM l c dt (g k)
  have hnorm_x : ‖spaceShiftCLM l c dx (g k)‖ = ‖g k‖ := norm_spaceShiftCLM l c dx (g k)
  rw [hnorm_t] at hcs2; rw [hnorm_x] at hcs3
  have hrem_norm : ‖shiftedActionL2 l c L_d dt dx (u + g k) - shiftedActionL2 l c L_d dt dx u -
      shiftedActionL2FDeriv l c hL ⟨C, hC⟩ dt dx u (g k)‖ ≤
      (3 * √(∫ p, ω k p ^ 2 ∂spaceTimeHaar l c)) * ‖g k‖ := by
    have hpt : ∀ p, ‖L_d (jetTriple dt dx u p + jetTriple dt dx (g k) p) -
        L_d (jetTriple dt dx u p) -
        fderiv ℝ L_d (jetTriple dt dx u p) (jetTriple dt dx (g k) p)‖ ≤
        (ω k p * ‖(g k) p‖ + ω k p * ‖(timeShiftCLM l c dt (g k)) p‖) +
          ω k p * ‖(spaceShiftCLM l c dx (g k)) p‖ := fun p ↦ by
      calc _ ≤ ω k p * ‖jetTriple dt dx (g k) p‖ :=
            mvt_fderiv_remainder_bound hL ⟨C, hC⟩ (jetTriple dt dx u p) (jetTriple dt dx (g k) p)
        _ ≤ ω k p * (‖(g k) p‖ + ‖(timeShiftCLM l c dt (g k)) p‖ +
              ‖(spaceShiftCLM l c dx (g k)) p‖) :=
            mul_le_mul_of_nonneg_left (norm_jetTriple_le dt dx (g k) p)
              (modContSup_nonneg ⟨C, hC⟩ _ _)
        _ = _ := by ring
    have hsum := integral_mono ((hi1.sub hi2).sub hi3).norm
      (((hint_prod (g k)).add (hint_prod (timeShiftCLM l c dt (g k)))).add
        (hint_prod (spaceShiftCLM l c dx (g k)))) hpt
    have ha1 := integral_add ((hint_prod (g k)).add (hint_prod (timeShiftCLM l c dt (g k))))
      (hint_prod (spaceShiftCLM l c dx (g k)))
    have ha2 := integral_add (hint_prod (g k)) (hint_prod (timeShiftCLM l c dt (g k)))
    simp only [Pi.add_apply] at ha1 ha2 hsum
    have h1 : ∫ p, ‖L_d (jetTriple dt dx u p + jetTriple dt dx (g k) p) -
        L_d (jetTriple dt dx u p) -
        fderiv ℝ L_d (jetTriple dt dx u p) (jetTriple dt dx (g k) p)‖ ∂spaceTimeHaar l c ≤
        (∫ p, ω k p * ‖(g k) p‖ ∂spaceTimeHaar l c +
          ∫ p, ω k p * ‖(timeShiftCLM l c dt (g k)) p‖ ∂spaceTimeHaar l c) +
          ∫ p, ω k p * ‖(spaceShiftCLM l c dx (g k)) p‖ ∂spaceTimeHaar l c :=
      hsum.trans (by rw [ha1, ha2])
    have h2 : (∫ p, ω k p * ‖(g k) p‖ ∂spaceTimeHaar l c +
          ∫ p, ω k p * ‖(timeShiftCLM l c dt (g k)) p‖ ∂spaceTimeHaar l c) +
          ∫ p, ω k p * ‖(spaceShiftCLM l c dx (g k)) p‖ ∂spaceTimeHaar l c ≤
        (√(∫ p, ω k p ^ 2 ∂spaceTimeHaar l c) * ‖g k‖ +
          √(∫ p, ω k p ^ 2 ∂spaceTimeHaar l c) * ‖g k‖) +
          √(∫ p, ω k p ^ 2 ∂spaceTimeHaar l c) * ‖g k‖ :=
      add_le_add (add_le_add hcs1 hcs2) hcs3
    rw [hrem_eq]
    refine (norm_integral_le_integral_norm _).trans (h1.trans (h2.trans (le_of_eq ?_)))
    ring
  calc ‖g k‖⁻¹ * ‖shiftedActionL2 l c L_d dt dx (u + g k) - shiftedActionL2 l c L_d dt dx u -
          shiftedActionL2FDeriv l c hL ⟨C, hC⟩ dt dx u (g k)‖
      ≤ ‖g k‖⁻¹ * ((3 * √(∫ p, ω k p ^ 2 ∂spaceTimeHaar l c)) * ‖g k‖) :=
        mul_le_mul_of_nonneg_left hrem_norm (inv_nonneg.mpr (norm_nonneg _))
    _ = (3 * √(∫ p, ω k p ^ 2 ∂spaceTimeHaar l c)) * (‖g k‖⁻¹ * ‖g k‖) := by ring
    _ ≤ (3 * √(∫ p, ω k p ^ 2 ∂spaceTimeHaar l c)) * 1 :=
        mul_le_mul_of_nonneg_left (by by_cases h0 : ‖g k‖ = 0 <;> simp [h0]) (by positivity)
    _ = 3 * √(∫ p, ω k p ^ 2 ∂spaceTimeHaar l c) := mul_one _

/-- The explicit Fréchet derivative of `shiftedActionH1 l c L_d dt dx` at `U : SpaceTimeH1 l c`
for any $C^1$ discrete Lagrangian `L_d` with globally bounded Fréchet derivative. -/
noncomputable def shiftedActionH1FDeriv (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    {L_d : ℝ × ℝ × ℝ → ℝ} (hL : ContDiff ℝ 1 L_d)
    (hL_bd : ∃ C : ℝ, ∀ p, ‖fderiv ℝ L_d p‖ ≤ C) (dt dx : ℝ)
    (U : SpaceTimeH1 l c) : SpaceTimeH1 l c →L[ℝ] ℝ :=
  (shiftedActionL2FDeriv l c hL hL_bd dt dx (h1ValCLM l c U)).comp (h1ValCLM l c)

/-- Explicit evaluation formula for `shiftedActionH1FDeriv`. -/
@[simp]
theorem shiftedActionH1FDeriv_apply (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    {L_d : ℝ × ℝ × ℝ → ℝ} (hL : ContDiff ℝ 1 L_d)
    (hL_bd : ∃ C : ℝ, ∀ p, ‖fderiv ℝ L_d p‖ ≤ C) (dt dx : ℝ)
    (U V : SpaceTimeH1 l c) :
    shiftedActionH1FDeriv l c hL hL_bd dt dx U V =
      shiftedActionL2FDeriv l c hL hL_bd dt dx (h1ValCLM l c U) (h1ValCLM l c V) := by
  simp only [shiftedActionH1FDeriv, ContinuousLinearMap.comp_apply]

/-- **Global Fréchet Differentiability of `shiftedActionH1` on `SpaceTimeH1 l c`.** For every $C^1$
discrete Lagrangian `L_d` with globally bounded Fréchet derivative, `shiftedActionH1 l c L_d dt dx`
is Fréchet differentiable everywhere on `SpaceTimeH1 l c`. -/
theorem hasFDerivAt_shiftedActionH1 (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    {L_d : ℝ × ℝ × ℝ → ℝ} (hL : ContDiff ℝ 1 L_d)
    (hL_bd : ∃ C : ℝ, ∀ p, ‖fderiv ℝ L_d p‖ ≤ C) (dt dx : ℝ)
    (U : SpaceTimeH1 l c) :
    HasFDerivAt (shiftedActionH1 l c L_d dt dx)
      (shiftedActionH1FDeriv l c hL hL_bd dt dx U) U :=
  (hasFDerivAt_shiftedActionL2 l c hL hL_bd dt dx (h1ValCLM l c U)).comp U
    (h1ValCLM l c).hasFDerivAt

end GeneralFDeriv

/-! ### Section 3: Palais Equivalence Between `H^1(X_c)` Criticality and Shadow TW Equation -/

section PalaisEquivalence

private lemma slot_deriv_eq_fderiv_local {L_d : ℝ × ℝ × ℝ → ℝ} (hL : ContDiff ℝ 1 L_d)
    (a b c : ℝ) :
    deriv (fun u ↦ L_d (u, b, c)) a = fderiv ℝ L_d (a, b, c) (1, 0, 0) ∧
      deriv (fun u ↦ L_d (a, u, c)) b = fderiv ℝ L_d (a, b, c) (0, 1, 0) ∧
      deriv (fun u ↦ L_d (a, b, u)) c = fderiv ℝ L_d (a, b, c) (0, 0, 1) := by
  have hLd := (hL.differentiable one_ne_zero (a, b, c)).hasFDerivAt
  exact ⟨(hLd.comp_hasDerivAt a
      ((hasDerivAt_id a).prodMk ((hasDerivAt_const a b).prodMk (hasDerivAt_const a c)))).deriv,
    (hLd.comp_hasDerivAt b
      ((hasDerivAt_const b a).prodMk ((hasDerivAt_id b).prodMk (hasDerivAt_const b c)))).deriv,
    (hLd.comp_hasDerivAt c
      ((hasDerivAt_const c a).prodMk ((hasDerivAt_const c b).prodMk (hasDerivAt_id c)))).deriv⟩

/-- Periodicity of `shadowTWResidualScalar L_d dt dx c f` whenever `f` is `l`-periodic. -/
theorem periodic_shadowTWResidualScalar {L_d : ℝ × ℝ × ℝ → ℝ} {l dt dx c : ℝ}
    {f : ℝ → ℝ} (hf : Function.Periodic f l) :
    Function.Periodic (shadowTWResidualScalar L_d dt dx c f) l := fun ξ ↦ by
  simp only [shadowTWResidualScalar_def]
  rw [show ξ + l + c * dt + dx = (ξ + c * dt + dx) + l by ring,
    show ξ + l - c * dt - dx = (ξ - c * dt - dx) + l by ring,
    show ξ + l - c * dt = (ξ - c * dt) + l by ring,
    show ξ + l + dx = (ξ + dx) + l by ring,
    show ξ + l + c * dt = (ξ + c * dt) + l by ring,
    show ξ + l - dx = (ξ - dx) + l by ring, hf, hf, hf, hf, hf, hf, hf]

private lemma contDiff_shadowTWResidualScalar {L_d : ℝ × ℝ × ℝ → ℝ} (hL2 : ContDiff ℝ 2 L_d)
    (dt dx c : ℝ) {f : ℝ → ℝ} (hf2 : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (shadowTWResidualScalar L_d dt dx c f) := by
  have hL1 : ContDiff ℝ 1 L_d := hL2.of_le one_le_two
  have hdf1 : ContDiff ℝ 1 (fderiv ℝ L_d) := hL2.fderiv_right (by norm_num)
  have hf1 : ContDiff ℝ 1 f := hf2.of_le one_le_two
  have heq : shadowTWResidualScalar L_d dt dx c f = fun ξ ↦
      fderiv ℝ L_d (f ξ, f (ξ - c * dt), f (ξ + dx)) (1, 0, 0) +
        fderiv ℝ L_d (f (ξ + c * dt), f ξ, f (ξ + c * dt + dx)) (0, 1, 0) +
        fderiv ℝ L_d (f (ξ - dx), f (ξ - c * dt - dx), f ξ) (0, 0, 1) := by
    ext ξ; rw [shadowTWResidualScalar_def, (slot_deriv_eq_fderiv_local hL1 _ _ _).1,
      (slot_deriv_eq_fderiv_local hL1 _ _ _).2.1, (slot_deriv_eq_fderiv_local hL1 _ _ _).2.2]
  rw [heq]
  have hc1 : ContDiff ℝ 1 (fun ξ ↦ fderiv ℝ L_d (f ξ, f (ξ - c * dt), f (ξ + dx)) (1, 0, 0)) :=
    (hdf1.comp (by fun_prop)).clm_apply contDiff_const
  have hc2 : ContDiff ℝ 1
      (fun ξ ↦ fderiv ℝ L_d (f (ξ + c * dt), f ξ, f (ξ + c * dt + dx)) (0, 1, 0)) :=
    (hdf1.comp (by fun_prop)).clm_apply contDiff_const
  have hc3 : ContDiff ℝ 1
      (fun ξ ↦ fderiv ℝ L_d (f (ξ - dx), f (ξ - c * dt - dx), f ξ) (0, 0, 1)) :=
    (hdf1.comp (by fun_prop)).clm_apply contDiff_const
  exact (hc1.add hc2).add hc3

private noncomputable def timeStepEquiv (l c dt : ℝ)
    : SpaceTimeTorus l c ≃ᵐ SpaceTimeTorus l c where
  toFun := timeStepMap l c dt
  invFun := timeStepMap l c (-dt)
  left_inv := fun ⟨t, x⟩ ↦ Prod.ext (by
    simp only [timeStepMap_def, add_assoc, ← QuotientAddGroup.mk_add, add_neg_cancel,
      QuotientAddGroup.mk_zero, add_zero]) rfl
  right_inv := fun ⟨t, x⟩ ↦ Prod.ext (by
    simp only [timeStepMap_def, add_assoc, ← QuotientAddGroup.mk_add, neg_add_cancel,
      QuotientAddGroup.mk_zero, add_zero]) rfl
  measurable_toFun := (continuous_fst.add continuous_const).prodMk continuous_snd |>.measurable
  measurable_invFun := (continuous_fst.add continuous_const).prodMk continuous_snd |>.measurable

private noncomputable def spaceStepEquiv (l c dx : ℝ) :
    SpaceTimeTorus l c ≃ᵐ SpaceTimeTorus l c where
  toFun := spaceStepMap l c dx
  invFun := spaceStepMap l c (-dx)
  left_inv := fun ⟨t, x⟩ ↦ Prod.ext rfl (by
    simp only [spaceStepMap_def, add_assoc, ← QuotientAddGroup.mk_add, add_neg_cancel,
      QuotientAddGroup.mk_zero, add_zero])
  right_inv := fun ⟨t, x⟩ ↦ Prod.ext rfl (by
    simp only [spaceStepMap_def, add_assoc, ← QuotientAddGroup.mk_add, neg_add_cancel,
      QuotientAddGroup.mk_zero, add_zero])
  measurable_toFun := continuous_fst.prodMk (continuous_snd.add continuous_const) |>.measurable
  measurable_invFun := continuous_fst.prodMk (continuous_snd.add continuous_const) |>.measurable

/-- Pairing `shiftedActionL2FDeriv` at a travelling wave `travellingWaveL2 l c hc hf hf1.continuous`
against any `v : Lp ℝ 2 (spaceTimeHaar l c)` equals the `L^2` pairing with
`liftedTravellingWave l c hc (periodic_shadowTWResidualScalar hf)`. -/
theorem shiftedActionL2FDeriv_travellingWaveL2_apply (l c : ℝ) (hc : c ≠ 0)
    [Fact (0 < l / |c|)] [Fact (0 < l)] {L_d : ℝ × ℝ × ℝ → ℝ} (hL : ContDiff ℝ 1 L_d)
    (hL_bd : ∃ C : ℝ, ∀ p, ‖fderiv ℝ L_d p‖ ≤ C) (dt dx : ℝ) {f : ℝ → ℝ}
    (hf : Function.Periodic f l) (hf1 : ContDiff ℝ 1 f)
    (v : Lp ℝ 2 (spaceTimeHaar l c)) :
    shiftedActionL2FDeriv l c hL hL_bd dt dx (travellingWaveL2 l c hc hf hf1.continuous) v =
      ∫ p : SpaceTimeTorus l c,
        liftedTravellingWave l c hc (periodic_shadowTWResidualScalar (L_d := L_d) (dt := dt)
          (dx := dx) (c := c) hf) p * v p ∂spaceTimeHaar l c := by
  let g := liftedTravellingWave l c hc hf
  have hg_cont : Continuous g := continuous_liftedTravellingWave l c hc hf hf1.continuous
  let τt := timeStepMap l c dt; let τx := spaceStepMap l c dx
  let τtn := timeStepMap l c (-dt); let τxn := spaceStepMap l c (-dx)
  let D₁ : SpaceTimeTorus l c → ℝ := fun p ↦ fderiv ℝ L_d (g p, g (τt p), g (τx p)) (1, 0, 0)
  let D₂ : SpaceTimeTorus l c → ℝ := fun p ↦ fderiv ℝ L_d (g p, g (τt p), g (τx p)) (0, 1, 0)
  let D₃ : SpaceTimeTorus l c → ℝ := fun p ↦ fderiv ℝ L_d (g p, g (τt p), g (τx p)) (0, 0, 1)
  have hγ_cont : Continuous fun p : SpaceTimeTorus l c ↦ (g p, g (τt p), g (τx p)) :=
    hg_cont.prodMk
      ((hg_cont.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)).prodMk
        (hg_cont.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))))
  have hD1_cont : Continuous D₁ :=
    ((hL.continuous_fderiv one_ne_zero).comp hγ_cont).clm_apply continuous_const
  have hD2_cont : Continuous D₂ :=
    ((hL.continuous_fderiv one_ne_zero).comp hγ_cont).clm_apply continuous_const
  have hD3_cont : Continuous D₃ :=
    ((hL.continuous_fderiv one_ne_zero).comp hγ_cont).clm_apply continuous_const
  have hint_prod : ∀ (A : SpaceTimeTorus l c → ℝ) (w : Lp ℝ 2 (spaceTimeHaar l c)),
      Continuous A → Integrable (fun p ↦ A p * w p) (spaceTimeHaar l c) := fun A w hA ↦ by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hA.continuousOn
    exact (((Lp.memLp w).integrable one_le_two).norm.const_mul (max M 0)).mono'
      (hA.aestronglyMeasurable.mul (Lp.aestronglyMeasurable w))
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right ((hM p (Set.mem_univ p)).trans (le_max_left M 0))
          (norm_nonneg (w p)))
  have hu_ae := coeFn_travellingWaveL2 l c hc hf hf1.continuous
  have hae_ut : (timeShiftCLM l c dt (travellingWaveL2 l c hc hf hf1.continuous) :
      SpaceTimeTorus l c → ℝ) =ᵐ[spaceTimeHaar l c] fun p ↦ g (τt p) :=
    (Lp.coeFn_compMeasurePreserving _ (measurePreserving_timeStepMap l c dt)).trans
      ((measurePreserving_timeStepMap l c dt).quasiMeasurePreserving.ae hu_ae)
  have hae_ux : (spaceShiftCLM l c dx (travellingWaveL2 l c hc hf hf1.continuous) :
      SpaceTimeTorus l c → ℝ) =ᵐ[spaceTimeHaar l c] fun p ↦ g (τx p) :=
    (Lp.coeFn_compMeasurePreserving _ (measurePreserving_spaceStepMap l c dx)).trans
      ((measurePreserving_spaceStepMap l c dx).quasiMeasurePreserving.ae hu_ae)
  have hae_vt : (timeShiftCLM l c dt v : SpaceTimeTorus l c → ℝ) =ᵐ[spaceTimeHaar l c]
      fun p ↦ v (τt p) :=
    Lp.coeFn_compMeasurePreserving v (measurePreserving_timeStepMap l c dt)
  have hae_vx : (spaceShiftCLM l c dx v : SpaceTimeTorus l c → ℝ) =ᵐ[spaceTimeHaar l c]
      fun p ↦ v (τx p) :=
    Lp.coeFn_compMeasurePreserving v (measurePreserving_spaceStepMap l c dx)
  have hae_split : (fun p ↦ fderiv ℝ L_d
      ((travellingWaveL2 l c hc hf hf1.continuous) p,
        (timeShiftCLM l c dt (travellingWaveL2 l c hc hf hf1.continuous)) p,
        (spaceShiftCLM l c dx (travellingWaveL2 l c hc hf hf1.continuous)) p)
      (v p, (timeShiftCLM l c dt v) p, (spaceShiftCLM l c dx v) p)) =ᵐ[spaceTimeHaar l c]
      fun p ↦ D₁ p * v p + D₂ p * v (τt p) + D₃ p * v (τx p) := by
    filter_upwards [hu_ae, hae_ut, hae_ux, hae_vt, hae_vx] with p h1 h2 h3 h4 h5
    have h1' : (travellingWaveL2 l c hc hf hf1.continuous) p = g p := h1
    have h4' : (timeShiftCLM l c dt v) p = v (τt p) := h4
    have h5' : (spaceShiftCLM l c dx v) p = v (τx p) := h5
    rw [h1', h2, h3, h4', h5', show (v p, v (τt p), v (τx p)) =
        v p • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + v (τt p) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
          v (τx p) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by ext <;> simp,
      map_add, map_add, map_smul, map_smul, map_smul]
    simp only [D₁, D₂, D₃, smul_eq_mul]; ring
  have hshift2 : ∫ p, D₂ p * v (τt p) ∂spaceTimeHaar l c =
      ∫ p, D₂ (τtn p) * v p ∂spaceTimeHaar l c := by
    have hmp : MeasurePreserving (timeStepEquiv l c (-dt)) (spaceTimeHaar l c)
        (spaceTimeHaar l c) := measurePreserving_timeStepMap l c (-dt)
    rw [← hmp.integral_comp' (g := fun q ↦ D₂ q * v (τt q))]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by
      change D₂ (τtn p) * v (τt (τtn p)) = D₂ (τtn p) * v p
      rw [show τt (τtn p) = p from (timeStepEquiv l c dt).right_inv p])
  have hshift3 : ∫ p, D₃ p * v (τx p) ∂spaceTimeHaar l c =
      ∫ p, D₃ (τxn p) * v p ∂spaceTimeHaar l c := by
    have hmp : MeasurePreserving (spaceStepEquiv l c (-dx)) (spaceTimeHaar l c)
        (spaceTimeHaar l c) := measurePreserving_spaceStepMap l c (-dx)
    rw [← hmp.integral_comp' (g := fun q ↦ D₃ q * v (τx q))]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by
      change D₃ (τxn p) * v (τx (τxn p)) = D₃ (τxn p) * v p
      rw [show τx (τxn p) = p from (spaceStepEquiv l c dx).right_inv p])
  have hpt_res : ∀ p : SpaceTimeTorus l c,
      D₁ p + D₂ (τtn p) + D₃ (τxn p) =
        liftedTravellingWave l c hc (periodic_shadowTWResidualScalar (L_d := L_d) (dt := dt)
          (dx := dx) (c := c) hf) p := fun ⟨t, x⟩ ↦ by
    induction t using QuotientAddGroup.induction_on with | H t =>
    induction x using QuotientAddGroup.induction_on with | H x =>
      change D₁ (↑t, ↑x) + D₂ (↑(t + -dt), ↑x) + D₃ (↑t, ↑(x + -dx)) =
        shadowTWResidualScalar L_d dt dx c f (x - c * t)
      simp only [D₁, D₂, D₃, τt, τx, timeStepMap_def, spaceStepMap_def, g, liftedTravellingWave_mk,
        shadowTWResidualScalar_def, ← QuotientAddGroup.mk_add]
      rw [show x + -dx + dx - c * t = x - c * t by ring]
      obtain ⟨hs1, _, _⟩ := slot_deriv_eq_fderiv_local hL (f (x - c * t))
        (f (x - c * (t + dt))) (f (x + dx - c * t))
      obtain ⟨_, hs2, _⟩ := slot_deriv_eq_fderiv_local hL (f (x - c * (t + -dt)))
        (f (x - c * (t + -dt + dt))) (f (x + dx - c * (t + -dt)))
      obtain ⟨_, _, hs3⟩ := slot_deriv_eq_fderiv_local hL (f (x + -dx - c * t))
        (f (x + -dx - c * (t + dt))) (f (x - c * t))
      rw [← hs1, ← hs2, ← hs3,
        show x - c * (t + dt) = x - c * t - c * dt by ring,
        show x + dx - c * t = x - c * t + dx by ring,
        show x - c * (t + -dt) = x - c * t + c * dt by ring,
        show x - c * (t + -dt + dt) = x - c * t by ring,
        show x + dx - c * (t + -dt) = x - c * t + c * dt + dx by ring,
        show x + -dx - c * t = x - c * t - dx by ring,
        show x + -dx - c * (t + dt) = x - c * t - c * dt - dx by ring]
  have hi_t : Integrable (fun p ↦ D₂ p * v (τt p)) (spaceTimeHaar l c) :=
    (hint_prod D₂ (timeShiftCLM l c dt v) hD2_cont).congr
      (by filter_upwards [hae_vt] with p hp; rw [hp])
  have hi_x : Integrable (fun p ↦ D₃ p * v (τx p)) (spaceTimeHaar l c) :=
    (hint_prod D₃ (spaceShiftCLM l c dx v) hD3_cont).congr
      (by filter_upwards [hae_vx] with p hp; rw [hp])
  have hi2s := hint_prod (fun p ↦ D₂ (τtn p)) v (hD2_cont.comp
    ((continuous_fst.add continuous_const).prodMk continuous_snd))
  have hi3s := hint_prod (fun p ↦ D₃ (τxn p)) v (hD3_cont.comp
    (continuous_fst.prodMk (continuous_snd.add continuous_const)))
  have ha1 := integral_add ((hint_prod D₁ v hD1_cont).add hi_t) hi_x
  have ha2 := integral_add (hint_prod D₁ v hD1_cont) hi_t
  have ha3 := integral_add (hint_prod D₁ v hD1_cont) hi2s
  have ha4 := integral_add ((hint_prod D₁ v hD1_cont).add hi2s) hi3s
  simp only [Pi.add_apply] at ha1 ha2 ha3 ha4
  rw [shiftedActionL2FDeriv_apply, integral_congr_ae hae_split, ha1, ha2, hshift2, hshift3]
  change (∫ a, D₁ a * v a ∂spaceTimeHaar l c +
      ∫ a, (fun p ↦ D₂ (τtn p)) a * v a ∂spaceTimeHaar l c) +
      ∫ a, (fun p ↦ D₃ (τxn p)) a * v a ∂spaceTimeHaar l c = _
  rw [← ha3, ← ha4]
  exact integral_congr_ae (ae_of_all _ fun p ↦ by dsimp only; rw [← hpt_res p]; ring)

/-- **First Variation Formula on `SpaceTimeH1` Against Doubly-Periodic Test Functions.** At
`U = uTorusH1 l c hc hf hf1`, evaluating `shiftedActionH1FDeriv` on `φ.toSpaceTimeH1 l c` equals
the $L^2(X_c)$ pairing of `liftedTravellingWave l c hc hr_per` with `φ`. -/
theorem fderiv_shiftedActionH1_uTorusH1_testFun (l c : ℝ) (hc : c ≠ 0)
    [Fact (0 < l / |c|)] [Fact (0 < l)] {L_d : ℝ × ℝ × ℝ → ℝ} (hL : ContDiff ℝ 1 L_d)
    (hL_bd : ∃ C : ℝ, ∀ p, ‖fderiv ℝ L_d p‖ ≤ C) (dt dx : ℝ) {f : ℝ → ℝ}
    (hf : Function.Periodic f l) (hf1 : ContDiff ℝ 1 f) (φ : TorusTestFun l c) :
    shiftedActionH1FDeriv l c hL hL_bd dt dx (uTorusH1 l c hc hf hf1) (φ.toSpaceTimeH1 l c) =
      ∫ p : SpaceTimeTorus l c,
        liftedTravellingWave l c hc (periodic_shadowTWResidualScalar (L_d := L_d) (dt := dt)
          (dx := dx) (c := c) hf) p *
          liftTorusFun l c φ.toFun φ.periodic_fst φ.periodic_snd p ∂spaceTimeHaar l c := by
  rw [shiftedActionH1FDeriv_apply, h1ValCLM_uTorusH1, TorusTestFun.h1ValCLM_toSpaceTimeH1,
    shiftedActionL2FDeriv_travellingWaveL2_apply l c hc hL hL_bd dt dx hf hf1]
  refine integral_congr_ae ?_
  filter_upwards [φ.coeFn_valL2 l c] with p hp; rw [hp]

/-- **Palais Equivalence on `SpaceTimeH1 l c` for General Bounded-Gradient $C^2$ Lagrangians.**
For `L_d : ℝ × ℝ × ℝ → ℝ` with `ContDiff ℝ 2 L_d` and globally bounded Fréchet derivative, and
`f : ℝ → ℝ` `l`-periodic with `ContDiff ℝ 2 f`, `uTorusH1 l c hc hf (hf2.of_le one_le_two)` is a
critical point of `shiftedActionH1 l c L_d dt dx` on `SpaceTimeH1 l c` if and only if
`shadowTWResidualScalar L_d dt dx c f ξ = 0` for all `ξ : ℝ`. -/
theorem critical_shiftedActionH1_uTorusH1_iff_shadowTWResidualScalar (l c dt dx : ℝ) (hc : c ≠ 0)
    [Fact (0 < l)] [Fact (0 < l / |c|)] {L_d : ℝ × ℝ × ℝ → ℝ} (hL2 : ContDiff ℝ 2 L_d)
    (hL_bd : ∃ C : ℝ, ∀ p, ‖fderiv ℝ L_d p‖ ≤ C) {f : ℝ → ℝ}
    (hf : Function.Periodic f l) (hf2 : ContDiff ℝ 2 f) :
    HasFDerivAt (shiftedActionH1 l c L_d dt dx) (0 : SpaceTimeH1 l c →L[ℝ] ℝ)
        (uTorusH1 l c hc hf (hf2.of_le one_le_two)) ↔
      ∀ ξ : ℝ, shadowTWResidualScalar L_d dt dx c f ξ = 0 := by
  have hL1 : ContDiff ℝ 1 L_d := hL2.of_le one_le_two
  have hf1 : ContDiff ℝ 1 f := hf2.of_le one_le_two
  let U := uTorusH1 l c hc hf hf1
  have hfd := hasFDerivAt_shiftedActionH1 l c hL1 hL_bd dt dx U
  refine ⟨fun hzero ξ₀ ↦ ?_, fun hsol ↦ ?_⟩
  · have hfderiv_eq : shiftedActionH1FDeriv l c hL1 hL_bd dt dx U = 0 := hfd.unique hzero
    have hr_per := periodic_shadowTWResidualScalar (L_d := L_d) (dt := dt) (dx := dx) (c := c) hf
    have hr1 := contDiff_shadowTWResidualScalar hL2 dt dx c hf2
    let φ := TorusTestFun.ofPeriodic1D l c hc hr_per hr1
    have htest := fderiv_shiftedActionH1_uTorusH1_testFun l c hc hL1 hL_bd dt dx hf hf1 φ
    rw [hfderiv_eq, zero_apply] at htest
    let R := liftedTravellingWave l c hc hr_per
    have hR_cont : Continuous R := continuous_liftedTravellingWave l c hc hr_per hr1.continuous
    have hφ_eq : liftTorusFun l c φ.toFun φ.periodic_fst φ.periodic_snd = R := by
      ext ⟨t, x⟩
      induction t using QuotientAddGroup.induction_on with | H t =>
      induction x using QuotientAddGroup.induction_on with | H x => rfl
    rw [hφ_eq] at htest
    have hR2_int : Integrable (fun p ↦ R p * R p) (spaceTimeHaar l c) :=
      (hR_cont.mul hR_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hae0 : (fun p ↦ R p * R p) =ᵐ[spaceTimeHaar l c] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun p ↦ mul_self_nonneg (R p)) hR2_int).mp htest.symm
    have hopen : Measure.IsOpenPosMeasure (spaceTimeHaar l c) := inferInstance
    have hall0 : (fun p ↦ R p * R p) = fun _ ↦ (0 : ℝ) :=
      Measure.eq_of_ae_eq hae0 (hR_cont.mul hR_cont) continuous_const
    have hpt0 := congrFun hall0 (((0 : ℝ) : AddCircle (l / |c|)), (ξ₀ : AddCircle l))
    simp only [R, liftedTravellingWave_mk, mul_zero, sub_zero] at hpt0
    exact mul_self_eq_zero.mp hpt0
  · refine hfd.congr_fderiv ?_
    ext V
    rw [shiftedActionH1FDeriv_apply, h1ValCLM_uTorusH1,
      shiftedActionL2FDeriv_travellingWaveL2_apply l c hc hL1 hL_bd dt dx hf hf1, zero_apply]
    have hzero_integrand : (fun p : SpaceTimeTorus l c ↦
        liftedTravellingWave l c hc (periodic_shadowTWResidualScalar (L_d := L_d) (dt := dt)
          (dx := dx) (c := c) hf) p * (h1ValCLM l c V) p) = fun _ ↦ (0 : ℝ) := by
      ext ⟨t, x⟩
      induction t using QuotientAddGroup.induction_on with | H t =>
      induction x using QuotientAddGroup.induction_on with | H x =>
        change shadowTWResidualScalar L_d dt dx c f (x - c * t) * (h1ValCLM l c V) (↑t, ↑x) = 0
        rw [hsol, zero_mul]
    rw [hzero_integrand, integral_zero]

/-- **Symmetric Criticality Corollary on `twFixedSubspaceH1 l c`.** Criticality of
`shiftedActionH1 l c L_d dt dx` restricted to `twFixedSubspaceH1 l c` at
`U = uTorusH1 l c hc hf (hf2.of_le one_le_two)` is equivalent to the shadow travelling wave
functional equation `∀ ξ, shadowTWResidualScalar L_d dt dx c f ξ = 0`. -/
theorem critical_twFixedSubspaceH1_uTorusH1_iff_shadowTWResidualScalar (l c dt dx : ℝ) (hc : c ≠ 0)
    [Fact (0 < l)] [Fact (0 < l / |c|)] {L_d : ℝ × ℝ × ℝ → ℝ} (hL2 : ContDiff ℝ 2 L_d)
    (hL_bd : ∃ C : ℝ, ∀ p, ‖fderiv ℝ L_d p‖ ≤ C) {f : ℝ → ℝ}
    (hf : Function.Periodic f l) (hf2 : ContDiff ℝ 2 f) :
    (shiftedActionH1FDeriv l c (hL2.of_le one_le_two) hL_bd dt dx
        (uTorusH1 l c hc hf (hf2.of_le one_le_two))).comp (twFixedSubspaceH1 l c).subtypeL = 0 ↔
      ∀ ξ : ℝ, shadowTWResidualScalar L_d dt dx c f ξ = 0 := by
  let U := uTorusH1 l c hc hf (hf2.of_le one_le_two)
  have hfd := hasFDerivAt_shiftedActionH1 l c (hL2.of_le one_le_two) hL_bd dt dx U
  rw [← palais_symmetricCriticality_shiftedActionH1 l c L_d dt dx
      (uTorusH1_mem_twFixedSubspaceH1 l c hc hf (hf2.of_le one_le_two)) hfd,
    ← critical_shiftedActionH1_uTorusH1_iff_shadowTWResidualScalar l c dt dx hc hL2 hL_bd hf hf2]
  exact ⟨fun h0 ↦ h0 ▸ hfd, fun hcrit ↦ hfd.unique hcrit⟩

end PalaisEquivalence

/-! ### Section 4: Concrete Non-Degenerate Bounded-Gradient `C^2` Nonlinear Witness -/

section NonlinearWitness

/-- Smooth bounded-gradient nonlinear discrete Lagrangian
`L_d(a, b, c) = cos(b - a) - cos(c - a)`. -/
noncomputable def trigCoupledLagrangian (p : ℝ × ℝ × ℝ) : ℝ :=
  Real.cos (p.2.1 - p.1) - Real.cos (p.2.2 - p.1)

private lemma hasFDerivAt_trigCoupledLagrangian (p : ℝ × ℝ × ℝ) :
    HasFDerivAt trigCoupledLagrangian
      ((-Real.sin (p.2.1 - p.1)) •
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) -
            ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) +
        Real.sin (p.2.2 - p.1) •
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) -
            ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) p := by
  have ha : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
    hasFDerivAt_fst
  have hb : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_fst.comp p hasFDerivAt_snd
  have hc : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_snd.comp p hasFDerivAt_snd
  refine (((Real.hasDerivAt_cos (p.2.1 - p.1)).comp_hasFDerivAt p (hb.sub ha)).sub
    ((Real.hasDerivAt_cos (p.2.2 - p.1)).comp_hasFDerivAt p (hc.sub ha))).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨va, vb, vc⟩ ↦ ?_
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-- **Joint Non-Degenerate Bounded-Gradient $C^2$ Nonlinear Witness.** The smooth nonlinear
discrete Lagrangian `trigCoupledLagrangian (a, b, c) = cos(b - a) - cos(c - a)` has $C^2$
regularity, globally bounded Fréchet derivative (`‖fderiv ℝ L_d p‖ ≤ 4`), and admits the
nonzero non-constant travelling wave `U = uTorusH1 1 1 ...` (`f(ξ) = sin(2πξ)`, `c = 1`, `l = 1`,
`dt = 1/4`, `dx = 1/4`) in `twFixedSubspaceH1 1 1` as a genuine Palais critical point satisfying
`shadowTWResidualScalar L_d (1/4) (1/4) 1 f ξ = 0` for all `ξ : ℝ`, while `U ≠ 0` and
`fderiv ℝ trigCoupledLagrangian` is non-constant (confirming nonlinearity). -/
theorem exists_palais_H1_general_nonlinear_witness :
    ∃ (L_d : ℝ × ℝ × ℝ → ℝ) (_ : ContDiff ℝ 2 L_d)
      (_ : ∃ C : ℝ, ∀ p, ‖fderiv ℝ L_d p‖ ≤ C)
      (l c dt dx : ℝ) (hc : c ≠ 0) (_ : Fact (0 < l)) (_ : Fact (0 < l / |c|))
      (f : ℝ → ℝ) (hf : Function.Periodic f l) (hf2 : ContDiff ℝ 2 f),
      uTorusH1 l c hc hf (hf2.of_le one_le_two) ≠ 0 ∧
      uTorusH1 l c hc hf (hf2.of_le one_le_two) ∈ twFixedSubspaceH1 l c ∧
      HasFDerivAt (shiftedActionH1 l c L_d dt dx) (0 : SpaceTimeH1 l c →L[ℝ] ℝ)
        (uTorusH1 l c hc hf (hf2.of_le one_le_two)) ∧
      (∀ ξ : ℝ, shadowTWResidualScalar L_d dt dx c f ξ = 0) ∧
      fderiv ℝ L_d (0, 0, 0) ≠ fderiv ℝ L_d (0, Real.pi / 2, 0) := by
  have hL2 : ContDiff ℝ 2 trigCoupledLagrangian := by unfold trigCoupledLagrangian; fun_prop
  have hL_bd : ∃ C : ℝ, ∀ p, ‖fderiv ℝ trigCoupledLagrangian p‖ ≤ C := by
    refine ⟨4, fun p ↦ ?_⟩
    rw [(hasFDerivAt_trigCoupledLagrangian p).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun ⟨va, vb, vc⟩ ↦ ?_
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Real.norm_eq_abs]
    have hva : |va| ≤ ‖(va, vb, vc)‖ := by
      simp only [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
    have hvb : |vb| ≤ ‖(va, vb, vc)‖ := by
      simp only [Prod.norm_def, Real.norm_eq_abs]; exact (le_max_left _ _).trans (le_max_right _ _)
    have hvc : |vc| ≤ ‖(va, vb, vc)‖ := by
      simp only [Prod.norm_def, Real.norm_eq_abs]; exact (le_max_right _ _).trans (le_max_right _ _)
    calc |-Real.sin (p.2.1 - p.1) * (vb - va) + Real.sin (p.2.2 - p.1) * (vc - va)|
        ≤ |-Real.sin (p.2.1 - p.1)| * |vb - va| + |Real.sin (p.2.2 - p.1)| * |vc - va| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ 1 * (|vb| + |va|) + 1 * (|vc| + |va|) := by
          rw [abs_neg]
          exact add_le_add
            (mul_le_mul (Real.abs_sin_le_one _) (abs_sub _ _) (abs_nonneg _) zero_le_one)
            (mul_le_mul (Real.abs_sin_le_one _) (abs_sub _ _) (abs_nonneg _) zero_le_one)
      _ ≤ 4 * ‖(va, vb, vc)‖ := by linarith
  let f : ℝ → ℝ := fun ξ ↦ Real.sin (2 * Real.pi * ξ)
  have hf : Function.Periodic f 1 := fun ξ ↦ by
    simp only [f]
    rw [show 2 * Real.pi * (ξ + 1) = 2 * Real.pi * ξ + 2 * Real.pi by ring, Real.sin_add_two_pi]
  have hf2 : ContDiff ℝ 2 f := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hd1 : ∀ a b c : ℝ, deriv (fun u : ℝ ↦ trigCoupledLagrangian (u, b, c)) a =
      Real.sin (b - a) - Real.sin (c - a) := fun a b c ↦ by
    have hfd := (hasFDerivAt_trigCoupledLagrangian (a, b, c)).comp_hasDerivAt a
      ((hasDerivAt_id' a).prodMk ((hasDerivAt_const a b).prodMk (hasDerivAt_const a c)))
    exact (hfd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).deriv.trans (by
      simp; ring)
  have hd2 : ∀ a b c : ℝ, deriv (fun u : ℝ ↦ trigCoupledLagrangian (a, u, c)) b =
      -Real.sin (b - a) := fun a b c ↦ by
    have hfd := (hasFDerivAt_trigCoupledLagrangian (a, b, c)).comp_hasDerivAt b
      ((hasDerivAt_const b a).prodMk ((hasDerivAt_id' b).prodMk (hasDerivAt_const b c)))
    exact (hfd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).deriv.trans (by
      simp)
  have hd3 : ∀ a b c : ℝ, deriv (fun u : ℝ ↦ trigCoupledLagrangian (a, b, u)) c =
      Real.sin (c - a) := fun a b c ↦ by
    have hfd := (hasFDerivAt_trigCoupledLagrangian (a, b, c)).comp_hasDerivAt c
      ((hasDerivAt_const c a).prodMk ((hasDerivAt_const c b).prodMk (hasDerivAt_id' c)))
    exact (hfd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).deriv.trans (by
      simp)
  have hsol : ∀ ξ : ℝ,
      shadowTWResidualScalar trigCoupledLagrangian (1 / 4) (1 / 4) 1 f ξ = 0 := by
    intro ξ
    rw [shadowTWResidualScalar_def, hd1, hd2, hd3]
    simp only [one_mul]
    rw [show f ξ - f (ξ + 1 / 4) = -(f (ξ + 1 / 4) - f ξ) by ring,
      show f ξ - f (ξ - 1 / 4) = -(f (ξ - 1 / 4) - f ξ) by ring,
      Real.sin_neg, Real.sin_neg]
    ring
  have hnonlin : fderiv ℝ trigCoupledLagrangian (0, 0, 0) ≠
      fderiv ℝ trigCoupledLagrangian (0, Real.pi / 2, 0) := by
    intro heq
    have hval := DFunLike.congr_fun heq ((0 : ℝ), (1 : ℝ), (0 : ℝ))
    rw [(hasFDerivAt_trigCoupledLagrangian (0, 0, 0)).fderiv,
      (hasFDerivAt_trigCoupledLagrangian (0, Real.pi / 2, 0)).fderiv] at hval
    simp [Real.sin_pi_div_two] at hval
  have hfact1 : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hfactc : Fact (0 < (1 : ℝ) / |(1 : ℝ)|) := ⟨by norm_num⟩
  have hne0 : uTorusH1 1 1 one_ne_zero hf (hf2.of_le one_le_two) ≠ 0 := by
    intro hzero
    have hval0 : travellingWaveL2 1 1 one_ne_zero hf (hf2.of_le one_le_two).continuous = 0 := by
      have h := congrArg (h1ValCLM 1 1) hzero
      rwa [h1ValCLM_uTorusH1, map_zero] at h
    have hae0 : liftedTravellingWave 1 1 one_ne_zero hf =ᵐ[spaceTimeHaar 1 1]
        (fun _ : SpaceTimeTorus 1 1 ↦ (0 : ℝ)) := by
      filter_upwards [coeFn_travellingWaveL2 1 1 one_ne_zero hf (hf2.of_le one_le_two).continuous,
        Lp.coeFn_zero ℝ 2 (spaceTimeHaar 1 1)] with p hp1 hp2
      rw [← hp1, hval0]; exact hp2
    have hall0 := Measure.eq_of_ae_eq hae0
      (continuous_liftedTravellingWave 1 1 one_ne_zero hf (hf2.of_le one_le_two).continuous)
      continuous_const
    have hpt := congrFun hall0
      (((0 : ℝ) : AddCircle (1 / |(1 : ℝ)|)), ((1 / 4 : ℝ) : AddCircle (1 : ℝ)))
    rw [liftedTravellingWave_mk] at hpt
    simp only [f, one_mul, sub_zero, show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring,
      Real.sin_pi_div_two] at hpt
    exact one_ne_zero hpt
  refine ⟨trigCoupledLagrangian, hL2, hL_bd, 1, 1, 1 / 4, 1 / 4, one_ne_zero, hfact1, hfactc,
    f, hf, hf2, hne0,
    uTorusH1_mem_twFixedSubspaceH1 1 1 one_ne_zero hf (hf2.of_le one_le_two),
    (critical_shiftedActionH1_uTorusH1_iff_shadowTWResidualScalar 1 1 (1 / 4) (1 / 4) one_ne_zero
      hL2 hL_bd hf hf2).mpr hsol,
    hsol, hnonlin⟩

end NonlinearWitness

end Papers.arxiv_2302_08232
