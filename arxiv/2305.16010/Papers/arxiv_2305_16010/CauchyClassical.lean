module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, "On the solution of the
   Kolmogorov-Feller equation arising in the model of biological evolution", arXiv:2305.16010
   (v2), https://arxiv.org/abs/2305.16010v2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16010.CauchyProblem

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Classical PDE Solvability of the Cauchy Problem

This module formalizes classical solvability (`solvesKF_cauchySol`) of the Kolmogorov–Feller
equation Eq. (1) by the integral representation `cauchySol p φ` for every initial
datum `φ ∈ C^1([0, ∞)) ∩ L^1(0, ∞)` from Olga S. Rozanova, *"On the solution of the
Kolmogorov-Feller equation arising in the model of biological evolution"*, `arXiv:2305.16010v2`
(`Vestnik_eng.tex`, lines 135–163), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2305_16010.solvesKF_cauchySol`: classical solvability of `solvesKF p` by
  `cauchySol p φ` for every `φ` with `ContDiffOn ℝ 1 φ (Ici 0)` and `IntegrableOn φ (Ioi 0)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_16010

open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped Real ENNReal ContDiff Interval

private lemma phi_ext_exists {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Ici 0)) :
    ∃ φe : ℝ → ℝ, ContDiff ℝ 1 φe ∧ EqOn φe φ (Ici 0) ∧
      EqOn (deriv φe) (derivWithin φ (Ici 0)) (Ici 0) := by
  let φ' : ℝ → ℝ := derivWithin φ (Ici 0)
  let φe : ℝ → ℝ := fun y ↦ if 0 ≤ y then φ y else φ 0 + φ' 0 * y
  let φe' : ℝ → ℝ := fun y ↦ if 0 ≤ y then φ' y else φ' 0
  have hd_within : ∀ y ∈ Ici (0 : ℝ), HasDerivWithinAt φ (φ' y) (Ici 0) y := fun y hy ↦
    (hφ.differentiableOn one_ne_zero y hy).hasDerivWithinAt
  have hderiv_e : ∀ y : ℝ, HasDerivAt φe (φe' y) y := by
    intro y; rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
    · have hev : φe =ᶠ[𝓝 y] fun z ↦ φ 0 + φ' 0 * z := by
        filter_upwards [isOpen_Iio.mem_nhds hy_neg] with z (hz : z < 0)
        dsimp only [φe]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hz)]
      dsimp only [φe']; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy_neg)]
      exact (by simpa using ((hasDerivAt_id y).const_mul (φ' 0)).const_add (φ 0) :
        HasDerivAt (fun z : ℝ ↦ φ 0 + φ' 0 * z) (φ' 0) y).congr_of_eventuallyEq hev
    · have hIci : HasDerivWithinAt φe (φ' 0) (Ici 0) 0 := (hd_within 0 le_rfl).congr
        (fun _ (hz : 0 ≤ _) ↦ by dsimp only [φe]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h])
        (by dsimp only [φe]; rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h])
      have hIic : HasDerivWithinAt φe (φ' 0) (Iic 0) 0 := by
        have hd_lin : HasDerivWithinAt (fun z : ℝ ↦ φ 0 + φ' 0 * z) (φ' 0) (Iic 0) 0 := by
          simpa using (((hasDerivAt_id 0).const_mul (φ' 0)).const_add (φ 0)).hasDerivWithinAt
        refine hd_lin.congr (fun z (hz : z ≤ 0) ↦ ?_) (by
          dsimp only [φe]; rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; ring)
        dsimp only [φe]; rcases eq_or_lt_of_le hz with rfl | hz0
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; ring
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hz0)]
      dsimp only [φe']
      rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, ← hasDerivWithinAt_univ, ← Ici_union_Iic]
      exact hIci.union hIic
    · have hev : φe =ᶠ[𝓝 y] φ := by
        filter_upwards [isOpen_Ioi.mem_nhds hy_pos] with z (hz : 0 < z)
        dsimp only [φe]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hz.le h]
      dsimp only [φe']; rw [ite_eq_left_iff.mpr fun h ↦ absurd hy_pos.le h]
      exact ((hd_within y hy_pos.le).hasDerivAt (Ici_mem_nhds hy_pos)).congr_of_eventuallyEq hev
  have hcont_e' : Continuous φe' := by
    have hc_Ici : ContinuousOn φe' (Ici 0) :=
      (hφ.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).congr fun y (hy : 0 ≤ y) ↦ by
        dsimp only [φe', φ']; rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
    have hc_Iic : ContinuousOn φe' (Iic 0) := continuousOn_const.congr fun y (hy : y ≤ 0) ↦ by
      dsimp only [φe', φ']; rcases eq_or_lt_of_le hy with rfl | hy0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy0)]
    rw [← continuousOn_univ, ← Ici_union_Iic]
    exact hc_Ici.union_of_isClosed hc_Iic isClosed_Ici isClosed_Iic
  exact ⟨φe, contDiff_one_iff_deriv.mpr ⟨fun y ↦ (hderiv_e y).differentiableAt,
    by simpa only [funext fun y ↦ (hderiv_e y).deriv] using hcont_e'⟩,
    fun y (hy : 0 ≤ y) ↦ by dsimp only [φe]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h],
    fun y (hy : 0 ≤ y) ↦ by
      rw [(hderiv_e y).deriv]; dsimp only [φe', φ']; rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]⟩

private lemma hasDerivAt_intervalIntegral_variable_right {F F_u : ℝ → ℝ → ℝ}
    (hF_cont : Continuous (Function.uncurry F)) (hFu_cont : Continuous (Function.uncurry F_u))
    (hF_deriv : ∀ u v : ℝ, HasDerivAt (fun w ↦ F w v) (F_u u v) u) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u ↦ ∫ v in (0 : ℝ)..u, F u v)
      (F x x + ∫ v in (0 : ℝ)..x, F_u x v) x := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  let K : Set (ℝ × ℝ) := Icc (x - 1) (x + 1) ×ˢ Icc 0 x
  have hFu_uc : UniformContinuousOn (Function.uncurry F_u) K :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hFu_cont.continuousOn
  set η₁ : ℝ := ε / (2 * (x + 1))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp hFu_uc η₁
    (div_pos hε (by linarith))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp
    (hF_cont.continuousAt (x := (x, x))) (ε / 2) (half_pos hε)
  filter_upwards [Metric.ball_mem_nhds x (lt_min (lt_min one_pos hδ₁_pos) hδ₂_pos)]
    with u (hu : dist u x < min (min 1 δ₁) δ₂)
  rw [Real.dist_eq] at hu
  have hu_lt1 : |u - x| < 1 := lt_of_lt_of_le hu ((min_le_left _ _).trans (min_le_left _ _))
  have hu_ltδ₁ : |u - x| < δ₁ := lt_of_lt_of_le hu ((min_le_left _ _).trans (min_le_right _ _))
  have hu_ltδ₂ : |u - x| < δ₂ := lt_of_lt_of_le hu (min_le_right _ _)
  have huIcc_le : ∀ w ∈ Set.uIcc x u, |w - x| ≤ |u - x| := fun w hw ↦ by
    rcases le_or_gt x u with hxu | hux
    · rw [Set.uIcc_of_le hxu] at hw
      rw [abs_of_nonneg (sub_nonneg.mpr hw.1), abs_of_nonneg (sub_nonneg.mpr hxu)]; linarith [hw.2]
    · rw [Set.uIcc_of_ge hux.le] at hw
      rw [abs_of_nonpos (sub_nonpos.mpr hw.2), abs_of_nonpos (sub_nonpos.mpr hux.le)]
      linarith [hw.1]
  have hF_int : ∀ r a b : ℝ, IntervalIntegrable (F r) volume a b := fun r a b ↦
    (hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  have hFu_int : IntervalIntegrable (F_u x) volume 0 x :=
    (hFu_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 x
  have hsplit : (∫ v in (0 : ℝ)..u, F u v) - (∫ v in (0 : ℝ)..x, F x v) -
      (u - x) • (F x x + ∫ v in (0 : ℝ)..x, F_u x v) =
      (∫ v in (0 : ℝ)..x, (F u v - F x v - (u - x) * F_u x v)) +
        ∫ v in x..u, (F u v - F x x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hF_int u 0 x) (hF_int u x u),
      smul_eq_mul, mul_add, show (u - x) * F x x = ∫ _ in x..u, F x x by
        rw [intervalIntegral.integral_const, smul_eq_mul],
      show (u - x) * ∫ v in (0 : ℝ)..x, F_u x v = ∫ v in (0 : ℝ)..x, (u - x) * F_u x v by
        rw [intervalIntegral.integral_const_mul],
      intervalIntegral.integral_sub ((hF_int u 0 x).sub (hF_int x 0 x))
        (hFu_int.const_mul (u - x)),
      intervalIntegral.integral_sub (hF_int u 0 x) (hF_int x 0 x),
      intervalIntegral.integral_sub (hF_int u x u) intervalIntegrable_const]; ring
  rw [hsplit, Real.norm_eq_abs, Real.norm_eq_abs]
  have hterm1 : |∫ v in (0 : ℝ)..x, (F u v - F x v - (u - x) * F_u x v)| ≤ (ε / 2) * |u - x| := by
    have hpt : ∀ v ∈ Set.uIoc (0 : ℝ) x, |F u v - F x v - (u - x) * F_u x v| ≤ η₁ * |u - x| := by
      intro v hv; rw [Set.uIoc_of_le hx.le] at hv
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun w ↦ F w v - w * F_u x v) (f' := fun w ↦ F_u w v - F_u x v)
        (fun w _ ↦ ((hF_deriv w v).sub (((hasDerivAt_id w).mul_const (F_u x v)).congr_deriv
          (one_mul _))).hasDerivWithinAt)
        (fun w hw ↦ by
          have hwx := huIcc_le w hw; have h1 := abs_lt.mp (lt_of_le_of_lt hwx hu_lt1)
          have hdist : dist (w, v) (x, v) < δ₁ := by
            rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
            exact lt_of_le_of_lt hwx hu_ltδ₁
          exact (hδ₁ (w, v) ⟨⟨by linarith, by linarith⟩, ⟨hv.1.le, hv.2⟩⟩
            (x, v) ⟨⟨by linarith, by linarith⟩, ⟨hv.1.le, hv.2⟩⟩ hdist).le)
        (convex_uIcc x u) left_mem_uIcc right_mem_uIcc
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      exact le_trans (le_of_eq (congrArg abs (by ring))) hmvt
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun v ↦
      F u v - F x v - (u - x) * F_u x v) (a := 0) (b := x) (C := η₁ * |u - x|)
      (fun v hv ↦ by simpa [Real.norm_eq_abs] using hpt v hv)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hx] at hnorm
    calc |∫ v in (0 : ℝ)..x, (F u v - F x v - (u - x) * F_u x v)| ≤ η₁ * |u - x| * x := hnorm
      _ = (ε / 2) * (x / (x + 1)) * |u - x| := by
          dsimp [η₁]; field_simp [(by positivity : 2 * (x + 1) ≠ 0)]
      _ ≤ (ε / 2) * 1 * |u - x| := by gcongr; exact (div_le_one (by linarith)).mpr (by linarith)
      _ = (ε / 2) * |u - x| := by ring
  have hterm2 : |∫ v in x..u, (F u v - F x x)| ≤ (ε / 2) * |u - x| := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := u)
      (C := ε / 2) fun v hv ↦ by
        have hlt : dist (u, v) (x, x) < δ₂ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          exact max_lt hu_ltδ₂
            (lt_of_le_of_lt (huIcc_le v (Set.uIoc_subset_uIcc hv)) hu_ltδ₂)
        rw [Real.norm_eq_abs, ← Real.dist_eq]; exact (hδ₂ hlt).le
    rwa [Real.norm_eq_abs] at hnorm
  refine (abs_add_le _ _).trans ?_
  calc |∫ v in (0 : ℝ)..x, (F u v - F x v - (u - x) * F_u x v)| + |∫ v in x..u, (F u v - F x x)|
      ≤ (ε / 2) * |u - x| + (ε / 2) * |u - x| := add_le_add hterm1 hterm2
    _ = ε * |u - x| := by ring

private lemma continuousOn_expJumpIntegral (p : KFRates) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) : ContinuousOn (expJumpIntegral p.k f) (Ici 0) := by
  let g : ℝ → ℝ := fun z ↦ f (max 0 z) * Real.exp (p.k * max 0 z)
  have hg : Continuous g :=
    (hf.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left 0 _).mul
      (by fun_prop)
  have hprim : Continuous (fun u : ℝ ↦ ∫ z in (0 : ℝ)..u, g z) :=
    continuous_iff_continuousAt.mpr fun u ↦ (intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable 0 u) (hg.stronglyMeasurableAtFilter volume (𝓝 u))
      hg.continuousAt).continuousAt
  refine ((Continuous.continuousOn (by fun_prop : Continuous fun u ↦ Real.exp (-(p.k * u)))).mul
    hprim.continuousOn).congr fun u hu ↦ ?_
  rw [Pi.mul_apply, expJumpIntegral_def, intervalIntegral.integral_of_le hu, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
  dsimp only [g]; rw [max_eq_right hz.1.le, mul_left_comm, ← Real.exp_add]; congr 2; ring

private lemma integrable_lt_Ioc_prod {x : ℝ} (hx : 0 ≤ x) {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Icc 0 x ×ˢ Icc 0 x)) :
    Integrable (fun q : ℝ × ℝ ↦ if q.1 < q.2 then G q.1 q.2 else 0)
      ((volume.restrict (Ioc 0 x)).prod (volume.restrict (Ioc 0 x))) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hG
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0) ⟨⟨le_rfl, hx⟩, ⟨le_rfl, hx⟩⟩)
  have hG_meas : AEStronglyMeasurable (Function.uncurry G)
      ((volume.restrict (Ioc 0 x)).prod (volume.restrict (Ioc 0 x))) := by
    have hm := (hG.mono (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).aestronglyMeasurable
      (μ := volume.prod volume) (measurableSet_Ioc.prod measurableSet_Ioc)
    rwa [← Measure.prod_restrict] at hm
  have hH_meas : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ if q.1 < q.2 then G q.1 q.2 else 0)
      ((volume.restrict (Ioc 0 x)).prod (volume.restrict (Ioc 0 x))) := by
    refine (hG_meas.indicator (measurableSet_lt measurable_fst measurable_snd)).congr
      (Eventually.of_forall fun q ↦ ?_)
    by_cases hq : q.1 < q.2
    · dsimp only; rw [Set.indicator_of_mem hq, ite_eq_left_iff.mpr fun h ↦ absurd hq h]; rfl
    · dsimp only; rw [Set.indicator_of_notMem hq, ite_eq_right_iff.mpr fun h ↦ absurd h hq]
  refine Integrable.of_bound hH_meas M ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with q hq
  by_cases hlt : q.1 < q.2
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    exact hM q ⟨Ioc_subset_Icc_self hq.1, Ioc_subset_Icc_self hq.2⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]; simpa using hM0

private lemma setIntegral_Ioc_lt_left {x v : ℝ} (hv : v ∈ Ioc 0 x) (f : ℝ → ℝ) :
    ∫ u in Ioc (0 : ℝ) x, (if u < v then f u else 0) = ∫ u in Ioc (0 : ℝ) v, f u := by
  rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr (by simp : volume {u : ℝ | ¬ u ≠ v} = 0)] with u huv
  by_cases huv_lt : u < v
  · by_cases hu0 : 0 < u
    · rw [Set.indicator_of_mem (s := Ioc 0 x) ⟨hu0, huv_lt.le.trans hv.2⟩,
        Set.indicator_of_mem (s := Ioc 0 v) ⟨hu0, huv_lt.le⟩,
        ite_eq_left_iff.mpr fun h ↦ absurd huv_lt h]
    · rw [Set.indicator_of_notMem (s := Ioc 0 x) fun h ↦ hu0 h.1,
        Set.indicator_of_notMem (s := Ioc 0 v) fun h ↦ hu0 h.1]
  · have huv_gt : v < u := lt_of_le_of_ne (not_lt.mp huv_lt) huv.symm
    rw [Set.indicator_of_notMem (s := Ioc 0 v) fun h ↦ (not_le.mpr huv_gt) h.2]
    by_cases hu : u ∈ Ioc (0 : ℝ) x
    · rw [Set.indicator_of_mem hu, ite_eq_right_iff.mpr fun h ↦ absurd h huv_lt]
    · rw [Set.indicator_of_notMem hu]

private lemma setIntegral_Ioc_lt_right {x u : ℝ} (hu : u ∈ Ioc 0 x) (f : ℝ → ℝ) :
    ∫ v in Ioc (0 : ℝ) x, (if u < v then f v else 0) = ∫ v in Ioc u x, f v := by
  rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
  congr 1 with v; by_cases hv : v ∈ Ioc u x
  · rw [Set.indicator_of_mem hv, Set.indicator_of_mem (s := Ioc 0 x) ⟨hu.1.trans hv.1, hv.2⟩,
      ite_eq_left_iff.mpr fun h ↦ absurd hv.1 h]
  · rw [Set.indicator_of_notMem hv]; by_cases hvx : v ∈ Ioc (0 : ℝ) x
    · rw [Set.indicator_of_mem hvx, ite_eq_right_iff.mpr fun huv ↦ absurd ⟨huv, hvx.2⟩ hv]
    · rw [Set.indicator_of_notMem hvx]

private lemma continuousOn_shifted_comp {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Ici 0))
    (x E : ℝ) (hE : 0 ≤ E) : ContinuousOn (fun v ↦ φ ((x - v) * E)) (Icc 0 x) :=
  hφ.comp (Continuous.continuousOn (by fun_prop) :
    ContinuousOn (fun v : ℝ ↦ (x - v) * E) (Icc 0 x))
    fun _ hv ↦ mul_nonneg (sub_nonneg.mpr hv.2) hE

private lemma greenReg_jump_fubini (p : KFRates) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Ici 0))
    {t x : ℝ} (ht : 0 ≤ t) (hx : 0 < x) :
    Real.exp (p.β * t) * ∫ v in Ioc (0 : ℝ) x,
        expJumpIntegral p.k (greenRegKernel p t) v * φ ((x - v) * Real.exp (p.β * t)) =
      expJumpIntegral p.k (cauchySolReg p φ t) x := by
  set E := Real.exp (p.β * t)
  let G : ℝ → ℝ → ℝ := fun u v ↦
    greenRegKernel p t u * Real.exp (-(p.k * (v - u))) * φ ((x - v) * E)
  let H : ℝ × ℝ → ℝ := fun q ↦ if q.1 < q.2 then G q.1 q.2 else 0
  have hG_cont : ContinuousOn (Function.uncurry G) (Icc 0 x ×ˢ Icc 0 x) :=
    (((continuousOn_greenRegKernel_space p ht).comp continuous_fst.continuousOn
      fun _ (hq : _ ∈ Icc 0 x ×ˢ Icc 0 x) ↦ hq.1.1).mul (Continuous.continuousOn (by fun_prop))).mul
      (hφ.comp (Continuous.continuousOn (by fun_prop))
        fun _ (hq : _ ∈ Icc 0 x ×ˢ Icc 0 x) ↦ mul_nonneg (sub_nonneg.mpr hq.2.2)
          (Real.exp_pos _).le)
  let G' : ℝ → ℝ → ℝ := fun u z ↦
    greenRegKernel p t u * Real.exp (-(p.k * (x - z))) * φ (max 0 ((z - u) * E))
  let H' : ℝ × ℝ → ℝ := fun q ↦ if q.1 < q.2 then G' q.1 q.2 else 0
  have hG'_cont : ContinuousOn (Function.uncurry G') (Icc 0 x ×ˢ Icc 0 x) :=
    (((continuousOn_greenRegKernel_space p ht).comp continuous_fst.continuousOn
      fun _ (hq : _ ∈ Icc 0 x ×ˢ Icc 0 x) ↦ hq.1.1).mul (Continuous.continuousOn (by fun_prop))).mul
      ((hφ.comp_continuous (continuous_const.max (by fun_prop))
        fun _ ↦ le_max_left 0 _).continuousOn)
  have hlhs : ∫ v in Ioc (0 : ℝ) x,
      expJumpIntegral p.k (greenRegKernel p t) v * φ ((x - v) * E) =
      ∫ v in Ioc (0 : ℝ) x, ∫ u in Ioc (0 : ℝ) x, H (u, v) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
    rw [expJumpIntegral_def, ← integral_mul_const, ← setIntegral_Ioc_lt_left hv (fun u ↦ G u v)]
  have hmid : (∫ u in Ioc (0 : ℝ) x, ∫ v in Ioc (0 : ℝ) x, H (u, v)) =
      ∫ u in Ioc (0 : ℝ) x, ∫ z in Ioc (0 : ℝ) x, H' (u, z) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [setIntegral_Ioc_lt_right hu (G u), setIntegral_Ioc_lt_right hu (G' u),
      ← intervalIntegral.integral_of_le hu.2, ← intervalIntegral.integral_of_le hu.2]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun z ↦ greenRegKernel p t u * Real.exp (-(p.k * (x - z))) * φ ((z - u) * E))
      (x + u) (a := u) (b := x)
    rw [show x + u - x = u by ring, show x + u - u = x by ring] at hsub
    exact (intervalIntegral.integral_congr fun v _ ↦ by
      dsimp only [G]
      rw [show x - (x + u - v) = v - u by ring, show x + u - v - u = x - v by ring]).trans
      (hsub.trans (intervalIntegral.integral_congr fun z hz ↦ by
        rw [Set.uIcc_of_le hu.2] at hz; dsimp only [G']
        rw [max_eq_right (mul_nonneg (sub_nonneg.mpr hz.1) (Real.exp_pos _).le)]))
  have hrhs : ∫ z in Ioc (0 : ℝ) x, ∫ u in Ioc (0 : ℝ) x, H' (u, z) =
      ∫ z in Ioc (0 : ℝ) x, Real.exp (-(p.k * (x - z))) *
        ∫ u in Ioc (0 : ℝ) z, greenRegKernel p t u * φ ((z - u) * E) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
    rw [setIntegral_Ioc_lt_left hz (fun u ↦ G' u z), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    dsimp only [G']; rw [max_eq_right (mul_nonneg (sub_nonneg.mpr hu.2) (Real.exp_pos _).le)]; ring
  rw [hlhs, (integral_integral_swap (integrable_lt_Ioc_prod hx.le hG_cont)).symm, hmid,
    integral_integral_swap (integrable_lt_Ioc_prod hx.le hG'_cont), hrhs,
    ← integral_const_mul, expJumpIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
  rw [cauchySolReg_eq_exp_mul_conv p φ ht hz.1.le]; dsimp only [E]; ring

private lemma greenRegKernel_abs_le_const (p : KFRates) {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀)
    (ht₁ : t₀ ≤ t₁) :
    ∃ C > 0, ∀ s ∈ Icc t₀ t₁, ∀ u ≥ 0, |greenRegKernel p s u| ≤ C := by
  obtain ⟨C, hC, hbd⟩ := abs_greenRegKernel_le_exp_half p ht₀ ht₁
  exact ⟨C, hC, fun s hs u hu ↦ (hbd s hs u hu).trans (mul_le_of_le_one_right hC.le
    (Real.exp_le_one_iff.mpr (by nlinarith [p.k_pos])))⟩

private lemma deriv_greenRegKernel_time_abs_le_const (p : KFRates) {t₀ t₁ : ℝ}
    (ht₀ : 0 < t₀) (ht₁ : t₀ ≤ t₁) :
    ∃ C > 0, ∀ s ∈ Icc t₀ t₁, ∀ u ≥ 0, |deriv (fun r ↦ greenRegKernel p r u) s| ≤ C := by
  obtain ⟨C, hC, hbd⟩ := abs_deriv_greenRegKernel_time_le_exp_half p ht₀ ht₁
  exact ⟨C, hC, fun s hs u hu ↦ (hbd s hs u hu).trans (mul_le_of_le_one_right hC.le
    (Real.exp_le_one_iff.mpr (by nlinarith [p.k_pos])))⟩

private lemma deriv_greenRegKernel_space_abs_le_const (p : KFRates) {t : ℝ} (ht : 0 ≤ t) :
    ∃ C > 0, ∀ u > 0, |deriv (greenRegKernel p t) u| ≤ C := by
  obtain ⟨C, hC, hbd⟩ := abs_deriv_greenRegKernel_space_le_exp_half p ht le_rfl
  exact ⟨C, hC, fun u hu ↦ (hbd t ⟨le_rfl, le_rfl⟩ u hu).trans (mul_le_of_le_one_right hC.le
    (Real.exp_le_one_iff.mpr (by nlinarith [p.k_pos])))⟩

private lemma tendsto_slope_nat_right {f : ℝ → ℝ} {a d : ℝ} (hd : HasDerivAt f d a) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (f (a + 1 / ((n : ℝ) + 1)) - f a)) atTop (𝓝 d) := by
  have hseq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n ↦ mem_Ioi.mpr (by positivity)⟩
  refine (hd.tendsto_slope_zero_right.comp hseq).congr' (Eventually.of_forall fun n ↦ ?_)
  simp only [Function.comp_apply, smul_eq_mul, inv_div, div_one]

private lemma aesm_of_slope_tendsto {x : ℝ} (hx : 0 ≤ x) (D : ℕ → ℝ → ℝ) (f' : ℝ → ℝ)
    (hD : ∀ n : ℕ, ContinuousOn (D n) (Icc 0 x))
    (hlim : ∀ᵐ v ∂(volume.restrict (Set.uIoc 0 x)),
      Tendsto (fun n ↦ D n v) atTop (𝓝 (f' v))) :
    AEStronglyMeasurable f' (volume.restrict (Set.uIoc 0 x)) := by
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ ?_) hlim
  refine ((hD n).mono ?_).aestronglyMeasurable measurableSet_uIoc
  rw [Set.uIoc_of_le hx]; exact Ioc_subset_Icc_self

private lemma intervalIntegrable_deriv_greenRegKernel_time_mul (p : KFRates) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Ici 0)) {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    IntervalIntegrable (fun v ↦ deriv (fun s ↦ greenRegKernel p s v) t *
      φ ((x - v) * Real.exp (p.β * t))) volume 0 x := by
  set E := Real.exp (p.β * t)
  let D : ℕ → ℝ → ℝ := fun n v ↦ ((n : ℝ) + 1) *
    (greenRegKernel p (t + 1 / ((n : ℝ) + 1)) v - greenRegKernel p t v) * φ ((x - v) * E)
  have hm := aesm_of_slope_tendsto hx D (fun v ↦ deriv (fun s ↦ greenRegKernel p s v) t *
      φ ((x - v) * E)) (fun n ↦ ((((continuousOn_greenRegKernel_space p (by positivity)).mono
        Icc_subset_Ici_self).sub ((continuousOn_greenRegKernel_space p ht.le).mono
        Icc_subset_Ici_self)).const_mul ((n : ℝ) + 1)).mul
        (continuousOn_shifted_comp hφ x E (Real.exp_pos _).le)) (by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
    rw [Set.uIoc_of_le hx] at hv
    exact (tendsto_slope_nat_right (hasDerivAt_greenRegKernel_time p ht
      hv.1.le).differentiableAt.hasDerivAt).mul_const _)
  obtain ⟨Ct, hCt, hbdt⟩ := deriv_greenRegKernel_time_abs_le_const p ht le_rfl
  obtain ⟨Mφ, hMφ⟩ := (isCompact_Icc (a := 0) (b := x)).exists_bound_of_continuousOn
    (continuousOn_shifted_comp hφ x E (Real.exp_pos _).le)
  rw [intervalIntegrable_iff]
  refine Integrable.mono' (integrableOn_const (C := Ct * Mφ) (hs := by
    rw [Set.uIoc_of_le hx]; exact measure_Ioc_lt_top.ne)) hm ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
  rw [Set.uIoc_of_le hx] at hv; rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hbdt t ⟨le_rfl, le_rfl⟩ v hv.1.le)
    (by simpa [Real.norm_eq_abs] using hMφ v ⟨hv.1.le, hv.2⟩) (abs_nonneg _) hCt.le

private lemma hasDerivAt_cauchySolReg_time (p : KFRates) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Ici 0)) {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun s ↦ cauchySolReg p φ s x)
      (p.β * cauchySolReg p φ t x +
        (Real.exp (p.β * t) * ∫ v in (0 : ℝ)..x,
          deriv (fun s ↦ greenRegKernel p s v) t * φ ((x - v) * Real.exp (p.β * t))) +
        Real.exp (p.β * t) * ∫ v in (0 : ℝ)..x,
          greenRegKernel p t v * (p.β * (x - v) * Real.exp (p.β * t) *
            derivWithin φ (Ici 0) ((x - v) * Real.exp (p.β * t)))) t := by
  let φ' : ℝ → ℝ := derivWithin φ (Ici 0)
  let F : ℝ → ℝ → ℝ := fun s z ↦ greenRegKernel p s (x - z) * φ (z * Real.exp (p.β * s))
  let F' : ℝ → ℝ → ℝ := fun s z ↦
    deriv (fun r ↦ greenRegKernel p r (x - z)) s * φ (z * Real.exp (p.β * s)) +
      greenRegKernel p s (x - z) *
        (p.β * z * Real.exp (p.β * s) * φ' (z * Real.exp (p.β * s)))
  have hball_pos : ∀ {s}, s ∈ Metric.ball t (t / 2) → 0 < s := fun {s} hs ↦ by
    have := (abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hs)).1; linarith
  have hF_cont : ∀ {s}, 0 ≤ s → ContinuousOn (F s) (Icc 0 x) := fun {s} hs ↦
    ((continuousOn_greenRegKernel_space p hs).comp
      (Continuous.continuousOn (by fun_prop) : ContinuousOn (fun z : ℝ ↦ x - z) (Icc 0 x))
      fun _ hz ↦ sub_nonneg.mpr hz.2).mul (hφ.continuousOn.comp
        (Continuous.continuousOn (by fun_prop) :
          ContinuousOn (fun z : ℝ ↦ z * Real.exp (p.β * s)) (Icc 0 x))
        fun _ hz ↦ mul_nonneg hz.1 (Real.exp_pos _).le)
  have hF_diff : ∀ z ∈ Set.uIoc (0 : ℝ) x, ∀ s ∈ Metric.ball t (t / 2),
      HasDerivAt (fun r ↦ F r z) (F' s z) s := fun z hz s hs ↦ by
    rw [Set.uIoc_of_le hx.le] at hz
    have hd_g := (hasDerivAt_greenRegKernel_time p (hball_pos hs)
      (sub_nonneg.mpr hz.2)).differentiableAt.hasDerivAt
    have hd_φ := (hφ.differentiableOn one_ne_zero (z * Real.exp (p.β * s))
      (mul_pos hz.1 (Real.exp_pos _)).le).hasDerivWithinAt.hasDerivAt
      (Ici_mem_nhds (mul_pos hz.1 (Real.exp_pos _)))
    have hd_arg : HasDerivAt (fun r ↦ z * Real.exp (p.β * r))
        (p.β * z * Real.exp (p.β * s)) s := by
      have h0 : HasDerivAt (fun r ↦ p.β * r) p.β s := by simpa using (hasDerivAt_id s).const_mul p.β
      simpa using (h0.exp.const_mul z).congr_deriv (by ring)
    exact (hd_g.mul (hd_φ.comp s hd_arg)).congr_deriv
      (by dsimp only [F', Function.comp_apply]; ring)
  have hF'_meas : AEStronglyMeasurable (F' t) (volume.restrict (Set.uIoc 0 x)) :=
    aesm_of_slope_tendsto hx.le (fun n z ↦ ((n : ℝ) + 1) * (F (t + 1 / ((n : ℝ) + 1)) z - F t z))
      (F' t) (fun n ↦ (((hF_cont (by positivity)).sub (hF_cont ht.le)).const_mul ((n : ℝ) + 1)))
      (by filter_upwards [ae_restrict_mem measurableSet_uIoc] with z hz
          exact tendsto_slope_nat_right (hF_diff z hz t (Metric.mem_ball_self (half_pos ht))))
  obtain ⟨C₀, _, hbd₀⟩ := greenRegKernel_abs_le_const p (half_pos ht).le
    (by linarith : t / 2 ≤ 3 * t / 2)
  obtain ⟨C₁, _, hbd₁⟩ := deriv_greenRegKernel_time_abs_le_const p (half_pos ht)
    (by linarith : t / 2 ≤ 3 * t / 2)
  set Ymax : ℝ := x * Real.exp (p.β * (3 * t / 2))
  have hYmax : 0 ≤ Ymax := mul_nonneg hx.le (Real.exp_pos _).le
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := 0) (b := Ymax)).exists_bound_of_continuousOn
    (hφ.continuousOn.mono fun _ h ↦ h.1)
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := 0) (b := Ymax)).exists_bound_of_continuousOn
    ((hφ.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono fun _ h ↦ h.1)
  have hd_int := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F)
    (F' := F') (a := 0) (b := x) (bound := fun _ ↦ C₁ * M₀ + C₀ * (p.β * Ymax * M₁))
    (Metric.ball_mem_nhds t (half_pos ht))
    (eventually_of_mem (Metric.ball_mem_nhds t (half_pos ht)) fun s hs ↦
      ((hF_cont (hball_pos hs).le).mono (by rw [Set.uIoc_of_le hx.le]; exact Ioc_subset_Icc_self)
        ).aestronglyMeasurable measurableSet_uIoc)
    ((hF_cont ht.le).intervalIntegrable_of_Icc hx.le) hF'_meas
    (Eventually.of_forall fun z hz s hs ↦ by
      rw [Set.uIoc_of_le hx.le] at hz
      have habs := abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hs)
      have hs_mem : s ∈ Icc (t / 2) (3 * t / 2) := ⟨by linarith, by linarith⟩
      have harg_mem : z * Real.exp (p.β * s) ∈ Icc 0 Ymax := ⟨mul_nonneg hz.1.le
        (Real.exp_pos _).le, mul_le_mul hz.2 (Real.exp_le_exp.mpr
        (by nlinarith [p.β_pos, hs_mem.2])) (Real.exp_pos _).le hx.le⟩
      have hg0 := hbd₀ s hs_mem (x - z) (sub_nonneg.mpr hz.2)
      have hg1 := hbd₁ s hs_mem (x - z) (sub_nonneg.mpr hz.2)
      have hφ0 : |φ (z * Real.exp (p.β * s))| ≤ M₀ := by
        simpa [Real.norm_eq_abs] using hM₀ _ harg_mem
      have hφ1 : |φ' (z * Real.exp (p.β * s))| ≤ M₁ := by
        simpa [Real.norm_eq_abs] using hM₁ _ harg_mem
      have hrate_le : |p.β * z * Real.exp (p.β * s)| ≤ p.β * Ymax := by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg p.β_pos.le hz.1.le) (Real.exp_pos _).le),
          mul_assoc]
        exact mul_le_mul_of_nonneg_left harg_mem.2 p.β_pos.le
      have hpβY : 0 ≤ p.β * Ymax := mul_nonneg p.β_pos.le hYmax
      dsimp only [F']; rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_mul]
      calc |deriv (fun r ↦ greenRegKernel p r (x - z)) s| * |φ (z * Real.exp (p.β * s))| +
            |greenRegKernel p s (x - z)| * (|p.β * z * Real.exp (p.β * s)| *
              |φ' (z * Real.exp (p.β * s))|)
          ≤ C₁ * M₀ + C₀ * (p.β * Ymax * M₁) := by gcongr)
    intervalIntegrable_const (Eventually.of_forall hF_diff)).2
  have hexp_d : HasDerivAt (fun s ↦ Real.exp (p.β * s)) (p.β * Real.exp (p.β * t)) t := by
    have h0 : HasDerivAt (fun s ↦ p.β * s) p.β t := by simpa using (hasDerivAt_id t).const_mul p.β
    simpa [mul_comm] using h0.exp
  have hev_sol : (fun s ↦ cauchySolReg p φ s x) =ᶠ[𝓝 t]
      fun s ↦ Real.exp (p.β * s) * ∫ z in (0 : ℝ)..x, F s z := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s (hs : 0 < s)
    rw [cauchySolReg_eq_exp_mul_conv p φ hs.le hx.le, ← intervalIntegral.integral_of_le hx.le]
    congr 1
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun z ↦ greenRegKernel p s (x - z) * φ (z * Real.exp (p.β * s))) x (a := 0) (b := x)
    rw [sub_self, sub_zero] at hsub
    exact (intervalIntegral.integral_congr fun v _ ↦ by rw [sub_sub_cancel]).trans hsub
  have hsplit_F' : ∫ z in (0 : ℝ)..x, F' t z =
      (∫ v in (0 : ℝ)..x,
        deriv (fun s ↦ greenRegKernel p s v) t * φ ((x - v) * Real.exp (p.β * t))) +
      ∫ v in (0 : ℝ)..x, greenRegKernel p t v * (p.β * (x - v) * Real.exp (p.β * t) *
        derivWithin φ (Ici 0) ((x - v) * Real.exp (p.β * t))) := by
    have h1 : IntervalIntegrable (fun z ↦ deriv (fun r ↦ greenRegKernel p r (x - z)) t *
        φ (z * Real.exp (p.β * t))) volume 0 x := by
      have hi := (intervalIntegrable_deriv_greenRegKernel_time_mul p hφ.continuousOn ht
        hx.le).comp_sub_left x
      rw [sub_self, sub_zero] at hi; simpa only [sub_sub_cancel] using hi.symm
    have h2 : IntervalIntegrable (fun z ↦ greenRegKernel p t (x - z) *
        (p.β * z * Real.exp (p.β * t) * φ' (z * Real.exp (p.β * t)))) volume 0 x :=
      (((continuousOn_greenRegKernel_space p ht.le).comp
        (Continuous.continuousOn (by fun_prop) : ContinuousOn (fun z : ℝ ↦ x - z) (Icc 0 x))
        fun _ hz ↦ sub_nonneg.mpr hz.2).mul ((Continuous.continuousOn (by fun_prop)).mul
        ((hφ.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).comp
          (Continuous.continuousOn (by fun_prop) :
            ContinuousOn (fun z : ℝ ↦ z * Real.exp (p.β * t)) (Icc 0 x))
          fun _ hz ↦ mul_nonneg hz.1 (Real.exp_pos _).le))).intervalIntegrable_of_Icc hx.le
    rw [show (fun z ↦ F' t z) = _ from rfl, intervalIntegral.integral_add h1 h2]
    have hsub1 := intervalIntegral.integral_comp_sub_left
      (fun v ↦ deriv (fun s ↦ greenRegKernel p s v) t * φ ((x - v) * Real.exp (p.β * t)))
      x (a := 0) (b := x)
    have hsub2 := intervalIntegral.integral_comp_sub_left
      (fun v ↦ greenRegKernel p t v * (p.β * (x - v) * Real.exp (p.β * t) *
        φ' ((x - v) * Real.exp (p.β * t)))) x (a := 0) (b := x)
    rw [sub_self, sub_zero] at hsub1 hsub2; simp_rw [sub_sub_cancel] at hsub1 hsub2
    dsimp only [φ'] at hsub2 ⊢; rw [hsub1, hsub2]
  have heq_reg : Real.exp (p.β * t) * ∫ z in (0 : ℝ)..x, F t z = cauchySolReg p φ t x :=
    (hev_sol.eq_of_nhds).symm
  refine ((hexp_d.mul hd_int).congr_of_eventuallyEq hev_sol).congr_deriv ?_
  rw [hsplit_F']; linear_combination p.β * heq_reg

private lemma hasDerivAt_cauchySolReg_space (p : KFRates) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Ici 0)) {t x : ℝ} (ht : 0 ≤ t) (hx : 0 < x) :
    HasDerivAt (cauchySolReg p φ t)
      (Real.exp (p.β * t) * (greenRegKernel p t x * φ 0 +
        Real.exp (p.β * t) * ∫ v in (0 : ℝ)..x,
          greenRegKernel p t v * derivWithin φ (Ici 0) ((x - v) * Real.exp (p.β * t)))) x := by
  obtain ⟨φe, hφe_cd, hφe_eq, hφe'_eq⟩ := phi_ext_exists hφ
  set E := Real.exp (p.β * t)
  let gExt : ℝ → ℝ := fun v ↦ greenRegKernel p t (max 0 v)
  have hgExt_cont : Continuous gExt :=
    (continuousOn_greenRegKernel_space p ht).comp_continuous (continuous_const.max continuous_id)
      fun _ ↦ le_max_left 0 _
  let F : ℝ → ℝ → ℝ := fun u v ↦ gExt v * φe ((u - v) * E)
  let F_u : ℝ → ℝ → ℝ := fun u v ↦ gExt v * (E * deriv φe ((u - v) * E))
  have hF_deriv : ∀ u v : ℝ, HasDerivAt (fun w ↦ F w v) (F_u u v) u := fun u v ↦ by
    have hd_φ := (hφe_cd.differentiable one_ne_zero ((u - v) * E)).hasDerivAt
    have hd_arg : HasDerivAt (fun w ↦ (w - v) * E) E u := by
      simpa using ((hasDerivAt_id u).sub_const v).mul_const E
    exact ((hd_φ.comp u hd_arg).const_mul (gExt v)).congr_deriv (by dsimp [F_u]; ring)
  have hF_c : Continuous (Function.uncurry F) := by
    change Continuous fun q : ℝ × ℝ ↦ gExt q.2 * φe ((q.1 - q.2) * E)
    exact (hgExt_cont.comp continuous_snd).mul
      (hφe_cd.continuous.comp ((continuous_fst.sub continuous_snd).mul continuous_const))
  have hFu_c : Continuous (Function.uncurry F_u) := by
    change Continuous fun q : ℝ × ℝ ↦ gExt q.2 * (E * deriv φe ((q.1 - q.2) * E))
    exact (hgExt_cont.comp continuous_snd).mul (continuous_const.mul
      ((hφe_cd.continuous_deriv le_rfl).comp
        ((continuous_fst.sub continuous_snd).mul continuous_const)))
  have hd_H := (hasDerivAt_intervalIntegral_variable_right hF_c hFu_c hF_deriv hx).const_mul E
  have hev : cauchySolReg p φ t =ᶠ[𝓝 x] fun u ↦ E * ∫ v in (0 : ℝ)..u, F u v := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with u (hu : 0 < u)
    rw [cauchySolReg_eq_exp_mul_conv p φ ht hu.le, ← intervalIntegral.integral_of_le hu.le]
    congr 1; refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [Set.uIcc_of_le hu.le] at hv; dsimp only [F, gExt]
    rw [max_eq_right hv.1, hφe_eq (mul_nonneg (sub_nonneg.mpr hv.2) (Real.exp_pos _).le)]
  refine (hd_H.congr_of_eventuallyEq hev).congr_deriv ?_
  have hFxx : F x x = greenRegKernel p t x * φ 0 := by
    dsimp only [F, gExt]; rw [max_eq_right hx.le, sub_self, zero_mul, hφe_eq le_rfl]
  have hint_eq : ∫ v in (0 : ℝ)..x, F_u x v =
      E * ∫ v in (0 : ℝ)..x, greenRegKernel p t v * derivWithin φ (Ici 0) ((x - v) * E) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [Set.uIcc_of_le hx.le] at hv; dsimp only [F_u, gExt]
    rw [max_eq_right hv.1, hφe'_eq (mul_nonneg (sub_nonneg.mpr hv.2) (Real.exp_pos _).le)]; ring
  rw [hFxx, hint_eq]

private lemma hasDerivAt_cauchySolSing_time (p : KFRates) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Ici 0)) {t x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun s ↦ cauchySolSing p φ s x)
      ((1 - p.α) * p.β * cauchySolSing p φ t x +
        Real.exp ((1 - p.α) * p.β * t) *
          (p.β * x * Real.exp (p.β * t) * derivWithin φ (Ici 0) (x * Real.exp (p.β * t)))) t := by
  have hd_φ := (hφ.differentiableOn one_ne_zero (x * Real.exp (p.β * t))
    (mul_pos hx (Real.exp_pos _)).le).hasDerivWithinAt.hasDerivAt
    (Ici_mem_nhds (mul_pos hx (Real.exp_pos _)))
  have hd_arg : HasDerivAt (fun s ↦ x * Real.exp (p.β * s)) (p.β * x * Real.exp (p.β * t)) t := by
    have h0 : HasDerivAt (fun s ↦ p.β * s) p.β t := by simpa using (hasDerivAt_id t).const_mul p.β
    simpa using (h0.exp.const_mul x).congr_deriv (by ring)
  have hd_amp : HasDerivAt (fun s ↦ Real.exp ((1 - p.α) * p.β * s))
      ((1 - p.α) * p.β * Real.exp ((1 - p.α) * p.β * t)) t := by
    have h0 : HasDerivAt (fun s ↦ (1 - p.α) * p.β * s) ((1 - p.α) * p.β) t := by
      simpa using (hasDerivAt_id t).const_mul ((1 - p.α) * p.β)
    simpa [mul_comm] using h0.exp
  refine ((hd_amp.mul (hd_φ.comp t hd_arg)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    dsimp only [Pi.mul_apply, Function.comp_apply]
    rw [cauchySolSing_def, ite_eq_left_iff.mpr fun h ↦ absurd hx.le h])).congr_deriv ?_
  dsimp only [Function.comp_apply]
  rw [cauchySolSing_def, ite_eq_left_iff.mpr fun h ↦ absurd hx.le h]; ring

private lemma hasDerivAt_cauchySolSing_space (p : KFRates) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Ici 0)) {t x : ℝ} (hx : 0 < x) :
    HasDerivAt (cauchySolSing p φ t)
      (Real.exp ((1 - p.α) * p.β * t) *
        (Real.exp (p.β * t) * derivWithin φ (Ici 0) (x * Real.exp (p.β * t)))) x := by
  have hd_φ := (hφ.differentiableOn one_ne_zero (x * Real.exp (p.β * t))
    (mul_pos hx (Real.exp_pos _)).le).hasDerivWithinAt.hasDerivAt
    (Ici_mem_nhds (mul_pos hx (Real.exp_pos _)))
  have hd_arg : HasDerivAt (fun u ↦ u * Real.exp (p.β * t)) (Real.exp (p.β * t)) x := by
    simpa using (hasDerivAt_id x).mul_const (Real.exp (p.β * t))
  have hev : cauchySolSing p φ t =ᶠ[𝓝 x]
      fun u ↦ Real.exp ((1 - p.α) * p.β * t) * φ (u * Real.exp (p.β * t)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with u (hu : 0 < u)
    rw [cauchySolSing_def, ite_eq_left_iff.mpr fun h ↦ absurd hu.le h]
  exact (((hd_φ.comp x hd_arg).const_mul
    (Real.exp ((1 - p.α) * p.β * t))).congr_of_eventuallyEq hev).congr_deriv (by ring)

private lemma continuousOn_cauchySolSing (p : KFRates) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Ici 0)) (t x : ℝ) : ContinuousOn (cauchySolSing p φ t) (Icc 0 x) :=
  ((hφ.comp (Continuous.continuousOn (by fun_prop) :
    ContinuousOn (fun z : ℝ ↦ z * Real.exp (p.β * t)) (Icc 0 x))
    fun _ hz ↦ mul_nonneg hz.1 (Real.exp_pos _).le).const_mul
    (Real.exp ((1 - p.α) * p.β * t))).congr fun _ hz ↦ by
    dsimp only [Function.comp_apply]
    rw [cauchySolSing_def, ite_eq_left_iff.mpr fun h ↦ absurd hz.1 h]

/-- Classical solvability of the Kolmogorov–Feller equation Eq. (1) by
`cauchySol p φ` for every initial datum `φ ∈ C^1([0, ∞)) ∩ L^1(0, ∞)` (`Vestnik_eng.tex`,
lines 135–163). -/
theorem solvesKF_cauchySol (p : KFRates) {φ : ℝ → ℝ} (hφ_smooth : ContDiffOn ℝ 1 φ (Ici 0))
    (hφ_int : IntegrableOn φ (Ioi 0)) : solvesKF p (cauchySol p φ) where
  diff_time := fun t ht x hx ↦ by
    rw [show (fun s ↦ cauchySol p φ s x) = fun s ↦ cauchySolSing p φ s x + cauchySolReg p φ s x
      from funext fun s ↦ cauchySol_def ..]
    exact (hasDerivAt_cauchySolSing_time p hφ_smooth hx).differentiableAt.add
      (hasDerivAt_cauchySolReg_time p hφ_smooth ht hx).differentiableAt
  diff_flux := fun t ht x hx ↦ by
    simp_rw [cauchySol_def]
    exact ((by fun_prop : DifferentiableAt ℝ (fun u ↦ p.β * u) x).mul
      ((hasDerivAt_cauchySolSing_space p hφ_smooth hx).differentiableAt.add
        (hasDerivAt_cauchySolReg_space p hφ_smooth ht.le hx).differentiableAt))
  integrable_jump := fun t ht x _ ↦
    ((((continuousOn_cauchySolSing p hφ_smooth.continuousOn t x).add
      ((continuousOn_cauchySolReg p hφ_int ht.le).mono Icc_subset_Ici_self)).mul
      (Continuous.continuousOn (by fun_prop : Continuous fun z ↦ Real.exp (-(p.k * (x - z)))))
      ).congr fun z _ ↦ by
        dsimp only [Pi.mul_apply, Pi.add_apply]; rw [cauchySol_def]).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  boundary_zero := fun t ht ↦ by
    have hsing_lim : Tendsto (fun x ↦ x * cauchySolSing p φ t x) (𝓝[>] 0) (𝓝 0) := by
      have hmap : Tendsto (fun x : ℝ ↦ x * Real.exp (p.β * t)) (𝓝[>] 0) (𝓝[Ici 0] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨by
          have hc : Continuous fun x : ℝ ↦ x * Real.exp (p.β * t) := by fun_prop
          simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds,
          by filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
             exact mem_Ici.mpr (mul_nonneg hx.le (Real.exp_pos (p.β * t)).le)⟩
      have hφ_lim : Tendsto (fun x ↦ Real.exp ((1 - p.α) * p.β * t) * φ (x * Real.exp (p.β * t)))
          (𝓝[>] 0) (𝓝 (Real.exp ((1 - p.α) * p.β * t) * φ 0)) :=
        tendsto_const_nhds.mul ((hφ_smooth.continuousOn 0 le_rfl).tendsto.comp hmap)
      have hid_lim : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
        continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
      refine (by simpa only [zero_mul] using hid_lim.mul hφ_lim : Tendsto (fun x ↦
        x * (Real.exp ((1 - p.α) * p.β * t) * φ (x * Real.exp (p.β * t))))
        (𝓝[>] 0) (𝓝 0)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      rw [cauchySolSing_def, ite_eq_left_iff.mpr fun h ↦ absurd hx.le h]
    have hreg_lim : Tendsto (fun x ↦ x * cauchySolReg p φ t x) (𝓝[>] 0) (𝓝 0) := by
      have hid_lim : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
        continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
      have hr : Tendsto (cauchySolReg p φ t) (𝓝[>] 0) (𝓝 (cauchySolReg p φ t 0)) :=
        (continuousOn_cauchySolReg p hφ_int ht.le 0 le_rfl).tendsto.mono_left
          (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      simpa only [zero_mul] using hid_lim.mul hr
    have hsum : Tendsto (fun x ↦ x * cauchySolSing p φ t x + x * cauchySolReg p φ t x)
        (𝓝[>] 0) (𝓝 0) := by simpa only [add_zero] using hsing_lim.add hreg_lim
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _; rw [cauchySol_def]; ring
  eq_kf := fun t ht x hx ↦ by
    set E := Real.exp (p.β * t); let φ' : ℝ → ℝ := derivWithin φ (Ici 0)
    have hg_cont : ContinuousOn (greenRegKernel p t) (Icc 0 x) :=
      (continuousOn_greenRegKernel_space p ht.le).mono Icc_subset_Ici_self
    have hφc := continuousOn_shifted_comp hφ_smooth.continuousOn x E (Real.exp_pos _).le
    have hφ'c := continuousOn_shifted_comp
      (hφ_smooth.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl) x E (Real.exp_pos _).le
    have hd_lin : HasDerivAt (fun u : ℝ ↦ p.β * u) p.β x := by
      simpa using (hasDerivAt_id x).const_mul p.β
    have hd_tot_t : HasDerivAt (fun s ↦ cauchySol p φ s x)
        (((1 - p.α) * p.β * cauchySolSing p φ t x +
          Real.exp ((1 - p.α) * p.β * t) * (p.β * x * E * φ' (x * E))) +
          (p.β * cauchySolReg p φ t x +
            (E * ∫ v in (0 : ℝ)..x, deriv (fun s ↦ greenRegKernel p s v) t * φ ((x - v) * E)) +
            E * ∫ v in (0 : ℝ)..x, greenRegKernel p t v *
              (p.β * (x - v) * E * φ' ((x - v) * E)))) t :=
      ((hasDerivAt_cauchySolSing_time p hφ_smooth hx).add
        (hasDerivAt_cauchySolReg_time p hφ_smooth ht hx)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by dsimp only [Pi.add_apply]; rw [cauchySol_def])
    have hd_tot_x : HasDerivAt (fun u ↦ p.β * u * cauchySol p φ t u)
        ((p.β * cauchySolSing p φ t x +
          p.β * x * (Real.exp ((1 - p.α) * p.β * t) * (E * φ' (x * E)))) +
          (p.β * cauchySolReg p φ t x + p.β * x *
            (E * (greenRegKernel p t x * φ 0 +
              E * ∫ v in (0 : ℝ)..x, greenRegKernel p t v * φ' ((x - v) * E))))) x :=
      (((hd_lin.mul (hasDerivAt_cauchySolSing_space p hφ_smooth hx)).congr_deriv (by ring)).add
        (hd_lin.mul (hasDerivAt_cauchySolReg_space p hφ_smooth ht.le hx))).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ by
          dsimp only [Pi.add_apply, Pi.mul_apply]; rw [cauchySol_def]; ring)
    let u_fn : ℝ → ℝ := fun v ↦ v * greenRegKernel p t v
    let u'_fn : ℝ → ℝ := fun v ↦ greenRegKernel p t v + v * deriv (greenRegKernel p t) v
    let w_fn : ℝ → ℝ := fun v ↦ φ ((x - v) * E); let w'_fn : ℝ → ℝ :=
      fun v ↦ -(E * φ' ((x - v) * E))
    have hu_deriv : ∀ v ∈ Ioo (min 0 x) (max 0 x), HasDerivAt u_fn (u'_fn v) v := fun v hv ↦ by
      rw [min_eq_left hx.le, max_eq_right hx.le] at hv
      exact ((hasDerivAt_id v).mul
        (hasDerivAt_greenRegKernel_space p ht.le hv.1).differentiableAt.hasDerivAt).congr_deriv
        (by dsimp [u'_fn]; ring)
    have hw_deriv : ∀ v ∈ Ioo (min 0 x) (max 0 x), HasDerivAt w_fn (w'_fn v) v := fun v hv ↦ by
      rw [min_eq_left hx.le, max_eq_right hx.le] at hv
      have harg : 0 < (x - v) * E := mul_pos (sub_pos.mpr hv.2) (Real.exp_pos _)
      have hφv := (hφ_smooth.differentiableOn one_ne_zero _ harg.le).hasDerivWithinAt.hasDerivAt
        (Ici_mem_nhds harg)
      have hlin : HasDerivAt (fun z ↦ (x - z) * E) (-E) v := by
        simpa using ((hasDerivAt_const v x).sub (hasDerivAt_id v)).mul_const E
      exact (hφv.comp v hlin).congr_deriv (by dsimp [w'_fn]; ring)
    have hu'_int : IntervalIntegrable u'_fn volume 0 x := by
      have hne_x : ∀ᵐ v ∂(volume.restrict (Set.uIoc 0 x)), v ≠ x := by
        rw [ae_restrict_iff' measurableSet_uIoc, ae_iff]
        refine measure_mono_null (fun _ ha ↦ by by_contra hne; exact ha (fun _ ↦ hne))
          (measure_singleton x)
      have hm := aesm_of_slope_tendsto hx.le
        (fun n v ↦ ((n : ℝ) + 1) * (u_fn (v + 1 / ((n : ℝ) + 1)) - u_fn v)) u'_fn (fun n ↦
        (((continuousOn_id.add continuousOn_const).mul ((continuousOn_greenRegKernel_space p
          ht.le).comp (Continuous.continuousOn (by fun_prop) :
            ContinuousOn (fun v : ℝ ↦ v + 1 / ((n : ℝ) + 1)) (Icc 0 x))
          fun _ (hv : _ ∈ Icc 0 x) ↦ add_nonneg hv.1 (by positivity))).sub
          (continuousOn_id.mul hg_cont)).const_mul ((n : ℝ) + 1)) (by
        filter_upwards [ae_restrict_mem measurableSet_uIoc, hne_x] with v hv hvx
        rw [Set.uIoc_of_le hx.le] at hv
        exact tendsto_slope_nat_right (hu_deriv v (by
          rw [min_eq_left hx.le, max_eq_right hx.le]; exact ⟨hv.1, lt_of_le_of_ne hv.2 hvx⟩)))
      obtain ⟨C₀, _, hbd₀⟩ := greenRegKernel_abs_le_const p ht.le le_rfl
      obtain ⟨C₁, _, hbd₁⟩ := deriv_greenRegKernel_space_abs_le_const p ht.le
      rw [intervalIntegrable_iff]
      refine Integrable.mono' (integrableOn_const (C := C₀ + x * C₁) (hs := by
        rw [Set.uIoc_of_le hx.le]; exact measure_Ioc_lt_top.ne)) hm ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
      rw [Set.uIoc_of_le hx.le] at hv; dsimp only [u'_fn]; rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_pos hv.1]
      exact add_le_add (hbd₀ t ⟨le_rfl, le_rfl⟩ v hv.1.le)
        (mul_le_mul hv.2 (hbd₁ v hv.1) (abs_nonneg _) hx.le)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (by rw [Set.uIcc_of_le hx.le]; exact continuousOn_id.mul hg_cont)
      (by rw [Set.uIcc_of_le hx.le]; exact hφc) hu_deriv hw_deriv hu'_int
      ((continuousOn_const.mul hφ'c).neg.intervalIntegrable_of_Icc hx.le)
    dsimp only [u_fn, w_fn, u'_fn, w'_fn] at hibp
    rw [zero_mul, zero_mul, sub_zero, sub_self, zero_mul] at hibp
    have hibp' : -p.β * E ^ 2 * ∫ v in (0 : ℝ)..x, v * greenRegKernel p t v * φ' ((x - v) * E) =
        p.β * x * E * greenRegKernel p t x * φ 0 - E * ∫ v in (0 : ℝ)..x,
          (p.β * greenRegKernel p t v + p.β * v * deriv (greenRegKernel p t) v) *
            φ ((x - v) * E) := by
      have hleft : -p.β * E ^ 2 * ∫ v in (0 : ℝ)..x, v * greenRegKernel p t v * φ' ((x - v) * E) =
          p.β * E * ∫ v in (0 : ℝ)..x, (v * greenRegKernel p t v) * (-(E * φ' ((x - v) * E))) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      have hright : ∫ v in (0 : ℝ)..x,
            (greenRegKernel p t v + v * deriv (greenRegKernel p t) v) * φ ((x - v) * E) =
          p.β⁻¹ * ∫ v in (0 : ℝ)..x,
            (p.β * greenRegKernel p t v + p.β * v * deriv (greenRegKernel p t) v) *
              φ ((x - v) * E) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by field_simp [p.β_pos.ne']
      rw [hleft, hibp, hright]; field_simp [p.β_pos.ne']
    have hpde_ae : (fun v ↦ (deriv (fun s ↦ greenRegKernel p s v) t -
          (p.β * greenRegKernel p t v + p.β * v * deriv (greenRegKernel p t) v) +
          p.rate * greenRegKernel p t v) * φ ((x - v) * E)) =ᵐ[volume.restrict (Ioc 0 x)]
        fun v ↦ p.rate * p.k * expJumpIntegral p.k (greenRegKernel p t) v * φ ((x - v) * E) +
          p.rate * p.k * greenSingAmp p t * Real.exp (-(p.k * v)) * φ ((x - v) * E) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v (hv : v ∈ Ioc 0 x)
      have hpde := greenRegKernel_pde p ht hv.1
      have hd_vg : HasDerivAt (fun w ↦ p.β * w * greenRegKernel p t w)
          (p.β * greenRegKernel p t v + p.β * v * deriv (greenRegKernel p t) v) v :=
        (((hasDerivAt_id v).const_mul p.β).mul
          (hasDerivAt_greenRegKernel_space p ht.le hv.1).differentiableAt.hasDerivAt).congr_deriv
          (by simp)
      rw [kfOperator_def, hd_vg.deriv] at hpde; linear_combination φ ((x - v) * E) * hpde
    have hjump_sing : E * ∫ v in (0 : ℝ)..x,
          p.rate * p.k * greenSingAmp p t * Real.exp (-(p.k * v)) * φ ((x - v) * E) =
        p.rate * p.k * expJumpIntegral p.k (cauchySolSing p φ t) x := by
      rw [← intervalIntegral.integral_const_mul, expJumpIntegral_def,
        ← intervalIntegral.integral_of_le hx.le, ← intervalIntegral.integral_const_mul]
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun z ↦ p.rate * p.k * (cauchySolSing p φ t z * Real.exp (-(p.k * (x - z)))))
        x (a := 0) (b := x)
      rw [sub_self, sub_zero] at hsub; rw [← hsub]
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [Set.uIcc_of_le hx.le] at hv
      rw [cauchySolSing_def, ite_eq_left_iff.mpr fun h ↦ absurd (sub_nonneg.mpr hv.2) h,
        show x - (x - v) = v by ring, greenSingAmp_def]
      have hexp_eq : E * Real.exp (-(p.α * p.β * t)) = Real.exp ((1 - p.α) * p.β * t) := by
        dsimp [E]; rw [← Real.exp_add]; congr 1; ring
      linear_combination p.rate * p.k * Real.exp (-(p.k * v)) * φ ((x - v) * E) * hexp_eq
    have hjump_reg : E * ∫ v in (0 : ℝ)..x,
          p.rate * p.k * expJumpIntegral p.k (greenRegKernel p t) v * φ ((x - v) * E) =
        p.rate * p.k * expJumpIntegral p.k (cauchySolReg p φ t) x := by
      rw [intervalIntegral.integral_of_le hx.le,
        show (fun v ↦ p.rate * p.k * expJumpIntegral p.k (greenRegKernel p t) v *
          φ ((x - v) * E)) = fun v ↦ (p.rate * p.k) *
          (expJumpIntegral p.k (greenRegKernel p t) v * φ ((x -
            v) * E)) from funext fun _ ↦ by ring,
        integral_const_mul, show E * (p.rate * p.k * ∫ v in Ioc (0 : ℝ) x,
          expJumpIntegral p.k (greenRegKernel p t) v * φ ((x - v) * E)) = p.rate * p.k *
          (E * ∫ v in Ioc (0 : ℝ) x, expJumpIntegral p.k (greenRegKernel p t) v * φ ((x - v) * E))
          by ring, greenReg_jump_fubini p hφ_smooth.continuousOn ht.le hx]
    have hjump_tot : expJumpIntegral p.k (cauchySol p φ t) x =
        expJumpIntegral p.k (cauchySolSing p φ t) x +
          expJumpIntegral p.k (cauchySolReg p φ t) x := by
      have hs_int : IntegrableOn (fun z ↦ cauchySolSing p φ t z * Real.exp (-(p.k * (x - z))))
          (Ioc 0 x) := ((continuousOn_cauchySolSing p hφ_smooth.continuousOn t x).mul
        (Continuous.continuousOn (by fun_prop))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hr_int : IntegrableOn (fun z ↦ cauchySolReg p φ t z * Real.exp (-(p.k * (x - z))))
          (Ioc 0 x) := (((continuousOn_cauchySolReg p hφ_int ht.le).mono Icc_subset_Ici_self).mul
        (Continuous.continuousOn (by fun_prop))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [expJumpIntegral_def, expJumpIntegral_def, expJumpIntegral_def,
        ← integral_add hs_int hr_int]
      exact setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ by rw [cauchySol_def]; ring
    have hint_t : IntervalIntegrable
        (fun v ↦ deriv (fun s ↦ greenRegKernel p s v) t * φ ((x - v) * E)) volume 0 x :=
      intervalIntegrable_deriv_greenRegKernel_time_mul p hφ_smooth.continuousOn ht hx.le
    have hint_drift : IntervalIntegrable (fun v ↦
        (p.β * greenRegKernel p t v + p.β * v * deriv (greenRegKernel p t) v) *
          φ ((x - v) * E)) volume 0 x :=
      ((hu'_int.continuousOn_mul (hφc.mono (by rw [Set.uIcc_of_le hx.le]))).const_mul p.β).congr
        fun _ _ ↦ by dsimp only [u'_fn]; ring
    have hint_g : IntervalIntegrable (fun v ↦ p.rate * greenRegKernel p t v * φ ((x - v) * E))
        volume 0 x := ((continuousOn_const.mul hg_cont).mul hφc).intervalIntegrable_of_Icc hx.le
    have hreg_conv : cauchySolReg p φ t x =
        E * ∫ v in (0 : ℝ)..x, greenRegKernel p t v * φ ((x - v) * E) := by
      rw [cauchySolReg_eq_exp_mul_conv p φ ht.le hx.le, intervalIntegral.integral_of_le hx.le]
    have hcomb_int : E * ∫ v in (0 : ℝ)..x,
        (deriv (fun s ↦ greenRegKernel p s v) t -
          (p.β * greenRegKernel p t v + p.β * v * deriv (greenRegKernel p t) v) +
          p.rate * greenRegKernel p t v) * φ ((x - v) * E) =
        p.rate * p.k * expJumpIntegral p.k (cauchySol p φ t) x := by
      have h1 : E * ∫ v in (0 : ℝ)..x, (deriv (fun s ↦ greenRegKernel p s v) t -
            (p.β * greenRegKernel p t v + p.β * v * deriv (greenRegKernel p t) v) +
            p.rate * greenRegKernel p t v) * φ ((x - v) * E) =
          E * ∫ v in (0 : ℝ)..x,
            (p.rate * p.k * expJumpIntegral p.k (greenRegKernel p t) v * φ ((x - v) * E) +
              p.rate * p.k * greenSingAmp p t * Real.exp (-(p.k * v)) * φ ((x - v) * E)) := by
        congr 1; rw [intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hx.le]
        exact integral_congr_ae hpde_ae
      have hI1 : IntervalIntegrable (fun v ↦
          p.rate * p.k * expJumpIntegral p.k (greenRegKernel p t) v * φ ((x - v) * E))
          volume 0 x :=
        ((continuousOn_const.mul ((continuousOn_expJumpIntegral p
          (continuousOn_greenRegKernel_space p ht.le)).mono Icc_subset_Ici_self)).mul
          hφc).intervalIntegrable_of_Icc hx.le
      have hI2 : IntervalIntegrable (fun v ↦
          p.rate * p.k * greenSingAmp p t * Real.exp (-(p.k * v)) * φ ((x - v) * E))
          volume 0 x :=
        ((Continuous.continuousOn (by fun_prop : Continuous fun v ↦
          p.rate * p.k * greenSingAmp p t * Real.exp (-(p.k * v)))).mul
          hφc).intervalIntegrable_of_Icc hx.le
      rw [h1, intervalIntegral.integral_add hI1 hI2, mul_add, hjump_reg, hjump_sing,
        hjump_tot]; ring
    have hsplit_lhs : ∫ v in (0 : ℝ)..x,
        (deriv (fun s ↦ greenRegKernel p s v) t -
          (p.β * greenRegKernel p t v + p.β * v * deriv (greenRegKernel p t) v) +
          p.rate * greenRegKernel p t v) * φ ((x - v) * E) =
        (∫ v in (0 : ℝ)..x, deriv (fun s ↦ greenRegKernel p s v) t * φ ((x - v) * E)) -
          (∫ v in (0 : ℝ)..x,
            (p.β * greenRegKernel p t v + p.β * v * deriv (greenRegKernel p t) v) *
              φ ((x - v) * E)) +
          ∫ v in (0 : ℝ)..x, p.rate * greenRegKernel p t v * φ ((x - v) * E) := by
      rw [← intervalIntegral.integral_sub hint_t hint_drift,
        ← intervalIntegral.integral_add (hint_t.sub hint_drift) hint_g]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hrate_reg : E * ∫ v in (0 : ℝ)..x, p.rate * greenRegKernel p t v * φ ((x - v) * E) =
        p.rate * cauchySolReg p φ t x := by
      rw [show (fun v ↦ p.rate * greenRegKernel p t v * φ ((x - v) * E)) =
        fun v ↦ p.rate * (greenRegKernel p t v * φ ((x - v) * E)) from funext fun _ ↦ by ring,
        intervalIntegral.integral_const_mul, hreg_conv]; ring
    have hsplit_k : E * (∫ v in (0 : ℝ)..x,
          greenRegKernel p t v * (p.β * (x - v) * E * φ' ((x - v) * E))) =
        p.β * x * E ^ 2 * (∫ v in (0 : ℝ)..x, greenRegKernel p t v * φ' ((x - v) * E)) -
          p.β * E ^ 2 * (∫ v in (0 : ℝ)..x, v * greenRegKernel p t v * φ' ((x - v) * E)) := by
      have hA : IntervalIntegrable (fun v ↦ greenRegKernel p t v * φ' ((x - v) * E)) volume 0 x :=
        (hg_cont.mul hφ'c).intervalIntegrable_of_Icc hx.le
      have hB : IntervalIntegrable (fun v ↦ v * greenRegKernel p t v * φ' ((x - v) * E))
          volume 0 x := ((continuousOn_id.mul hg_cont).mul hφ'c).intervalIntegrable_of_Icc hx.le
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
          (hA.const_mul (p.β * x * E ^ 2)) (hB.const_mul (p.β * E ^ 2))]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hsplit_lhs, mul_add, mul_sub, hrate_reg] at hcomb_int
    rw [kfOperator_def, hd_tot_t.deriv, hd_tot_x.deriv, hsplit_k, cauchySol_def]
    have hαβ : p.α * p.β = p.rate := p.α_mul_β
    linear_combination hcomb_int + hibp' - cauchySolSing p φ t x * hαβ


end Papers.arxiv_2305_16010
