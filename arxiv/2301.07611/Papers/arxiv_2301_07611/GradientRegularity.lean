module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Remond-Tiedrez, Leslie M. Smith,
   Samuel N. Stechmann, "A nonlinear elliptic PDE from atmospheric science: well-posedness and
   regularity at cloud edge", arXiv:2301.07611v2, https://arxiv.org/abs/2301.07611, DOI:
   https://doi.org/10.1007/s00021-024-00865-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2301_07611.Defs
public import Papers.arxiv_2301_07611.PeriodicLift
public import Papers.arxiv_2301_07611.WellPosedness

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2301_07611.CampanatoCaccioppoli
import Papers.arxiv_2301_07611.DeGiorgiTools
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Global Hölder Continuity of the Gradient and Openness of Phases

Formalizes `thm:Holder_cty_grad` (`JMFM_resubmission.tex:961–1070`) and `cor:phases_are_open`
(`JMFM_resubmission.tex:1077–1086`) of `JMFM_resubmission.tex`
(`arXiv:2301.07611v2`) under standard Lean axioms.

## Main declarations

* `thm_Holder_cty_grad`: if `p ∈ mathring{H}¹` solves $PV_e$-and-$M$ inversion with
  `∇M ∈ L^q({M < ∂₃p})` and `PV_e ∈ L^q(𝕋³)` for `q > 3`, then `∇p` agrees a.e. with a globally
  `α`-Hölder continuous vector field (`0 < α ≤ 1 - 3 / q`), lifts to a `C^{1,α}` function on `ℝ³`,
  and satisfies the global `C^{0,α}` norm estimate.
* `cor_phases_are_open`: when `M` is additionally continuous, `∂₃p - M` is continuous and both the
  unsaturated phase `{M < ∂₃p}` and saturated phase `{∂₃p < M}` are open sets (on `𝕋³` and `ℝ³`).
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric Set TopologicalSpace Topology UnitAddTorus
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2301_07611

private lemma memLp_gradH1_torus_gr (u : H1Torus) : MemLp (gradH1 u) 2 torusMeasure :=
  (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_gradH1 u)).2
    (by simpa only [real_inner_self_eq_norm_sq, sq] using integrable_inner_gradH1 u u)

private lemma aestronglyMeasurable_comp_toTorus_gr {E : Type*} [TopologicalSpace E]
    {f : T3 → E} (hf : AEStronglyMeasurable f torusMeasure) (S : Set (EuclideanSpace ℝ (Fin 3))) :
    AEStronglyMeasurable (fun x ↦ f (toTorus x)) (volume.restrict S) :=
  hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_toTorus.mono_left
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self))

private lemma aestronglyMeasurable_F_gradSol_gr (M : H1Torus) (PV_e : L2Torus)
    (p : ZeroMeanH1Dot) (i : Fin 3) :
    AEStronglyMeasurable (F_gradSol M PV_e p i) torusMeasure :=
  (memLp_F_gradSol M PV_e p i).aestronglyMeasurable

private lemma memLp_F_gradSol_q (M : H1Torus) (PV_e : L2Torus) (p : ZeroMeanH1Dot) (i : Fin 3)
    {q : ℝ} (hq : 3 < q)
    (hMq : MemLp (gradH1 M) (ENNReal.ofReal q)
      (torusMeasure.restrict {z : T3 | M.val z < (partialDeriv 2 p.toH1).val z}))
    (hPVq : MemLp (PV_e : T3 → ℝ) (ENNReal.ofReal q) torusMeasure) :
    MemLp (F_gradSol M PV_e p i) (ENNReal.ofReal q) torusMeasure ∧
    (eLpNorm (F_gradSol M PV_e p i) (ENNReal.ofReal q) torusMeasure).toReal ≤
      (eLpNorm (PV_e : T3 → ℝ) (ENNReal.ofReal q) torusMeasure).toReal +
      (1 / 2 : ℝ) * (eLpNorm (gradH1 M) (ENNReal.ofReal q)
        (torusMeasure.restrict {z : T3 | M.val z < (partialDeriv 2 p.toH1).val z})).toReal := by
  have h1q : 1 ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  let U : Set T3 := {z : T3 | M.val z < (partialDeriv 2 p.toH1).val z}
  let mM := (Lp.memLp M.val).aestronglyMeasurable.mk M.val
  let mp := (Lp.memLp (partialDeriv 2 p.toH1).val).aestronglyMeasurable.mk
    (partialDeriv 2 p.toH1).val
  have hmM_meas : Measurable mM :=
    (Lp.memLp M.val).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hmp_meas : Measurable mp :=
    (Lp.memLp (partialDeriv 2 p.toH1).val).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let U' : Set T3 := {z : T3 | mM z < mp z}
  have hU'_meas : MeasurableSet U' := measurableSet_lt hmM_meas hmp_meas
  have hU_ae : U =ᵐ[torusMeasure] U' := by
    filter_upwards [(Lp.memLp M.val).aestronglyMeasurable.ae_eq_mk,
      (Lp.memLp (partialDeriv 2 p.toH1).val).aestronglyMeasurable.ae_eq_mk] with z hzM hzp
    change (M.val z < (partialDeriv 2 p.toH1).val z) ↔ (mM z < mp z)
    rw [hzM, hzp]
  have hres_eq : torusMeasure.restrict U = torusMeasure.restrict U' :=
    Measure.restrict_congr_set hU_ae
  let f₁ : T3 → EuclideanSpace ℝ (Fin 3) :=
    fun z ↦ (-PV_e z) • EuclideanSpace.single i (1 : ℝ)
  let f₂ : T3 → EuclideanSpace ℝ (Fin 3) :=
    fun z ↦ ((1 / 2 : ℝ) * heavisideUnsat (M.val z - (partialDeriv 2 p.toH1).val z) *
      (partialDeriv i M).val z) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hf₁_meas : AEStronglyMeasurable f₁ torusMeasure :=
    (Lp.memLp PV_e).aestronglyMeasurable.neg.smul_const _
  have hf₂_meas : AEStronglyMeasurable f₂ torusMeasure := by
    have hhu : Measurable heavisideUnsat := by
      rw [heavisideUnsat_def]
      exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
        measurable_const
    have hsub := ((Lp.memLp M.val).aestronglyMeasurable.sub
      (Lp.memLp (partialDeriv 2 p.toH1).val).aestronglyMeasurable).aemeasurable
    exact ((aestronglyMeasurable_const.mul (hhu.comp_aemeasurable hsub).aestronglyMeasurable).mul
      (Lp.memLp (partialDeriv i M).val).aestronglyMeasurable).smul_const _
  have hf₁_norm : eLpNorm f₁ (ENNReal.ofReal q) torusMeasure =
      eLpNorm (PV_e : T3 → ℝ) (ENNReal.ofReal q) torusMeasure := by
    refine eLpNorm_congr_norm_ae hf₁_meas (Lp.memLp PV_e).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [norm_smul, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one,
      Real.norm_eq_abs, abs_neg, Real.norm_eq_abs]
  have hf₁_mem : MemLp f₁ (ENNReal.ofReal q) torusMeasure := by
    rw [memLp_iff, hf₁_norm]; exact hPVq.eLpNorm_lt_top
  let g₂ : T3 → ℝ := U'.indicator fun z ↦ (1 / 2 : ℝ) * ‖gradH1 M z‖
  have hf₂_dom : ∀ᵐ z ∂torusMeasure, ‖f₂ z‖ ≤ ‖g₂ z‖ := by
    filter_upwards [(Lp.memLp M.val).aestronglyMeasurable.ae_eq_mk,
      (Lp.memLp (partialDeriv 2 p.toH1).val).aestronglyMeasurable.ae_eq_mk] with z hzM hzp
    have hmem : z ∈ U' ↔ M.val z < (partialDeriv 2 p.toH1).val z := by
      change mM z < mp z ↔ _; rw [hzM, hzp]
    rw [norm_smul, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    dsimp only [g₂]
    by_cases hz : z ∈ U'
    · rw [Set.indicator_of_mem hz, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)), heavisideUnsat_apply,
        ite_eq_left_iff.2 (fun h ↦ absurd (sub_neg.2 (hmem.1 hz)) h), abs_one, mul_one]
      have hcoord : |(partialDeriv i M).val z| ≤ ‖gradH1 M z‖ := by
        simpa only [gradH1_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (gradH1 M z) i
      exact mul_le_mul_of_nonneg_left hcoord (by norm_num)
    · have hge : (partialDeriv 2 p.toH1).val z ≤ M.val z := not_lt.1 (mt hmem.2 hz)
      rw [Set.indicator_of_notMem hz, norm_zero, heavisideUnsat_apply,
        ite_eq_right_iff.2 (fun h ↦ absurd h (not_lt.2 (sub_nonneg.2 hge))), abs_zero, mul_zero,
        zero_mul]
  have hg₂_elp : eLpNorm g₂ (ENNReal.ofReal q) torusMeasure =
      ENNReal.ofReal (1 / 2) * eLpNorm (gradH1 M) (ENNReal.ofReal q) (torusMeasure.restrict U) := by
    dsimp only [g₂]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hU'_meas.nullMeasurableSet, ← hres_eq,
      show (fun z ↦ (1 / 2 : ℝ) * ‖gradH1 M z‖) = (1 / 2 : ℝ) • fun z ↦ ‖gradH1 M z‖ from rfl,
      eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by norm_num),
      eLpNorm_norm]
    exact hMq.aestronglyMeasurable
  have hf₂_elp : eLpNorm f₂ (ENNReal.ofReal q) torusMeasure ≤
      ENNReal.ofReal (1 / 2) * eLpNorm (gradH1 M) (ENNReal.ofReal q) (torusMeasure.restrict U) :=
    (eLpNorm_mono_ae hf₂_meas hf₂_dom).trans_eq hg₂_elp
  have hf₂_mem : MemLp f₂ (ENNReal.ofReal q) torusMeasure := by
    rw [memLp_iff]
    exact hf₂_elp.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMq.eLpNorm_lt_top)
  have hF_eq : F_gradSol M PV_e p i = f₁ + f₂ := by
    ext z j
    rw [Pi.add_apply, PiLp.add_apply, F_gradSol_apply]
    simp only [f₁, f₂, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply,
      eq_comm]
    split_ifs <;> ring
  refine ⟨hF_eq ▸ hf₁_mem.add hf₂_mem, ?_⟩
  have htri : eLpNorm (F_gradSol M PV_e p i) (ENNReal.ofReal q) torusMeasure ≤
      eLpNorm (PV_e : T3 → ℝ) (ENNReal.ofReal q) torusMeasure +
      ENNReal.ofReal (1 / 2) * eLpNorm (gradH1 M) (ENNReal.ofReal q) (torusMeasure.restrict U) := by
    rw [hF_eq, ← hf₁_norm]
    exact (eLpNorm_add_le (f := f₁) (g := f₂) h1q).trans (add_le_add le_rfl hf₂_elp)
  have hfin1 : eLpNorm (PV_e : T3 → ℝ) (ENNReal.ofReal q) torusMeasure ≠ ⊤ :=
    hPVq.eLpNorm_ne_top
  have hfin2 : ENNReal.ofReal (1 / 2) *
      eLpNorm (gradH1 M) (ENNReal.ofReal q) (torusMeasure.restrict U) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMq.eLpNorm_ne_top
  calc (eLpNorm (F_gradSol M PV_e p i) (ENNReal.ofReal q) torusMeasure).toReal
      ≤ (eLpNorm (PV_e : T3 → ℝ) (ENNReal.ofReal q) torusMeasure +
          ENNReal.ofReal (1 / 2) *
            eLpNorm (gradH1 M) (ENNReal.ofReal q) (torusMeasure.restrict U)).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin1, hfin2⟩) htri
    _ = (eLpNorm (PV_e : T3 → ℝ) (ENNReal.ofReal q) torusMeasure).toReal + (1 / 2 : ℝ) *
          (eLpNorm (gradH1 M) (ENNReal.ofReal q) (torusMeasure.restrict U)).toReal := by
        rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]

private lemma norm_F_gradSol_L2_le (M : H1Torus) (PV_e : L2Torus) (p : ZeroMeanH1Dot)
    (i : Fin 3) {q : ℝ} (hq : 3 < q)
    (hFq : MemLp (F_gradSol M PV_e p i) (ENNReal.ofReal q) torusMeasure) :
    √(∫ x : T3, ‖F_gradSol M PV_e p i x‖ ^ 2 ∂torusMeasure) ≤
      ((2 * Real.pi) ^ 3) ^ (1 / 2 - 1 / q) *
        (eLpNorm (F_gradSol M PV_e p i) (ENNReal.ofReal q) torusMeasure).toReal := by
  have hq0 : 0 < q := by linarith
  have h2q : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ h2q hFq.aestronglyMeasurable
  rw [ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hq0.le] at hcmp
  have hvol_eq : (torusMeasure Set.univ) ^ (1 / 2 - 1 / q) =
      ENNReal.ofReal (((2 * Real.pi) ^ 3) ^ (1 / 2 - 1 / q)) := by
    have hr := torusMeasure_real_univ
    rw [measureReal_def] at hr
    have htu : torusMeasure Set.univ = ENNReal.ofReal ((2 * Real.pi) ^ 3) := by
      rw [← hr, ENNReal.ofReal_toReal (measure_ne_top torusMeasure Set.univ)]
    rw [htu, ENNReal.ofReal_rpow_of_nonneg (by positivity)
      (sub_nonneg.2 (one_div_le_one_div_of_le (by norm_num) (by linarith)))]
  rw [hvol_eq] at hcmp
  have hF2 := memLp_F_gradSol M PV_e p i
  have hl2 : √(∫ x : T3, ‖F_gradSol M PV_e p i x‖ ^ 2 ∂torusMeasure) =
      (eLpNorm (F_gradSol M PV_e p i) 2 torusMeasure).toReal := by
    rw [← hF2.norm_toLp_sq, Real.sqrt_sq (norm_nonneg _), Lp.norm_toLp]
  rw [hl2]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top hFq.eLpNorm_ne_top ENNReal.ofReal_ne_top)
    hcmp).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_comm])

private lemma div_ball_estimate_explicit {q : ℝ} (hq : 3 < q)
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r)
    {A : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsUniformlyElliptic (Metric.ball x₀ r) A (1 / 2) 1)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Metric.ball x₀ r)))
    (v : TauCeti.W1p0 volume ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ 2)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hFq : MemLp F (ENNReal.ofReal q) (volume.restrict (Metric.ball x₀ r)))
    (hsol : ∀ ψ : TauCeti.W1p0 volume ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ 2,
      TauCeti.PDE.energyFormH1 A 0 0
        (v : TauCeti.W1p volume ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ 2)
        (ψ : TauCeti.W1p volume ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ 2) =
        -∫ x in Metric.ball x₀ r, ⟪F x, TauCeti.W1p.gradient
          (ψ : TauCeti.W1p volume ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ 2) x⟫_ℝ) :
    ∫ x in Metric.ball x₀ r, ‖TauCeti.W1p.gradient
        (v : TauCeti.W1p volume ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ 2) x‖ ^ 2 ≤
      (4 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ^ (1 - 2 / q)) *
        (eLpNorm F (ENNReal.ofReal q) (volume.restrict (Metric.ball x₀ r))).toReal ^ 2 *
        r ^ ((3 : ℝ) - 2 + 2 * (1 - 3 / q)) := by
  have h2q : (2 : ℝ) ≤ q := by linarith
  let vol0 : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hvol0 : 0 < vol0 :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hAB : TauCeti.PDE.UniformlyEllipticOn
      ((⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ : Opens _) : Set _) A (1 / 2) 1 :=
    hA.toUniformlyEllipticOn ⟨x₀, Metric.mem_ball_self hr⟩
  have hel := Measure.eLpNorm_ball_le_mul_rpow volume (f := F) (p₀ := 2) (p := q)
    (x₀ := x₀) (R := r) two_pos h2q hFq.aestronglyMeasurable
  rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num, finrank_euclideanSpace_fin] at hel
  have hF2 : MemLp F 2 (volume.restrict (Metric.ball x₀ r)) := by
    rw [memLp_iff]
    exact hel.trans_lt (ENNReal.mul_lt_top hFq.eLpNorm_lt_top ENNReal.ofReal_lt_top)
  let v' : TauCeti.W1p volume ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ 2 := v
  let N_2 : ℝ := (eLpNorm F 2 (volume.restrict (Metric.ball x₀ r))).toReal
  let N_q : ℝ := (eLpNorm F (ENNReal.ofReal q) (volume.restrict (Metric.ball x₀ r))).toReal
  let G : ℝ := √(∫ x in Metric.ball x₀ r, ‖TauCeti.W1p.gradient v' x‖ ^ 2)
  have hGsq : ∫ x in Metric.ball x₀ r, ‖TauCeti.W1p.gradient v' x‖ ^ 2 = G ^ 2 :=
    (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
  have he2_real : N_2 ≤ N_q * (r ^ 3 * vol0) ^ (1 / 2 - 1 / q) := by
    have hr' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hFq.eLpNorm_lt_top.ne ENNReal.ofReal_ne_top) hel
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hr'
  have hcoer : (1 / 2 : ℝ) * G ^ 2 ≤ TauCeti.PDE.energyFormH1 A 0 0 v' v' := by
    have hmc := hAB.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift
      (b := 0) (c := 0) (gamma := 0) hA_meas aestronglyMeasurable_const
      (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) v'
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq] at hmc
    change (1 / 2 : ℝ) * ∫ x in Metric.ball x₀ r, ‖TauCeti.W1p.gradient v' x‖ ^ 2 ≤ _ at hmc
    rwa [hGsq] at hmc
  have hrhs_le : TauCeti.PDE.energyFormH1 A 0 0 v' v' ≤ N_2 * G := by
    have hsolv := hsol v; dsimp only [v']; rw [hsolv]
    have heq : ∫ x in Metric.ball x₀ r, ⟪F x, TauCeti.W1p.gradient v' x⟫_ℝ =
        ∫ x in Metric.ball x₀ r, ⟪hF2.toLp F x, TauCeti.W1p.gradient v' x⟫_ℝ :=
      integral_congr_ae (hF2.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
    have hin : -∫ x in Metric.ball x₀ r, ⟪F x, TauCeti.W1p.gradient v' x⟫_ℝ ≤
        |⟪hF2.toLp F, TauCeti.W1p.gradient v'⟫_ℝ| := by
      rw [heq, ← L2.inner_def]; exact neg_le_abs _
    refine hin.trans ((abs_real_inner_le_norm _ _).trans_eq ?_)
    rw [Lp.norm_toLp, ← Real.sqrt_sq (norm_nonneg (TauCeti.W1p.gradient _)),
      ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]; rfl
  have hlin_G : (1 / 2 : ℝ) * G ≤ N_2 := by
    have h1 := hcoer.trans hrhs_le
    rcases (Real.sqrt_nonneg _).eq_or_lt with h0 | hpos
    · rw [show G = 0 from h0.symm, mul_zero]; exact ENNReal.toReal_nonneg
    · rw [sq, ← mul_assoc] at h1; exact le_of_mul_le_mul_right h1 hpos
  have hG_nn : 0 ≤ G := Real.sqrt_nonneg _
  have hN2_nn : 0 ≤ N_2 := ENNReal.toReal_nonneg
  have hsq_G : G ^ 2 ≤ 4 * N_2 ^ 2 := by
    have h1 : G ≤ 2 * N_2 := by linarith
    exact (pow_le_pow_left₀ hG_nn h1 2).trans_eq (by ring)
  rw [show ∫ x in Metric.ball x₀ r, ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume
      ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ 2) x‖ ^ 2 = G ^ 2 from hGsq]
  refine hsq_G.trans ?_
  calc 4 * N_2 ^ 2 ≤ 4 * (N_q * (r ^ 3 * vol0) ^ (1 / 2 - 1 / q)) ^ 2 := by gcongr
    _ = (4 * vol0 ^ (1 - 2 / q)) * N_q ^ 2 * r ^ ((3 : ℝ) - 2 + 2 * (1 - 3 / q)) := by
        have hpow_v : ((r ^ 3 * vol0) ^ (1 / 2 - 1 / q)) ^ 2 =
            vol0 ^ (1 - 2 / q) * r ^ ((3 : ℝ) - 2 + 2 * (1 - 3 / q)) := by
          rw [← Real.rpow_natCast ((r ^ 3 * vol0) ^ _) 2, ← Real.rpow_mul (by positivity),
            Nat.cast_ofNat, show (1 / 2 - 1 / q) * 2 = 1 - 2 / q by ring,
            Real.mul_rpow (by positivity) hvol0.le, ← Real.rpow_natCast r 3, Nat.cast_ofNat,
            ← Real.rpow_mul hr.le,
            show (3 : ℝ) * (1 - 2 / q) = (3 : ℝ) - 2 + 2 * (1 - 3 / q) by ring, mul_comm]
        rw [mul_pow, hpow_v]; ring

section

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup

private lemma holder_cty_grad_lift_sol (M : H1Torus) (PV_e : L2Torus) (p : ZeroMeanH1Dot)
    (i : Fin 3) (u_i : ZeroMeanH1Dot)
    (hF2 : MemLp (F_gradSol M PV_e p i) 2 torusMeasure)
    (hu_sol : ∀ ψ : ZeroMeanH1Dot,
      ∫ z : T3, ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A_gradSol p M z) (gradH1 u_i.toH1 z),
          gradH1 ψ.toH1 z⟫_ℝ ∂torusMeasure =
        -∫ z : T3, ⟪F_gradSol M PV_e p i z, gradH1 ψ.toH1 z⟫_ℝ ∂torusMeasure)
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r) (hr_pi : r ≤ Real.pi)
    {B : Opens (EuclideanSpace ℝ (Fin 3))} (hB : (B : Set _) = Metric.ball x₀ r)
    (hB_bdd : Bornology.IsBounded (B : Set (EuclideanSpace ℝ (Fin 3))))
    (uB w : TauCeti.W1p volume B 2)
    (huB : uB = liftW1p (Omega := B) hB_bdd u_i.toH1)
    (hw_eq : ∀ ψ : TauCeti.W1p0 volume B 2,
      TauCeti.PDE.energyFormH1 (fun x ↦ A_gradSol p M (toTorus x)) 0 0 w
        (ψ : TauCeti.W1p volume B 2) = (0 : StrongDual ℝ (TauCeti.W1p0 volume B 2)) ψ)
    (v : TauCeti.W1p0 volume B 2) (hv : (v : TauCeti.W1p volume B 2) = uB - w)
    (ψ : TauCeti.W1p0 volume B 2) :
    TauCeti.PDE.energyFormH1 (fun x ↦ A_gradSol p M (toTorus x)) 0 0
        (v : TauCeti.W1p volume B 2) (ψ : TauCeti.W1p volume B 2) =
      -∫ x in Metric.ball x₀ r, ⟪liftTorusVec (F_gradSol M PV_e p i) x,
        TauCeti.W1p.gradient (ψ : TauCeti.W1p volume B 2) x⟫_ℝ := by
  let A_eucl : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ :=
    fun x ↦ A_gradSol p M (toTorus x)
  have hA_unif : IsUniformlyElliptic (B : Set _) A_eucl (1 / 2) 1 :=
    (isUniformlyElliptic_A_gradSol p M).comp_toTorus.mono_set (V := (B : Set _))
      fun _ _ ↦ Set.mem_univ _
  have hA_on : TauCeti.PDE.UniformlyEllipticOn (B : Set _) A_eucl (1 / 2) 1 :=
    hA_unif.toUniformlyEllipticOn ⟨x₀, hB ▸ Metric.mem_ball_self hr⟩
  have hA_meas : AEStronglyMeasurable A_eucl (volume.restrict (B : Set _)) :=
    aestronglyMeasurable_comp_toTorus_gr (aestronglyMeasurable_A_gradSol p M) _
  have hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A_eucl x)
      ((0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x)
      ((0 : EuclideanSpace ℝ (Fin 3) → ℝ) x)) ⊤ (volume.restrict (B : Set _)) :=
    TauCeti.PDE.memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0)
      hA_on.upper_nonneg hA_meas aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _ hx η ξ ↦ hA_on.upper_bound hx η ξ) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have hAm : MemLp (fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A_gradSol p M z)
      (gradH1 u_i.toH1 z)) 2 torusMeasure := by
    have hgm : AEStronglyMeasurable (fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
        (A_gradSol p M z) (gradH1 u_i.toH1 z)) torusMeasure :=
      (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        ((Matrix.continuous_toEuclideanCLM.comp_aestronglyMeasurable
          (aestronglyMeasurable_A_gradSol p M)).prodMk (aestronglyMeasurable_gradH1 u_i.toH1))
    refine (memLp_two_iff_integrable_sq_norm hgm).2
      (((memLp_gradH1_torus_gr u_i.toH1).norm.integrable_sq.const_mul (1 ^ 2)).mono'
        (hgm.norm.pow 2) (Eventually.of_forall fun z ↦ ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (((Matrix.toEuclideanCLM (𝕜 := ℝ) (A_gradSol p M z)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((isUniformlyElliptic_A_gradSol p M).opNorm_le z)
          (norm_nonneg _))) 2
  have hB_sub : (B : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.ball x₀ r := hB.subset
  have heq_integrand :
      (fun x ↦ TauCeti.PDE.matrixBilinearForm (A_eucl x)
          (TauCeti.W1p.gradient (ψ : TauCeti.W1p volume B 2) x)
          (TauCeti.W1p.gradient uB x)) =ᵐ[volume.restrict (B : Set _)]
        fun x ↦ ⟪liftTorusVec (fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A_gradSol p M z)
            (gradH1 u_i.toH1 z)) x,
          TauCeti.W1p.gradient (ψ : TauCeti.W1p volume B 2) x⟫_ℝ := by
    have huBg := huB ▸ liftW1p_gradient_ae (Omega := B) hB_bdd u_i.toH1
    filter_upwards [huBg] with x hx
    rw [hx, TauCeti.PDE.matrixBilinearForm_apply, real_inner_comm,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [liftTorusVec_apply, A_eucl, Matrix.toEuclideanCLM_apply_apply]; rfl
  have huB_eq : TauCeti.PDE.energyFormH1 A_eucl 0 0 uB (ψ : TauCeti.W1p volume B 2) =
      -∫ x in Metric.ball x₀ r, ⟪liftTorusVec (F_gradSol M PV_e p i) x,
        TauCeti.W1p.gradient (ψ : TauCeti.W1p volume B 2) x⟫_ℝ := by
    calc TauCeti.PDE.energyFormH1 A_eucl 0 0 uB (ψ : TauCeti.W1p volume B 2)
        = ∫ x in (B : Set _), TauCeti.PDE.matrixBilinearForm (A_eucl x)
            (TauCeti.W1p.gradient (ψ : TauCeti.W1p volume B 2) x)
            (TauCeti.W1p.gradient uB x) :=
          TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral _ _ _
      _ = ∫ x in (B : Set _), ⟪liftTorusVec (fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
            (A_gradSol p M z) (gradH1 u_i.toH1 z)) x,
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume B 2) x⟫_ℝ :=
          integral_congr_ae heq_integrand
      _ = ∫ z : T3, ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A_gradSol p M z) (gradH1 u_i.toH1 z),
            gradH1 (periodizeW1p0ZeroMean (B := B) (x₀ := x₀) (r := r)
              hB_sub hr_pi ψ).toH1 z⟫_ℝ ∂torusMeasure :=
          liftW1p_test_zeroMean_eq (B := B) (x₀ := x₀) (r := r) hB_sub hr_pi hAm ψ
      _ = -∫ z : T3, ⟪F_gradSol M PV_e p i z, gradH1 (periodizeW1p0ZeroMean (B := B)
            (x₀ := x₀) (r := r) hB_sub hr_pi ψ).toH1 z⟫_ℝ ∂torusMeasure :=
          hu_sol _
      _ = -∫ x in (B : Set _), ⟪liftTorusVec (F_gradSol M PV_e p i) x,
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume B 2) x⟫_ℝ :=
          congrArg Neg.neg (liftW1p_test_zeroMean_eq (B := B) (x₀ := x₀) (r := r)
            hB_sub hr_pi hF2 ψ).symm
      _ = -∫ x in Metric.ball x₀ r, ⟪liftTorusVec (F_gradSol M PV_e p i) x,
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume B 2) x⟫_ℝ :=
          congrArg (fun S ↦ -∫ x, ⟪liftTorusVec (F_gradSol M PV_e p i) x,
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume B 2) x⟫_ℝ ∂volume.restrict S) hB
  have hsub : TauCeti.PDE.energyFormH1 A_eucl 0 0 (v : TauCeti.W1p volume B 2)
      (ψ : TauCeti.W1p volume B 2) =
      TauCeti.PDE.energyFormH1 A_eucl 0 0 uB (ψ : TauCeti.W1p volume B 2) -
        TauCeti.PDE.energyFormH1 A_eucl 0 0 w (ψ : TauCeti.W1p volume B 2) := by
    rw [hv]
    exact TauCeti.PDE.energyFormH1_sub_left (a := A_eucl) (b := 0) (c := 0) hcoeff uB
      (ψ : TauCeti.W1p volume B 2) w
  have hw_zero : TauCeti.PDE.energyFormH1 A_eucl 0 0 w (ψ : TauCeti.W1p volume B 2) = 0 :=
    (hw_eq ψ).trans rfl
  exact (hsub.trans (congrArg₂ (· - ·) huB_eq hw_zero)).trans (sub_zero _)

private lemma holder_cty_grad_step {q α₁ C_hom C_div β γ : ℝ} (hq : 3 < q)
    (hC_hom : 0 < C_hom) (hC_div : 0 ≤ C_div) (hγ : 0 ≤ γ)
    (hβ_le : β ≤ (3 : ℝ) - 2 + 2 * (1 - 3 / q))
    (hdg : ∀ {Omega : Opens (EuclideanSpace ℝ (Fin 3))}
        {A : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
        {w : TauCeti.W1p volume Omega 2} {x₀ : EuclideanSpace ℝ (Fin 3)} {ρ R : ℝ},
        IsUniformlyElliptic (Omega : Set _) A (1 / 2) 1 →
        AEStronglyMeasurable A (volume.restrict Omega) →
        (∀ v : TauCeti.W1p0 volume Omega 2,
          TauCeti.PDE.energyFormH1 A 0 0 w (v : TauCeti.W1p volume Omega 2) = 0) →
        0 < ρ → ρ ≤ R → Metric.ball x₀ R ⊆ (Omega : Set _) →
        ∫ x in Metric.ball x₀ ρ, ‖TauCeti.W1p.gradient w x‖ ^ 2 ≤
          C_hom * (ρ / R) ^ ((3 : ℝ) - 2 + 2 * α₁) *
            ∫ x in Metric.ball x₀ R, ‖TauCeti.W1p.gradient w x‖ ^ 2)
    (hγ_eq : (3 : ℝ) - 2 + 2 * α₁ = γ)
    (M : H1Torus) (PV_e : L2Torus) (p : ZeroMeanH1Dot) (i : Fin 3)
    (u_i : ZeroMeanH1Dot)
    (hF_mem : MemLp (F_gradSol M PV_e p i) (ENNReal.ofReal q) torusMeasure)
    (hF2 : MemLp (F_gradSol M PV_e p i) 2 torusMeasure)
    (hC_div_eq :
      C_div = 4 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ^ (1 - 2 / q))
    (hu_sol : ∀ ψ : ZeroMeanH1Dot,
      ∫ z : T3, ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A_gradSol p M z) (gradH1 u_i.toH1 z),
          gradH1 ψ.toH1 z⟫_ℝ ∂torusMeasure =
        -∫ z : T3, ⟪F_gradSol M PV_e p i z, gradH1 ψ.toH1 z⟫_ℝ ∂torusMeasure)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (ρ r : ℝ) (hρ : 0 < ρ) (hρr : ρ ≤ r) (hr1 : r ≤ 1) :
    ∫ x in Metric.ball x₀ ρ, ‖liftTorusVec (gradH1 u_i.toH1) x‖ ^ 2 ≤
      (4 * C_hom) * (ρ / r) ^ γ *
          (∫ x in Metric.ball x₀ r, ‖liftTorusVec (gradH1 u_i.toH1) x‖ ^ 2) +
        ((4 * C_hom + 2) * C_div *
          (eLpNorm (F_gradSol M PV_e p i) (ENNReal.ofReal q) torusMeasure).toReal ^ 2) * r ^ β := by
  have hr : 0 < r := hρ.trans_le hρr
  have hr_pi : r ≤ Real.pi := hr1.trans (by linarith [Real.two_le_pi])
  let B : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
  let uB : TauCeti.W1p volume B 2 := liftW1p (Omega := B) Metric.isBounded_ball u_i.toH1
  let A_eucl : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ :=
    fun x ↦ A_gradSol p M (toTorus x)
  have hA_unif : IsUniformlyElliptic (B : Set _) A_eucl (1 / 2) 1 :=
    (isUniformlyElliptic_A_gradSol p M).comp_toTorus.mono_set (V := (B : Set _))
      fun _ _ ↦ Set.mem_univ _
  have hA_on : TauCeti.PDE.UniformlyEllipticOn (B : Set _) A_eucl (1 / 2) 1 :=
    hA_unif.toUniformlyEllipticOn ⟨x₀, Metric.mem_ball_self hr⟩
  have hA_meas : AEStronglyMeasurable A_eucl (volume.restrict (B : Set _)) :=
    aestronglyMeasurable_comp_toTorus_gr (aestronglyMeasurable_A_gradSol p M) _
  obtain ⟨w, ⟨hwu, hw_eq⟩, _⟩ :=
    hA_on.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball
      hA_meas (b := 0) (c := 0) aestronglyMeasurable_const aestronglyMeasurable_const
      (beta := 0) (fun _ _ ↦ by simp) (gamma := 0) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl)
      (z := x₀) (R := r) subset_rfl (by norm_num) 0 uB
  have hvw_mem : uB - w ∈ TauCeti.w1p0Submodule volume B 2 := by
    rw [← neg_sub w uB]
    exact (TauCeti.w1p0Submodule volume B 2).neg_mem hwu
  let v : TauCeti.W1p0 volume B 2 := ⟨uB - w, hvw_mem⟩
  let F_eucl : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    liftTorusVec (F_gradSol M PV_e p i)
  have hF_eucl_le :
      eLpNorm F_eucl (ENNReal.ofReal q) (volume.restrict (Metric.ball x₀ r)) ≤
        eLpNorm (F_gradSol M PV_e p i) (ENNReal.ofReal q) torusMeasure := by
    dsimp only [F_eucl]; rw [liftTorusVec_def]
    exact eLpNorm_ball_comp_toTorus_le (aestronglyMeasurable_F_gradSol_gr M PV_e p i)
      (ENNReal.ofReal q) x₀ hr_pi
  have hF_eucl_q : MemLp F_eucl (ENNReal.ofReal q) (volume.restrict (Metric.ball x₀ r)) := by
    rw [memLp_iff]; exact hF_eucl_le.trans_lt hF_mem.eLpNorm_lt_top
  have hv_sol (ψ : TauCeti.W1p0 volume B 2) :
      TauCeti.PDE.energyFormH1 A_eucl 0 0 (v : TauCeti.W1p volume B 2)
          (ψ : TauCeti.W1p volume B 2) =
        -∫ x in Metric.ball x₀ r, ⟪F_eucl x, TauCeti.W1p.gradient
          (ψ : TauCeti.W1p volume B 2) x⟫_ℝ :=
    holder_cty_grad_lift_sol M PV_e p i u_i hF2 hu_sol hr hr_pi rfl Metric.isBounded_ball
      uB w rfl hw_eq v rfl ψ
  let N_q := (eLpNorm (F_gradSol M PV_e p i) (ENNReal.ofReal q) torusMeasure).toReal
  have hv_est : ∫ x in Metric.ball x₀ r, ‖TauCeti.W1p.gradient
      (v : TauCeti.W1p volume B 2) x‖ ^ 2 ≤ C_div * N_q ^ 2 * r ^ β := by
    have hdv := div_ball_estimate_explicit hq hr hA_unif hA_meas v F_eucl hF_eucl_q hv_sol
    have hFnq : (eLpNorm F_eucl (ENNReal.ofReal q) (volume.restrict (Metric.ball x₀ r))).toReal ≤
        N_q := ENNReal.toReal_mono hF_mem.eLpNorm_ne_top hF_eucl_le
    have hpow_r : r ^ ((3 : ℝ) - 2 + 2 * (1 - 3 / q)) ≤ r ^ β :=
      Real.rpow_le_rpow_of_exponent_ge hr hr1 hβ_le
    rw [← hC_div_eq] at hdv
    calc ∫ x in Metric.ball x₀ r, ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume B 2) x‖ ^ 2
        ≤ C_div * (eLpNorm F_eucl (ENNReal.ofReal q) (volume.restrict (Metric.ball x₀ r))).toReal ^
            2 * r ^ ((3 : ℝ) - 2 + 2 * (1 - 3 / q)) := hdv
      _ ≤ C_div * N_q ^ 2 * r ^ β := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ ENNReal.toReal_nonneg hFnq 2) hC_div)
            hpow_r (by positivity) (by positivity)
  have hw_hom := hdg (Omega := B) (A := A_eucl) (w := w) (x₀ := x₀) (ρ := ρ) (R := r)
    hA_unif hA_meas (fun ψ ↦ (hw_eq ψ).trans rfl) hρ hρr subset_rfl
  have hsplit_add (S : Set (EuclideanSpace ℝ (Fin 3))) (hSB : S ⊆ (B : Set _))
      (a b c : TauCeti.W1p volume B 2) (hc : a = b + c) :
      (∫ x in S, ‖TauCeti.W1p.gradient a x‖ ^ 2) ≤
        2 * (∫ x in S, ‖TauCeti.W1p.gradient b x‖ ^ 2) +
          2 * (∫ x in S, ‖TauCeti.W1p.gradient c x‖ ^ 2) := by
    have hi_a : IntegrableOn (fun x ↦ ‖TauCeti.W1p.gradient a x‖ ^ 2) S volume :=
      IntegrableOn.mono_set (Lp.memLp (TauCeti.W1p.gradient a)).norm.integrable_sq hSB
    have hi_b : IntegrableOn (fun x ↦ ‖TauCeti.W1p.gradient b x‖ ^ 2) S volume :=
      IntegrableOn.mono_set (Lp.memLp (TauCeti.W1p.gradient b)).norm.integrable_sq hSB
    have hi_c : IntegrableOn (fun x ↦ ‖TauCeti.W1p.gradient c x‖ ^ 2) S volume :=
      IntegrableOn.mono_set (Lp.memLp (TauCeti.W1p.gradient c)).norm.integrable_sq hSB
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi_b.const_mul 2)
      (hi_c.const_mul 2)]
    refine integral_mono_ae hi_a ((hi_b.const_mul 2).add (hi_c.const_mul 2)) ?_
    have hga : TauCeti.W1p.gradient a = TauCeti.W1p.gradient b + TauCeti.W1p.gradient c := by
      rw [hc, TauCeti.W1p.gradient_add]
    have hae : (TauCeti.W1p.gradient a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =ᵐ[
        volume.restrict S] fun x ↦ TauCeti.W1p.gradient b x + TauCeti.W1p.gradient c x := by
      rw [hga]
      exact ae_restrict_of_ae_restrict_of_subset hSB
        (Lp.coeFn_add (TauCeti.W1p.gradient b) (TauCeti.W1p.gradient c))
    filter_upwards [hae] with x hx
    rw [hx]
    have h2 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le (TauCeti.W1p.gradient b x) (TauCeti.W1p.gradient c x)) 2
    nlinarith [sq_nonneg (‖TauCeti.W1p.gradient b x‖ - ‖TauCeti.W1p.gradient c x‖)]
  have hu_split : (∫ x in Metric.ball x₀ ρ, ‖TauCeti.W1p.gradient uB x‖ ^ 2) ≤
      2 * (∫ x in Metric.ball x₀ ρ, ‖TauCeti.W1p.gradient w x‖ ^ 2) +
        2 * (∫ x in Metric.ball x₀ ρ, ‖TauCeti.W1p.gradient
          (v : TauCeti.W1p volume B 2) x‖ ^ 2) :=
    hsplit_add (Metric.ball x₀ ρ) (Metric.ball_subset_ball hρr) uB w (v : TauCeti.W1p volume B 2)
      (by dsimp only [v]; abel)
  have hw_split : (∫ x in Metric.ball x₀ r, ‖TauCeti.W1p.gradient w x‖ ^ 2) ≤
      2 * (∫ x in Metric.ball x₀ r, ‖TauCeti.W1p.gradient uB x‖ ^ 2) +
        2 * (∫ x in Metric.ball x₀ r, ‖TauCeti.W1p.gradient
          (-v : TauCeti.W1p volume B 2) x‖ ^ 2) :=
    hsplit_add (Metric.ball x₀ r) subset_rfl w uB (-v : TauCeti.W1p volume B 2)
      (by dsimp only [v]; abel)
  have hneg_v : ∫ x in Metric.ball x₀ r, ‖TauCeti.W1p.gradient
        (-v : TauCeti.W1p volume B 2) x‖ ^ 2 =
      ∫ x in Metric.ball x₀ r, ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume B 2) x‖ ^ 2 := by
    rw [TauCeti.W1p.gradient_neg]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg (TauCeti.W1p.gradient (v : TauCeti.W1p volume B 2))] with x hx
    rw [hx, Pi.neg_apply, norm_neg]
  have hv_mono : ∫ x in Metric.ball x₀ ρ, ‖TauCeti.W1p.gradient
        (v : TauCeti.W1p volume B 2) x‖ ^ 2 ≤
      ∫ x in Metric.ball x₀ r, ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume B 2) x‖ ^ 2 :=
    setIntegral_mono_set
      (Lp.memLp (TauCeti.W1p.gradient (v : TauCeti.W1p volume B 2))).norm.integrable_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Metric.ball_subset_ball hρr).eventuallySubset
  have hu_eq_ρ : ∫ x in Metric.ball x₀ ρ, ‖TauCeti.W1p.gradient uB x‖ ^ 2 =
      ∫ x in Metric.ball x₀ ρ, ‖liftTorusVec (gradH1 u_i.toH1) x‖ ^ 2 :=
    integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset
      (Metric.ball_subset_ball hρr : Metric.ball x₀ ρ ⊆ (B : Set _))
      (liftW1p_gradient_ae (Omega := B) Metric.isBounded_ball u_i.toH1)).mono
      fun _ hx ↦ by dsimp only at hx ⊢; rw [hx])
  have hu_eq_r : ∫ x in Metric.ball x₀ r, ‖TauCeti.W1p.gradient uB x‖ ^ 2 =
      ∫ x in Metric.ball x₀ r, ‖liftTorusVec (gradH1 u_i.toH1) x‖ ^ 2 :=
    integral_congr_ae ((liftW1p_gradient_ae (Omega := B) Metric.isBounded_ball u_i.toH1).mono
      fun _ hx ↦ by dsimp only at hx ⊢; rw [hx])
  have hrpow_le1 : (ρ / r) ^ γ ≤ 1 :=
    Real.rpow_le_one (div_nonneg hρ.le hr.le) ((div_le_one hr).2 hρr) hγ
  have hrpow_nn : 0 ≤ (ρ / r) ^ γ := Real.rpow_nonneg (div_nonneg hρ.le hr.le) _
  have hIv_nn : 0 ≤ ∫ x in Metric.ball x₀ r, ‖TauCeti.W1p.gradient
      (v : TauCeti.W1p volume B 2) x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hw_hom' : ∫ x in Metric.ball x₀ ρ, ‖TauCeti.W1p.gradient w x‖ ^ 2 ≤
      C_hom * (ρ / r) ^ γ * (∫ x in Metric.ball x₀ r, ‖TauCeti.W1p.gradient w x‖ ^ 2) := by
    simpa only [hγ_eq] using hw_hom
  have hcoeff_bd : 4 * C_hom * (ρ / r) ^ γ + 2 ≤ 4 * C_hom + 2 :=
    add_le_add (mul_le_of_le_one_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hC_hom.le)
      hrpow_le1) le_rfl
  rw [hneg_v] at hw_split
  rw [← hu_eq_ρ, ← hu_eq_r]
  calc ∫ x in Metric.ball x₀ ρ, ‖TauCeti.W1p.gradient uB x‖ ^ 2
      ≤ 2 * (C_hom * (ρ / r) ^ γ *
            (∫ x in Metric.ball x₀ r, ‖TauCeti.W1p.gradient w x‖ ^ 2)) +
          2 * (∫ x in Metric.ball x₀ r, ‖TauCeti.W1p.gradient
            (v : TauCeti.W1p volume B 2) x‖ ^ 2) :=
        hu_split.trans (add_le_add (mul_le_mul_of_nonneg_left hw_hom' zero_le_two)
          (mul_le_mul_of_nonneg_left hv_mono zero_le_two))
    _ ≤ 2 * (C_hom * (ρ / r) ^ γ *
            (2 * (∫ x in Metric.ball x₀ r, ‖TauCeti.W1p.gradient uB x‖ ^ 2) +
              2 * (∫ x in Metric.ball x₀ r, ‖TauCeti.W1p.gradient
                (v : TauCeti.W1p volume B 2) x‖ ^ 2))) +
          2 * (∫ x in Metric.ball x₀ r, ‖TauCeti.W1p.gradient
            (v : TauCeti.W1p volume B 2) x‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hw_split (mul_nonneg hC_hom.le hrpow_nn)) zero_le_two)
          le_rfl
    _ = (4 * C_hom) * (ρ / r) ^ γ * (∫ x in Metric.ball x₀ r, ‖TauCeti.W1p.gradient uB x‖ ^ 2) +
          (4 * C_hom * (ρ / r) ^ γ + 2) * (∫ x in Metric.ball x₀ r, ‖TauCeti.W1p.gradient
            (v : TauCeti.W1p volume B 2) x‖ ^ 2) := by ring
    _ ≤ (4 * C_hom) * (ρ / r) ^ γ * (∫ x in Metric.ball x₀ r, ‖TauCeti.W1p.gradient uB x‖ ^ 2) +
          (4 * C_hom + 2) * (C_div * N_q ^ 2 * r ^ β) :=
        add_le_add le_rfl (mul_le_mul hcoeff_bd hv_est hIv_nn (by positivity))
    _ = (4 * C_hom) * (ρ / r) ^ γ * (∫ x in Metric.ball x₀ r, ‖TauCeti.W1p.gradient uB x‖ ^ 2) +
          ((4 * C_hom + 2) * C_div * N_q ^ 2) * r ^ β := by ring

end

private lemma holder_cty_grad_coord {q : ℝ} (hq : 3 < q) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ α ≤ 1 - 3 / q ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (M : H1Torus) (PV_e : L2Torus) (p : ZeroMeanH1Dot)
        (pH2 : H2Torus),
        PeriodicSobolev.toLower (by decide : 1 ≤ 2) pH2 = p.toH1 →
        weakSolution M.val (l2ToHMinus1 PV_e) p →
        MemLp (gradH1 M) (ENNReal.ofReal q)
          (torusMeasure.restrict {z : T3 | M.val z < (partialDeriv 2 p.toH1).val z}) →
        MemLp (PV_e : T3 → ℝ) (ENNReal.ofReal q) torusMeasure →
        ∀ i : Fin 3,
          let N_M := (eLpNorm (gradH1 M) (ENNReal.ofReal q)
            (torusMeasure.restrict {z : T3 | M.val z < (partialDeriv 2 p.toH1).val z})).toReal
          let N_PV := (eLpNorm (PV_e : T3 → ℝ) (ENNReal.ofReal q) torusMeasure).toReal
          ∃ g_i : C(T3, ℝ),
            ((partialDeriv i p.toH1).val : T3 → ℝ) =ᵐ[torusMeasure] g_i ∧
            (∀ z : T3, |g_i z| ≤ C * (N_M + N_PV)) ∧
            HolderWith (Real.toNNReal (C * (N_M + N_PV))) (Real.toNNReal α)
              (fun x : EuclideanSpace ℝ (Fin 3) ↦ g_i (toTorus x)) := by
  obtain ⟨α₁, hα₁0, hα₁1, C_hom, hC_hom, hdg⟩ :=
    campanato_formulation_hom_DG 3 (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
  let α : ℝ := min (α₁ / 2) (1 - 3 / q)
  have hα_pos : 0 < α := lt_min (half_pos hα₁0) (sub_pos.2 ((div_lt_one (by linarith)).2 hq))
  have hα_lt_α₁ : α < α₁ := (min_le_left _ _).trans_lt (half_lt_self hα₁0)
  have hα_lt1 : α < 1 := hα_lt_α₁.trans hα₁1
  have hα_le_q : α ≤ 1 - 3 / q := min_le_right _ _
  let β : ℝ := 1 + 2 * α
  let γ : ℝ := 1 + 2 * α₁
  let δ : ℝ := 1 + α + α₁
  have hβγ : β < γ := by dsimp only [β, γ]; linarith
  have hδγ : δ < γ := by dsimp only [δ, γ]; linarith
  let A_iter : ℝ := 4 * C_hom
  obtain ⟨C_iter, hC_iter, hiter⟩ :=
    technical_lemma_inhom_DG (A := A_iter) (β := β) (γ := γ) (δ := δ) (by positivity) hβγ hδγ
  obtain ⟨C_camp, hC_camp, hsuff⟩ := suff_Campanato_cond_gradients hα_pos hα_lt1
  let vol0 : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hvol0 : 0 < vol0 :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  let C_div : ℝ := 4 * vol0 ^ (1 - 2 / q)
  let B₀ : ℝ := (4 * C_hom + 2) * C_div
  let C_T : ℝ := ((2 * Real.pi) ^ 3) ^ (1 / 2 - 1 / q)
  let K_mult : ℝ := Real.sqrt (C_iter * (4 * C_T ^ 2 + B₀))
  let C_final : ℝ := C_camp * (K_mult + 2 * C_T)
  have hC_final : 0 < C_final := by
    refine mul_pos hC_camp (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) ?_)
    have hCT : 0 < C_T := Real.rpow_pos_of_pos (pow_pos Real.two_pi_pos 3) _
    positivity
  refine ⟨α, hα_pos, hα_lt1, hα_le_q, C_final, hC_final,
    fun M PV_e p pH2 hpH2 hp hMq hPVq i ↦ ?_⟩
  let u_i : ZeroMeanH1Dot := ⟨partialDeriv i pH2, isPeriodicZeroMean_partialDeriv i pH2⟩
  let F_i := F_gradSol M PV_e p i
  have hFq := memLp_F_gradSol_q M PV_e p i hq hMq hPVq
  have hF2 : MemLp F_i 2 torusMeasure := memLp_F_gradSol M PV_e p i
  let N_M := (eLpNorm (gradH1 M) (ENNReal.ofReal q)
    (torusMeasure.restrict {z : T3 | M.val z < (partialDeriv 2 p.toH1).val z})).toReal
  let N_PV := (eLpNorm (PV_e : T3 → ℝ) (ENNReal.ofReal q) torusMeasure).toReal
  let N_q := (eLpNorm F_i (ENNReal.ofReal q) torusMeasure).toReal
  have hNq_bd : N_q ≤ N_PV + N_M := by
    have hle := hFq.2
    have hNM0 : 0 ≤ N_M := ENNReal.toReal_nonneg
    linarith
  have hu_sol (ψ : ZeroMeanH1Dot) :
      ∫ z : T3, ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A_gradSol p M z) (gradH1 u_i.toH1 z),
          gradH1 ψ.toH1 z⟫_ℝ ∂torusMeasure =
        -∫ z : T3, ⟪F_i z, gradH1 ψ.toH1 z⟫_ℝ ∂torusMeasure :=
    (eqtn_satisfied_by_gradient_matrix M PV_e p hp pH2 hpH2 i ψ).1
  have hu_H1 : ‖u_i‖ ≤ 2 * C_T * N_q := by
    have h1 := std_H_1_est_unif_ell_op_sharp (isUniformlyElliptic_A_gradSol p M)
      (aestronglyMeasurable_A_gradSol p M) hF2 hu_sol
    have h2 := norm_F_gradSol_L2_le M PV_e p i hq hFq.1
    rw [show (1 / (1 / 2 : ℝ)) = (2 : ℝ) by norm_num] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 zero_le_two).trans_eq (by ring))
  have hgrad_1 (x₀ : EuclideanSpace ℝ (Fin 3)) :
      ∫ x in Metric.ball x₀ 1, ‖liftTorusVec (gradH1 u_i.toH1) x‖ ^ 2 ≤
        ‖u_i‖ ^ 2 := by
    have hm1 : MemLp (liftTorusVec (gradH1 u_i.toH1)) 2 (volume.restrict (Metric.ball x₀ 1)) :=
      memLp_liftTorusVec_of_isBounded Metric.isBounded_ball (memLp_gradH1_torus_gr u_i.toH1)
    have hball_le := eLpNorm_ball_comp_toTorus_le (aestronglyMeasurable_gradH1 u_i.toH1)
      2 x₀ (by linarith [Real.two_le_pi] : (1 : ℝ) ≤ Real.pi)
    have heq_l : ∫ x in Metric.ball x₀ 1, ‖liftTorusVec (gradH1 u_i.toH1) x‖ ^ 2 =
        (eLpNorm (liftTorusVec (gradH1 u_i.toH1)) 2 (volume.restrict (Metric.ball x₀ 1))).toReal ^
          2 := by
      rw [← Lp.norm_toLp (liftTorusVec (gradH1 u_i.toH1)) hm1, ← hm1.norm_toLp_sq]
    have heq_r : ‖u_i‖ ^ 2 = (eLpNorm (gradH1 u_i.toH1) 2 torusMeasure).toReal ^ 2 := by
      have hmT := memLp_gradH1_torus_gr u_i.toH1
      rw [ZeroMeanH1Dot.norm_sq_eq_integral, ← hmT.norm_toLp_sq, Lp.norm_toLp]
    rw [heq_l, heq_r, liftTorusVec_def]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg
      (ENNReal.toReal_mono (memLp_gradH1_torus_gr u_i.toH1).eLpNorm_ne_top hball_le) 2
  have hstep (x₀ : EuclideanSpace ℝ (Fin 3)) (ρ r : ℝ) (hρ : 0 < ρ) (hρr : ρ ≤ r)
      (hr1 : r ≤ 1) :
      ∫ x in Metric.ball x₀ ρ, ‖liftTorusVec (gradH1 u_i.toH1) x‖ ^ 2 ≤
        A_iter * (ρ / r) ^ γ * (∫ x in Metric.ball x₀ r, ‖liftTorusVec (gradH1 u_i.toH1) x‖ ^ 2) +
        (B₀ * N_q ^ 2) * r ^ β :=
    holder_cty_grad_step hq hC_hom (by positivity) (by dsimp only [γ]; linarith)
      (by dsimp only [β]; linarith [hα_le_q]) hdg (by dsimp only [γ]; ring) M PV_e p i u_i hFq.1
      hF2 rfl hu_sol x₀ ρ r hρ hρr hr1
  have hcamp_cond (x₀ : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
      ∫ x in Metric.ball x₀ ρ, ‖liftTorusVec (gradH1 u_i.toH1) x‖ ^ 2 ≤
        (K_mult * N_q) ^ 2 * ρ ^ ((3 : ℝ) + 2 * α - 2) := by
    let φ : ℝ → ℝ := fun t ↦ ∫ x in Metric.ball x₀ t, ‖liftTorusVec (gradH1 u_i.toH1) x‖ ^ 2
    have hmono : MonotoneOn φ (Set.Ioc 0 1) := fun a _ b _ hab ↦
      setIntegral_mono_set
        ((memLp_liftTorusVec_of_isBounded Metric.isBounded_ball
          (memLp_gradH1_torus_gr u_i.toH1)).norm.integrable_sq)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Metric.ball_subset_ball hab).eventuallySubset
    have hnn : ∀ r ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ φ r := fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hit := hiter (φ := φ) (R₀ := 1) (B := B₀ * N_q ^ 2) (by positivity) hmono hnn
      (fun ρ' r' h1 h2 h3 ↦ hstep x₀ ρ' r' h1 h2 h3) ρ 1 hρ hρ1 le_rfl
    rw [div_one] at hit
    have hρδ_le : ρ ^ δ ≤ ρ ^ β :=
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by dsimp only [β, δ]; linarith)
    have hφ1_le : φ 1 ≤ 4 * C_T ^ 2 * N_q ^ 2 := by
      have h1 := hgrad_1 x₀
      have h2 : ‖u_i‖ ^ 2 ≤ (2 * C_T * N_q) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hu_H1 2
      exact h1.trans (h2.trans_eq (by ring))
    have hKsq : K_mult ^ 2 = C_iter * (4 * C_T ^ 2 + B₀) :=
      Real.sq_sqrt (mul_nonneg hC_iter.le (by positivity))
    calc φ ρ ≤ C_iter * (ρ ^ δ * φ 1 + B₀ * N_q ^ 2 * ρ ^ β) := hit
      _ ≤ C_iter * (ρ ^ β * (4 * C_T ^ 2 * N_q ^ 2) + B₀ * N_q ^ 2 * ρ ^ β) := by gcongr
      _ = C_iter * (4 * C_T ^ 2 + B₀) * N_q ^ 2 * ρ ^ β := by ring
      _ = (K_mult * N_q) ^ 2 * ρ ^ ((3 : ℝ) + 2 * α - 2) := by
          rw [mul_pow, hKsq]; congr 2; dsimp only [β]; ring
  obtain ⟨g_i, hae_i, hbd_i, hhol_i⟩ :=
    hsuff (K := K_mult * N_q) (by positivity) u_i.toH1 hcamp_cond
  have hu_ae : ((partialDeriv i p.toH1).val : T3 → ℝ) =ᵐ[torusMeasure] g_i := by
    have hval_eq : (partialDeriv i p.toH1).val = (PeriodicSobolev.toL2 u_i.toH1 : L2Torus) := by
      rw [PeriodicSobolev.toL2_apply]
      change (partialDeriv i p.toH1).val = (partialDeriv i pH2).val
      rw [← hpH2, ← toLower_partialDeriv (by decide : 0 ≤ 1) i pH2, PeriodicSobolev.val_toLower]
    rwa [hval_eq]
  have hconst_le : C_camp * (K_mult * N_q + ‖PeriodicSobolev.toL2 u_i.toH1‖) ≤
      C_final * (N_M + N_PV) := by
    have hL2 : ‖PeriodicSobolev.toL2 u_i.toH1‖ ≤ 2 * C_T * N_q :=
      u_i.norm_toL2_le.trans hu_H1
    calc C_camp * (K_mult * N_q + ‖PeriodicSobolev.toL2 u_i.toH1‖)
        ≤ C_camp * (K_mult * N_q + 2 * C_T * N_q) := by gcongr
      _ = C_final * N_q := by dsimp only [C_final]; ring
      _ ≤ C_final * (N_M + N_PV) :=
          mul_le_mul_of_nonneg_left (by linarith) hC_final.le
  refine ⟨g_i, hu_ae, fun z ↦ (hbd_i z).trans hconst_le, ?_⟩
  have hhol' := hhol_i.mono (Real.toNNReal_mono hconst_le)
  rwa [show (⟨α, hα_pos.le⟩ : ℝ≥0) = Real.toNNReal α from
    Subtype.ext (Real.coe_toNNReal α hα_pos.le).symm] at hhol'

/-- **Hölder continuity of the gradient** (`thm:Holder_cty_grad`, `JMFM_resubmission.tex:961–1070`):
if `q > 3`, `M ∈ H¹(𝕋³)` satisfies `∇M ∈ L^q({M < ∂₃p})`, `PV_e ∈ L^q(𝕋³)`, and
`p ∈ mathring{H}¹(𝕋³)` is a weak solution of $PV_e$-and-$M$ inversion, then there exists
`α = α(q) ∈ (0, 1)` with `α ≤ 1 - 3 / q` and `C = C(q) > 0` such that `∇p` agrees a.e. with
a continuous periodic vector field `G : C(T3, ℝ³)` (lifting to `pLift : ℝ³ → ℝ` of class `C^{1,α}`)
whose $L^\infty$ norm and $\alpha$-Hölder seminorm are bounded by
`C * (‖∇M‖_{L^q(M < ∂₃p)} + ‖PV_e‖_{L^q(𝕋³)})`. -/
theorem thm_Holder_cty_grad {q : ℝ} (hq : 3 < q) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ α ≤ 1 - 3 / q ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (M : H1Torus) (PV_e : L2Torus) (p : ZeroMeanH1Dot),
        weakSolution M.val (l2ToHMinus1 PV_e) p →
        MemLp (gradH1 M) (ENNReal.ofReal q)
          (torusMeasure.restrict {z : T3 | M.val z < (partialDeriv 2 p.toH1).val z}) →
        MemLp (PV_e : T3 → ℝ) (ENNReal.ofReal q) torusMeasure →
        let N_M := (eLpNorm (gradH1 M) (ENNReal.ofReal q)
          (torusMeasure.restrict {z : T3 | M.val z < (partialDeriv 2 p.toH1).val z})).toReal
        let N_PV := (eLpNorm (PV_e : T3 → ℝ) (ENNReal.ofReal q) torusMeasure).toReal
        ∃ (G : C(T3, EuclideanSpace ℝ (Fin 3))) (pLift : EuclideanSpace ℝ (Fin 3) → ℝ),
          gradH1 p.toH1 =ᵐ[torusMeasure] G ∧
          ContDiff ℝ 1 pLift ∧
          liftTorus (PeriodicSobolev.toL2 p.toH1) =ᵐ[volume] pLift ∧
          liftTorusVec (gradH1 p.toH1) =ᵐ[volume] gradient pLift ∧
          (∀ x : EuclideanSpace ℝ (Fin 3), gradient pLift x = G (toTorus x)) ∧
          (∀ z : T3, ‖G z‖ ≤ C * (N_M + N_PV)) ∧
          HolderWith (Real.toNNReal (C * (N_M + N_PV))) (Real.toNNReal α)
            (fun x : EuclideanSpace ℝ (Fin 3) ↦ G (toTorus x)) ∧
          HolderWith (Real.toNNReal (C * (N_M + N_PV))) (Real.toNNReal α) (gradient pLift) := by
  obtain ⟨α, hα0, hα1, hαq, C₁, hC₁, hcoord⟩ := holder_cty_grad_coord hq
  refine ⟨α, hα0, hα1, hαq, Real.sqrt 3 * C₁, mul_pos (Real.sqrt_pos.2 (by norm_num)) hC₁,
    fun M PV_e p hp hMq hPVq ↦ ?_⟩
  obtain ⟨pH2, hpH2, -⟩ := lemma_H_2_reg M PV_e p hp
  choose g hg_ae hg_bd hg_hol using fun i : Fin 3 ↦ hcoord M PV_e p pH2 hpH2 hp hMq hPVq i
  let Gfun : T3 → EuclideanSpace ℝ (Fin 3) := fun z ↦ WithLp.toLp 2 fun i ↦ g i z
  have hG_cont : Continuous Gfun :=
    (PiLp.continuous_toLp 2 fun _ : Fin 3 ↦ ℝ).comp (continuous_pi fun i ↦ (g i).continuous)
  let G : C(T3, EuclideanSpace ℝ (Fin 3)) := ⟨Gfun, hG_cont⟩
  have hG_ae : gradH1 p.toH1 =ᵐ[torusMeasure] G := by
    filter_upwards [ae_all_iff.2 hg_ae] with z hz
    ext i
    simpa [G, Gfun, gradH1_apply] using hz i
  let N_M := (eLpNorm (gradH1 M) (ENNReal.ofReal q)
    (torusMeasure.restrict {z : T3 | M.val z < (partialDeriv 2 p.toH1).val z})).toReal
  let N_PV := (eLpNorm (PV_e : T3 → ℝ) (ENNReal.ofReal q) torusMeasure).toReal
  have hN_nn : 0 ≤ C₁ * (N_M + N_PV) :=
    mul_nonneg hC₁.le (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hG_bd (z : T3) : ‖G z‖ ≤ Real.sqrt 3 * C₁ * (N_M + N_PV) := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin 3, ‖G z i‖ ^ 2 ≤ 3 * (C₁ * (N_M + N_PV)) ^ 2 := by
      refine (Finset.sum_le_sum (f := fun i : Fin 3 ↦ ‖G z i‖ ^ 2)
        (g := fun _ : Fin 3 ↦ (C₁ * (N_M + N_PV)) ^ 2) fun i _ ↦ ?_).trans_eq ?_
      · exact pow_le_pow_left₀ (norm_nonneg _)
          (by simpa only [G, Gfun, ContinuousMap.coe_mk, WithLp.ofLp_toLp, Real.norm_eq_abs,
            N_M, N_PV] using hg_bd i z) 2
      · simp
    exact (Real.sqrt_le_sqrt hsum).trans_eq
      (by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hN_nn, mul_assoc])
  have hG_hol : HolderWith (Real.toNNReal (Real.sqrt 3 * C₁ * (N_M + N_PV))) (Real.toNNReal α)
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ G (toTorus x)) := by
    intro x y
    have hdist_le : dist (G (toTorus x)) (G (toTorus y)) ≤
        Real.sqrt 3 * C₁ * (N_M + N_PV) * dist x y ^ (Real.toNNReal α : ℝ) := by
      rw [Real.coe_toNNReal _ hα0.le, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _),
        EuclideanSpace.norm_sq_eq]
      have hcoord_sq (i : Fin 3) : ‖(G (toTorus x) - G (toTorus y)) i‖ ^ 2 ≤
          (C₁ * (N_M + N_PV) * dist x y ^ α) ^ 2 := by
        have hi := (hg_hol i).dist_le x y
        rw [Real.dist_eq, Real.coe_toNNReal _ hN_nn, Real.coe_toNNReal _ hα0.le] at hi
        exact pow_le_pow_left₀ (norm_nonneg _)
          (by simpa only [G, Gfun, PiLp.sub_apply, ContinuousMap.coe_mk, WithLp.ofLp_toLp,
            Real.norm_eq_abs, N_M, N_PV] using hi) 2
      have hsum : ∑ i : Fin 3, ‖(G (toTorus x) - G (toTorus y)) i‖ ^ 2 ≤
          3 * (C₁ * (N_M + N_PV) * dist x y ^ α) ^ 2 :=
        (Finset.sum_le_sum fun i _ ↦ hcoord_sq i).trans_eq (by simp)
      exact (Real.sqrt_le_sqrt hsum).trans_eq (by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (mul_nonneg hN_nn (by positivity))]; ring)
    have hN3_nn : 0 ≤ Real.sqrt 3 * C₁ * (N_M + N_PV) := by positivity
    calc edist (G (toTorus x)) (G (toTorus y))
        = ENNReal.ofReal (dist (G (toTorus x)) (G (toTorus y))) := edist_dist _ _
      _ ≤ ENNReal.ofReal (Real.sqrt 3 * C₁ * (N_M + N_PV) *
            dist x y ^ (Real.toNNReal α : ℝ)) := ENNReal.ofReal_le_ofReal hdist_le
      _ = ENNReal.ofReal (Real.sqrt 3 * C₁ * (N_M + N_PV)) *
            ENNReal.ofReal (dist x y) ^ (Real.toNNReal α : ℝ) := by
          rw [ENNReal.ofReal_mul hN3_nn,
            ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg _)]
      _ = (Real.toNNReal (Real.sqrt 3 * C₁ * (N_M + N_PV)) : ℝ≥0∞) *
            edist x y ^ (Real.toNNReal α : ℝ) := by
          rw [edist_dist]; rfl
  have hweak : TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))
      (liftTorus p.toH1.val) fun x ↦ innerSL ℝ (G (toTorus x)) := by
    refine (liftTorus_hasWeakFDerivOn ⊤ p.toH1).congr_ae_deriv ?_
    filter_upwards [ae_restrict_of_ae (ae_liftTorusVec_eq hG_ae)] with x hx
    exact congrArg (innerSL ℝ (E := EuclideanSpace ℝ (Fin 3)))
      (by simpa only [liftTorusVec_apply] using hx)
  have hcont_deriv : ContinuousOn
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ innerSL ℝ (G (toTorus x)))
      ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set _) :=
    ((innerSL ℝ (E := EuclideanSpace ℝ (Fin 3))).continuous.comp
      (G.continuous.comp continuous_toTorus)).continuousOn
  obtain ⟨pLift, hpLift_cd, hpLift_ae, hpLift_fderiv⟩ :=
    hweak.exists_contDiffOn_one_ae_eq hcont_deriv
  have hpLift_cd' : ContDiff ℝ 1 pLift :=
    contDiffOn_univ.1 (by simpa only [Opens.coe_top] using hpLift_cd)
  have hpLift_ae' : liftTorus (PeriodicSobolev.toL2 p.toH1) =ᵐ[volume] pLift := by
    rw [PeriodicSobolev.toL2_apply]
    simpa only [Opens.coe_top, Measure.restrict_univ] using hpLift_ae
  have hpLift_grad (x : EuclideanSpace ℝ (Fin 3)) : gradient pLift x = G (toTorus x) := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left, (hpLift_fderiv x trivial).fderiv, innerSL_apply_apply]
  have hgrad_ae : liftTorusVec (gradH1 p.toH1) =ᵐ[volume] gradient pLift := by
    filter_upwards [ae_liftTorusVec_eq hG_ae] with x hx
    exact (hx.trans (liftTorusVec_apply _ x)).trans (hpLift_grad x).symm
  have hpLift_hol : HolderWith (Real.toNNReal (Real.sqrt 3 * C₁ * (N_M + N_PV)))
      (Real.toNNReal α) (gradient pLift) := by
    simpa only [funext hpLift_grad] using hG_hol
  exact ⟨G, pLift, hG_ae, hpLift_cd', hpLift_ae', hgrad_ae, hpLift_grad, hG_bd, hG_hol, hpLift_hol⟩

/-- **Each phase is an open set** (`cor:phases_are_open`, `JMFM_resubmission.tex:1077–1086`):
if `M ∈ H¹(𝕋³)` agrees a.e. with a continuous `M_cont : C(T3, ℝ)`, `∇M ∈ L^q({M < ∂₃p})`,
`PV_e ∈ L^q(𝕋³)` for `q > 3`, and `p ∈ mathring{H}¹` is a weak solution, then `∂₃p - M` is
continuous and both `{M < ∂₃p}` and `{∂₃p < M}` are open sets on `𝕋³` (and on `ℝ³`), agreeing a.e.
with the $L^2$-defined phase sets. -/
theorem cor_phases_are_open {q : ℝ} (hq : 3 < q) (M : H1Torus) (M_cont : C(T3, ℝ))
    (hM_cont : (M.val : T3 → ℝ) =ᵐ[torusMeasure] M_cont)
    (PV_e : L2Torus) (p : ZeroMeanH1Dot)
    (hp : weakSolution M.val (l2ToHMinus1 PV_e) p)
    (hMq : MemLp (gradH1 M) (ENNReal.ofReal q)
      (torusMeasure.restrict {z : T3 | M.val z < (partialDeriv 2 p.toH1).val z}))
    (hPVq : MemLp (PV_e : T3 → ℝ) (ENNReal.ofReal q) torusMeasure) :
    ∃ (G : C(T3, EuclideanSpace ℝ (Fin 3))) (pLift : EuclideanSpace ℝ (Fin 3) → ℝ),
      gradH1 p.toH1 =ᵐ[torusMeasure] G ∧
      ContDiff ℝ 1 pLift ∧
      liftTorus (PeriodicSobolev.toL2 p.toH1) =ᵐ[volume] pLift ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), gradient pLift x = G (toTorus x)) ∧
      Continuous (fun z : T3 ↦ G z 2 - M_cont z) ∧
      IsOpen {z : T3 | M_cont z < G z 2} ∧
      IsOpen {z : T3 | G z 2 < M_cont z} ∧
      ({z : T3 | M.val z < (partialDeriv 2 p.toH1).val z} =ᵐ[torusMeasure]
        {z : T3 | M_cont z < G z 2}) ∧
      ({z : T3 | (partialDeriv 2 p.toH1).val z < M.val z} =ᵐ[torusMeasure]
        {z : T3 | G z 2 < M_cont z}) ∧
      IsOpen {x : EuclideanSpace ℝ (Fin 3) | M_cont (toTorus x) < gradient pLift x 2} ∧
      IsOpen {x : EuclideanSpace ℝ (Fin 3) | gradient pLift x 2 < M_cont (toTorus x)} := by
  obtain ⟨_, _, _, _, _, _, hmain⟩ := thm_Holder_cty_grad hq
  obtain ⟨G, pLift, hG_ae, hpLift_cd, hpLift_ae, -, hpLift_grad, -, -, -⟩ :=
    hmain M PV_e p hp hMq hPVq
  have hG2_cont : Continuous fun z : T3 ↦ G z 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp G.continuous
  have hp3_ae : ((partialDeriv 2 p.toH1).val : T3 → ℝ) =ᵐ[torusMeasure] fun z ↦ G z 2 :=
    hG_ae.mono fun z hz ↦ by simpa [gradH1_apply] using congrArg (fun v ↦ v 2) hz
  have hopen_u_T3 : IsOpen {z : T3 | M_cont z < G z 2} := isOpen_lt M_cont.continuous hG2_cont
  have hopen_s_T3 : IsOpen {z : T3 | G z 2 < M_cont z} := isOpen_lt hG2_cont M_cont.continuous
  have hae_u : {z : T3 | M.val z < (partialDeriv 2 p.toH1).val z} =ᵐ[torusMeasure]
      {z : T3 | M_cont z < G z 2} := by
    filter_upwards [hM_cont, hp3_ae] with z hzM hzp
    change (M.val z < (partialDeriv 2 p.toH1).val z) ↔ (M_cont z < G z 2)
    rw [hzM, hzp]
  have hae_s : {z : T3 | (partialDeriv 2 p.toH1).val z < M.val z} =ᵐ[torusMeasure]
      {z : T3 | G z 2 < M_cont z} := by
    filter_upwards [hM_cont, hp3_ae] with z hzM hzp
    change ((partialDeriv 2 p.toH1).val z < M.val z) ↔ (G z 2 < M_cont z)
    rw [hzM, hzp]
  have hopen_u_R3 :
      IsOpen {x : EuclideanSpace ℝ (Fin 3) | M_cont (toTorus x) < gradient pLift x 2} := by
    have hpre : {x : EuclideanSpace ℝ (Fin 3) | M_cont (toTorus x) < gradient pLift x 2} =
        toTorus ⁻¹' {z : T3 | M_cont z < G z 2} := by
      ext x; simp [hpLift_grad x]
    rw [hpre]
    exact hopen_u_T3.preimage continuous_toTorus
  have hopen_s_R3 :
      IsOpen {x : EuclideanSpace ℝ (Fin 3) | gradient pLift x 2 < M_cont (toTorus x)} := by
    have hpre : {x : EuclideanSpace ℝ (Fin 3) | gradient pLift x 2 < M_cont (toTorus x)} =
        toTorus ⁻¹' {z : T3 | G z 2 < M_cont z} := by
      ext x; simp [hpLift_grad x]
    rw [hpre]
    exact hopen_s_T3.preimage continuous_toTorus
  exact ⟨G, pLift, hG_ae, hpLift_cd, hpLift_ae, hpLift_grad, hG2_cont.sub M_cont.continuous,
    hopen_u_T3, hopen_s_T3, hae_u, hae_s, hopen_u_R3, hopen_s_R3⟩

end Papers.arxiv_2301_07611
