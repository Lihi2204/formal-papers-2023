module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amarjit Budhiraja, Adam Waterbury, Pavlos
   Zoubouloglou, "Large deviations for empirical measures of self-interacting Markov chains",
   arXiv:2304.01384, https://arxiv.org/abs/2304.01384, DOI:
   https://doi.org/10.1016/j.spa.2025.104640. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMeasure.VagueConvergence
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Papers.arxiv_2304_01384.HarmonicInterpolation
public import Papers.arxiv_2304_01384.StochasticControl

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Continuous-Time Controlled Processes and Discounted Random Measures

This module formalizes the continuous-time harmonic interpolations, time-reversed trajectories,
discounted random measures, relative-entropy chain-rule identity, and continuous-time variational
representation (`\eqref{eq:411}`–`\eqref{eq:642}`) from Section 3 of Amarjit Budhiraja, Adam
Waterbury, and Pavlos Zoubouloglou, *Large deviations for empirical measures of self-interacting
Markov chains* (`arXiv:2304.01384`). All results hold under standard Lean axioms.

## Main declarations and source correspondence

- Lebesgue measure on $\mathbb{R}_{\ge 0}$ and continuous-time harmonic interpolations
  (`\eqref{eq:411}`, `\eqref{eq:411b}`, `\eqref{eq:526}`):
  `nnrealLebesgue`, `probHarmonicInterp`, `probHarmonicTimeRev`, `controlledRevL`,
  `controlledRevT`, `probMass_controlledRevL_sub_zero`, `probMass_controlledRevT_sub_zero`.
- Time-reversed random locally finite measure $\check\Lambda^n$ (`\eqref{eq:527}`) and discounted
  random probability measures $\gamma^n, \beta^n, \theta^n$ (`\eqref{eq:525}`):
  `controlledRevLambdaMeasure`, `controlledRevLambda`, `harmonicDiscountDensity`,
  `harmonicDiscountProb`, `controlledGamma`, `controlledBeta`, `controlledTheta`.
- Relative-entropy chain-rule identity (`\eqref{eq:540}`–`\eqref{eq:541}`) and continuous-time
  variational representation (`\eqref{eq:642}`):
  `klDiv_controlledBeta_controlledTheta`, `scaledNegLogLaplace_eq_iInf_controlledMeasures`.
-/

@[expose] public section

namespace Papers.arxiv_2304_01384

open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal

/-! ### 1. Lebesgue Measure on `ℝ≥0` and Continuous-Time Harmonic Interpolations -/

section NNRealLebesgue

/-- Canonical Lebesgue measure on $\mathbb{R}_{\ge 0}$, pulled back along the subtype coercion
`ℝ≥0 → ℝ`. -/
noncomputable def nnrealLebesgue : Measure ℝ≥0 :=
  Measure.comap ((↑) : ℝ≥0 → ℝ) volume

theorem measurableEmbedding_nnrealCoe : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) where
  injective := NNReal.coe_injective
  measurable := measurable_coe_nnreal_real
  measurableSet_image' U hU := by
    let clamp : ℝ → ℝ≥0 := fun x ↦ ⟨max x 0, le_max_right x 0⟩
    have hclamp : Measurable clamp :=
      Measurable.subtype_mk (measurable_id.max measurable_const)
    have heq : ((↑) : ℝ≥0 → ℝ) '' U = Ici (0 : ℝ) ∩ clamp ⁻¹' U := by
      ext x; constructor
      · rintro ⟨r, hr, rfl⟩
        refine ⟨r.2, ?_⟩
        have hcl : clamp (r : ℝ) = r := Subtype.ext (max_eq_left r.2)
        simpa [hcl] using hr
      · rintro ⟨hx, hmem⟩
        have hcl : (clamp x : ℝ) = x := max_eq_left hx
        exact ⟨clamp x, hmem, hcl⟩
    rw [heq]; exact measurableSet_Ici.inter (hclamp hU)

theorem range_nnrealCoe : Set.range ((↑) : ℝ≥0 → ℝ) = Ici (0 : ℝ) := by
  ext x; exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

@[simp] theorem map_coe_nnrealLebesgue :
    nnrealLebesgue.map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ici (0 : ℝ)) := by
  rw [nnrealLebesgue, measurableEmbedding_nnrealCoe.map_comap, range_nnrealCoe]

theorem lintegral_nnrealLebesgue (f : ℝ≥0 → ℝ≥0∞) :
    (∫⁻ s : ℝ≥0, f s ∂nnrealLebesgue) = ∫⁻ t : ℝ in Ici (0 : ℝ), f (Real.toNNReal t) := by
  have heq : (∫⁻ t : ℝ in Ici (0 : ℝ), f (Real.toNNReal t)) =
      ∫⁻ t : ℝ, f (Real.toNNReal t) ∂(nnrealLebesgue.map ((↑) : ℝ≥0 → ℝ)) := by
    rw [map_coe_nnrealLebesgue]
  rw [heq, measurableEmbedding_nnrealCoe.lintegral_map]
  refine lintegral_congr fun s ↦ ?_
  simp

theorem integral_nnrealLebesgue (f : ℝ≥0 → ℝ) :
    (∫ s : ℝ≥0, f s ∂nnrealLebesgue) = ∫ t : ℝ in Ici (0 : ℝ), f (Real.toNNReal t) := by
  have heq : (∫ t : ℝ in Ici (0 : ℝ), f (Real.toNNReal t)) =
      ∫ t : ℝ, f (Real.toNNReal t) ∂(nnrealLebesgue.map ((↑) : ℝ≥0 → ℝ)) := by
    rw [map_coe_nnrealLebesgue]
  rw [heq, measurableEmbedding_nnrealCoe.integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  simp

@[simp] theorem nnrealLebesgue_Iic (t : ℝ≥0) :
    nnrealLebesgue (Iic t) = ENNReal.ofReal (t : ℝ) := by
  rw [nnrealLebesgue, measurableEmbedding_nnrealCoe.comap_apply]
  have himg : ((↑) : ℝ≥0 → ℝ) '' Iic t = Icc (0 : ℝ) (t : ℝ) := by
    ext x; constructor
    · rintro ⟨r, hr, rfl⟩; exact ⟨r.2, hr⟩
    · rintro ⟨hx0, hxt⟩; exact ⟨⟨x, hx0⟩, hxt, rfl⟩
  rw [himg, Real.volume_Icc, sub_zero]

@[simp] theorem nnrealLebesgue_Icc_zero (t : ℝ≥0) :
    nnrealLebesgue (Icc 0 t) = ENNReal.ofReal (t : ℝ) := by
  have heq : Icc (0 : ℝ≥0) t = Iic t := by ext s; simp
  rw [heq, nnrealLebesgue_Iic]

instance instNullSingletonClassNNRealLebesgue : NullSingletonClass nnrealLebesgue := by
  refine ⟨fun t ↦ ?_⟩
  rw [nnrealLebesgue, measurableEmbedding_nnrealCoe.comap_apply, Set.image_singleton,
    Real.volume_singleton]

instance instSigmaFiniteNNRealLebesgue : SigmaFinite nnrealLebesgue := by
  refine ⟨⟨fun n ↦ Iic (n : ℝ≥0), fun _ ↦ trivial,
    fun n ↦ by simp, iUnion_eq_univ_iff.mpr fun s ↦ ?_⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_ge s
  exact ⟨n, hn⟩

instance instIsLocallyFiniteMeasureNNRealLebesgue : IsLocallyFiniteMeasure nnrealLebesgue := by
  refine ⟨fun t ↦ ⟨Iio (t + 1), isOpen_Iio.mem_nhds (lt_add_of_pos_right t zero_lt_one), ?_⟩⟩
  exact (measure_mono Iio_subset_Iic_self).trans_lt (by simp)

end NNRealLebesgue

section ContinuousTimeInterpolations

theorem harmonicInterp_probVec_nonneg {S : Type*} [MeasurableSpace S]
    (u : ℕ → ProbabilityMeasure S) (t : ℝ) (x : S) :
    0 ≤ harmonicInterp (fun k ↦ probVec (u k)) t x := by
  by_cases ht : t ≤ 0
  · rw [harmonicInterp_of_nonpos _ ht]; exact probMass_nonneg (u 0) x
  · push Not at ht
    rw [harmonicInterp_of_nonneg _ ht.le]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, probVec_apply]
    have hκ0 : 0 ≤ ((stepIndex t : ℝ) + 2) * (t - leftGridTime t) :=
      mul_nonneg (by positivity) (sub_leftGridTime_nonneg ht.le)
    have hκ1 : ((stepIndex t : ℝ) + 2) * (t - leftGridTime t) ≤ 1 := by
      have hlt := sub_leftGridTime_lt t
      have hpos : (0 : ℝ) < (stepIndex t : ℝ) + 2 := by positivity
      calc ((stepIndex t : ℝ) + 2) * (t - leftGridTime t)
          ≤ ((stepIndex t : ℝ) + 2) * ((stepIndex t : ℝ) + 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hlt.le hpos.le
        _ = 1 := mul_inv_cancel₀ hpos.ne'
    calc 0 ≤ (1 - ((stepIndex t : ℝ) + 2) * (t - leftGridTime t)) *
              probMass (u (stepIndex t)) x +
            ((stepIndex t : ℝ) + 2) * (t - leftGridTime t) *
              probMass (u (stepIndex t + 1)) x :=
          add_nonneg (mul_nonneg (sub_nonneg.mpr hκ1) (probMass_nonneg _ x))
            (mul_nonneg hκ0 (probMass_nonneg _ x))
      _ = probMass (u (stepIndex t)) x +
            ((stepIndex t : ℝ) + 2) * ((t - leftGridTime t) *
              (probMass (u (stepIndex t + 1)) x - probMass (u (stepIndex t)) x)) := by ring

private theorem harmonicInterp_toLp_one {S : Type*} (w : ℕ → S → ℝ) (t : ℝ) :
    harmonicInterp (fun k ↦ WithLp.toLp (1 : ℝ≥0∞) (w k)) t =
      WithLp.toLp (1 : ℝ≥0∞) (harmonicInterp w t) := by
  by_cases ht : t ≤ 0
  · simp [harmonicInterp_of_nonpos _ ht]
  · push Not at ht
    simp [harmonicInterp_of_nonneg _ ht.le]

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

theorem sum_harmonicInterp_probVec (u : ℕ → ProbabilityMeasure S) (t : ℝ) :
    ∑ x : S, harmonicInterp (fun k ↦ probVec (u k)) t x = 1 := by
  by_cases ht : t ≤ 0
  · rw [harmonicInterp_of_nonpos _ ht]; exact sum_probMass (u 0)
  · push Not at ht
    rw [harmonicInterp_of_nonneg _ ht.le]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, probVec_apply,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_probMass, sub_self,
      mul_zero, add_zero]

/-- Continuous-time piecewise-linear interpolation on the harmonic time grid $(t_k)_{k \ge 0}$
taking values in $\mathcal{P}(S)$. -/
noncomputable def probHarmonicInterp (u : ℕ → ProbabilityMeasure S) (t : ℝ) :
    ProbabilityMeasure S :=
  probOfWeights (harmonicInterp (fun k ↦ probVec (u k)) t)
    (harmonicInterp_probVec_nonneg u t) (sum_harmonicInterp_probVec u t)

@[simp] theorem probVec_probHarmonicInterp (u : ℕ → ProbabilityMeasure S) (t : ℝ) :
    probVec (probHarmonicInterp u t) = harmonicInterp (fun k ↦ probVec (u k)) t := by
  ext x; exact probMass_probOfWeights _ _ _ x

theorem probHarmonicInterp_of_nonpos (u : ℕ → ProbabilityMeasure S) {t : ℝ}
    (ht : t ≤ 0) : probHarmonicInterp u t = u 0 :=
  probVec_injective (by simp [harmonicInterp_of_nonpos _ ht])

@[simp] theorem probHarmonicInterp_zero (u : ℕ → ProbabilityMeasure S) :
    probHarmonicInterp u 0 = u 0 := probHarmonicInterp_of_nonpos u le_rfl

@[simp] theorem probHarmonicInterp_harmonicTime (u : ℕ → ProbabilityMeasure S) (k : ℕ) :
    probHarmonicInterp u (harmonicTime k) = u k :=
  probVec_injective (by simp [harmonicInterp_harmonicTime])

/-- Time-reversed continuous-time interpolation on $[0, t_n]$ extended constantly by $u_0$ for
$t \ge t_n$ (`\eqref{eq:526}`). -/
noncomputable def probHarmonicTimeRev (u : ℕ → ProbabilityMeasure S) (n : ℕ) (t : ℝ) :
    ProbabilityMeasure S :=
  if t ≤ 0 then u n else probHarmonicInterp u (harmonicTime n - t)

@[simp] theorem probVec_probHarmonicTimeRev (u : ℕ → ProbabilityMeasure S) (n : ℕ) (t : ℝ) :
    probVec (probHarmonicTimeRev u n t) = harmonicTimeRev (fun k ↦ probVec (u k)) n t := by
  by_cases ht : t ≤ 0
  · simp [probHarmonicTimeRev, harmonicTimeRev_of_nonpos, ht]
  · simp [probHarmonicTimeRev, harmonicTimeRev_of_nonneg _ _ (le_of_not_ge ht), ht]

theorem probHarmonicTimeRev_of_nonpos (u : ℕ → ProbabilityMeasure S) (n : ℕ) {t : ℝ}
    (ht : t ≤ 0) : probHarmonicTimeRev u n t = u n := by simp [probHarmonicTimeRev, ht]

@[simp] theorem probHarmonicTimeRev_zero (u : ℕ → ProbabilityMeasure S) (n : ℕ) :
    probHarmonicTimeRev u n 0 = u n := probHarmonicTimeRev_of_nonpos u n le_rfl

theorem probHarmonicTimeRev_of_nonneg (u : ℕ → ProbabilityMeasure S) (n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) : probHarmonicTimeRev u n t = probHarmonicInterp u (harmonicTime n - t) :=
  probVec_injective (by simp [harmonicTimeRev_of_nonneg _ _ ht])

theorem probHarmonicTimeRev_of_ge_harmonicTime (u : ℕ → ProbabilityMeasure S) {n : ℕ}
    {t : ℝ} (ht : harmonicTime n ≤ t) : probHarmonicTimeRev u n t = u 0 :=
  probVec_injective (by simp [harmonicTimeRev_of_ge_harmonicTime _ ht])

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem norm_toLp_one_eq_l1Norm (v : S → ℝ) :
    ‖WithLp.toLp (1 : ℝ≥0∞) v‖ = l1Norm v := by
  rw [PiLp.norm_eq_sum (by simp), l1Norm_def]
  simp

theorem l1Dist_probHarmonicInterp_le {u : ℕ → ProbabilityMeasure S} {C : ℝ≥0}
    (hu : ∀ k, l1Dist (u (k + 1)) (u k) ≤ (C : ℝ) / ((k : ℝ) + 2)) (s t : ℝ) :
    l1Dist (probHarmonicInterp u t) (probHarmonicInterp u s) ≤ (C : ℝ) * |t - s| := by
  let w : ℕ → PiLp 1 (fun _ : S ↦ ℝ) := fun k ↦ WithLp.toLp 1 (probVec (u k))
  have hw : ∀ k, ‖w (k + 1) - w k‖ ≤ (C : ℝ) / ((k : ℝ) + 2) := fun k ↦ by
    change ‖WithLp.toLp (1 : ℝ≥0∞) (probVec (u (k + 1)) - probVec (u k))‖ ≤ _
    rw [norm_toLp_one_eq_l1Norm]
    exact hu k
  have hlip := (lipschitzWith_harmonicInterp hw).dist_le_mul t s
  rw [dist_eq_norm, Real.dist_eq, harmonicInterp_toLp_one, harmonicInterp_toLp_one] at hlip
  change ‖WithLp.toLp (1 : ℝ≥0∞)
    (harmonicInterp (fun k ↦ probVec (u k)) t - harmonicInterp (fun k ↦ probVec (u k)) s)‖ ≤ _
    at hlip
  rw [norm_toLp_one_eq_l1Norm, ← probVec_probHarmonicInterp u t,
    ← probVec_probHarmonicInterp u s] at hlip
  exact hlip

theorem l1Dist_probHarmonicTimeRev_le {u : ℕ → ProbabilityMeasure S} {C : ℝ≥0}
    (hu : ∀ k, l1Dist (u (k + 1)) (u k) ≤ (C : ℝ) / ((k : ℝ) + 2)) (n : ℕ) (s t : ℝ) :
    l1Dist (probHarmonicTimeRev u n t) (probHarmonicTimeRev u n s) ≤ (C : ℝ) * |t - s| := by
  by_cases hs : s ≤ 0 <;> by_cases ht : t ≤ 0
  · rw [probHarmonicTimeRev_of_nonpos _ _ hs, probHarmonicTimeRev_of_nonpos _ _ ht, l1Dist_self]
    positivity
  · push Not at ht
    rw [probHarmonicTimeRev_of_nonpos _ _ hs, probHarmonicTimeRev_of_nonneg _ _ ht.le,
      ← probHarmonicInterp_harmonicTime u n]
    refine (l1Dist_probHarmonicInterp_le hu (harmonicTime n) (harmonicTime n - t)).trans ?_
    have habs : |(harmonicTime n - t) - harmonicTime n| ≤ |t - s| := by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos ht, abs_of_pos (by linarith)]
      linarith
    exact mul_le_mul_of_nonneg_left habs C.2
  · push Not at hs
    rw [probHarmonicTimeRev_of_nonpos _ _ ht, probHarmonicTimeRev_of_nonneg _ _ hs.le,
      ← probHarmonicInterp_harmonicTime u n]
    refine (l1Dist_probHarmonicInterp_le hu (harmonicTime n - s) (harmonicTime n)).trans ?_
    have habs : |harmonicTime n - (harmonicTime n - s)| ≤ |t - s| := by
      rw [sub_sub_cancel, abs_of_pos hs, abs_of_neg (by linarith)]
      linarith
    exact mul_le_mul_of_nonneg_left habs C.2
  · push Not at hs ht
    rw [probHarmonicTimeRev_of_nonneg _ _ hs.le, probHarmonicTimeRev_of_nonneg _ _ ht.le]
    refine (l1Dist_probHarmonicInterp_le hu (harmonicTime n - s) (harmonicTime n - t)).trans ?_
    have habs : |(harmonicTime n - t) - (harmonicTime n - s)| = |t - s| := by
      rw [show (harmonicTime n - t) - (harmonicTime n - s) = -(t - s) by ring, abs_neg]
    rw [habs]

section ControlledProcesses

/-- Closed embedding of $C(\mathbb{R}_{\ge 0}, \mathcal{P}(Y))$ into
$C(\mathbb{R}_{\ge 0}, Y \to \mathbb{R})$ via postcomposition with `probVec`. -/
noncomputable def probVecContinuousMap (Y : Type*) [TopologicalSpace Y] [DiscreteTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] :
    C(ℝ≥0, ProbabilityMeasure Y) → C(ℝ≥0, Y → ℝ) :=
  ContinuousMap.comp ⟨probVec, continuous_probVec⟩

theorem isClosedEmbedding_probVecContinuousMap (Y : Type*) [Finite Y] [TopologicalSpace Y]
    [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y] :
    IsClosedEmbedding (probVecContinuousMap Y) := by
  have hemb := isClosedEmbedding_probVec (S := Y)
  refine ⟨ContinuousMap.isEmbedding_postcomp ⟨probVec, continuous_probVec⟩ hemb.isEmbedding, ?_⟩
  have hrng : Set.range (probVecContinuousMap Y) =
      ⋂ t : ℝ≥0, (fun g : C(ℝ≥0, Y → ℝ) ↦ g t) ⁻¹' Set.range (probVec (S := Y)) := by
    ext g; simp only [Set.mem_range, Set.mem_iInter, Set.mem_preimage]
    refine ⟨fun ⟨f, hf⟩ t ↦ ⟨f t, congrFun (congrArg DFunLike.coe hf) t⟩, fun hg ↦ ?_⟩
    choose f hf using hg
    have hf_cont : Continuous f :=
      hemb.isEmbedding.continuous_iff.mpr (by simpa [Function.comp_def, hf] using g.continuous)
    exact ⟨⟨f, hf_cont⟩, ContinuousMap.ext hf⟩
  rw [hrng]
  exact isClosed_iInter fun t ↦ hemb.isClosed_range.preimage (continuous_eval_const t)

variable [TopologicalSpace S] [DiscreteTopology S] [BorelSpace S]

theorem continuous_probHarmonicInterp (u : ℕ → ProbabilityMeasure S) :
    Continuous (probHarmonicInterp u) :=
  (isClosedEmbedding_probVec (S := S)).continuous_iff.mpr
    (by simpa [Function.comp_def] using continuous_harmonicInterp (fun k ↦ probVec (u k)))

theorem continuous_probHarmonicTimeRev (u : ℕ → ProbabilityMeasure S) (n : ℕ) :
    Continuous (probHarmonicTimeRev u n) :=
  (isClosedEmbedding_probVec (S := S)).continuous_iff.mpr
    (by simpa [Function.comp_def] using continuous_harmonicTimeRev (fun k ↦ probVec (u k)) n)

/-- Time-reversed empirical measure path $\check{\mathbf{L}}^n \in
C(\mathbb{R}_{\ge 0}, \mathcal{P}(S))$ (`\eqref{eq:526}`). -/
noncomputable def controlledRevL {Ω' : Type*} (Xbar : ℕ → Ω' → S) (n : ℕ) (ω : Ω') :
    C(ℝ≥0, ProbabilityMeasure S) where
  toFun t := probHarmonicTimeRev (fun k ↦ empiricalMeasure (fun i ↦ Xbar i ω) k) n (t : ℝ)
  continuous_toFun := (continuous_probHarmonicTimeRev _ n).comp continuous_subtype_val

/-- Time-reversed pair empirical measure path $\check{\boldsymbol{\mathcal{T}}}^n \in
C(\mathbb{R}_{\ge 0}, \mathcal{P}(S \times S))$ (`\eqref{eq:526}`). -/
noncomputable def controlledRevT {Ω' : Type*} (Xbar : ℕ → Ω' → S) (n : ℕ) (ω : Ω') :
    C(ℝ≥0, ProbabilityMeasure (S × S)) where
  toFun t := probHarmonicTimeRev (fun k ↦ pairEmpiricalMeasure (fun i ↦ Xbar i ω) k) n (t : ℝ)
  continuous_toFun := (continuous_probHarmonicTimeRev _ n).comp continuous_subtype_val

@[simp] theorem controlledRevL_zero {Ω' : Type*} (Xbar : ℕ → Ω' → S) (n : ℕ) (ω : Ω') :
    controlledRevL Xbar n ω 0 = empiricalMeasure (fun i ↦ Xbar i ω) n := by
  simp [controlledRevL]

@[simp] theorem controlledRevT_zero {Ω' : Type*} (Xbar : ℕ → Ω' → S) (n : ℕ) (ω : Ω') :
    controlledRevT Xbar n ω 0 = pairEmpiricalMeasure (fun i ↦ Xbar i ω) n := by
  simp [controlledRevT]

theorem l1Dist_controlledRevL_le {Ω' : Type*} (Xbar : ℕ → Ω' → S) (n : ℕ) (ω : Ω')
    (s t : ℝ≥0) :
    l1Dist (controlledRevL Xbar n ω t) (controlledRevL Xbar n ω s) ≤
      2 * |(t : ℝ) - (s : ℝ)| := by
  have hu : ∀ k, l1Dist (empiricalMeasure (fun i ↦ Xbar i ω) (k + 1))
      (empiricalMeasure (fun i ↦ Xbar i ω) k) ≤ ((2 : ℝ≥0) : ℝ) / ((k : ℝ) + 2) :=
    fun k ↦ l1Dist_empiricalMeasure_succ_le (fun i ↦ Xbar i ω) k
  exact l1Dist_probHarmonicTimeRev_le hu n (s : ℝ) (t : ℝ)

theorem l1Dist_controlledRevT_le {Ω' : Type*} (Xbar : ℕ → Ω' → S) (n : ℕ) (ω : Ω')
    (s t : ℝ≥0) :
    l1Dist (controlledRevT Xbar n ω t) (controlledRevT Xbar n ω s) ≤
      2 * |(t : ℝ) - (s : ℝ)| := by
  have hu : ∀ k, l1Dist (pairEmpiricalMeasure (fun i ↦ Xbar i ω) (k + 1))
      (pairEmpiricalMeasure (fun i ↦ Xbar i ω) k) ≤ ((2 : ℝ≥0) : ℝ) / ((k : ℝ) + 2) :=
    fun k ↦ l1Dist_pairEmpiricalMeasure_succ_le (fun i ↦ Xbar i ω) k
  exact l1Dist_probHarmonicTimeRev_le hu n (s : ℝ) (t : ℝ)

theorem fstProb_controlledRevT {Ω' : Type*} (Xbar : ℕ → Ω' → S) (n : ℕ) (ω : Ω') (t : ℝ≥0) :
    fstProb (controlledRevT Xbar n ω t) = controlledRevL Xbar n ω t := by
  refine ext_probMass fun x ↦ ?_
  have h1 : ∀ k, ∑ y : S, probMass (pairEmpiricalMeasure (fun i ↦ Xbar i ω) k) (x, y) =
      probMass (empiricalMeasure (fun i ↦ Xbar i ω) k) x := fun k ↦ by
    have h := congrArg (fun m ↦ probMass m x)
      (fstProb_pairEmpiricalMeasure (fun i ↦ Xbar i ω) k)
    rwa [probMass_fstProb] at h
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
  by_cases hle : harmonicTime n - (t : ℝ) ≤ 0
  · change probMass (fstProb (probHarmonicTimeRev _ n (t : ℝ))) x =
      probMass (probHarmonicTimeRev _ n (t : ℝ)) x
    rw [probHarmonicTimeRev_of_nonneg _ _ ht0, probHarmonicTimeRev_of_nonneg _ _ ht0,
      probHarmonicInterp_of_nonpos _ hle, probHarmonicInterp_of_nonpos _ hle,
      fstProb_pairEmpiricalMeasure]
  · push Not at hle
    change probMass (fstProb (probHarmonicTimeRev _ n (t : ℝ))) x =
      probMass (probHarmonicTimeRev _ n (t : ℝ)) x
    rw [probHarmonicTimeRev_of_nonneg _ _ ht0, probHarmonicTimeRev_of_nonneg _ _ ht0,
      probMass_fstProb]
    simp_rw [← probVec_apply, probVec_probHarmonicInterp, harmonicInterp_of_nonneg _ hle.le]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, probVec_apply]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      h1, h1]

theorem l1Dist_sndProb_fstProb_controlledRevT_le {Ω' : Type*} (Xbar : ℕ → Ω' → S) (n : ℕ)
    (ω : Ω') {t : ℝ≥0} (ht : (t : ℝ) ≤ harmonicTime n) :
    l1Dist (sndProb (controlledRevT Xbar n ω t)) (fstProb (controlledRevT Xbar n ω t)) ≤
      2 / ((stepIndex (harmonicTime n - (t : ℝ)) : ℝ) + 1) := by
  have hs0 : 0 ≤ harmonicTime n - (t : ℝ) := sub_nonneg.mpr ht
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
  set s := harmonicTime n - (t : ℝ)
  set k := stepIndex s
  have hκ0 : 0 ≤ ((k : ℝ) + 2) * (s - leftGridTime s) :=
    mul_nonneg (by positivity) (sub_leftGridTime_nonneg hs0)
  have hκ1 : ((k : ℝ) + 2) * (s - leftGridTime s) ≤ 1 := by
    have hlt := sub_leftGridTime_lt s
    have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    calc ((k : ℝ) + 2) * (s - leftGridTime s)
        ≤ ((k : ℝ) + 2) * ((k : ℝ) + 2)⁻¹ := mul_le_mul_of_nonneg_left hlt.le hpos.le
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  set κ := ((k : ℝ) + 2) * (s - leftGridTime s)
  let pairEmp := fun j ↦ pairEmpiricalMeasure (fun i ↦ Xbar i ω) j
  have hT_eq : controlledRevT Xbar n ω t =
      convexCombProb κ hκ0 hκ1 (pairEmp (k + 1)) (pairEmp k) := by
    refine ext_probMass fun p ↦ ?_
    change probMass (probHarmonicTimeRev pairEmp n (t : ℝ)) p = _
    rw [probHarmonicTimeRev_of_nonneg _ _ ht0, ← probVec_apply, probVec_probHarmonicInterp,
      harmonicInterp_of_nonneg _ hs0, probMass_convexCombProb]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, probVec_apply]
    ring
  rw [hT_eq]
  have hlin : ∀ y : S,
      probMass (sndProb (convexCombProb κ hκ0 hκ1 (pairEmp (k + 1)) (pairEmp k))) y -
        probMass (fstProb (convexCombProb κ hκ0 hκ1 (pairEmp (k + 1)) (pairEmp k))) y =
      κ * (probMass (sndProb (pairEmp (k + 1))) y - probMass (fstProb (pairEmp (k + 1))) y) +
        (1 - κ) * (probMass (sndProb (pairEmp k)) y - probMass (fstProb (pairEmp k)) y) :=
    fun y ↦ by
      simp only [probMass_sndProb, probMass_fstProb, probMass_convexCombProb,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
  have hd1 := l1Dist_sndProb_fstProb_pairEmpiricalMeasure_le (fun i ↦ Xbar i ω) (k + 1)
  have hd0 := l1Dist_sndProb_fstProb_pairEmpiricalMeasure_le (fun i ↦ Xbar i ω) k
  calc l1Dist (sndProb (convexCombProb κ hκ0 hκ1 _ _))
        (fstProb (convexCombProb κ hκ0 hκ1 _ _))
      = ∑ y : S, |probMass (sndProb (convexCombProb κ hκ0 hκ1 _ _)) y -
          probMass (fstProb (convexCombProb κ hκ0 hκ1 _ _)) y| := l1Dist_eq_sum _ _
    _ ≤ ∑ y : S, (κ * |probMass (sndProb (pairEmp (k + 1))) y -
            probMass (fstProb (pairEmp (k + 1))) y| +
          (1 - κ) * |probMass (sndProb (pairEmp k)) y -
            probMass (fstProb (pairEmp k)) y|) := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        rw [hlin y]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg hκ0]
        · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hκ1)]
    _ = κ * l1Dist (sndProb (pairEmp (k + 1))) (fstProb (pairEmp (k + 1))) +
        (1 - κ) * l1Dist (sndProb (pairEmp k)) (fstProb (pairEmp k)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, l1Dist_eq_sum]
    _ ≤ κ * (2 / ((k : ℝ) + 1)) + (1 - κ) * (2 / ((k : ℝ) + 1)) := by
        have hk1_le : 2 / (((k + 1 : ℕ) : ℝ) + 1) ≤ 2 / ((k : ℝ) + 1) := by
          have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          exact div_le_div_of_nonneg_left zero_le_two hpos (by push_cast; linarith)
        exact add_le_add
          (mul_le_mul_of_nonneg_left (hd1.trans hk1_le) hκ0)
          (mul_le_mul_of_nonneg_left hd0 (sub_nonneg.mpr hκ1))
    _ = 2 / ((k : ℝ) + 1) := by ring

theorem measurable_controlledRevL {Ω' : Type*} [MeasurableSpace Ω']
    {Xbar : ℕ → Ω' → S} (hX : ∀ k, Measurable (Xbar k)) (n : ℕ) :
    Measurable (controlledRevL Xbar n) := by
  rw [← (isClosedEmbedding_probVecContinuousMap S).measurableEmbedding.measurable_comp_iff,
    ContinuousMap.measurable_iff_eval]
  intro t
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
  rw [measurable_pi_iff]
  intro x
  have hemp : ∀ k, Measurable (fun ω ↦ probMass (empiricalMeasure (fun i ↦ Xbar i ω) k) x) :=
    fun k ↦ by
      simp_rw [probMass_empiricalMeasure]
      exact (Finset.measurable_sum _ fun i _ ↦
        (measurable_const.indicator (measurableSet_singleton x)).comp (hX i)).const_mul _
  by_cases hle : harmonicTime n - (t : ℝ) ≤ 0
  · simp_rw [Function.comp_apply, probVecContinuousMap, ContinuousMap.coe_comp,
      ContinuousMap.coe_mk, Function.comp_apply, controlledRevL, ContinuousMap.coe_mk,
      probHarmonicTimeRev_of_nonneg _ _ ht0, probHarmonicInterp_of_nonpos _ hle, probVec_apply]
    exact hemp 0
  · push Not at hle
    simp_rw [Function.comp_apply, probVecContinuousMap, ContinuousMap.coe_comp,
      ContinuousMap.coe_mk, Function.comp_apply, controlledRevL, ContinuousMap.coe_mk,
      probHarmonicTimeRev_of_nonneg _ _ ht0, probVec_probHarmonicInterp,
      harmonicInterp_of_nonneg _ hle.le]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, probVec_apply]
    exact (hemp _).add ((((hemp _).sub (hemp _)).const_mul _).const_mul _)

theorem measurable_controlledRevT {Ω' : Type*} [MeasurableSpace Ω']
    {Xbar : ℕ → Ω' → S} (hX : ∀ k, Measurable (Xbar k)) (n : ℕ) :
    Measurable (controlledRevT Xbar n) := by
  rw [← (isClosedEmbedding_probVecContinuousMap (S × S)).measurableEmbedding.measurable_comp_iff,
    ContinuousMap.measurable_iff_eval]
  intro t
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
  rw [measurable_pi_iff]
  intro p
  have hemp : ∀ k,
      Measurable (fun ω ↦ probMass (pairEmpiricalMeasure (fun i ↦ Xbar i ω) k) p) := fun k ↦ by
    simp_rw [pairEmpiricalMeasure_def, probMass_empiricalMeasure]
    exact (Finset.measurable_sum _ fun i _ ↦
      (measurable_const.indicator (measurableSet_singleton p)).comp
        ((hX i).prodMk (hX (i + 1)))).const_mul _
  by_cases hle : harmonicTime n - (t : ℝ) ≤ 0
  · simp_rw [Function.comp_apply, probVecContinuousMap, ContinuousMap.coe_comp,
      ContinuousMap.coe_mk, Function.comp_apply, controlledRevT, ContinuousMap.coe_mk,
      probHarmonicTimeRev_of_nonneg _ _ ht0, probHarmonicInterp_of_nonpos _ hle, probVec_apply]
    exact hemp 0
  · push Not at hle
    simp_rw [Function.comp_apply, probVecContinuousMap, ContinuousMap.coe_comp,
      ContinuousMap.coe_mk, Function.comp_apply, controlledRevT, ContinuousMap.coe_mk,
      probHarmonicTimeRev_of_nonneg _ _ ht0, probVec_probHarmonicInterp,
      harmonicInterp_of_nonneg _ hle.le]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, probVec_apply]
    exact (hemp _).add ((((hemp _).sub (hemp _)).const_mul _).const_mul _)

private theorem harmonicTimeRev_eval {Y : Type*} (w : ℕ → Y → ℝ) (n : ℕ) (t : ℝ) (y : Y) :
    harmonicTimeRev w n t y = harmonicTimeRev (fun k ↦ w k y) n t := by
  by_cases ht : t ≤ 0
  · simp [harmonicTimeRev_of_nonpos _ _ ht]
  · push Not at ht
    rw [harmonicTimeRev_of_nonneg _ _ ht.le, harmonicTimeRev_of_nonneg _ _ ht.le]
    by_cases hs : harmonicTime n - t ≤ 0
    · simp [harmonicInterp_of_nonpos _ hs]
    · simp [harmonicInterp_of_nonneg _ (le_of_not_ge hs)]

/-- Time-reversed evolution identity `\eqref{eq:timrev}` for $\check{\mathbf{L}}^n$ on
$t \in [0, t_n]$. -/
theorem probMass_controlledRevL_sub_zero {Ω' : Type*} (Xbar : ℕ → Ω' → S) (n : ℕ) (ω : Ω')
    {t : ℝ} (ht : t ∈ Icc 0 (harmonicTime n)) (x : S) :
    probMass (controlledRevL Xbar n ω (Real.toNNReal t)) x -
        probMass (controlledRevL Xbar n ω 0) x =
      -(∫ s in (0 : ℝ)..t,
          ({x} : Set S).indicator (1 : S → ℝ) (Xbar (stepIndex (harmonicTime n - s) + 1) ω)) +
        ∫ s in (harmonicTime n - t)..harmonicTime n,
          probMass (controlledRevL Xbar n ω
            (Real.toNNReal (harmonicTime n - leftGridTime s))) x := by
  let u : ℕ → ℝ := fun k ↦ probMass (empiricalMeasure (fun i ↦ Xbar i ω) k) x
  let v : ℕ → ℝ := fun k ↦ ({x} : Set S).indicator (1 : S → ℝ) (Xbar (k + 1) ω)
  have hind (a : S) : ({a} : Set S).indicator (1 : S → ℝ) x = ({x} : Set S).indicator 1 a := by
    by_cases hxa : x = a <;> simp [hxa, eq_comm]
  have huv : ∀ k, u (k + 1) = u k + ((k : ℝ) + 2)⁻¹ • (v k - u k) := fun k ↦ by
    have h := congrFun (probVec_empiricalMeasure_succ (fun i ↦ Xbar i ω) k) x
    simpa [u, v, unitCoord_apply, hind] using h
  have hev := harmonicTimeRev_eq_sub_integral_add_integral huv ht
  have hlhs : probMass (controlledRevL Xbar n ω (Real.toNNReal t)) x -
      probMass (controlledRevL Xbar n ω 0) x =
      harmonicTimeRev u n t - harmonicTimeRev u n 0 := by
    change probVec (probHarmonicTimeRev (fun k ↦ empiricalMeasure (fun i ↦ Xbar i ω) k) n
        (Real.toNNReal t : ℝ)) x -
      probVec (probHarmonicTimeRev (fun k ↦ empiricalMeasure (fun i ↦ Xbar i ω) k) n 0) x = _
    rw [probVec_probHarmonicTimeRev, Real.coe_toNNReal t ht.1, probVec_probHarmonicTimeRev,
      harmonicTimeRev_eval, harmonicTimeRev_eval]
    rfl
  have halg (a b c : ℝ) : a - b + c - a = -b + c := by ring
  rw [hlhs, hev, halg]
  congr 1
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
  rw [uIoc_of_le (by linarith [ht.1] : harmonicTime n - t ≤ harmonicTime n)] at hs
  have hs_nn : 0 ≤ harmonicTime n - leftGridTime s :=
    sub_nonneg.mpr ((leftGridTime_le ((sub_nonneg.mpr ht.2).trans hs.1.le)).trans hs.2)
  change _ = probVec (probHarmonicTimeRev (fun k ↦ empiricalMeasure (fun i ↦ Xbar i ω) k) n
    (Real.toNNReal (harmonicTime n - leftGridTime s) : ℝ)) x
  rw [probVec_probHarmonicTimeRev, Real.coe_toNNReal _ hs_nn, harmonicTimeRev_eval]
  rfl

/-- Time-reversed evolution identity `\eqref{eq:timrevb}` for $\check{\boldsymbol{\mathcal{T}}}^n$
on $t \in [0, t_n]$. -/
theorem probMass_controlledRevT_sub_zero {Ω' : Type*} (Xbar : ℕ → Ω' → S) (n : ℕ) (ω : Ω')
    {t : ℝ} (ht : t ∈ Icc 0 (harmonicTime n)) (p : S × S) :
    probMass (controlledRevT Xbar n ω (Real.toNNReal t)) p -
        probMass (controlledRevT Xbar n ω 0) p =
      -(∫ s in (0 : ℝ)..t,
          ({p} : Set (S × S)).indicator (1 : S × S → ℝ)
            (Xbar (stepIndex (harmonicTime n - s) + 1) ω,
              Xbar (stepIndex (harmonicTime n - s) + 2) ω)) +
        ∫ s in (harmonicTime n - t)..harmonicTime n,
          probMass (controlledRevT Xbar n ω
            (Real.toNNReal (harmonicTime n - leftGridTime s))) p := by
  let u : ℕ → ℝ := fun k ↦ probMass (pairEmpiricalMeasure (fun i ↦ Xbar i ω) k) p
  let v : ℕ → ℝ := fun k ↦
    ({p} : Set (S × S)).indicator (1 : S × S → ℝ) (Xbar (k + 1) ω, Xbar (k + 2) ω)
  have hind (q : S × S) :
      ({q} : Set (S × S)).indicator (1 : S × S → ℝ) p = ({p} : Set (S × S)).indicator 1 q := by
    by_cases hpq : p = q <;> simp [hpq, eq_comm]
  have huv : ∀ k, u (k + 1) = u k + ((k : ℝ) + 2)⁻¹ • (v k - u k) := fun k ↦ by
    have h := congrFun (probVec_pairEmpiricalMeasure_succ (fun i ↦ Xbar i ω) k) p
    simpa [u, v, unitCoord_apply, hind] using h
  have hev := harmonicTimeRev_eq_sub_integral_add_integral huv ht
  have hlhs : probMass (controlledRevT Xbar n ω (Real.toNNReal t)) p -
      probMass (controlledRevT Xbar n ω 0) p =
      harmonicTimeRev u n t - harmonicTimeRev u n 0 := by
    change probVec (probHarmonicTimeRev (fun k ↦ pairEmpiricalMeasure (fun i ↦ Xbar i ω) k) n
        (Real.toNNReal t : ℝ)) p -
      probVec (probHarmonicTimeRev (fun k ↦ pairEmpiricalMeasure (fun i ↦ Xbar i ω) k) n 0) p = _
    rw [probVec_probHarmonicTimeRev, Real.coe_toNNReal t ht.1, probVec_probHarmonicTimeRev,
      harmonicTimeRev_eval, harmonicTimeRev_eval]
    rfl
  have halg (a b c : ℝ) : a - b + c - a = -b + c := by ring
  rw [hlhs, hev, halg]
  congr 1
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
  rw [uIoc_of_le (by linarith [ht.1] : harmonicTime n - t ≤ harmonicTime n)] at hs
  have hs_nn : 0 ≤ harmonicTime n - leftGridTime s :=
    sub_nonneg.mpr ((leftGridTime_le ((sub_nonneg.mpr ht.2).trans hs.1.le)).trans hs.2)
  change _ = probVec (probHarmonicTimeRev (fun k ↦ pairEmpiricalMeasure (fun i ↦ Xbar i ω) k) n
    (Real.toNNReal (harmonicTime n - leftGridTime s) : ℝ)) p
  rw [probVec_probHarmonicTimeRev, Real.coe_toNNReal _ hs_nn, harmonicTimeRev_eval]
  rfl

end ControlledProcesses
end ContinuousTimeInterpolations

/-! ### 2. Random Locally Finite Measure $\check\Lambda^n$ and Discounted Measures
$\gamma^n, \beta^n, \theta^n$ -/

section ControlledRandomMeasures

section FintypeLambda

variable {S : Type*} [Finite S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]

/-- Underlying measure on $S \times \mathbb{R}_{\ge 0}$ for $\check\Lambda^n(\omega)$
(`\eqref{eq:527}`). -/
noncomputable def controlledRevLambdaMeasure {Ω' : Type*} (Xbar : ℕ → Ω' → S) (n : ℕ)
    (ω : Ω') : Measure (S × ℝ≥0) :=
  Measure.sum fun x : S ↦ (Measure.dirac x).prod (nnrealLebesgue.withDensity fun s : ℝ≥0 ↦
    {u : ℝ≥0 | (u : ℝ) < harmonicTime n ∧
      Xbar (stepIndex (harmonicTime n - (u : ℝ)) + 1) ω = x}.indicator 1 s)

theorem controlledRevLambdaMeasure_apply_singleton_prod {Ω' : Type*} (Xbar : ℕ → Ω' → S)
    (n : ℕ) (ω : Ω') (x : S) {B : Set ℝ≥0} (hB : MeasurableSet B) :
    controlledRevLambdaMeasure Xbar n ω ({x} ×ˢ B) =
      ∫⁻ s : ℝ≥0 in B,
        {u : ℝ≥0 | (u : ℝ) < harmonicTime n ∧
          Xbar (stepIndex (harmonicTime n - (u : ℝ)) + 1) ω = x}.indicator 1 s
        ∂nnrealLebesgue := by
  classical
  rw [controlledRevLambdaMeasure, Measure.sum_apply _ ((measurableSet_singleton x).prod hB),
    tsum_eq_single x]
  · rw [Measure.prod_prod, Measure.dirac_apply' x (measurableSet_singleton x),
      Set.indicator_of_mem (Set.mem_singleton x), Pi.one_apply, one_mul, withDensity_apply _ hB]
  · intro y hyx
    rw [Measure.prod_prod, Measure.dirac_apply' y (measurableSet_singleton x),
      Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hyx), zero_mul]

theorem controlledRevLambdaMeasure_univ_prod_Iic {Ω' : Type*} (Xbar : ℕ → Ω' → S) (n : ℕ)
    (ω : Ω') (t : ℝ≥0) :
    controlledRevLambdaMeasure Xbar n ω (univ ×ˢ Iic t) ≤ ENNReal.ofReal (t : ℝ) := by
  classical
  cases nonempty_fintype S
  let slice : S → Set (S × ℝ≥0) := fun x ↦ ({x} : Set S) ×ˢ Iic t
  have huniv : (univ : Set S) ×ˢ Iic t = ⋃ x ∈ (Finset.univ : Finset S), slice x := by
    ext ⟨y, s⟩; simp [slice]
  rw [huniv, measure_biUnion_finset (fun x _ y _ hxy ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hxy (Set.eq_of_mem_singleton h1.1 ▸
      Set.eq_of_mem_singleton h2.1))
    (fun _ _ ↦ (measurableSet_singleton _).prod measurableSet_Iic)]
  simp_rw [controlledRevLambdaMeasure_apply_singleton_prod Xbar n ω _ measurableSet_Iic]
  have hmeas_x : ∀ x : S, Measurable (fun s : ℝ≥0 ↦
      {u : ℝ≥0 | (u : ℝ) < harmonicTime n ∧
        Xbar (stepIndex (harmonicTime n - (u : ℝ)) + 1) ω = x}.indicator
        (1 : ℝ≥0 → ℝ≥0∞) s) := fun x ↦ by
    have h1 : MeasurableSet {u : ℝ≥0 | (u : ℝ) < harmonicTime n} :=
      measurableSet_lt measurable_coe_nnreal_real measurable_const
    have h2 : MeasurableSet
        {u : ℝ≥0 | Xbar (stepIndex (harmonicTime n - (u : ℝ)) + 1) ω = x} := by
      have hm : Measurable (fun u : ℝ≥0 ↦
          Xbar (stepIndex (harmonicTime n - (u : ℝ)) + 1) ω) :=
        (Measurable.of_discrete (f := fun k : ℕ ↦ Xbar (k + 1) ω)).comp
          (measurable_stepIndex.comp (measurable_const.sub measurable_coe_nnreal_real))
      exact hm (measurableSet_singleton x)
    exact measurable_const.indicator (h1.inter h2)
  rw [← lintegral_finsetSum _ fun x _ ↦ hmeas_x x]
  have hsum_le : ∀ s : ℝ≥0, (∑ x : S,
      {u : ℝ≥0 | (u : ℝ) < harmonicTime n ∧
        Xbar (stepIndex (harmonicTime n - (u : ℝ)) + 1) ω = x}.indicator
        (1 : ℝ≥0 → ℝ≥0∞) s) ≤ 1 := fun s ↦ by
    by_cases hs : (s : ℝ) < harmonicTime n
    · rw [Finset.sum_eq_single (Xbar (stepIndex (harmonicTime n - (s : ℝ)) + 1) ω)]
      · simp [hs]
      · intro x _ hx; simp [hs, Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hs]
  calc (∫⁻ s : ℝ≥0 in Iic t, ∑ x : S,
          {u : ℝ≥0 | (u : ℝ) < harmonicTime n ∧
            Xbar (stepIndex (harmonicTime n - (u : ℝ)) + 1) ω = x}.indicator 1 s
          ∂nnrealLebesgue)
      ≤ ∫⁻ _ : ℝ≥0 in Iic t, (1 : ℝ≥0∞) ∂nnrealLebesgue :=
          setLIntegral_mono' measurableSet_Iic fun s _ ↦ hsum_le s
    _ = nnrealLebesgue (Iic t) := by simp
    _ = ENNReal.ofReal (t : ℝ) := nnrealLebesgue_Iic t

/-- When $t \le t_n$, the total mass of $\check\Lambda^n(\omega)$ on $S \times [0, t]$ equals $t$
identically. -/
theorem controlledRevLambdaMeasure_univ_prod_Iic_eq {Ω' : Type*} (Xbar : ℕ → Ω' → S) (n : ℕ)
    (ω : Ω') {t : ℝ≥0} (ht : (t : ℝ) ≤ harmonicTime n) :
    controlledRevLambdaMeasure Xbar n ω (univ ×ˢ Iic t) = ENNReal.ofReal (t : ℝ) := by
  classical
  cases nonempty_fintype S
  let slice : S → Set (S × ℝ≥0) := fun x ↦ ({x} : Set S) ×ˢ Iic t
  have huniv : (univ : Set S) ×ˢ Iic t = ⋃ x ∈ (Finset.univ : Finset S), slice x := by
    ext ⟨y, s⟩; simp [slice]
  rw [huniv, measure_biUnion_finset (fun x _ y _ hxy ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hxy (Set.eq_of_mem_singleton h1.1 ▸
      Set.eq_of_mem_singleton h2.1))
    (fun _ _ ↦ (measurableSet_singleton _).prod measurableSet_Iic)]
  simp_rw [controlledRevLambdaMeasure_apply_singleton_prod Xbar n ω _ measurableSet_Iic]
  have hmeas_x : ∀ x : S, Measurable (fun s : ℝ≥0 ↦
      {u : ℝ≥0 | (u : ℝ) < harmonicTime n ∧
        Xbar (stepIndex (harmonicTime n - (u : ℝ)) + 1) ω = x}.indicator
        (1 : ℝ≥0 → ℝ≥0∞) s) := fun x ↦ by
    have h1 : MeasurableSet {u : ℝ≥0 | (u : ℝ) < harmonicTime n} :=
      measurableSet_lt measurable_coe_nnreal_real measurable_const
    have h2 : MeasurableSet
        {u : ℝ≥0 | Xbar (stepIndex (harmonicTime n - (u : ℝ)) + 1) ω = x} := by
      have hm : Measurable (fun u : ℝ≥0 ↦
          Xbar (stepIndex (harmonicTime n - (u : ℝ)) + 1) ω) :=
        (Measurable.of_discrete (f := fun k : ℕ ↦ Xbar (k + 1) ω)).comp
          (measurable_stepIndex.comp (measurable_const.sub measurable_coe_nnreal_real))
      exact hm (measurableSet_singleton x)
    exact measurable_const.indicator (h1.inter h2)
  rw [← lintegral_finsetSum _ fun x _ ↦ hmeas_x x, ← setLIntegral_congr Iio_ae_eq_Iic]
  have hsum_eq : EqOn (fun s : ℝ≥0 ↦ ∑ x : S,
      {u : ℝ≥0 | (u : ℝ) < harmonicTime n ∧
        Xbar (stepIndex (harmonicTime n - (u : ℝ)) + 1) ω = x}.indicator
        (1 : ℝ≥0 → ℝ≥0∞) s) (fun _ ↦ 1) (Iio t) := fun s hs ↦ by
    dsimp only
    have hs_lt : (s : ℝ) < harmonicTime n := (NNReal.coe_lt_coe.mpr hs).trans_le ht
    rw [Finset.sum_eq_single (Xbar (stepIndex (harmonicTime n - (s : ℝ)) + 1) ω)]
    · simp [hs_lt]
    · intro x _ hx; simp [hs_lt, Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [setLIntegral_congr_fun measurableSet_Iio hsum_eq, setLIntegral_congr Iio_ae_eq_Iic]
  simp

instance instIsLocallyFiniteMeasureControlledRevLambdaMeasure {Ω' : Type*}
    (Xbar : ℕ → Ω' → S) (n : ℕ) (ω : Ω') :
    IsLocallyFiniteMeasure (controlledRevLambdaMeasure Xbar n ω) := by
  refine ⟨fun ⟨_, t⟩ ↦ ⟨univ ×ˢ Iio (t + 1),
    isOpen_univ.prod isOpen_Iio |>.mem_nhds ⟨trivial, lt_add_of_pos_right t zero_lt_one⟩, ?_⟩⟩
  exact (measure_mono (Set.prod_mono_right Iio_subset_Iic_self)).trans_lt
    ((controlledRevLambdaMeasure_univ_prod_Iic Xbar n ω (t + 1)).trans_lt ENNReal.ofReal_lt_top)

/-- Time-reversed random locally finite measure $\check\Lambda^n \in \mathcal{M}(S \times
\mathbb{R}_{\ge 0})$ (`\eqref{eq:527}`). -/
noncomputable def controlledRevLambda {Ω' : Type*} (Xbar : ℕ → Ω' → S) (n : ℕ) (ω : Ω') :
    LocallyFiniteMeasure (S × ℝ≥0) :=
  ⟨controlledRevLambdaMeasure Xbar n ω,
    instIsLocallyFiniteMeasureControlledRevLambdaMeasure Xbar n ω⟩

theorem measurable_controlledRevLambda {Ω' : Type*} [MeasurableSpace Ω']
    {Xbar : ℕ → Ω' → S} (hX : ∀ k, Measurable (Xbar k)) (n : ℕ) :
    Measurable (controlledRevLambda Xbar n) := by
  classical
  cases nonempty_fintype S
  rw [LocallyFiniteMeasure.measurable_iff_toMeasure]
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  have heq : (fun ω : Ω' ↦ (controlledRevLambda Xbar n ω : Measure (S × ℝ≥0)) B) =
      fun ω : Ω' ↦ ∑ x : S, ∫⁻ s : ℝ≥0,
        (if (x, s) ∈ B ∧ (s : ℝ) < harmonicTime n ∧
            Xbar (stepIndex (harmonicTime n - (s : ℝ)) + 1) ω = x
         then (1 : ℝ≥0∞) else 0) ∂nnrealLebesgue := funext fun ω ↦ by
    change controlledRevLambdaMeasure Xbar n ω B = _
    rw [controlledRevLambdaMeasure, Measure.sum_apply _ hB, tsum_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Measure.prod_apply hB, lintegral_dirac' x (measurable_measure_prodMk_left hB),
      withDensity_apply _ (measurable_prodMk_left hB),
      ← lintegral_indicator (measurable_prodMk_left hB)]
    refine lintegral_congr fun s ↦ ?_
    by_cases hx : (x, s) ∈ B <;>
      by_cases hs : (s : ℝ) < harmonicTime n ∧
        Xbar (stepIndex (harmonicTime n - (s : ℝ)) + 1) ω = x <;>
      simp [hx, hs]
  rw [heq]
  refine Finset.measurable_sum _ fun x _ ↦ ?_
  have hjoint : Measurable (fun p : Ω' × ℝ≥0 ↦
      if (x, p.2) ∈ B ∧ (p.2 : ℝ) < harmonicTime n ∧
          Xbar (stepIndex (harmonicTime n - (p.2 : ℝ)) + 1) p.1 = x
      then (1 : ℝ≥0∞) else 0) := by
    have hm1 : MeasurableSet {p : Ω' × ℝ≥0 | (x, p.2) ∈ B} :=
      (measurable_const.prodMk measurable_snd) hB
    have hm2 : MeasurableSet {p : Ω' × ℝ≥0 | (p.2 : ℝ) < harmonicTime n} :=
      measurableSet_lt (measurable_coe_nnreal_real.comp measurable_snd) measurable_const
    have hm3 : MeasurableSet
        {p : Ω' × ℝ≥0 | Xbar (stepIndex (harmonicTime n - (p.2 : ℝ)) + 1) p.1 = x} := by
      let f : Ω' × ℕ → S := fun q ↦ Xbar (q.2 + 1) q.1
      have hf : Measurable f :=
        measurable_from_prod_countable_left fun k ↦ hX (k + 1)
      have hg : Measurable (fun p : Ω' × ℝ≥0 ↦
          (p.1, stepIndex (harmonicTime n - (p.2 : ℝ)))) :=
        measurable_fst.prodMk (measurable_stepIndex.comp
          (measurable_const.sub (measurable_coe_nnreal_real.comp measurable_snd)))
      exact (hf.comp hg) (measurableSet_singleton x)
    exact Measurable.ite (hm1.inter (hm2.inter hm3)) measurable_const measurable_const
  exact hjoint.lintegral_prod_right'

end FintypeLambda

/-- Deterministic harmonic discount density
$w_n(s) = n^{-1}\psi_e(t_n - s)\mathbf{1}_{[0, t_n)}(s)$ on $\mathbb{R}_{\ge 0}$. -/
noncomputable def harmonicDiscountDensity (n : ℕ) (s : ℝ≥0) : ℝ :=
  if (s : ℝ) < harmonicTime n then (n : ℝ)⁻¹ * stepWeight (harmonicTime n - (s : ℝ)) else 0

theorem harmonicDiscountDensity_nonneg (n : ℕ) (s : ℝ≥0) : 0 ≤ harmonicDiscountDensity n s := by
  dsimp [harmonicDiscountDensity]; split_ifs
  · exact mul_nonneg (by positivity) (stepWeight_pos _).le
  · exact le_rfl

theorem measurable_harmonicDiscountDensity (n : ℕ) : Measurable (harmonicDiscountDensity n) :=
  Measurable.ite (measurableSet_lt measurable_coe_nnreal_real measurable_const)
    ((measurable_stepWeight.comp
      (measurable_const.sub measurable_coe_nnreal_real)).const_mul _)
    measurable_const

private theorem lintegral_harmonicDiscountDensity_mul_stepIndex {n : ℕ} (hn : 1 ≤ n)
    (f : ℕ → ℝ≥0∞) :
    (∫⁻ s : ℝ≥0, ENNReal.ofReal (harmonicDiscountDensity n s) *
        f (stepIndex (harmonicTime n - (s : ℝ))) ∂nnrealLebesgue) =
      ENNReal.ofReal ((n : ℝ)⁻¹) * ∑ k ∈ Finset.range n, f k := by
  rw [lintegral_nnrealLebesgue]
  have hae : EqOn
      (fun t : ℝ ↦ ENNReal.ofReal (harmonicDiscountDensity n (Real.toNNReal t)) *
        f (stepIndex (harmonicTime n - (Real.toNNReal t : ℝ))))
      ((Ico 0 (harmonicTime n)).indicator
        (fun t : ℝ ↦ ENNReal.ofReal ((n : ℝ)⁻¹ * stepWeight (harmonicTime n - t)) *
          f (stepIndex (harmonicTime n - t))))
      (Ici 0) := fun t ht ↦ by
    have hcoe : (Real.toNNReal t : ℝ) = t := Real.coe_toNNReal t ht
    by_cases hlt : t < harmonicTime n
    · have hmem : t ∈ Ico 0 (harmonicTime n) := ⟨ht, hlt⟩
      simp [harmonicDiscountDensity, hcoe, hlt, hmem]
    · have hnmem : t ∉ Ico 0 (harmonicTime n) := fun h ↦ hlt h.2
      simp [harmonicDiscountDensity, hcoe, hlt, hnmem]
  rw [setLIntegral_congr_fun measurableSet_Ici hae, lintegral_indicator measurableSet_Ico,
    Measure.restrict_restrict measurableSet_Ico, inter_eq_left.mpr Ico_subset_Ici_self,
    setLIntegral_congr (Ioo_ae_eq_Ico.symm.trans Ioo_ae_eq_Ioc)]
  let cell : ℕ → Set ℝ := fun k ↦ Ioc (harmonicTime n - harmonicTime (k + 1))
    (harmonicTime n - harmonicTime k)
  have hmem_cell : ∀ {k : ℕ} {t : ℝ},
      t ∈ cell k ↔ harmonicTime n - t ∈ Ico (harmonicTime k) (harmonicTime (k + 1)) := by
    intro k t; simp only [cell, mem_Ioc, mem_Ico]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hioc_eq : Ioc 0 (harmonicTime n) = ⋃ k ∈ Finset.range n, cell k := by
    ext t; simp only [mem_Ioc, mem_iUnion, Finset.mem_range, exists_prop, hmem_cell, mem_Ico]
    constructor
    · rintro ⟨ht0, htn⟩
      have hu0 : 0 ≤ harmonicTime n - t := by linarith
      refine ⟨stepIndex (harmonicTime n - t), ?_, harmonicTime_stepIndex_le hu0,
        lt_harmonicTime_stepIndex_succ _⟩
      by_contra hge; push Not at hge
      linarith [(harmonicTime_mono hge).trans (harmonicTime_stepIndex_le hu0)]
    · rintro ⟨k, hkn, hk1, hk2⟩
      have hkn' := harmonicTime_mono (Nat.succ_le_of_lt hkn)
      have hk0 := harmonicTime_nonneg k
      exact ⟨by linarith, by linarith⟩
  rw [hioc_eq, lintegral_biUnion_finset (fun j _ k _ hjk ↦
    Set.disjoint_left.mpr fun t htj htk ↦ hjk <|
      (stepIndex_eq_of_mem_Ico (hmem_cell.mp htj)).symm.trans
        (stepIndex_eq_of_mem_Ico (hmem_cell.mp htk)))
    (fun _ _ ↦ measurableSet_Ioc)]
  have hterm : ∀ k ∈ Finset.range n,
      (∫⁻ t : ℝ in cell k,
        ENNReal.ofReal ((n : ℝ)⁻¹ * stepWeight (harmonicTime n - t)) *
          f (stepIndex (harmonicTime n - t))) =
      ENNReal.ofReal ((n : ℝ)⁻¹) * f k := fun k _ ↦ by
    have heq_k : EqOn
        (fun t : ℝ ↦ ENNReal.ofReal ((n : ℝ)⁻¹ * stepWeight (harmonicTime n - t)) *
          f (stepIndex (harmonicTime n - t)))
        (fun _ ↦ f k * ENNReal.ofReal ((n : ℝ)⁻¹ * ((k : ℝ) + 2))) (cell k) := fun t ht ↦ by
      dsimp only
      have hm := hmem_cell.mp ht
      rw [stepIndex_eq_of_mem_Ico hm, stepWeight_eq_on_Ico hm, mul_comm]
    rw [setLIntegral_congr_fun measurableSet_Ioc heq_k, lintegral_const,
      Measure.restrict_apply_univ, Real.volume_Ioc,
      show (harmonicTime n - harmonicTime k) - (harmonicTime n - harmonicTime (k + 1)) =
        ((k : ℝ) + 2)⁻¹ by rw [harmonicTime_succ]; ring]
    have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
      mul_inv_cancel₀ hpos.ne', mul_one, mul_comm]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]

theorem lintegral_harmonicDiscountDensity {n : ℕ} (hn : 1 ≤ n) :
    (∫⁻ s : ℝ≥0, ENNReal.ofReal (harmonicDiscountDensity n s) ∂nnrealLebesgue) = 1 := by
  have h := lintegral_harmonicDiscountDensity_mul_stepIndex hn (fun _ ↦ 1)
  simp only [mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [h, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ hn_pos.ne', ENNReal.ofReal_one]

/-- Deterministic discounted time probability measure on $\mathbb{R}_{\ge 0}$ with density
$n^{-1}\psi_e(t_n - s)\mathbf{1}_{[0, t_n)}(s)$. -/
noncomputable def harmonicDiscountProb {n : ℕ} (hn : 1 ≤ n) : ProbabilityMeasure ℝ≥0 :=
  ⟨nnrealLebesgue.withDensity (fun s ↦ ENNReal.ofReal (harmonicDiscountDensity n s)),
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        exact lintegral_harmonicDiscountDensity hn⟩⟩

@[simp] theorem harmonicDiscountProb_apply {n : ℕ} (hn : 1 ≤ n) {B : Set ℝ≥0}
    (hB : MeasurableSet B) :
    (harmonicDiscountProb hn : Measure ℝ≥0) B =
      ∫⁻ s : ℝ≥0 in B, ENNReal.ofReal (harmonicDiscountDensity n s) ∂nnrealLebesgue := by
  change (nnrealLebesgue.withDensity _) B = _
  rw [withDensity_apply _ hB]

theorem lintegral_stepIndex_harmonicDiscountProb {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℝ≥0∞) :
    (∫⁻ s : ℝ≥0, f (stepIndex (harmonicTime n - (s : ℝ)))
      ∂(harmonicDiscountProb hn : Measure ℝ≥0)) =
      ENNReal.ofReal ((n : ℝ)⁻¹) * ∑ k ∈ Finset.range n, f k := by
  have hmf : Measurable (fun s : ℝ≥0 ↦ ENNReal.ofReal (harmonicDiscountDensity n s)) :=
    (measurable_harmonicDiscountDensity n).ennreal_ofReal
  have hmg : Measurable (fun s : ℝ≥0 ↦ f (stepIndex (harmonicTime n - (s : ℝ)))) :=
    (Measurable.of_discrete (f := f)).comp
      (measurable_stepIndex.comp (measurable_const.sub measurable_coe_nnreal_real))
  change (∫⁻ s : ℝ≥0, f (stepIndex (harmonicTime n - (s : ℝ)))
    ∂nnrealLebesgue.withDensity (fun s ↦ ENNReal.ofReal (harmonicDiscountDensity n s))) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hmf hmg]
  exact lintegral_harmonicDiscountDensity_mul_stepIndex hn f

/-- Measurable re-indexing equivalence $\mathbb{R}_{\ge 0} \times S \simeq_m S \times
\mathbb{R}_{\ge 0}$. -/
def timeStateMeasurableEquiv (S : Type*) [MeasurableSpace S] : ℝ≥0 × S ≃ᵐ S × ℝ≥0 :=
  MeasurableEquiv.prodComm

/-- Measurable re-indexing equivalence $\mathbb{R}_{\ge 0} \times (S \times S) \simeq_m
S \times S \times \mathbb{R}_{\ge 0}$. -/
def timePairMeasurableEquiv (S : Type*) [MeasurableSpace S] :
    ℝ≥0 × (S × S) ≃ᵐ S × S × ℝ≥0 :=
  (MeasurableEquiv.prodComm).trans (MeasurableEquiv.prodAssoc)

section DiscountedGammaBeta

variable {S : Type*} [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]

/-- Kernel on $\mathbb{R}_{\ge 0}$ taking $s$ to $\delta_{\bar X_{m(t_n - s) + 1}(\omega)}$ for
$\gamma^n$ (`\eqref{eq:525}`). -/
noncomputable def controlledGammaKernel {Ω' : Type*} (Xbar : ℕ → Ω' → S) (n : ℕ) (ω : Ω') :
    Kernel ℝ≥0 S :=
  Kernel.comap
    (Kernel.ofFunOfCountable fun k : ℕ ↦ (diracProba (Xbar (k + 1) ω) : Measure S))
    (fun s : ℝ≥0 ↦ stepIndex (harmonicTime n - (s : ℝ)))
    (measurable_stepIndex.comp (measurable_const.sub measurable_coe_nnreal_real))

omit [TopologicalSpace S] [DiscreteTopology S] [BorelSpace S] in
instance instIsMarkovKernelControlledGammaKernel {Ω' : Type*} (Xbar : ℕ → Ω' → S) (n : ℕ)
    (ω : Ω') : IsMarkovKernel (controlledGammaKernel Xbar n ω) :=
  ⟨fun _ ↦ by
    dsimp [controlledGammaKernel, Kernel.ofFunOfCountable]
    infer_instance⟩

/-- Kernel on $\mathbb{R}_{\ge 0}$ taking $s$ to $\delta_{\bar X_{m(t_n - s)}(\omega)} \otimes
\bar\mu_{m(t_n - s) + 1}(\omega)$ for $\beta^n$ (`\eqref{eq:525}`). -/
noncomputable def controlledBetaKernel {Ω' : Type*} (Xbar : ℕ → Ω' → S)
    (mubar : ℕ → Ω' → ProbabilityMeasure S) (n : ℕ) (ω : Ω') : Kernel ℝ≥0 (S × S) :=
  Kernel.comap
    (Kernel.ofFunOfCountable fun k : ℕ ↦
      (prodProb (diracProba (Xbar k ω)) (mubar (k + 1) ω) : Measure (S × S)))
    (fun s : ℝ≥0 ↦ stepIndex (harmonicTime n - (s : ℝ)))
    (measurable_stepIndex.comp (measurable_const.sub measurable_coe_nnreal_real))

omit [TopologicalSpace S] [DiscreteTopology S] [BorelSpace S] in
instance instIsMarkovKernelControlledBetaKernel {Ω' : Type*} (Xbar : ℕ → Ω' → S)
    (mubar : ℕ → Ω' → ProbabilityMeasure S) (n : ℕ) (ω : Ω') :
    IsMarkovKernel (controlledBetaKernel Xbar mubar n ω) :=
  ⟨fun _ ↦ by
    dsimp [controlledBetaKernel, Kernel.ofFunOfCountable]
    infer_instance⟩

/-- Discounted random probability measure $\gamma^n \in \mathcal{P}(S \times \mathbb{R}_{\ge 0})$
(`\eqref{eq:525}`). -/
noncomputable def controlledGamma {Ω' : Type*} (Xbar : ℕ → Ω' → S) {n : ℕ} (hn : 1 ≤ n)
    (ω : Ω') : ProbabilityMeasure (S × ℝ≥0) :=
  ⟨(((harmonicDiscountProb hn : Measure ℝ≥0) ⊗ₘ controlledGammaKernel Xbar n ω).map
      (timeStateMeasurableEquiv S)),
    (Measure.isProbabilityMeasure_map_iff
      (timeStateMeasurableEquiv S).measurable.aemeasurable).mpr inferInstance⟩

/-- Discounted random probability measure $\beta^n \in \mathcal{P}(S \times S \times
\mathbb{R}_{\ge 0})$ (`\eqref{eq:525}`). -/
noncomputable def controlledBeta {Ω' : Type*} (Xbar : ℕ → Ω' → S)
    (mubar : ℕ → Ω' → ProbabilityMeasure S) {n : ℕ} (hn : 1 ≤ n) (ω : Ω') :
    ProbabilityMeasure (S × S × ℝ≥0) :=
  ⟨(((harmonicDiscountProb hn : Measure ℝ≥0) ⊗ₘ controlledBetaKernel Xbar mubar n ω).map
      (timePairMeasurableEquiv S)),
    (Measure.isProbabilityMeasure_map_iff
      (timePairMeasurableEquiv S).measurable.aemeasurable).mpr inferInstance⟩

theorem controlledGamma_apply_singleton_prod {Ω' : Type*} (Xbar : ℕ → Ω' → S) {n : ℕ}
    (hn : 1 ≤ n) (ω : Ω') (x : S) {B : Set ℝ≥0} (hB : MeasurableSet B) :
    (controlledGamma Xbar hn ω : Measure (S × ℝ≥0)) ({x} ×ˢ B) =
      ∫⁻ s : ℝ≥0 in B,
        {u : ℝ≥0 | Xbar (stepIndex (harmonicTime n - (u : ℝ)) + 1) ω = x}.indicator
          (fun u ↦ ENNReal.ofReal (harmonicDiscountDensity n u)) s ∂nnrealLebesgue := by
  classical
  change (((harmonicDiscountProb hn : Measure ℝ≥0) ⊗ₘ controlledGammaKernel Xbar n ω).map
    (timeStateMeasurableEquiv S)) ({x} ×ˢ B) = _
  rw [Measure.map_apply (timeStateMeasurableEquiv S).measurable
    ((measurableSet_singleton x).prod hB)]
  have hpre : (timeStateMeasurableEquiv S) ⁻¹' ({x} ×ˢ B) = B ×ˢ {x} := by
    ext ⟨s, y⟩; exact and_comm
  rw [hpre, Measure.compProd_apply (hB.prod (measurableSet_singleton x))]
  have hsec : ∀ s : ℝ≥0,
      controlledGammaKernel Xbar n ω s (Prod.mk s ⁻¹' (B ×ˢ {x})) =
        if s ∈ B ∧ Xbar (stepIndex (harmonicTime n - (s : ℝ)) + 1) ω = x
        then (1 : ℝ≥0∞) else 0 := fun s ↦ by
    dsimp [controlledGammaKernel, Kernel.ofFunOfCountable]
    change (Measure.dirac (Xbar (stepIndex (harmonicTime n - (s : ℝ)) + 1) ω))
      (Prod.mk s ⁻¹' (B ×ˢ {x})) = _
    rw [Measure.dirac_apply' _ (measurable_prodMk_left (hB.prod (measurableSet_singleton x)))]
    by_cases hsB : s ∈ B <;>
      by_cases hx : Xbar (stepIndex (harmonicTime n - (s : ℝ)) + 1) ω = x <;>
      simp [hsB, hx]
  simp_rw [hsec]
  rw [← lintegral_indicator hB]
  change ∫⁻ s : ℝ≥0, _ ∂nnrealLebesgue.withDensity _ = _
  have hm_sec : Measurable (fun s : ℝ≥0 ↦
      if s ∈ B ∧ Xbar (stepIndex (harmonicTime n - (s : ℝ)) + 1) ω = x
      then (1 : ℝ≥0∞) else 0) :=
    Measurable.ite (hB.inter ((Measurable.of_discrete (f := fun k ↦ Xbar (k + 1) ω)).comp
      (measurable_stepIndex.comp (measurable_const.sub measurable_coe_nnreal_real))
      (measurableSet_singleton x))) measurable_const measurable_const
  rw [lintegral_withDensity_eq_lintegral_mul _
    (measurable_harmonicDiscountDensity n).ennreal_ofReal hm_sec]
  refine lintegral_congr fun s ↦ ?_
  by_cases hsB : s ∈ B <;> by_cases hx : Xbar (stepIndex (harmonicTime n - (s : ℝ)) + 1) ω = x <;>
    simp [hsB, hx]

theorem controlledBeta_apply_singleton_prod {Ω' : Type*} (Xbar : ℕ → Ω' → S)
    (mubar : ℕ → Ω' → ProbabilityMeasure S) {n : ℕ} (hn : 1 ≤ n) (ω : Ω') (x y : S)
    {B : Set ℝ≥0} (hB : MeasurableSet B) :
    (controlledBeta Xbar mubar hn ω : Measure (S × S × ℝ≥0)) ({x} ×ˢ ({y} ×ˢ B)) =
      ∫⁻ s : ℝ≥0 in B,
        {u : ℝ≥0 | Xbar (stepIndex (harmonicTime n - (u : ℝ))) ω = x}.indicator
          (fun u ↦ ENNReal.ofReal (harmonicDiscountDensity n u *
            probMass (mubar (stepIndex (harmonicTime n - (u : ℝ)) + 1) ω) y)) s
        ∂nnrealLebesgue := by
  classical
  change (((harmonicDiscountProb hn : Measure ℝ≥0) ⊗ₘ controlledBetaKernel Xbar mubar n ω).map
    (timePairMeasurableEquiv S)) ({x} ×ˢ ({y} ×ˢ B)) = _
  rw [Measure.map_apply (timePairMeasurableEquiv S).measurable
    ((measurableSet_singleton x).prod ((measurableSet_singleton y).prod hB))]
  have hpre : (timePairMeasurableEquiv S) ⁻¹' ({x} ×ˢ ({y} ×ˢ B)) = B ×ˢ {(x, y)} := by
    ext ⟨s, a, b⟩; simp [timePairMeasurableEquiv, Prod.ext_iff]; tauto
  rw [hpre, Measure.compProd_apply (hB.prod (measurableSet_singleton (x, y)))]
  have hsec : ∀ s : ℝ≥0,
      controlledBetaKernel Xbar mubar n ω s (Prod.mk s ⁻¹' (B ×ˢ {(x, y)})) =
        if s ∈ B ∧ Xbar (stepIndex (harmonicTime n - (s : ℝ))) ω = x
        then ENNReal.ofReal (probMass (mubar (stepIndex (harmonicTime n - (s : ℝ)) + 1) ω) y)
        else 0 := fun s ↦ by
    by_cases hsB : s ∈ B
    · have hset : Prod.mk s ⁻¹' (B ×ˢ {(x, y)}) = {(x, y)} := by ext p; simp [hsB]
      rw [hset]
      dsimp [controlledBetaKernel, Kernel.ofFunOfCountable]
      rw [← ofReal_probMass, probMass_prodProb, probMass_dirac]
      by_cases hx : Xbar (stepIndex (harmonicTime n - (s : ℝ))) ω = x
      · simp [hsB, hx]
      · simp [hsB, hx, Ne.symm hx]
    · have hset : Prod.mk s ⁻¹' (B ×ˢ {(x, y)}) = ∅ := by ext p; simp [hsB]
      rw [hset]; simp [hsB]
  simp_rw [hsec]
  rw [← lintegral_indicator hB]
  change ∫⁻ s : ℝ≥0, _ ∂nnrealLebesgue.withDensity _ = _
  have hm_sec : Measurable (fun s : ℝ≥0 ↦
      if s ∈ B ∧ Xbar (stepIndex (harmonicTime n - (s : ℝ))) ω = x
      then ENNReal.ofReal (probMass (mubar (stepIndex (harmonicTime n - (s : ℝ)) + 1) ω) y)
      else 0) := by
    have hm_idx : Measurable (fun s : ℝ≥0 ↦ stepIndex (harmonicTime n - (s : ℝ))) :=
      measurable_stepIndex.comp (measurable_const.sub measurable_coe_nnreal_real)
    have hm_x : MeasurableSet {s : ℝ≥0 | Xbar (stepIndex (harmonicTime n - (s : ℝ))) ω = x} :=
      ((Measurable.of_discrete (f := fun k ↦ Xbar k ω)).comp hm_idx) (measurableSet_singleton x)
    have hm_mu : Measurable (fun s : ℝ≥0 ↦
        ENNReal.ofReal (probMass (mubar (stepIndex (harmonicTime n - (s : ℝ)) + 1) ω) y)) :=
      ((Measurable.of_discrete (f := fun k ↦ probMass (mubar (k + 1) ω) y)).comp
        hm_idx).ennreal_ofReal
    exact Measurable.ite (hB.inter hm_x) hm_mu measurable_const
  rw [lintegral_withDensity_eq_lintegral_mul _
    (measurable_harmonicDiscountDensity n).ennreal_ofReal hm_sec]
  refine lintegral_congr fun s ↦ ?_
  by_cases hsB : s ∈ B <;> by_cases hx : Xbar (stepIndex (harmonicTime n - (s : ℝ))) ω = x
  · simp only [Pi.mul_apply, hsB, hx, and_self, ↓reduceIte, mem_ofPred_eq, indicator_of_mem]
    rw [← ENNReal.ofReal_mul (harmonicDiscountDensity_nonneg n s)]
  · simp [hsB, hx]
  · simp [hsB, hx]
  · simp [hsB, hx]

theorem measurable_controlledGamma [Finite S] {Ω' : Type*} [MeasurableSpace Ω']
    {Xbar : ℕ → Ω' → S} (hX : ∀ k, Measurable (Xbar k)) {n : ℕ} (hn : 1 ≤ n) :
    Measurable (controlledGamma Xbar hn) := by
  classical
  cases nonempty_fintype S
  refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_)
  have heq : (fun ω : Ω' ↦ (controlledGamma Xbar hn ω : Measure (S × ℝ≥0)) B) =
      fun ω : Ω' ↦ ∑ x : S, ∫⁻ s : ℝ≥0,
        (if (x, s) ∈ B ∧ Xbar (stepIndex (harmonicTime n - (s : ℝ)) + 1) ω = x
         then ENNReal.ofReal (harmonicDiscountDensity n s) else 0) ∂nnrealLebesgue := by
    ext ω
    let slice : S → Set (S × ℝ≥0) := fun x ↦ ({x} : Set S) ×ˢ (Prod.mk x ⁻¹' B)
    have hpart : B = ⋃ x ∈ (Finset.univ : Finset S), slice x := by
      ext ⟨a, s⟩; simp [slice]
    conv_lhs => rw [hpart]
    rw [measure_biUnion_finset (fun x _ y _ hxy ↦
      Set.disjoint_left.mpr fun _ h1 h2 ↦ hxy (Set.eq_of_mem_singleton h1.1 ▸
        Set.eq_of_mem_singleton h2.1))
      (fun x _ ↦ (measurableSet_singleton x).prod (measurable_prodMk_left hB))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [controlledGamma_apply_singleton_prod Xbar hn ω x (measurable_prodMk_left hB),
      ← lintegral_indicator (measurable_prodMk_left hB)]
    refine lintegral_congr fun s ↦ ?_
    by_cases hxB : (x, s) ∈ B <;> by_cases hxs :
      Xbar (stepIndex (harmonicTime n - (s : ℝ)) + 1) ω = x <;> simp [hxB, hxs]
  change Measurable fun ω : Ω' ↦ (controlledGamma Xbar hn ω : Measure (S × ℝ≥0)) B
  rw [heq]
  refine Finset.measurable_sum _ fun x _ ↦ ?_
  have hm_idx : Measurable (fun p : Ω' × ℝ≥0 ↦ stepIndex (harmonicTime n - (p.2 : ℝ))) :=
    measurable_stepIndex.comp
      (measurable_const.sub (measurable_coe_nnreal_real.comp measurable_snd))
  have hm_x : MeasurableSet
      {p : Ω' × ℝ≥0 | Xbar (stepIndex (harmonicTime n - (p.2 : ℝ)) + 1) p.1 = x} :=
    ((measurable_from_prod_countable_left (f := fun q : Ω' × ℕ ↦ Xbar (q.2 + 1) q.1)
      fun k ↦ hX (k + 1)).comp (measurable_fst.prodMk hm_idx)) (measurableSet_singleton x)
  have hm_B : MeasurableSet {p : Ω' × ℝ≥0 | (x, p.2) ∈ B} :=
    (measurable_const.prodMk measurable_snd) hB
  exact (Measurable.ite (hm_B.inter hm_x)
    ((measurable_harmonicDiscountDensity n).comp measurable_snd).ennreal_ofReal
    measurable_const).lintegral_prod_right'

theorem measurable_controlledBeta [Finite S] {Ω' : Type*} [MeasurableSpace Ω']
    {Xbar : ℕ → Ω' → S} (hX : ∀ k, Measurable (Xbar k))
    {mubar : ℕ → Ω' → ProbabilityMeasure S} (hmu : ∀ k, Measurable (mubar k))
    {n : ℕ} (hn : 1 ≤ n) : Measurable (controlledBeta Xbar mubar hn) := by
  classical
  cases nonempty_fintype S
  refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_)
  have hBsec : ∀ x y : S, MeasurableSet {s : ℝ≥0 | (x, y, s) ∈ B} := fun x y ↦
    (measurable_const.prodMk (measurable_const.prodMk measurable_id)) hB
  have heq : (fun ω : Ω' ↦ (controlledBeta Xbar mubar hn ω : Measure (S × S × ℝ≥0)) B) =
      fun ω : Ω' ↦ ∑ p : S × S, ∫⁻ s : ℝ≥0,
        (if (p.1, p.2, s) ∈ B ∧ Xbar (stepIndex (harmonicTime n - (s : ℝ))) ω = p.1
         then ENNReal.ofReal (harmonicDiscountDensity n s *
           probMass (mubar (stepIndex (harmonicTime n - (s : ℝ)) + 1) ω) p.2)
         else 0) ∂nnrealLebesgue := by
    ext ω
    let slice : S × S → Set (S × S × ℝ≥0) :=
      fun p ↦ ({p.1} : Set S) ×ˢ (({p.2} : Set S) ×ˢ {s : ℝ≥0 | (p.1, p.2, s) ∈ B})
    have hpart : B = ⋃ p ∈ (Finset.univ : Finset (S × S)), slice p := by
      ext ⟨a, b, s⟩; simp [slice]
    conv_lhs => rw [hpart]
    rw [measure_biUnion_finset (fun p _ q _ hpq ↦
      Set.disjoint_left.mpr fun ⟨a, b, s⟩ h1 h2 ↦ hpq (Prod.ext
        (Set.eq_of_mem_singleton h1.1 ▸ Set.eq_of_mem_singleton h2.1)
        (Set.eq_of_mem_singleton h1.2.1 ▸ Set.eq_of_mem_singleton h2.2.1)))
      (fun p _ ↦ (measurableSet_singleton p.1).prod
        ((measurableSet_singleton p.2).prod (hBsec p.1 p.2)))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change (controlledBeta Xbar mubar hn ω : Measure (S × S × ℝ≥0))
      (({p.1} : Set S) ×ˢ (({p.2} : Set S) ×ˢ {s : ℝ≥0 | (p.1, p.2, s) ∈ B})) = _
    rw [controlledBeta_apply_singleton_prod Xbar mubar hn ω p.1 p.2 (hBsec p.1 p.2),
      ← lintegral_indicator (hBsec p.1 p.2)]
    refine lintegral_congr fun s ↦ ?_
    by_cases hxB : (p.1, p.2, s) ∈ B <;> by_cases hxs :
      Xbar (stepIndex (harmonicTime n - (s : ℝ))) ω = p.1 <;> simp [hxB, hxs]
  change Measurable fun ω : Ω' ↦ (controlledBeta Xbar mubar hn ω : Measure (S × S × ℝ≥0)) B
  rw [heq]
  refine Finset.measurable_sum _ fun p _ ↦ ?_
  have hm_idx : Measurable (fun q : Ω' × ℝ≥0 ↦ stepIndex (harmonicTime n - (q.2 : ℝ))) :=
    measurable_stepIndex.comp
      (measurable_const.sub (measurable_coe_nnreal_real.comp measurable_snd))
  have hm_x : MeasurableSet
      {q : Ω' × ℝ≥0 | Xbar (stepIndex (harmonicTime n - (q.2 : ℝ))) q.1 = p.1} :=
    ((measurable_from_prod_countable_left (f := fun r : Ω' × ℕ ↦ Xbar r.2 r.1) hX).comp
      (measurable_fst.prodMk hm_idx)) (measurableSet_singleton p.1)
  have hm_B : MeasurableSet {q : Ω' × ℝ≥0 | (p.1, p.2, q.2) ∈ B} :=
    (hBsec p.1 p.2).preimage measurable_snd
  have hm_val : Measurable (fun q : Ω' × ℝ≥0 ↦
      ENNReal.ofReal (harmonicDiscountDensity n q.2 *
        probMass (mubar (stepIndex (harmonicTime n - (q.2 : ℝ)) + 1) q.1) p.2)) := by
    have hm_pm : Measurable (fun q : Ω' × ℝ≥0 ↦
        probMass (mubar (stepIndex (harmonicTime n - (q.2 : ℝ)) + 1) q.1) p.2) :=
      (measurable_from_prod_countable_left
        (f := fun r : Ω' × ℕ ↦ probMass (mubar (r.2 + 1) r.1) p.2) fun k ↦
        (measurable_iff_forall_probMass.mp (hmu (k + 1))) p.2).comp (measurable_fst.prodMk hm_idx)
    exact (((measurable_harmonicDiscountDensity n).comp measurable_snd).mul hm_pm).ennreal_ofReal
  exact (Measurable.ite (hm_B.inter hm_x) hm_val measurable_const).lintegral_prod_right'

omit [TopologicalSpace S] [DiscreteTopology S] [BorelSpace S] in
@[simp] theorem map_snd_controlledGamma {Ω' : Type*} (Xbar : ℕ → Ω' → S) {n : ℕ} (hn : 1 ≤ n)
    (ω : Ω') :
    (controlledGamma Xbar hn ω : Measure (S × ℝ≥0)).map Prod.snd =
      (harmonicDiscountProb hn : Measure ℝ≥0) := by
  change (((harmonicDiscountProb hn : Measure ℝ≥0) ⊗ₘ controlledGammaKernel Xbar n ω).map
    (timeStateMeasurableEquiv S)).map Prod.snd = _
  rw [Measure.map_map measurable_snd (timeStateMeasurableEquiv S).measurable]
  exact Measure.fst_compProd _ _

omit [TopologicalSpace S] [DiscreteTopology S] [BorelSpace S] in
@[simp] theorem map_snd_snd_controlledBeta {Ω' : Type*} (Xbar : ℕ → Ω' → S)
    (mubar : ℕ → Ω' → ProbabilityMeasure S) {n : ℕ} (hn : 1 ≤ n) (ω : Ω') :
    (controlledBeta Xbar mubar hn ω : Measure (S × S × ℝ≥0)).map (fun q ↦ q.2.2) =
      (harmonicDiscountProb hn : Measure ℝ≥0) := by
  have hm : Measurable (fun q : S × S × ℝ≥0 ↦ q.2.2) := measurable_snd.comp measurable_snd
  change (((harmonicDiscountProb hn : Measure ℝ≥0) ⊗ₘ controlledBetaKernel Xbar mubar n ω).map
    (timePairMeasurableEquiv S)).map (fun q ↦ q.2.2) = _
  rw [Measure.map_map hm (timePairMeasurableEquiv S).measurable]
  exact Measure.fst_compProd _ _

end DiscountedGammaBeta

section DiscountedThetaAndChainRule

variable {S : Type*} [Fintype S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]

/-- Kernel on $\mathbb{R}_{\ge 0}$ taking $s$ to $\delta_{\bar X_{m(t_n - s)}(\omega)} \otimes
G(\bar L^{m(t_n - s) + 1}(\omega))(\bar X_{m(t_n - s)}(\omega), \cdot)$ for $\theta^n$
(`\eqref{eq:525}`). -/
noncomputable def controlledThetaKernel (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) {Ω' : Type*} (Xbar : ℕ → Ω' → S) (n : ℕ) (ω : Ω') :
    Kernel ℝ≥0 (S × S) :=
  Kernel.comap
    (Kernel.ofFunOfCountable fun k : ℕ ↦
      (semiDirectProb (diracProba (Xbar k ω))
        (G (empiricalMeasure (fun i ↦ Xbar i ω) k)) (hG _) : Measure (S × S)))
    (fun s : ℝ≥0 ↦ stepIndex (harmonicTime n - (s : ℝ)))
    (measurable_stepIndex.comp (measurable_const.sub measurable_coe_nnreal_real))

instance instIsMarkovKernelControlledThetaKernel (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) {Ω' : Type*} (Xbar : ℕ → Ω' → S) (n : ℕ) (ω : Ω') :
    IsMarkovKernel (controlledThetaKernel G hG Xbar n ω) :=
  ⟨fun _ ↦ by
    dsimp [controlledThetaKernel, Kernel.ofFunOfCountable]
    infer_instance⟩

/-- Discounted random probability measure $\theta^n \in \mathcal{P}(S \times S \times
\mathbb{R}_{\ge 0})$ (`\eqref{eq:525}`). -/
noncomputable def controlledTheta (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) {Ω' : Type*} (Xbar : ℕ → Ω' → S) {n : ℕ} (hn : 1 ≤ n)
    (ω : Ω') : ProbabilityMeasure (S × S × ℝ≥0) :=
  ⟨(((harmonicDiscountProb hn : Measure ℝ≥0) ⊗ₘ controlledThetaKernel G hG Xbar n ω).map
      (timePairMeasurableEquiv S)),
    (Measure.isProbabilityMeasure_map_iff
      (timePairMeasurableEquiv S).measurable.aemeasurable).mpr inferInstance⟩

theorem controlledTheta_apply_singleton_prod (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) {Ω' : Type*} (Xbar : ℕ → Ω' → S) {n : ℕ} (hn : 1 ≤ n)
    (ω : Ω') (x y : S) {B : Set ℝ≥0} (hB : MeasurableSet B) :
    (controlledTheta G hG Xbar hn ω : Measure (S × S × ℝ≥0)) ({x} ×ˢ ({y} ×ˢ B)) =
      ∫⁻ s : ℝ≥0 in B,
        {u : ℝ≥0 | Xbar (stepIndex (harmonicTime n - (u : ℝ))) ω = x}.indicator
          (fun u ↦ ENNReal.ofReal (harmonicDiscountDensity n u *
            G (empiricalMeasure (fun i ↦ Xbar i ω) (stepIndex (harmonicTime n - (u : ℝ)))) x y)) s
        ∂nnrealLebesgue := by
  classical
  change (((harmonicDiscountProb hn : Measure ℝ≥0) ⊗ₘ controlledThetaKernel G hG Xbar n ω).map
    (timePairMeasurableEquiv S)) ({x} ×ˢ ({y} ×ˢ B)) = _
  rw [Measure.map_apply (timePairMeasurableEquiv S).measurable
    ((measurableSet_singleton x).prod ((measurableSet_singleton y).prod hB))]
  have hpre : (timePairMeasurableEquiv S) ⁻¹' ({x} ×ˢ ({y} ×ˢ B)) = B ×ˢ {(x, y)} := by
    ext ⟨s, a, b⟩; simp [timePairMeasurableEquiv, Prod.ext_iff]; tauto
  rw [hpre, Measure.compProd_apply (hB.prod (measurableSet_singleton (x, y)))]
  have hsec : ∀ s : ℝ≥0,
      controlledThetaKernel G hG Xbar n ω s (Prod.mk s ⁻¹' (B ×ˢ {(x, y)})) =
        if s ∈ B ∧ Xbar (stepIndex (harmonicTime n - (s : ℝ))) ω = x
        then ENNReal.ofReal (G (empiricalMeasure (fun i ↦ Xbar i ω)
          (stepIndex (harmonicTime n - (s : ℝ)))) x y)
        else 0 := fun s ↦ by
    by_cases hsB : s ∈ B
    · have hset : Prod.mk s ⁻¹' (B ×ˢ {(x, y)}) = {(x, y)} := by ext p; simp [hsB]
      rw [hset]
      dsimp [controlledThetaKernel, Kernel.ofFunOfCountable]
      rw [← ofReal_probMass, probMass_semiDirectProb, probMass_dirac]
      by_cases hx : Xbar (stepIndex (harmonicTime n - (s : ℝ))) ω = x
      · simp [hsB, hx]
      · simp [hsB, hx, Ne.symm hx]
    · have hset : Prod.mk s ⁻¹' (B ×ˢ {(x, y)}) = ∅ := by ext p; simp [hsB]
      rw [hset]; simp [hsB]
  simp_rw [hsec]
  rw [← lintegral_indicator hB]
  change ∫⁻ s : ℝ≥0, _ ∂nnrealLebesgue.withDensity _ = _
  have hm_sec : Measurable (fun s : ℝ≥0 ↦
      if s ∈ B ∧ Xbar (stepIndex (harmonicTime n - (s : ℝ))) ω = x
      then ENNReal.ofReal (G (empiricalMeasure (fun i ↦ Xbar i ω)
        (stepIndex (harmonicTime n - (s : ℝ)))) x y)
      else 0) := by
    have hm_idx : Measurable (fun s : ℝ≥0 ↦ stepIndex (harmonicTime n - (s : ℝ))) :=
      measurable_stepIndex.comp (measurable_const.sub measurable_coe_nnreal_real)
    have hm_x : MeasurableSet {s : ℝ≥0 | Xbar (stepIndex (harmonicTime n - (s : ℝ))) ω = x} :=
      ((Measurable.of_discrete (f := fun k ↦ Xbar k ω)).comp hm_idx) (measurableSet_singleton x)
    have hm_g : Measurable (fun s : ℝ≥0 ↦
        ENNReal.ofReal (G (empiricalMeasure (fun i ↦ Xbar i ω)
          (stepIndex (harmonicTime n - (s : ℝ)))) x y)) :=
      ((Measurable.of_discrete (f := fun k ↦
        G (empiricalMeasure (fun i ↦ Xbar i ω) k) x y)).comp hm_idx).ennreal_ofReal
    exact Measurable.ite (hB.inter hm_x) hm_g measurable_const
  rw [lintegral_withDensity_eq_lintegral_mul _
    (measurable_harmonicDiscountDensity n).ennreal_ofReal hm_sec]
  refine lintegral_congr fun s ↦ ?_
  by_cases hsB : s ∈ B <;> by_cases hx : Xbar (stepIndex (harmonicTime n - (s : ℝ))) ω = x
  · simp only [Pi.mul_apply, hsB, hx, and_self, ↓reduceIte, mem_ofPred_eq, indicator_of_mem]
    rw [← ENNReal.ofReal_mul (harmonicDiscountDensity_nonneg n s)]
  · simp [hsB, hx]
  · simp [hsB, hx]
  · simp [hsB, hx]

theorem measurable_controlledTheta (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) {Ω' : Type*} [MeasurableSpace Ω']
    {Xbar : ℕ → Ω' → S} (hX : ∀ k, Measurable (Xbar k)) {n : ℕ} (hn : 1 ≤ n) :
    Measurable (controlledTheta G hG Xbar hn) := by
  classical
  refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_)
  have hBsec : ∀ x y : S, MeasurableSet {s : ℝ≥0 | (x, y, s) ∈ B} := fun x y ↦
    (measurable_const.prodMk (measurable_const.prodMk measurable_id)) hB
  have heq : (fun ω : Ω' ↦ (controlledTheta G hG Xbar hn ω : Measure (S × S × ℝ≥0)) B) =
      fun ω : Ω' ↦ ∑ p : S × S, ∫⁻ s : ℝ≥0,
        (if (p.1, p.2, s) ∈ B ∧ Xbar (stepIndex (harmonicTime n - (s : ℝ))) ω = p.1
         then ENNReal.ofReal (harmonicDiscountDensity n s *
           G (empiricalMeasure (fun i ↦ Xbar i ω) (stepIndex (harmonicTime n - (s : ℝ)))) p.1 p.2)
         else 0) ∂nnrealLebesgue := by
    ext ω
    let slice : S × S → Set (S × S × ℝ≥0) :=
      fun p ↦ ({p.1} : Set S) ×ˢ (({p.2} : Set S) ×ˢ {s : ℝ≥0 | (p.1, p.2, s) ∈ B})
    have hpart : B = ⋃ p ∈ (Finset.univ : Finset (S × S)), slice p := by
      ext ⟨a, b, s⟩; simp [slice]
    conv_lhs => rw [hpart]
    rw [measure_biUnion_finset (fun p _ q _ hpq ↦
      Set.disjoint_left.mpr fun ⟨a, b, s⟩ h1 h2 ↦ hpq (Prod.ext
        (Set.eq_of_mem_singleton h1.1 ▸ Set.eq_of_mem_singleton h2.1)
        (Set.eq_of_mem_singleton h1.2.1 ▸ Set.eq_of_mem_singleton h2.2.1)))
      (fun p _ ↦ (measurableSet_singleton p.1).prod
        ((measurableSet_singleton p.2).prod (hBsec p.1 p.2)))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change (controlledTheta G hG Xbar hn ω : Measure (S × S × ℝ≥0))
      (({p.1} : Set S) ×ˢ (({p.2} : Set S) ×ˢ {s : ℝ≥0 | (p.1, p.2, s) ∈ B})) = _
    rw [controlledTheta_apply_singleton_prod G hG Xbar hn ω p.1 p.2 (hBsec p.1 p.2),
      ← lintegral_indicator (hBsec p.1 p.2)]
    refine lintegral_congr fun s ↦ ?_
    by_cases hxB : (p.1, p.2, s) ∈ B <;> by_cases hxs :
      Xbar (stepIndex (harmonicTime n - (s : ℝ))) ω = p.1 <;> simp [hxB, hxs]
  change Measurable fun ω : Ω' ↦ (controlledTheta G hG Xbar hn ω : Measure (S × S × ℝ≥0)) B
  rw [heq]
  refine Finset.measurable_sum _ fun p _ ↦ ?_
  have hm_idx : Measurable (fun q : Ω' × ℝ≥0 ↦ stepIndex (harmonicTime n - (q.2 : ℝ))) :=
    measurable_stepIndex.comp
      (measurable_const.sub (measurable_coe_nnreal_real.comp measurable_snd))
  have hm_x : MeasurableSet
      {q : Ω' × ℝ≥0 | Xbar (stepIndex (harmonicTime n - (q.2 : ℝ))) q.1 = p.1} :=
    ((measurable_from_prod_countable_left (f := fun r : Ω' × ℕ ↦ Xbar r.2 r.1) hX).comp
      (measurable_fst.prodMk hm_idx)) (measurableSet_singleton p.1)
  have hm_B : MeasurableSet {q : Ω' × ℝ≥0 | (p.1, p.2, q.2) ∈ B} :=
    (hBsec p.1 p.2).preimage measurable_snd
  have hm_val : Measurable (fun q : Ω' × ℝ≥0 ↦
      ENNReal.ofReal (harmonicDiscountDensity n q.2 *
        G (empiricalMeasure (fun i ↦ Xbar i q.1)
          (stepIndex (harmonicTime n - (q.2 : ℝ)))) p.1 p.2)) := by
    have hm_g : Measurable (fun q : Ω' × ℝ≥0 ↦
        G (empiricalMeasure (fun i ↦ Xbar i q.1)
          (stepIndex (harmonicTime n - (q.2 : ℝ)))) p.1 p.2) := by
      refine (measurable_from_prod_countable_left
        (f := fun r : Ω' × ℕ ↦ G (empiricalMeasure (fun i ↦ Xbar i r.1) r.2) p.1 p.2)
        fun k ↦ ?_).comp (measurable_fst.prodMk hm_idx)
      let rowG : (Fin (k + 1) → S) → ℝ := fun u ↦ G (empiricalMeasureOfFintype u) p.1 p.2
      have heq_g : (fun ω ↦ G (empiricalMeasure (fun i ↦ Xbar i ω) k) p.1 p.2) =
          rowG ∘ fun ω (i : Fin (k + 1)) ↦ Xbar i ω := by
        ext ω; dsimp [rowG]; rw [empiricalMeasure_eq_empiricalMeasureOfFintype]
      rw [heq_g]
      exact (Measurable.of_discrete (f := rowG)).comp
        (measurable_pi_iff.mpr fun i ↦ hX i.1)
    exact (((measurable_harmonicDiscountDensity n).comp measurable_snd).mul hm_g).ennreal_ofReal
  exact (Measurable.ite (hm_B.inter hm_x) hm_val measurable_const).lintegral_prod_right'

@[simp] theorem map_snd_snd_controlledTheta (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) {Ω' : Type*} (Xbar : ℕ → Ω' → S) {n : ℕ} (hn : 1 ≤ n)
    (ω : Ω') :
    (controlledTheta G hG Xbar hn ω : Measure (S × S × ℝ≥0)).map (fun q ↦ q.2.2) =
      (harmonicDiscountProb hn : Measure ℝ≥0) := by
  have hm : Measurable (fun q : S × S × ℝ≥0 ↦ q.2.2) := measurable_snd.comp measurable_snd
  change (((harmonicDiscountProb hn : Measure ℝ≥0) ⊗ₘ controlledThetaKernel G hG Xbar n ω).map
    (timePairMeasurableEquiv S)).map (fun q ↦ q.2.2) = _
  rw [Measure.map_map hm (timePairMeasurableEquiv S).measurable]
  exact Measure.fst_compProd _ _

theorem map_fst_snd_snd_controlledBeta_eq_controlledTheta
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m))
    {Ω' : Type*} (Xbar : ℕ → Ω' → S) (mubar : ℕ → Ω' → ProbabilityMeasure S)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω') :
    (controlledBeta Xbar mubar hn ω : Measure (S × S × ℝ≥0)).map (fun q ↦ (q.1, q.2.2)) =
      (controlledTheta G hG Xbar hn ω : Measure (S × S × ℝ≥0)).map (fun q ↦ (q.1, q.2.2)) := by
  let proj13 : ℝ≥0 × (S × S) → S × ℝ≥0 := fun p ↦ (p.2.1, p.1)
  have hproj : Measurable proj13 :=
    (measurable_fst.comp measurable_snd).prodMk measurable_fst
  have hm13 : Measurable (fun q : S × S × ℝ≥0 ↦ (q.1, q.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  change (((harmonicDiscountProb hn : Measure ℝ≥0) ⊗ₘ controlledBetaKernel Xbar mubar n ω).map
    (timePairMeasurableEquiv S)).map (fun q ↦ (q.1, q.2.2)) =
    (((harmonicDiscountProb hn : Measure ℝ≥0) ⊗ₘ controlledThetaKernel G hG Xbar n ω).map
    (timePairMeasurableEquiv S)).map (fun q ↦ (q.1, q.2.2))
  rw [Measure.map_map hm13 (timePairMeasurableEquiv S).measurable,
    Measure.map_map hm13 (timePairMeasurableEquiv S).measurable]
  have hcomp : ((fun q : S × S × ℝ≥0 ↦ (q.1, q.2.2)) ∘ timePairMeasurableEquiv S) = proj13 := rfl
  rw [hcomp]
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.map_apply hproj hB, Measure.map_apply hproj hB,
    Measure.compProd_apply (hproj hB), Measure.compProd_apply (hproj hB)]
  refine lintegral_congr fun s ↦ ?_
  dsimp [controlledBetaKernel, controlledThetaKernel, Kernel.ofFunOfCountable]
  have hsec_eq : (Prod.mk s ⁻¹' (proj13 ⁻¹' B)) =
      {x : S | (x, s) ∈ B} ×ˢ univ := by ext ⟨a, b⟩; simp [proj13]
  rw [hsec_eq]
  change ((diracProba (Xbar (stepIndex (harmonicTime n - (s : ℝ))) ω) : Measure S).prod _)
      ({x : S | (x, s) ∈ B} ×ˢ univ) =
    (semiDirectProb (diracProba (Xbar (stepIndex (harmonicTime n - (s : ℝ))) ω)) _ (hG _) :
      Measure (S × S)) ({x : S | (x, s) ∈ B} ×ˢ univ)
  rw [semiDirectProb_diracProba]
  change ((diracProba (Xbar (stepIndex (harmonicTime n - (s : ℝ))) ω) : Measure S).prod _)
      ({x : S | (x, s) ∈ B} ×ˢ univ) =
    ((diracProba (Xbar (stepIndex (harmonicTime n - (s : ℝ))) ω) : Measure S).prod _)
      ({x : S | (x, s) ∈ B} ×ˢ univ)
  rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one]

/-- **Relative-entropy chain rule identity (`\eqref{eq:540}` and `\eqref{eq:541}`)**:
$R(\beta^n \| \theta^n) = n^{-1} \sum_{k=0}^{n-1} R(\bar\mu_{k+1} \|
G(\bar L^{k+1})(\bar X_k, \cdot))$. -/
theorem klDiv_controlledBeta_controlledTheta (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) {Ω' : Type*} (Xbar : ℕ → Ω' → S)
    (mubar : ℕ → Ω' → ProbabilityMeasure S) {n : ℕ} (hn : 1 ≤ n) (ω : Ω') :
    klDiv (controlledBeta Xbar mubar hn ω : Measure (S × S × ℝ≥0))
        (controlledTheta G hG Xbar hn ω : Measure (S × S × ℝ≥0)) =
      ENNReal.ofReal ((n : ℝ)⁻¹) * ∑ k ∈ Finset.range n,
        klDiv (mubar (k + 1) ω : Measure S)
          (kernelRowProb (G (empiricalMeasure (fun i ↦ Xbar i ω) k)) (hG _) (Xbar k ω) :
            Measure S) := by
  let e := timePairMeasurableEquiv S
  let μ₀ := (harmonicDiscountProb hn : Measure ℝ≥0) ⊗ₘ controlledBetaKernel Xbar mubar n ω
  let ν₀ := (harmonicDiscountProb hn : Measure ℝ≥0) ⊗ₘ controlledThetaKernel G hG Xbar n ω
  have hmap_eq : klDiv (μ₀.map e) (ν₀.map e) = klDiv μ₀ ν₀ := by
    refine le_antisymm ?_ ?_
    · exact klDiv_map_le μ₀ ν₀ e.measurable
    · have h1 := klDiv_map_le (μ₀.map e) (ν₀.map e) e.symm.measurable
      rw [Measure.map_map e.symm.measurable e.measurable,
        Measure.map_map e.symm.measurable e.measurable] at h1
      simpa [e] using h1
  change klDiv (μ₀.map e) (ν₀.map e) = _
  rw [hmap_eq, TauCeti.klDiv_compProd_right]
  have hpt : ∀ s : ℝ≥0,
      klDiv (controlledBetaKernel Xbar mubar n ω s) (controlledThetaKernel G hG Xbar n ω s) =
        klDiv (mubar (stepIndex (harmonicTime n - (s : ℝ)) + 1) ω : Measure S)
          (kernelRowProb (G (empiricalMeasure (fun i ↦ Xbar i ω)
            (stepIndex (harmonicTime n - (s : ℝ))))) (hG _)
            (Xbar (stepIndex (harmonicTime n - (s : ℝ))) ω) : Measure S) := fun s ↦ by
    dsimp [controlledBetaKernel, controlledThetaKernel]
    exact klDiv_prodProb_diracProba_semiDirectProb _ _ _ (hG _)
  simp_rw [hpt]
  exact lintegral_stepIndex_harmonicDiscountProb hn fun k ↦
    klDiv (mubar (k + 1) ω : Measure S)
      (kernelRowProb (G (empiricalMeasure (fun i ↦ Xbar i ω) k)) (hG _) (Xbar k ω) : Measure S)

/-- **Continuous-time variational representation `\eqref{eq:642}`**:
$-n^{-1} \log E[\exp(-n F(L^{n+1}))] = \inf_{\pi \in \Theta^n}
E[F(\check{\mathbf{L}}^n(0)) + R(\beta^n \| \theta^n)]$. -/
theorem scaledNegLogLaplace_eq_iInf_controlledMeasures {Ω : Type*} [MeasurableSpace Ω]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m))
    {A : Matrix S S ℝ} (hA : IsCompatibleAdjacency G A) (x₀ : S) {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → S} (hX : IsSelfInteractingChain G x₀ P X)
    {n : ℕ} (hn : 1 ≤ n) {F : ProbabilityMeasure S → ℝ} (hFm : Measurable F) :
    scaledNegLogLaplace ((n : ℝ≥0)⁻¹)
        (P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n)) F =
      ⨅ (π : FeedbackPolicy S n) (_ : IsSupportFeedbackPolicy A π),
        (((∫ ω, F (controlledRevL (fun k (ω : ℕ → S) ↦ ω k) n ω 0)
            ∂feedbackCanonicalLaw G hG x₀ π : ℝ) : EReal) +
          ((∫⁻ ω, klDiv
              (controlledBeta (fun k (ω : ℕ → S) ↦ ω k)
                (feedbackControlSeq G hG x₀ π) hn ω : Measure (S × S × ℝ≥0))
              (controlledTheta G hG (fun k (ω : ℕ → S) ↦ ω k) hn ω : Measure (S × S × ℝ≥0))
            ∂feedbackCanonicalLaw G hG x₀ π : ℝ≥0∞) : EReal)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [scaledNegLogLaplace_eq_iInf_feedbackPolicy hG hA hX hn hFm]
  refine iInf_congr fun π ↦ iInf_congr fun _ ↦ ?_
  have h1 : (∫ ω, F (empiricalMeasure ω n) ∂feedbackCanonicalLaw G hG x₀ π) =
      ∫ ω, F (controlledRevL (fun k (ω : ℕ → S) ↦ ω k) n ω 0)
        ∂feedbackCanonicalLaw G hG x₀ π := by
    simp only [controlledRevL_zero]
  rw [h1]
  congr 2
  simp_rw [klDiv_prodProb_diracProba_semiDirectProb, klDiv_controlledBeta_controlledTheta]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, EReal.coe_ennreal_mul,
    EReal.coe_ennreal_ofReal, max_eq_left (inv_nonneg.mpr hn_pos.le)]

end DiscountedThetaAndChainRule
end ControlledRandomMeasures
end Papers.arxiv_2304_01384
