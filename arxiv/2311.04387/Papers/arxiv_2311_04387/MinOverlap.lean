module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergio Palomo and Jamol Pender,
"The Maximum Overlap Time in the M/M/1 Queue", arXiv:2311.04387 (v1),
https://arxiv.org/abs/2311.04387v1. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Queueing.MM1Waiting
public import Papers.arxiv_2311_04387.OverlapModel

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Steady-State Minimum Adjacent Overlap Time in the $M/M/1$ Queue

Lean 4 formalization under standard Lean axioms of the steady-state minimum adjacent overlap
time distribution, stationary and transient $M/M/1$ queue bridges, positive integer moments,
variance, and Laplace transform / moment-generating function from Section 4 (`\label{Min_overlap}`)
of Sergio Palomo and Jamol Pender, *The Maximum Overlap Time in the M/M/1 Queue*
(`arXiv:2311.04387v1`, <https://arxiv.org/abs/2311.04387v1>).

## Mathematical scope

1. **Steady-state minimum-adjacent-overlap measure (`mm1MinAdjOverlapMeasure`)**: zero-overlap atom
   weight `mm1MinAdjOverlapZeroWeight` equal to $1 - \frac{2\lambda^2}{\mu(\mu + \lambda)}$ in the
   subcritical regime $0 < \lambda < \mu$, atom-exponential mixture law `mm1MinAdjOverlapMeasure`,
   probability normalization, support on $[0, \infty)$, atom mass at $0$, cumulative distribution
   function, and upper-tail survival formula
   $\frac{2\lambda^2}{\mu(\mu + \lambda)} e^{-(\mu - \lambda)t}$ for $t \ge 0$.
2. **One-step steady-state coupling and $M/M/1$ queue bridges (`\label{Min_overlap}`)**: exact
   pushforward identification of `minOverlapFunc W S A` and of the indicator representation
   $W \mathbf{1}_{A \le S} + (W + S - A)^+ \mathbf{1}_{S < A}$ when
   $W \sim \text{mm1WaitingMeasure}$, $S \sim \mathrm{Exp}(\mu)$, and $A \sim \mathrm{Exp}(\lambda)$
   are independent; stationary trajectory law and tail formula along an `IsMM1Queue` process (for
   both `minAdjOverlap` at all $n \in \mathbb{N}$ and $\min(O_{n-1,n}, O_{n,n+1})$ for $n \ge 1$);
   and $n \to \infty$ transient tail convergence from any nonnegative independent initial waiting
   time (including $W_0 = 0$).
3. **Positive integer moments and variance (`\label{Min_overlap}`, `\label{thm_moment}`)**: $L^p$
   integrability for all $p \in \mathbb{N}$, closed-form raw moments
   $\mathbb{E}[(M_\infty^*)^p] = \frac{2\lambda^2}{\mu(\mu + \lambda)} \frac{p!}{(\mu - \lambda)^p}$
   for $p \ge 1$, mean, $L^2$ membership, and closed-form variance
   $\frac{4\lambda^2(\mu^2 + \mu\lambda - \lambda^2)}{\mu^2(\mu + \lambda)^2(\mu - \lambda)^2}$.
4. **Laplace transform and moment-generating function (`\label{Min_overlap}`)**: exact exponential
   integrability domain $\mu + \theta - \lambda > 0$ (equivalently $t < \mu - \lambda$), Laplace
   transform $\mathbb{E}[e^{-\theta M_\infty^*}]$, and moment-generating function
   $\mathbb{E}[e^{t M_\infty^*}]$, together with stationary queue specializations.
5. **Stationary product-space inhabitation and numerical benchmarks (`\label{fig:min_1}`)**:
   instantiation on `mm1StationaryPathMeasure`, concrete evaluations at $(\lambda, \mu) = (1/2, 1)$
   and $(4/5, 1)$, and critical-boundary degeneracy at $\lambda = \mu = 1$.

## Main declarations

- `mm1MinAdjOverlapZeroWeight`, `mm1MinAdjOverlapMeasure`,
  `Papers.arxiv_2311_04387.isProbabilityMeasure_mm1MinAdjOverlapMeasure`,
  `Papers.arxiv_2311_04387.cdf_mm1MinAdjOverlapMeasure`,
  `Papers.arxiv_2311_04387.measureReal_Ioi_mm1MinAdjOverlapMeasure_of_nonneg`.
- `Papers.arxiv_2311_04387.hasLaw_minOverlapFunc_mm1`,
  `Papers.arxiv_2311_04387.hasLaw_minAdjOverlap_indicator_mm1`,
  `Papers.arxiv_2311_04387.probReal_mm1MinAdjOverlap_gt`,
  `Papers.arxiv_2311_04387.probReal_minAdjOverlap_indicator_gt`.
- `Papers.arxiv_2311_04387.IsMM1Queue.hasLaw_minAdjOverlap_mm1MinAdjOverlapMeasure`,
  `Papers.arxiv_2311_04387.IsMM1Queue.probReal_stationary_minAdjOverlap_gt`,
  `Papers.arxiv_2311_04387.IsMM1Queue.hasLaw_min_customerOverlap_adj_mm1MinAdjOverlapMeasure`,
  `Papers.arxiv_2311_04387.IsMM1Queue.probReal_stationary_min_customerOverlap_adj_gt`,
  `Papers.arxiv_2311_04387.IsMM1Queue.tendsto_measureReal_Ioi_minAdjOverlap`,
  `Papers.arxiv_2311_04387.IsMM1Queue.tendsto_measureReal_Ioi_minAdjOverlap_zero`.
- `integrable_pow_mm1MinAdjOverlap`, `moment_mm1MinAdjOverlap`,
  `integral_pow_mm1MinAdjOverlap`, `memLp_mm1MinAdjOverlap`,
  `Papers.arxiv_2311_04387.variance_mm1MinAdjOverlap`,
  `Papers.arxiv_2311_04387.integrable_exp_neg_mul_mm1MinAdjOverlap_iff`,
  `laplace_mm1MinAdjOverlap`, `mgf_mm1MinAdjOverlap`.

## Source correspondence

All line references below refer to `Maximum_Overlap.tex` (`arXiv:2311.04387v1`):
- Section 4 (`\label{Min_overlap}`, tail distribution theorem and proof at lines 315–335, displayed
  tail equation at line 318 and indicator coupling at line 323):
  `mm1MinAdjOverlapZeroWeight`, `mm1MinAdjOverlapMeasure`,
  `measureReal_Ioi_mm1MinAdjOverlapMeasure_of_nonneg`, `hasLaw_minOverlapFunc_mm1`,
  `hasLaw_minAdjOverlap_indicator_mm1`, `probReal_mm1MinAdjOverlap_gt`,
  `probReal_minAdjOverlap_indicator_gt`,
  `IsMM1Queue.hasLaw_minAdjOverlap_mm1MinAdjOverlapMeasure`,
  `IsMM1Queue.probReal_stationary_minAdjOverlap_gt`,
  `IsMM1Queue.hasLaw_min_customerOverlap_adj_mm1MinAdjOverlapMeasure`,
  `IsMM1Queue.probReal_stationary_min_customerOverlap_adj_gt`,
  `IsMM1Queue.tendsto_measureReal_Ioi_minAdjOverlap`,
  `IsMM1Queue.tendsto_measureReal_Ioi_minAdjOverlap_zero`.
- Section 4 (`\label{Min_overlap}`, $p$-th moment theorem at lines 344–353, displayed formula at
  line 347, cross-referencing `\label{thm_moment}`):
  `integrable_pow_mm1MinAdjOverlapMeasure`, `integral_pow_mm1MinAdjOverlapMeasure`,
  `integral_id_mm1MinAdjOverlapMeasure`, `variance_id_mm1MinAdjOverlapMeasure`,
  `integrable_pow_mm1MinAdjOverlap`, `moment_mm1MinAdjOverlap`,
  `integral_pow_mm1MinAdjOverlap`, `memLp_mm1MinAdjOverlap`, `variance_mm1MinAdjOverlap`,
  `IsMM1Queue.moment_stationary_minAdjOverlap`, `IsMM1Queue.variance_stationary_minAdjOverlap`.
- Section 4 (`\label{Min_overlap}`, Laplace / moment-generating function theorem at lines 355–369,
  displayed formula at line 358):
  `integrable_exp_mul_mm1MinAdjOverlapMeasure_iff`, `mgf_id_mm1MinAdjOverlapMeasure`,
  `integrable_exp_neg_mul_mm1MinAdjOverlap_iff`, `laplace_mm1MinAdjOverlap`,
  `mgf_mm1MinAdjOverlap`, `IsMM1Queue.laplace_stationary_minAdjOverlap`,
  `IsMM1Queue.mgf_stationary_minAdjOverlap`.
- Section 4 (`\label{Min_overlap}`, `\label{fig:min_1}`, lines 337–341):
  `hasLaw_minAdjOverlap_mm1StationaryPathMeasure`, `mm1MinAdjOverlapMeasure_half_one_stats`,
  `mm1MinAdjOverlapMeasure_four_fifths_one_stats`, `mm1MinAdjOverlapMeasure_critical_one_one`.

-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2311_04387

/-! ### 1. Steady-State Minimum-Adjacent-Overlap Measure -/

section MinAdjOverlapMeasure

/-- Clamped zero-overlap atom probability
$1 - \frac{2\lambda^2}{\mu(\mu + \lambda)} \in [0, 1]$ for the steady-state minimum adjacent
overlap time in an $M/M/1$ queue with arrival rate `lam` and service rate `mu`. -/
noncomputable def mm1MinAdjOverlapZeroWeight (lam mu : ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (1 - 2 * lam ^ 2 / (mu * (mu + lam)))

/-- Definitional formula for `ProbabilityTheory.mm1MinAdjOverlapZeroWeight`. -/
theorem mm1MinAdjOverlapZeroWeight_def (lam mu : ℝ) :
    mm1MinAdjOverlapZeroWeight lam mu =
      Set.projIcc 0 1 zero_le_one (1 - 2 * lam ^ 2 / (mu * (mu + lam))) := rfl

@[simp, grind =]
theorem coe_mm1MinAdjOverlapZeroWeight_of_pos_of_lt {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : lam < mu) :
    (mm1MinAdjOverlapZeroWeight lam mu : ℝ) = 1 - 2 * lam ^ 2 / (mu * (mu + lam)) := by
  rw [mm1MinAdjOverlapZeroWeight_def]
  have hmu_pos : 0 < mu := hlam.trans hmu
  have hden_pos : 0 < mu * (mu + lam) := mul_pos hmu_pos (add_pos hmu_pos hlam)
  have hlt : 2 * lam ^ 2 < mu * (mu + lam) := by nlinarith
  have hmem : 1 - 2 * lam ^ 2 / (mu * (mu + lam)) ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one hden_pos).mpr hlt.le),
      sub_le_self 1 (div_nonneg (by positivity) hden_pos.le)⟩
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)

/-- Complementary exponential mixture weight in the subcritical regime `0 < lam < mu`:
`1 - (mm1MinAdjOverlapZeroWeight lam mu : ℝ) = 2 * lam ^ 2 / (mu * (mu + lam))`. -/
theorem one_sub_coe_mm1MinAdjOverlapZeroWeight {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) :
    1 - (mm1MinAdjOverlapZeroWeight lam mu : ℝ) = 2 * lam ^ 2 / (mu * (mu + lam)) := by
  rw [coe_mm1MinAdjOverlapZeroWeight_of_pos_of_lt hlam hmu]
  ring

/-- In the subcritical regime `0 < lam < mu`, `mm1MinAdjOverlapZeroWeight lam mu ≠ 1`. -/
theorem mm1MinAdjOverlapZeroWeight_ne_one_of_pos_of_lt {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : lam < mu) :
    mm1MinAdjOverlapZeroWeight lam mu ≠ 1 := fun h ↦ by
  have hval := congrArg (Subtype.val : unitInterval → ℝ) h
  rw [coe_mm1MinAdjOverlapZeroWeight_of_pos_of_lt hlam hmu, Icc.coe_one] at hval
  have hmu_pos : 0 < mu := hlam.trans hmu
  have hpos : 0 < 2 * lam ^ 2 / (mu * (mu + lam)) :=
    div_pos (by positivity) (mul_pos hmu_pos (add_pos hmu_pos hlam))
  linarith

/-- Steady-state minimum-adjacent-overlap measure of an $M/M/1$ queue with arrival rate `lam` and
service rate `mu`: for `0 < lam < mu`, the mixture placing atom weight
`1 - 2 * lam ^ 2 / (mu * (mu + lam))` at `0` and weight `2 * lam ^ 2 / (mu * (mu + lam))` on
`expMeasure (mu - lam)`, and `0` outside `0 < lam < mu`. -/
noncomputable def mm1MinAdjOverlapMeasure (lam mu : ℝ) : Measure ℝ :=
  if 0 < lam ∧ lam < mu then
    (expMeasure (mu - lam)).atomMixture 0 (mm1MinAdjOverlapZeroWeight lam mu)
  else 0

/-- Definitional formula for `ProbabilityTheory.mm1MinAdjOverlapMeasure`. -/
theorem mm1MinAdjOverlapMeasure_def (lam mu : ℝ) :
    mm1MinAdjOverlapMeasure lam mu = if 0 < lam ∧ lam < mu then
      (expMeasure (mu - lam)).atomMixture 0 (mm1MinAdjOverlapZeroWeight lam mu) else 0 := rfl

/-- Evaluation of `mm1MinAdjOverlapMeasure` in the subcritical regime `0 < lam < mu`. -/
theorem mm1MinAdjOverlapMeasure_of_pos_of_lt {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) :
    mm1MinAdjOverlapMeasure lam mu =
      (expMeasure (mu - lam)).atomMixture 0 (mm1MinAdjOverlapZeroWeight lam mu) := by
  rw [mm1MinAdjOverlapMeasure_def, ite_eq_left ⟨hlam, hmu⟩]

@[simp] theorem mm1MinAdjOverlapMeasure_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) (mu : ℝ) :
    mm1MinAdjOverlapMeasure lam mu = 0 := by
  rw [mm1MinAdjOverlapMeasure_def, ite_eq_right fun h ↦ not_lt_of_ge hlam h.1]

@[simp] theorem mm1MinAdjOverlapMeasure_of_le {lam mu : ℝ} (hmu : mu ≤ lam) :
    mm1MinAdjOverlapMeasure lam mu = 0 := by
  rw [mm1MinAdjOverlapMeasure_def, ite_eq_right fun h ↦ not_lt_of_ge hmu h.2]

/-- In the subcritical regime `0 < lam < mu`, `mm1MinAdjOverlapMeasure lam mu` is a probability
measure on `ℝ`. -/
theorem isProbabilityMeasure_mm1MinAdjOverlapMeasure {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : lam < mu) : IsProbabilityMeasure (mm1MinAdjOverlapMeasure lam mu) := by
  have hexp : IsProbabilityMeasure (expMeasure (mu - lam)) :=
    isProbabilityMeasure_expMeasure (sub_pos.mpr hmu)
  rw [mm1MinAdjOverlapMeasure_of_pos_of_lt hlam hmu]; infer_instance

/-- `mm1MinAdjOverlapMeasure lam mu` assigns zero mass to `(-∞, 0)` for all `lam, mu : ℝ`. -/
@[simp]
theorem mm1MinAdjOverlapMeasure_Iio_zero (lam mu : ℝ) :
    mm1MinAdjOverlapMeasure lam mu (Iio 0) = 0 := by
  rw [mm1MinAdjOverlapMeasure_def]
  split_ifs with h
  · rw [Measure.atomMixture_apply _ _ _ measurableSet_Iio]
    have hexp : expMeasure (mu - lam) (Iio 0) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      exact (ae_pos_expMeasure (mu - lam)).mono fun x hx hmem ↦ not_lt.mpr hx.le hmem
    simp [hexp]
  · simp

/-- Real mass of `mm1MinAdjOverlapMeasure lam mu` at `{0}` in `0 < lam < mu`. -/
@[simp] theorem mm1MinAdjOverlapMeasure_real_singleton_zero {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : lam < mu) :
    (mm1MinAdjOverlapMeasure lam mu).real {0} = 1 - 2 * lam ^ 2 / (mu * (mu + lam)) := by
  have hexp : IsProbabilityMeasure (expMeasure (mu - lam)) :=
    isProbabilityMeasure_expMeasure (sub_pos.mpr hmu)
  rw [mm1MinAdjOverlapMeasure_of_pos_of_lt hlam hmu, Measure.atomMixture_real_singleton,
    coe_mm1MinAdjOverlapZeroWeight_of_pos_of_lt hlam hmu, measureReal_def, measure_singleton]
  simp

/-- Closed-form CDF of `mm1MinAdjOverlapMeasure lam mu` for `0 < lam < mu`. -/
theorem cdf_mm1MinAdjOverlapMeasure {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) (t : ℝ) :
    cdf (mm1MinAdjOverlapMeasure lam mu) t =
      if 0 ≤ t then 1 - (2 * lam ^ 2 / (mu * (mu + lam))) * Real.exp (-(mu - lam) * t) else 0 := by
  have hsub : 0 < mu - lam := sub_pos.mpr hmu
  have hexp : IsProbabilityMeasure (expMeasure (mu - lam)) := isProbabilityMeasure_expMeasure hsub
  rw [mm1MinAdjOverlapMeasure_of_pos_of_lt hlam hmu, Measure.cdf_atomMixture,
    one_sub_coe_mm1MinAdjOverlapZeroWeight hlam hmu,
    coe_mm1MinAdjOverlapZeroWeight_of_pos_of_lt hlam hmu, cdf_expMeasure_eq hsub]
  split_ifs with ht
  · rw [show -((mu - lam) * t) = -(mu - lam) * t by ring]; ring
  · ring

/-- Real-valued upper-tail probability `(mm1MinAdjOverlapMeasure lam mu).real (Ioi t)` for
`0 < lam < mu` and all `t : ℝ`. -/
theorem measureReal_Ioi_mm1MinAdjOverlapMeasure {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu)
    (t : ℝ) : (mm1MinAdjOverlapMeasure lam mu).real (Ioi t) =
      if 0 ≤ t then (2 * lam ^ 2 / (mu * (mu + lam))) * Real.exp (-(mu - lam) * t) else 1 := by
  have hprob : IsProbabilityMeasure (mm1MinAdjOverlapMeasure lam mu) :=
    isProbabilityMeasure_mm1MinAdjOverlapMeasure hlam hmu
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
    cdf_mm1MinAdjOverlapMeasure hlam hmu t]
  split_ifs <;> ring

/-- Real-valued upper-tail survival probability of `mm1MinAdjOverlapMeasure lam mu` for
`0 < lam < mu` and `0 ≤ t`. -/
theorem measureReal_Ioi_mm1MinAdjOverlapMeasure_of_nonneg {lam mu t : ℝ} (hlam : 0 < lam)
    (hmu : lam < mu) (ht : 0 ≤ t) : (mm1MinAdjOverlapMeasure lam mu).real (Ioi t) =
      (2 * lam ^ 2 / (mu * (mu + lam))) * Real.exp (-(mu - lam) * t) := by
  rw [measureReal_Ioi_mm1MinAdjOverlapMeasure hlam hmu t, ite_eq_left ht]

end MinAdjOverlapMeasure

/-! ### 2. End-to-End Law Derivation and $M/M/1$ Queue Bridges -/

section LawDerivationAndQueueBridges

private lemma ae_nonneg_of_hasLaw_mm1WaitingMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Ω → ℝ} {lam mu : ℝ} (hW : HasLaw W (mm1WaitingMeasure lam mu) P) :
    0 ≤ᵐ[P] W := by
  have hae : ∀ᵐ x ∂mm1WaitingMeasure lam mu, 0 ≤ x := by
    rw [ae_iff, show {x : ℝ | ¬ 0 ≤ x} = Iio 0 by ext x; simp]
    exact mm1WaitingMeasure_Iio_zero lam mu
  exact (hW.ae_iff measurableSet_Ici.mem).mpr hae

private lemma lt_min_max_add_zero_iff {w z t : ℝ} (ht : 0 ≤ t) :
    t < min w (max (w + z) 0) ↔ max t (t - z) < w := by
  rw [lt_min_iff, lt_max_iff, max_lt_iff]
  refine ⟨fun ⟨hw, h⟩ ↦ ⟨hw, ?_⟩, fun ⟨hw, htz⟩ ↦ ⟨hw, Or.inl (by linarith)⟩⟩
  rcases h with hwz | hneg <;> linarith

/-- Fubini representation of the upper-tail probability of `minOverlapFunc W S A` for `0 ≤ t` when
`W` is independent of `(S, A)` and `S - A` has law `μZ`. -/
private lemma probReal_minOverlapFunc_gt_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W S A : Ω → ℝ} {μZ : Measure ℝ}
    [IsProbabilityMeasure μZ] (hW_meas : AEMeasurable W P)
    (hZ : HasLaw (fun ω ↦ S ω - A ω) μZ P)
    (hWSA : IndepFun W (fun ω ↦ (S ω, A ω)) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < minOverlapFunc (W ω) (S ω) (A ω)} =
      ∫ z, P.real {ω | max t (t - z) < W ω} ∂μZ := by
  let μW : Measure ℝ := P.map W
  have hμW_prob : IsProbabilityMeasure μW :=
    (Measure.isProbabilityMeasure_map_iff hW_meas).mpr inferInstance
  have hW_law : HasLaw W μW P := hasLaw_map hW_meas
  have hWZ : IndepFun W (fun ω ↦ S ω - A ω) P :=
    hWSA.comp measurable_id (measurable_fst.sub measurable_snd)
  have hprod : HasLaw (fun ω ↦ (W ω, S ω - A ω)) (μW.prod μZ) P :=
    (indepFun_iff_hasLaw_prodMk_prod hW_law hZ).mp hWZ
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | max t (t - p.2) < p.1}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt (measurable_const.max (measurable_const.sub measurable_snd)) measurable_fst
  have hset_eq : {ω | t < minOverlapFunc (W ω) (S ω) (A ω)} =
      {ω | (W ω, S ω - A ω) ∈ E} := by
    ext ω
    simp only [mem_ofPred_eq, minOverlapFunc_def, show W ω + S ω - A ω = W ω + (S ω - A ω) by ring,
      lt_min_max_add_zero_iff ht, E]
  rw [hset_eq, hprod.measureReal_eq (p := (· ∈ E)) hE_meas,
    show {p : ℝ × ℝ | p ∈ E} = E from rfl, measureReal_def, Measure.prod_apply_symm hE_meas]
  have hslice_meas : Measurable (fun z : ℝ ↦ μW ((fun w : ℝ ↦ (w, z)) ⁻¹' E)) :=
    measurable_measure_prodMk_right hE_meas
  have hslice_fin : ∀ᵐ z ∂μZ, μW ((fun w : ℝ ↦ (w, z)) ⁻¹' E) < ⊤ :=
    ae_of_all _ fun z ↦ measure_lt_top μW _
  rw [← integral_toReal hslice_meas.aemeasurable hslice_fin]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  have hpre : (fun w : ℝ ↦ (w, z)) ⁻¹' E = {w : ℝ | max t (t - z) < w} := rfl
  rw [hpre, ← measureReal_def, ← hW_law.measureReal_eq (p := (max t (t - z) < ·)) measurableSet_Ioi]

/-- Exact asymmetric-Laplace convolution integral yielding the steady-state minimum-overlap tail
for `0 < lam < mu` and `0 ≤ t`. -/
private lemma integral_mm1WaitingMeasure_tail_asymmetricLaplace {lam mu t : ℝ}
    (hlam : 0 < lam) (hmu : lam < mu) (ht : 0 ≤ t) :
    (∫ z, (mm1WaitingMeasure lam mu).real (Ioi (max t (t - z)))
        ∂asymmetricLaplaceMeasure 0 lam mu) =
      (2 * lam ^ 2 / (mu * (mu + lam))) * Real.exp (-(mu - lam) * t) := by
  have hmu_pos : 0 < mu := hlam.trans hmu
  have hsum_pos : 0 < lam + mu := add_pos hlam hmu_pos
  have hμZ_prob : IsProbabilityMeasure (asymmetricLaplaceMeasure 0 lam mu) :=
    isProbabilityMeasure_asymmetricLaplaceMeasure hlam hmu_pos 0
  have hπ_prob : IsProbabilityMeasure (mm1WaitingMeasure lam mu) :=
    isProbabilityMeasure_mm1WaitingMeasure hlam.le hmu
  have hg_meas :
      Measurable (fun z : ℝ ↦ (mm1WaitingMeasure lam mu).real (Ioi (max t (t - z)))) := by
    have hcdf : Measurable (fun u : ℝ ↦ (mm1WaitingMeasure lam mu).real (Ioi u)) := by
      have heq : (fun u : ℝ ↦ (mm1WaitingMeasure lam mu).real (Ioi u)) =
          fun u : ℝ ↦ 1 - cdf (mm1WaitingMeasure lam mu) u := by
        ext u; rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, cdf_eq_real]
      rw [heq]; exact measurable_const.sub (monotone_cdf _).measurable
    exact hcdf.comp (measurable_const.max (measurable_const.sub measurable_id))
  have hg_int : Integrable (fun z : ℝ ↦ (mm1WaitingMeasure lam mu).real (Ioi (max t (t - z))))
      (asymmetricLaplaceMeasure 0 lam mu) := by
    refine (integrable_const (1 : ℝ)).mono hg_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, Real.norm_eq_abs, abs_one]
    exact measureReal_le_one
  have hdens_int : Integrable (fun z : ℝ ↦ asymmetricLaplacePDFReal 0 lam mu z *
      (mm1WaitingMeasure lam mu).real (Ioi (max t (t - z)))) := by
    simpa only [smul_eq_mul] using (integrable_asymmetricLaplaceMeasure_iff 0 lam mu).mp hg_int
  rw [integral_asymmetricLaplaceMeasure_eq 0 lam mu]; simp only [smul_eq_mul]
  rw [← integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hdens_int, compl_Iic]
  have hIic : (∫ z in Iic (0 : ℝ), asymmetricLaplacePDFReal 0 lam mu z *
        (mm1WaitingMeasure lam mu).real (Ioi (max t (t - z)))) =
      (lam ^ 2 / (mu * (lam + mu))) * Real.exp (-(mu - lam) * t) := by
    have hcongr : EqOn
        (fun z : ℝ ↦ asymmetricLaplacePDFReal 0 lam mu z *
          (mm1WaitingMeasure lam mu).real (Ioi (max t (t - z))))
        (fun z : ℝ ↦ (lam ^ 2 / (lam + mu) * Real.exp (-(mu - lam) * t)) *
          Real.exp (mu * z))
        (Iic 0) := fun z (hz : z ≤ 0) ↦ by
      dsimp only
      have hmax : max t (t - z) = t - z := max_eq_right (by linarith)
      rw [asymmetricLaplacePDFReal_of_le hlam hmu_pos hz, sub_zero, hmax,
        measureReal_Ioi_mm1WaitingMeasure_of_nonneg hlam.le hmu (by linarith)]
      have hexp : Real.exp (lam * z) * Real.exp (-(mu - lam) * (t - z)) =
          Real.exp (-(mu - lam) * t) * Real.exp (mu * z) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hconst : (lam * mu / (lam + mu)) * (lam / mu) = lam ^ 2 / (lam + mu) := by
        field_simp [hmu_pos.ne', hsum_pos.ne']
      linear_combination ((lam * mu / (lam + mu)) * (lam / mu)) * hexp +
        (Real.exp (-(mu - lam) * t) * Real.exp (mu * z)) * hconst
    rw [setIntegral_congr_fun measurableSet_Iic hcongr, integral_const_mul,
      integral_exp_mul_Iic hmu_pos 0]
    simp only [mul_zero, Real.exp_zero]; field_simp [hmu_pos.ne', hsum_pos.ne']
  have hIoi : (∫ z in Ioi (0 : ℝ), asymmetricLaplacePDFReal 0 lam mu z *
        (mm1WaitingMeasure lam mu).real (Ioi (max t (t - z)))) =
      (lam ^ 2 / (mu * (lam + mu))) * Real.exp (-(mu - lam) * t) := by
    have hcongr : EqOn
        (fun z : ℝ ↦ asymmetricLaplacePDFReal 0 lam mu z *
          (mm1WaitingMeasure lam mu).real (Ioi (max t (t - z))))
        (fun z : ℝ ↦ ((lam / mu) * Real.exp (-(mu - lam) * t)) *
          asymmetricLaplacePDFReal 0 lam mu z) (Ioi 0) := fun z (hz : 0 < z) ↦ by
      dsimp only
      rw [max_eq_left (by linarith), measureReal_Ioi_mm1WaitingMeasure_of_nonneg hlam.le hmu ht,
        mul_comm]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_asymmetricLaplacePDFReal_Ioi hlam hmu_pos le_rfl]
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one]
    field_simp [hmu_pos.ne', hsum_pos.ne']
  rw [hIic, hIoi]; field_simp [hmu_pos.ne', hsum_pos.ne']; ring

/-- One-step steady-state minimum-overlap law: if `0 < lam < mu`, `W` has law
`mm1WaitingMeasure lam mu`, `S` has law `expMeasure mu`, `A` has law `expMeasure lam`, `S` and `A`
are independent, and `W` is independent of `(S, A)`, then `minOverlapFunc W S A` has law
`mm1MinAdjOverlapMeasure lam mu`. -/
theorem hasLaw_minOverlapFunc_mm1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W S A : Ω → ℝ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu)
    (hW : HasLaw W (mm1WaitingMeasure lam mu) P)
    (hS : HasLaw S (expMeasure mu) P) (hA : HasLaw A (expMeasure lam) P)
    (hSA : IndepFun S A P) (hWSA : IndepFun W (fun ω ↦ (S ω, A ω)) P) :
    HasLaw (fun ω ↦ minOverlapFunc (W ω) (S ω) (A ω)) (mm1MinAdjOverlapMeasure lam mu) P := by
  have hmu_pos : 0 < mu := hlam.trans hmu
  have hπ_prob : IsProbabilityMeasure (mm1WaitingMeasure lam mu) :=
    isProbabilityMeasure_mm1WaitingMeasure hlam.le hmu
  have hP_prob : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hμZ_prob : IsProbabilityMeasure (asymmetricLaplaceMeasure 0 lam mu) :=
    isProbabilityMeasure_asymmetricLaplaceMeasure hlam hmu_pos 0
  have hM_prob : IsProbabilityMeasure (mm1MinAdjOverlapMeasure lam mu) :=
    isProbabilityMeasure_mm1MinAdjOverlapMeasure hlam hmu
  have hZ : HasLaw (fun ω ↦ S ω - A ω) (asymmetricLaplaceMeasure 0 lam mu) P :=
    hasLaw_sub_expMeasure hSA hS hA
  have hM_aemeas : AEMeasurable (fun ω ↦ minOverlapFunc (W ω) (S ω) (A ω)) P :=
    measurable_uncurry_minOverlapFunc.comp_aemeasurable
      (hW.aemeasurable.prodMk (hS.aemeasurable.prodMk hA.aemeasurable))
  have hmap_prob : IsProbabilityMeasure (P.map (fun ω ↦ minOverlapFunc (W ω) (S ω) (A ω))) :=
    (Measure.isProbabilityMeasure_map_iff hM_aemeas).mpr inferInstance
  refine ⟨hM_aemeas, Measure.eq_of_cdf _ _ ?_⟩
  ext t
  by_cases ht : 0 ≤ t
  · rw [cdf_eq_real, ← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
      map_measureReal_apply_of_aemeasurable hM_aemeas measurableSet_Ioi]
    change 1 - P.real {ω | t < minOverlapFunc (W ω) (S ω) (A ω)} = _
    rw [probReal_minOverlapFunc_gt_eq_integral hW.aemeasurable hZ hWSA ht]
    have hint_eq : (∫ z, P.real {ω | max t (t - z) < W ω}
          ∂asymmetricLaplaceMeasure 0 lam mu) =
        ∫ z, (mm1WaitingMeasure lam mu).real (Ioi (max t (t - z)))
          ∂asymmetricLaplaceMeasure 0 lam mu := by
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      exact hW.measureReal_eq (p := (max t (t - z) < ·)) measurableSet_Ioi
    rw [hint_eq, integral_mm1WaitingMeasure_tail_asymmetricLaplace hlam hmu ht,
      cdf_mm1MinAdjOverlapMeasure hlam hmu t, ite_eq_left ht]
  · have hW_nonneg : 0 ≤ᵐ[P] W := ae_nonneg_of_hasLaw_mm1WaitingMeasure hW
    have hzero : P ((fun ω ↦ minOverlapFunc (W ω) (S ω) (A ω)) ⁻¹' Iic t) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      refine hW_nonneg.mono fun ω hω hmem ↦ ?_
      have hmin_nonneg : 0 ≤ minOverlapFunc (W ω) (S ω) (A ω) := by
        rw [minOverlapFunc_def]
        exact le_min hω (le_max_right _ 0)
      exact ht (hmin_nonneg.trans hmem)
    rw [cdf_eq_real, map_measureReal_apply_of_aemeasurable hM_aemeas measurableSet_Iic,
      measureReal_def, hzero, ENNReal.toReal_zero, cdf_mm1MinAdjOverlapMeasure hlam hmu t,
      ite_eq_right ht]

/-- Steady-state law of the explicit waiting-time indicator representation
`W * 1_{A ≤ S} + max (W + S - A) 0 * 1_{S < A}` in an underloaded $M/M/1$ queue (`0 < lam < mu`). -/
theorem hasLaw_minAdjOverlap_indicator_mm1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W S A : Ω → ℝ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu)
    (hW : HasLaw W (mm1WaitingMeasure lam mu) P)
    (hS : HasLaw S (expMeasure mu) P) (hA : HasLaw A (expMeasure lam) P)
    (hSA : IndepFun S A P) (hWSA : IndepFun W (fun ω ↦ (S ω, A ω)) P) :
    HasLaw
      (fun ω ↦ W ω * ({ω' | A ω' ≤ S ω'}.indicator 1 ω) +
        max (W ω + S ω - A ω) 0 * ({ω' | S ω' < A ω'}.indicator 1 ω))
      (mm1MinAdjOverlapMeasure lam mu) P := by
  refine (hasLaw_minOverlapFunc_mm1 hlam hmu hW hS hA hSA hWSA).congr ?_
  filter_upwards [ae_nonneg_of_hasLaw_mm1WaitingMeasure hW] with ω hω
  exact (minOverlapFunc_rv_eq_indicator W S A hω).symm

/-- Steady-state upper-tail survival probability of any random variable `Mstar` with law
`mm1MinAdjOverlapMeasure lam mu` (`0 < lam < mu`, `0 ≤ t`):
`P.real {ω | t < Mstar ω} = (2 * lam ^ 2 / (mu * (mu + lam))) * exp (-(mu - lam) * t)`. -/
theorem probReal_mm1MinAdjOverlap_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Mstar : Ω → ℝ} {lam mu t : ℝ} (hlam : 0 < lam) (hmu : lam < mu)
    (hM : HasLaw Mstar (mm1MinAdjOverlapMeasure lam mu) P) (ht : 0 ≤ t) :
    P.real {ω | t < Mstar ω} =
      (2 * lam ^ 2 / (mu * (mu + lam))) * Real.exp (-(mu - lam) * t) := by
  rw [hM.measureReal_eq (p := (t < ·)) measurableSet_Ioi]
  exact measureReal_Ioi_mm1MinAdjOverlapMeasure_of_nonneg hlam hmu ht

/-- Steady-state upper-tail survival probability of the coupled minimum-overlap indicator random
variable `W * 1_{A ≤ S} + max (W + S - A) 0 * 1_{S < A}` for `0 < lam < mu` and `0 ≤ t`. -/
theorem probReal_minAdjOverlap_indicator_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W S A : Ω → ℝ} {lam mu t : ℝ} (hlam : 0 < lam) (hmu : lam < mu)
    (hW : HasLaw W (mm1WaitingMeasure lam mu) P)
    (hS : HasLaw S (expMeasure mu) P) (hA : HasLaw A (expMeasure lam) P)
    (hSA : IndepFun S A P) (hWSA : IndepFun W (fun ω ↦ (S ω, A ω)) P) (ht : 0 ≤ t) :
    P.real {ω | t < W ω * ({ω' | A ω' ≤ S ω'}.indicator 1 ω) +
        max (W ω + S ω - A ω) 0 * ({ω' | S ω' < A ω'}.indicator 1 ω)} =
      (2 * lam ^ 2 / (mu * (mu + lam))) * Real.exp (-(mu - lam) * t) :=
  probReal_mm1MinAdjOverlap_gt hlam hmu
    (hasLaw_minAdjOverlap_indicator_mm1 hlam hmu hW hS hA hSA hWSA) ht

namespace IsMM1Queue

section QueueOverlapBridges

private lemma ae_minAdjOverlap_eq_minOverlapFunc {Ω : Type*} [MeasurableSpace Ω]
    {lam mu : ℝ} {S A : ℕ → Ω → ℝ} {P : Measure Ω} (hQ : IsMM1Queue lam mu S A P)
    {W₀ : Ω → ℝ} (hW₀_nonneg : 0 ≤ᵐ[P] W₀) (n : ℕ) :
    (fun ω ↦ minAdjOverlap (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n) =ᵐ[P]
      fun ω ↦ minOverlapFunc (lindleyWait (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n)
        (S n ω) (A n ω) := by
  have hS_nonneg : ∀ᵐ ω ∂P, ∀ k, 0 ≤ S k ω :=
    ae_all_iff.mpr fun k ↦ (ae_pos_of_hasLaw_expMeasure (hQ.hasLaw_service k)).mono fun _ h ↦ h.le
  have hA_nonneg : ∀ᵐ ω ∂P, ∀ k, 0 ≤ A k ω :=
    ae_all_iff.mpr fun k ↦ (ae_pos_of_hasLaw_expMeasure (hQ.hasLaw_arrival k)).mono fun _ h ↦ h.le
  filter_upwards [hW₀_nonneg, hS_nonneg, hA_nonneg] with ω hW₀ hS hA
  exact minAdjOverlap_eq_minOverlapFunc hW₀ hS hA n

variable {Ω : Type*} [MeasurableSpace Ω] {lam mu : ℝ} {S A : ℕ → Ω → ℝ} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- Stationary minimum-adjacent-overlap trajectory law in an underloaded $M/M/1$ queue (`lam < mu`):
if `W₀` is measurable, independent of `(S, A)`, and distributed according to
`mm1WaitingMeasure lam mu`, then for every customer `n : ℕ`, `minAdjOverlap W₀ S A n` has law
`mm1MinAdjOverlapMeasure lam mu`. -/
theorem hasLaw_minAdjOverlap_mm1MinAdjOverlapMeasure (hQ : IsMM1Queue lam mu S A P)
    (hmu : lam < mu) {W₀ : Ω → ℝ} (hW₀_meas : Measurable W₀)
    (hW₀_law : HasLaw W₀ (mm1WaitingMeasure lam mu) P)
    (hW₀_indep : IndepFun W₀ (fun ω n ↦ (S n ω, A n ω)) P) (n : ℕ) :
    HasLaw (fun ω ↦ minAdjOverlap (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n)
      (mm1MinAdjOverlapMeasure lam mu) P := by
  have hlam : 0 < lam := hQ.lam_pos
  have hWn_law := hQ.hasLaw_lindleyWait_mm1WaitingMeasure hmu hW₀_meas hW₀_law hW₀_indep n
  have hWn_indep := hQ.indepFun_lindleyWait_pair hW₀_meas hW₀_indep n
  have hfunc := hasLaw_minOverlapFunc_mm1 hlam hmu hWn_law (hQ.hasLaw_service n)
    (hQ.hasLaw_arrival n) (hQ.indepFun_step n) hWn_indep
  exact hfunc.congr (ae_minAdjOverlap_eq_minOverlapFunc hQ
    (ae_nonneg_of_hasLaw_mm1WaitingMeasure hW₀_law) n)

/-- Stationary upper-tail distribution of `minAdjOverlap W₀ S A n` in an underloaded $M/M/1$ queue
(`lam < mu`) for all `n : ℕ` and `0 ≤ t`. -/
theorem probReal_stationary_minAdjOverlap_gt (hQ : IsMM1Queue lam mu S A P) (hmu : lam < mu)
    {W₀ : Ω → ℝ} (hW₀_meas : Measurable W₀) (hW₀_law : HasLaw W₀ (mm1WaitingMeasure lam mu) P)
    (hW₀_indep : IndepFun W₀ (fun ω n ↦ (S n ω, A n ω)) P) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < minAdjOverlap (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n} =
      (2 * lam ^ 2 / (mu * (mu + lam))) * Real.exp (-(mu - lam) * t) :=
  probReal_mm1MinAdjOverlap_gt hQ.lam_pos hmu
    (hasLaw_minAdjOverlap_mm1MinAdjOverlapMeasure hQ hmu hW₀_meas hW₀_law hW₀_indep n) ht

/-- Stationary law of the explicit pairwise adjacent minimum `min O_{n-1,n} O_{n,n+1}` for any
customer `1 ≤ n` in an underloaded $M/M/1$ queue (`lam < mu`). -/
theorem hasLaw_min_customerOverlap_adj_mm1MinAdjOverlapMeasure (hQ : IsMM1Queue lam mu S A P)
    (hmu : lam < mu) {W₀ : Ω → ℝ} (hW₀_meas : Measurable W₀)
    (hW₀_law : HasLaw W₀ (mm1WaitingMeasure lam mu) P)
    (hW₀_indep : IndepFun W₀ (fun ω n ↦ (S n ω, A n ω)) P) {n : ℕ} (hn : 1 ≤ n) :
    HasLaw (fun ω ↦ min (customerOverlap (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) (n - 1) n)
      (customerOverlap (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n (n + 1)))
      (mm1MinAdjOverlapMeasure lam mu) P := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using hasLaw_minAdjOverlap_mm1MinAdjOverlapMeasure hQ hmu hW₀_meas hW₀_law hW₀_indep
    (m + 1)

/-- Stationary upper-tail distribution of the explicit pairwise adjacent minimum
`min O_{n-1,n} O_{n,n+1}` for any customer `1 ≤ n` and `0 ≤ t` in an underloaded $M/M/1$ queue
(`lam < mu`). -/
theorem probReal_stationary_min_customerOverlap_adj_gt (hQ : IsMM1Queue lam mu S A P)
    (hmu : lam < mu) {W₀ : Ω → ℝ} (hW₀_meas : Measurable W₀)
    (hW₀_law : HasLaw W₀ (mm1WaitingMeasure lam mu) P)
    (hW₀_indep : IndepFun W₀ (fun ω n ↦ (S n ω, A n ω)) P) {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : 0 ≤ t) :
    P.real {ω | t < min (customerOverlap (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) (n - 1) n)
        (customerOverlap (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n (n + 1))} =
      (2 * lam ^ 2 / (mu * (mu + lam))) * Real.exp (-(mu - lam) * t) :=
  probReal_mm1MinAdjOverlap_gt hQ.lam_pos hmu
    (hasLaw_min_customerOverlap_adj_mm1MinAdjOverlapMeasure hQ hmu hW₀_meas hW₀_law hW₀_indep hn) ht

/-- Transient minimum-adjacent-overlap tail convergence as `n → ∞`: in an underloaded $M/M/1$ queue
(`lam < mu`), for any measurable, almost surely nonnegative initial waiting time `W₀` independent of
`(S, A)` and any `0 ≤ t`, `P.real {ω | t < minAdjOverlap W₀ S A n}` converges to
`(2 * lam ^ 2 / (mu * (mu + lam))) * exp (-(mu - lam) * t)`. -/
theorem tendsto_measureReal_Ioi_minAdjOverlap (hQ : IsMM1Queue lam mu S A P) (hmu : lam < mu)
    {W₀ : Ω → ℝ} (hW₀_meas : Measurable W₀) (hW₀_nonneg : 0 ≤ᵐ[P] W₀)
    (hW₀_indep : IndepFun W₀ (fun ω n ↦ (S n ω, A n ω)) P) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto
      (fun n ↦ P.real {ω | t < minAdjOverlap (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n})
      atTop (𝓝 ((2 * lam ^ 2 / (mu * (mu + lam))) * Real.exp (-(mu - lam) * t))) := by
  have hlam : 0 < lam := hQ.lam_pos
  have hmu_pos : 0 < mu := hQ.mu_pos
  let μZ : Measure ℝ := asymmetricLaplaceMeasure 0 lam mu
  have hμZ_prob : IsProbabilityMeasure μZ :=
    isProbabilityMeasure_asymmetricLaplaceMeasure hlam hmu_pos 0
  let Wn : ℕ → Ω → ℝ := fun n ω ↦ lindleyWait (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n
  have hWn_meas (n : ℕ) : Measurable (Wn n) :=
    measurable_lindleyWait hW₀_meas (fun k _ ↦ hQ.measurable_service k)
      (fun k _ ↦ hQ.measurable_arrival k)
  have hstep_eq (n : ℕ) :
      P.real {ω | t < minAdjOverlap (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n} =
        ∫ z, P.real {ω | max t (t - z) < Wn n ω} ∂μZ := by
    have hae_set : ({ω | t < minAdjOverlap (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n} : Set Ω) =ᵐ[P]
        {ω | t < minOverlapFunc (Wn n ω) (S n ω) (A n ω)} := by
      filter_upwards [ae_minAdjOverlap_eq_minOverlapFunc hQ hW₀_nonneg n] with ω hω
      exact iff_of_eq (congrArg (t < ·) hω)
    rw [measureReal_congr hae_set, probReal_minOverlapFunc_gt_eq_integral (hWn_meas n).aemeasurable
      (hQ.hasLaw_sub_asymmetricLaplaceMeasure n)
      (hQ.indepFun_lindleyWait_pair hW₀_meas hW₀_indep n) ht]
  simp_rw [hstep_eq]; rw [← integral_mm1WaitingMeasure_tail_asymmetricLaplace hlam hmu ht]
  refine tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ)) (fun n ↦ ?_)
    (integrable_const 1) (fun n ↦ ae_of_all _ fun z ↦ ?_) (ae_of_all _ fun z ↦
      hQ.tendsto_measureReal_Ioi_lindleyWait hmu hW₀_meas hW₀_nonneg hW₀_indep (max t (t - z)))
  · have hWn_prob : IsProbabilityMeasure (P.map (Wn n)) :=
      (Measure.isProbabilityMeasure_map_iff (hWn_meas n).aemeasurable).mpr inferInstance
    have hfn_eq : (fun z : ℝ ↦ P.real {ω | max t (t - z) < Wn n ω}) =
        fun z : ℝ ↦ 1 - cdf (P.map (Wn n)) (max t (t - z)) := by
      ext z
      rw [(hasLaw_map (hWn_meas n).aemeasurable).measureReal_eq (p := (max t (t - z) < ·))
        measurableSet_Ioi]
      change (P.map (Wn n)).real (Ioi (max t (t - z))) = _
      rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, cdf_eq_real]
    rw [hfn_eq]
    exact (measurable_const.sub ((monotone_cdf _).measurable.comp
      (measurable_const.max (measurable_const.sub measurable_id)))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one

/-- Specialization of `tendsto_measureReal_Ioi_minAdjOverlap` to an initially empty $M/M/1$ queue
(`W₀ = 0`). -/
theorem tendsto_measureReal_Ioi_minAdjOverlap_zero (hQ : IsMM1Queue lam mu S A P)
    (hmu : lam < mu) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n ↦ P.real {ω | t < minAdjOverlap 0 (fun k ↦ S k ω) (fun k ↦ A k ω) n})
      atTop (𝓝 ((2 * lam ^ 2 / (mu * (mu + lam))) * Real.exp (-(mu - lam) * t))) :=
  tendsto_measureReal_Ioi_minAdjOverlap hQ hmu measurable_const (ae_of_all _ fun _ ↦ le_rfl)
    (indepFun_const_left 0 _) ht

/-- Transient `n → ∞` convergence for the explicit pairwise adjacent minimum
`min O_{n-1,n} O_{n,n+1}` in an underloaded $M/M/1$ queue (`lam < mu`, `0 ≤ t`). -/
theorem tendsto_measureReal_Ioi_min_customerOverlap_adj (hQ : IsMM1Queue lam mu S A P)
    (hmu : lam < mu) {W₀ : Ω → ℝ} (hW₀_meas : Measurable W₀) (hW₀_nonneg : 0 ≤ᵐ[P] W₀)
    (hW₀_indep : IndepFun W₀ (fun ω n ↦ (S n ω, A n ω)) P) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n ↦ P.real {ω | t <
      min (customerOverlap (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) (n - 1) n)
        (customerOverlap (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n (n + 1))})
      atTop (𝓝 ((2 * lam ^ 2 / (mu * (mu + lam))) * Real.exp (-(mu - lam) * t))) := by
  refine (tendsto_measureReal_Ioi_minAdjOverlap hQ hmu hW₀_meas hW₀_nonneg hW₀_indep ht).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [minAdjOverlap_succ, Nat.add_sub_cancel, show m + 1 + 1 = m + 2 from rfl]

end QueueOverlapBridges

end IsMM1Queue

end LawDerivationAndQueueBridges

/-! ### 3. Positive Integer Raw Moments and Variance -/

section MomentsAndVariance

/-- Every integer power `x ↦ x ^ p` is integrable under `mm1MinAdjOverlapMeasure lam mu` for all
parameters `lam, mu : ℝ`. -/
theorem integrable_pow_mm1MinAdjOverlapMeasure (lam mu : ℝ) (p : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ p) (mm1MinAdjOverlapMeasure lam mu) := by
  rw [mm1MinAdjOverlapMeasure_def]
  split_ifs with h
  · exact _root_.Integrable.atomMixture (integrable_pow_expMeasure (sub_pos.mpr h.2) p) 0
      (mm1MinAdjOverlapZeroWeight lam mu)
  · exact integrable_zero_measure

/-- Positive integer raw moments of `mm1MinAdjOverlapMeasure lam mu` (`0 < lam < mu`, `1 ≤ p`):
`∫ x, x ^ p ∂mm1MinAdjOverlapMeasure lam mu =
(2 * lam ^ 2 / (mu * (mu + lam))) * (p! / (mu - lam) ^ p)`. -/
theorem integral_pow_mm1MinAdjOverlapMeasure {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu)
    {p : ℕ} (hp : 1 ≤ p) :
    ∫ x, x ^ p ∂mm1MinAdjOverlapMeasure lam mu =
      (2 * lam ^ 2 / (mu * (mu + lam))) * ((Nat.factorial p : ℝ) / (mu - lam) ^ p) := by
  have hsub : 0 < mu - lam := sub_pos.mpr hmu
  have hp0 : p ≠ 0 := Nat.one_le_iff_ne_zero.mp hp
  rw [mm1MinAdjOverlapMeasure_of_pos_of_lt hlam hmu,
    Measure.integral_atomMixture _ _ _ _ (integrable_pow_expMeasure hsub p),
    one_sub_coe_mm1MinAdjOverlapZeroWeight hlam hmu, integral_pow_expMeasure hsub p,
    zero_pow hp0, smul_zero, zero_add, smul_eq_mul]

/-- Mean of `mm1MinAdjOverlapMeasure lam mu` (`0 < lam < mu`):
`2 * lam ^ 2 / (mu * (mu + lam) * (mu - lam))`. -/
theorem integral_id_mm1MinAdjOverlapMeasure {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) :
    ∫ x, x ∂mm1MinAdjOverlapMeasure lam mu = 2 * lam ^ 2 / (mu * (mu + lam) * (mu - lam)) := by
  have hsub : 0 < mu - lam := sub_pos.mpr hmu
  have hmu_pos : 0 < mu := hlam.trans hmu
  have hsum_pos : 0 < mu + lam := add_pos hmu_pos hlam
  have h := integral_pow_mm1MinAdjOverlapMeasure hlam hmu le_rfl
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h
  rw [h]; field_simp [hmu_pos.ne', hsum_pos.ne', hsub.ne']

/-- The identity belongs to `L²(mm1MinAdjOverlapMeasure lam mu)` for all `lam, mu : ℝ`. -/
theorem memLp_id_mm1MinAdjOverlapMeasure (lam mu : ℝ) :
    MemLp id 2 (mm1MinAdjOverlapMeasure lam mu) := by
  rw [mm1MinAdjOverlapMeasure_def]
  split_ifs with h
  · rw [Measure.atomMixture_def]
    have hdirac : MemLp id 2 (Measure.dirac (0 : ℝ)) := memLp_dirac (by simp)
    exact (hdirac.smul_measure (by simp)).add_measure
      ((memLp_id_expMeasure (sub_pos.mpr h.2)).smul_measure (by simp))
  · simp

/-- Variance of `mm1MinAdjOverlapMeasure lam mu` (`0 < lam < mu`):
`4 * lam ^ 2 * (mu ^ 2 + mu * lam - lam ^ 2) / (mu ^ 2 * (mu + lam) ^ 2 * (mu - lam) ^ 2)`. -/
theorem variance_id_mm1MinAdjOverlapMeasure {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) :
    variance id (mm1MinAdjOverlapMeasure lam mu) =
      4 * lam ^ 2 * (mu ^ 2 + mu * lam - lam ^ 2) /
        (mu ^ 2 * (mu + lam) ^ 2 * (mu - lam) ^ 2) := by
  have hsub : 0 < mu - lam := sub_pos.mpr hmu
  have hmu_pos : 0 < mu := hlam.trans hmu
  have hsum_pos : 0 < mu + lam := add_pos hmu_pos hlam
  have hexp : IsProbabilityMeasure (expMeasure (mu - lam)) := isProbabilityMeasure_expMeasure hsub
  rw [mm1MinAdjOverlapMeasure_of_pos_of_lt hlam hmu,
    Measure.variance_id_atomMixture _ 0 _ (memLp_id_expMeasure hsub),
    one_sub_coe_mm1MinAdjOverlapZeroWeight hlam hmu,
    coe_mm1MinAdjOverlapZeroWeight_of_pos_of_lt hlam hmu,
    variance_id_expMeasure hsub, integral_id_expMeasure hsub]
  field_simp [hmu_pos.ne', hsum_pos.ne', hsub.ne']; ring

/-- Every integer power `ω ↦ Mstar ω ^ p` of a random variable with law
`mm1MinAdjOverlapMeasure lam mu` is integrable. -/
theorem integrable_pow_mm1MinAdjOverlap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Mstar : Ω → ℝ} {lam mu : ℝ} (hM : HasLaw Mstar (mm1MinAdjOverlapMeasure lam mu) P) (p : ℕ) :
    Integrable (fun ω ↦ Mstar ω ^ p) P :=
  hM.integrable_fun_comp (integrable_pow_mm1MinAdjOverlapMeasure lam mu p)

/-- Closed-form `p`-th moment (`∫ ω, Mstar ω ^ p ∂P`) of any random variable `Mstar` with law
`mm1MinAdjOverlapMeasure lam mu` (`0 < lam < mu`, `1 ≤ p`). -/
theorem integral_pow_mm1MinAdjOverlap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Mstar : Ω → ℝ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu)
    (hM : HasLaw Mstar (mm1MinAdjOverlapMeasure lam mu) P) {p : ℕ} (hp : 1 ≤ p) :
    ∫ ω, Mstar ω ^ p ∂P =
      (2 * lam ^ 2 / (mu * (mu + lam))) * ((Nat.factorial p : ℝ) / (mu - lam) ^ p) := by
  have h := hM.integral_comp (f := fun x : ℝ ↦ x ^ p)
    (measurable_id.pow_const p).aestronglyMeasurable
  dsimp only [Function.comp_def] at h
  rw [h, integral_pow_mm1MinAdjOverlapMeasure hlam hmu hp]

/-- Closed-form `p`-th raw moment `moment Mstar p P` of any random variable `Mstar` with law
`mm1MinAdjOverlapMeasure lam mu` (`0 < lam < mu`, `1 ≤ p`). -/
theorem moment_mm1MinAdjOverlap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Mstar : Ω → ℝ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu)
    (hM : HasLaw Mstar (mm1MinAdjOverlapMeasure lam mu) P) {p : ℕ} (hp : 1 ≤ p) :
    moment Mstar p P =
      (2 * lam ^ 2 / (mu * (mu + lam))) * ((Nat.factorial p : ℝ) / (mu - lam) ^ p) := by
  rw [moment_def]; exact integral_pow_mm1MinAdjOverlap hlam hmu hM hp

/-- Square-integrability (`MemLp Mstar 2 P`) of any random variable with law
`mm1MinAdjOverlapMeasure lam mu`. -/
theorem memLp_mm1MinAdjOverlap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Mstar : Ω → ℝ} {lam mu : ℝ} (hM : HasLaw Mstar (mm1MinAdjOverlapMeasure lam mu) P) :
    MemLp Mstar 2 P :=
  hM.memLp (memLp_id_mm1MinAdjOverlapMeasure lam mu)

/-- Closed-form variance of any random variable `Mstar` with law `mm1MinAdjOverlapMeasure lam mu`
(`0 < lam < mu`). -/
theorem variance_mm1MinAdjOverlap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Mstar : Ω → ℝ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu)
    (hM : HasLaw Mstar (mm1MinAdjOverlapMeasure lam mu) P) :
    variance Mstar P = 4 * lam ^ 2 * (mu ^ 2 + mu * lam - lam ^ 2) /
      (mu ^ 2 * (mu + lam) ^ 2 * (mu - lam) ^ 2) := by
  rw [hM.variance_eq, variance_id_mm1MinAdjOverlapMeasure hlam hmu]

namespace IsMM1Queue

section StationaryMoments

variable {Ω : Type*} [MeasurableSpace Ω] {lam mu : ℝ} {S A : ℕ → Ω → ℝ} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- Integrability of `(minAdjOverlap W₀ S A n) ^ p` along a stationary $M/M/1$ queue
(`lam < mu`). -/
theorem integrable_pow_stationary_minAdjOverlap (hQ : IsMM1Queue lam mu S A P) (hmu : lam < mu)
    {W₀ : Ω → ℝ} (hW₀_meas : Measurable W₀) (hW₀_law : HasLaw W₀ (mm1WaitingMeasure lam mu) P)
    (hW₀_indep : IndepFun W₀ (fun ω n ↦ (S n ω, A n ω)) P) (n p : ℕ) :
    Integrable (fun ω ↦ minAdjOverlap (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n ^ p) P :=
  integrable_pow_mm1MinAdjOverlap
    (hasLaw_minAdjOverlap_mm1MinAdjOverlapMeasure hQ hmu hW₀_meas hW₀_law hW₀_indep n) p

/-- Stationary `p`-th raw moment (`1 ≤ p`) of `minAdjOverlap W₀ S A n` in an underloaded $M/M/1$
queue (`lam < mu`). -/
theorem moment_stationary_minAdjOverlap (hQ : IsMM1Queue lam mu S A P) (hmu : lam < mu)
    {W₀ : Ω → ℝ} (hW₀_meas : Measurable W₀) (hW₀_law : HasLaw W₀ (mm1WaitingMeasure lam mu) P)
    (hW₀_indep : IndepFun W₀ (fun ω n ↦ (S n ω, A n ω)) P) (n : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    moment (fun ω ↦ minAdjOverlap (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n) p P =
      (2 * lam ^ 2 / (mu * (mu + lam))) * ((Nat.factorial p : ℝ) / (mu - lam) ^ p) :=
  moment_mm1MinAdjOverlap hQ.lam_pos hmu
    (hasLaw_minAdjOverlap_mm1MinAdjOverlapMeasure hQ hmu hW₀_meas hW₀_law hW₀_indep n) hp

/-- Stationary `p`-th expectation `∫ ω, (minAdjOverlap W₀ S A n) ^ p ∂P` (`1 ≤ p`) in an
underloaded $M/M/1$ queue (`lam < mu`). -/
theorem integral_pow_stationary_minAdjOverlap (hQ : IsMM1Queue lam mu S A P) (hmu : lam < mu)
    {W₀ : Ω → ℝ} (hW₀_meas : Measurable W₀) (hW₀_law : HasLaw W₀ (mm1WaitingMeasure lam mu) P)
    (hW₀_indep : IndepFun W₀ (fun ω n ↦ (S n ω, A n ω)) P) (n : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    (∫ ω, minAdjOverlap (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n ^ p ∂P) =
      (2 * lam ^ 2 / (mu * (mu + lam))) * ((Nat.factorial p : ℝ) / (mu - lam) ^ p) :=
  integral_pow_mm1MinAdjOverlap hQ.lam_pos hmu
    (hasLaw_minAdjOverlap_mm1MinAdjOverlapMeasure hQ hmu hW₀_meas hW₀_law hW₀_indep n) hp

/-- Square-integrability of `minAdjOverlap W₀ S A n` along a stationary $M/M/1$ queue
(`lam < mu`). -/
theorem memLp_stationary_minAdjOverlap (hQ : IsMM1Queue lam mu S A P) (hmu : lam < mu)
    {W₀ : Ω → ℝ} (hW₀_meas : Measurable W₀) (hW₀_law : HasLaw W₀ (mm1WaitingMeasure lam mu) P)
    (hW₀_indep : IndepFun W₀ (fun ω n ↦ (S n ω, A n ω)) P) (n : ℕ) :
    MemLp (fun ω ↦ minAdjOverlap (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n) 2 P :=
  memLp_mm1MinAdjOverlap
    (hasLaw_minAdjOverlap_mm1MinAdjOverlapMeasure hQ hmu hW₀_meas hW₀_law hW₀_indep n)

/-- Stationary variance of `minAdjOverlap W₀ S A n` in an underloaded $M/M/1$ queue (`lam < mu`). -/
theorem variance_stationary_minAdjOverlap (hQ : IsMM1Queue lam mu S A P) (hmu : lam < mu)
    {W₀ : Ω → ℝ} (hW₀_meas : Measurable W₀) (hW₀_law : HasLaw W₀ (mm1WaitingMeasure lam mu) P)
    (hW₀_indep : IndepFun W₀ (fun ω n ↦ (S n ω, A n ω)) P) (n : ℕ) :
    variance (fun ω ↦ minAdjOverlap (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n) P =
      4 * lam ^ 2 * (mu ^ 2 + mu * lam - lam ^ 2) /
        (mu ^ 2 * (mu + lam) ^ 2 * (mu - lam) ^ 2) :=
  variance_mm1MinAdjOverlap hQ.lam_pos hmu
    (hasLaw_minAdjOverlap_mm1MinAdjOverlapMeasure hQ hmu hW₀_meas hW₀_law hW₀_indep n)

end StationaryMoments

end IsMM1Queue

end MomentsAndVariance

/-! ### 4. Laplace Transform and Moment-Generating Function -/

section LaplaceAndMGF

/-- Exact exponential-moment integrability domain of `mm1MinAdjOverlapMeasure lam mu` for
`0 < lam < mu`: `x ↦ exp (t * x)` is integrable iff `t < mu - lam`. -/
theorem integrable_exp_mul_mm1MinAdjOverlapMeasure_iff {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : lam < mu) (t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) (mm1MinAdjOverlapMeasure lam mu) ↔
      t < mu - lam := by
  rw [mm1MinAdjOverlapMeasure_of_pos_of_lt hlam hmu]
  change t ∈ integrableExpSet id
    ((expMeasure (mu - lam)).atomMixture 0 (mm1MinAdjOverlapZeroWeight lam mu)) ↔ t < mu - lam
  rw [Measure.integrableExpSet_id_atomMixture,
    ite_eq_right (mm1MinAdjOverlapZeroWeight_ne_one_of_pos_of_lt hlam hmu),
    integrableExpSet_id_expMeasure (sub_pos.mpr hmu), mem_Iio]

/-- Moment-generating function of `mm1MinAdjOverlapMeasure lam mu` for `0 < lam < mu` and
`t < mu - lam`. -/
theorem mgf_id_mm1MinAdjOverlapMeasure {lam mu t : ℝ} (hlam : 0 < lam) (hmu : lam < mu)
    (ht : t < mu - lam) : mgf id (mm1MinAdjOverlapMeasure lam mu) t =
      (1 - 2 * lam ^ 2 / (mu * (mu + lam))) +
        2 * lam ^ 2 * (mu - lam) / (mu * (mu + lam) * (mu - lam - t)) := by
  have hsub : 0 < mu - lam := sub_pos.mpr hmu
  have hmu_pos : 0 < mu := hlam.trans hmu
  have hsum_pos : 0 < mu + lam := add_pos hmu_pos hlam
  have hden_pos : 0 < mu - lam - t := sub_pos.mpr ht
  have hexp_mem : t ∈ integrableExpSet id
      ((expMeasure (mu - lam)).atomMixture 0 (mm1MinAdjOverlapZeroWeight lam mu)) := by
    rw [Measure.integrableExpSet_id_atomMixture]
    split_ifs with hw
    · exact mem_univ t
    · rwa [integrableExpSet_id_expMeasure hsub, mem_Iio]
  rw [mm1MinAdjOverlapMeasure_of_pos_of_lt hlam hmu, Measure.mgf_id_atomMixture _ 0 _ t hexp_mem,
    one_sub_coe_mm1MinAdjOverlapZeroWeight hlam hmu,
    coe_mm1MinAdjOverlapZeroWeight_of_pos_of_lt hlam hmu, mgf_id_expMeasure hsub ht]
  simp only [mul_zero, Real.exp_zero, mul_one]; congr 1
  field_simp [hmu_pos.ne', hsum_pos.ne', hden_pos.ne']

/-- Exact Laplace-transform integrability domain for `Mstar` with law
`mm1MinAdjOverlapMeasure lam mu` (`0 < lam < mu`). -/
theorem integrable_exp_neg_mul_mm1MinAdjOverlap_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Mstar : Ω → ℝ} {lam mu θ : ℝ} (hlam : 0 < lam) (hmu : lam < mu)
    (hM : HasLaw Mstar (mm1MinAdjOverlapMeasure lam mu) P) :
    Integrable (fun ω ↦ Real.exp (-θ * Mstar ω)) P ↔ 0 < mu + θ - lam := by
  have heq : Integrable (fun ω ↦ Real.exp (-θ * Mstar ω)) P ↔
      Integrable (fun x : ℝ ↦ Real.exp (-θ * x)) (mm1MinAdjOverlapMeasure lam mu) := by
    rw [← hM.map_eq]
    exact (integrable_map_measure (g := fun x : ℝ ↦ Real.exp (-θ * x))
      (measurable_const.mul measurable_id).exp.aestronglyMeasurable hM.aemeasurable).symm
  rw [heq, integrable_exp_mul_mm1MinAdjOverlapMeasure_iff hlam hmu (-θ)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Moment-generating function `mgf Mstar P t` of any random variable `Mstar` with law
`mm1MinAdjOverlapMeasure lam mu` (`0 < lam < mu`, `t < mu - lam`). -/
theorem mgf_mm1MinAdjOverlap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Mstar : Ω → ℝ} {lam mu t : ℝ} (hlam : 0 < lam) (hmu : lam < mu)
    (hM : HasLaw Mstar (mm1MinAdjOverlapMeasure lam mu) P) (ht : t < mu - lam) :
    mgf Mstar P t = (1 - 2 * lam ^ 2 / (mu * (mu + lam))) +
      2 * lam ^ 2 * (mu - lam) / (mu * (mu + lam) * (mu - lam - t)) := by
  have h := hM.integral_comp (f := fun x : ℝ ↦ Real.exp (t * x))
    (measurable_const.mul measurable_id).exp.aestronglyMeasurable
  dsimp only [Function.comp_def] at h
  rw [mgf, h, ← mgf_id_mm1MinAdjOverlapMeasure hlam hmu ht]; rfl

/-- Laplace transform `∫ ω, exp (-θ * Mstar ω) ∂P` of any random variable `Mstar` with law
`mm1MinAdjOverlapMeasure lam mu` (`0 < lam < mu`, `0 < mu + θ - lam`). -/
theorem laplace_mm1MinAdjOverlap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Mstar : Ω → ℝ} {lam mu θ : ℝ} (hlam : 0 < lam) (hmu : lam < mu)
    (hM : HasLaw Mstar (mm1MinAdjOverlapMeasure lam mu) P) (hθ : 0 < mu + θ - lam) :
    ∫ ω, Real.exp (-θ * Mstar ω) ∂P = (1 - 2 * lam ^ 2 / (mu * (mu + lam))) +
      2 * lam ^ 2 * (mu - lam) / (mu * (mu + lam) * (mu + θ - lam)) := by
  have h := mgf_mm1MinAdjOverlap hlam hmu hM (show -θ < mu - lam by linarith)
  rw [mgf] at h; rw [h, show mu - lam - -θ = mu + θ - lam by ring]

namespace IsMM1Queue

section StationaryTransforms

variable {Ω : Type*} [MeasurableSpace Ω] {lam mu : ℝ} {S A : ℕ → Ω → ℝ} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- Exact Laplace-transform integrability threshold for `minAdjOverlap W₀ S A n` along a stationary
underloaded $M/M/1$ queue (`lam < mu`). -/
theorem integrable_exp_neg_mul_stationary_minAdjOverlap_iff (hQ : IsMM1Queue lam mu S A P)
    (hmu : lam < mu) {W₀ : Ω → ℝ} (hW₀_meas : Measurable W₀)
    (hW₀_law : HasLaw W₀ (mm1WaitingMeasure lam mu) P)
    (hW₀_indep : IndepFun W₀ (fun ω n ↦ (S n ω, A n ω)) P) (n : ℕ) {θ : ℝ} :
    Integrable
        (fun ω ↦ Real.exp (-θ * minAdjOverlap (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n)) P ↔
      0 < mu + θ - lam :=
  integrable_exp_neg_mul_mm1MinAdjOverlap_iff hQ.lam_pos hmu
    (hasLaw_minAdjOverlap_mm1MinAdjOverlapMeasure hQ hmu hW₀_meas hW₀_law hW₀_indep n)

/-- Stationary Laplace transform of `minAdjOverlap W₀ S A n` in an underloaded $M/M/1$ queue
(`lam < mu`, `0 < mu + θ - lam`). -/
theorem laplace_stationary_minAdjOverlap (hQ : IsMM1Queue lam mu S A P) (hmu : lam < mu)
    {W₀ : Ω → ℝ} (hW₀_meas : Measurable W₀) (hW₀_law : HasLaw W₀ (mm1WaitingMeasure lam mu) P)
    (hW₀_indep : IndepFun W₀ (fun ω n ↦ (S n ω, A n ω)) P) (n : ℕ) {θ : ℝ}
    (hθ : 0 < mu + θ - lam) :
    (∫ ω, Real.exp (-θ * minAdjOverlap (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n) ∂P) =
      (1 - 2 * lam ^ 2 / (mu * (mu + lam))) +
        2 * lam ^ 2 * (mu - lam) / (mu * (mu + lam) * (mu + θ - lam)) :=
  laplace_mm1MinAdjOverlap hQ.lam_pos hmu
    (hasLaw_minAdjOverlap_mm1MinAdjOverlapMeasure hQ hmu hW₀_meas hW₀_law hW₀_indep n) hθ

/-- Stationary moment-generating function of `minAdjOverlap W₀ S A n` in an underloaded $M/M/1$
queue (`lam < mu`, `t < mu - lam`). -/
theorem mgf_stationary_minAdjOverlap (hQ : IsMM1Queue lam mu S A P) (hmu : lam < mu)
    {W₀ : Ω → ℝ} (hW₀_meas : Measurable W₀) (hW₀_law : HasLaw W₀ (mm1WaitingMeasure lam mu) P)
    (hW₀_indep : IndepFun W₀ (fun ω n ↦ (S n ω, A n ω)) P) (n : ℕ) {t : ℝ} (ht : t < mu - lam) :
    mgf (fun ω ↦ minAdjOverlap (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n) P t =
      (1 - 2 * lam ^ 2 / (mu * (mu + lam))) +
        2 * lam ^ 2 * (mu - lam) / (mu * (mu + lam) * (mu - lam - t)) :=
  mgf_mm1MinAdjOverlap hQ.lam_pos hmu
    (hasLaw_minAdjOverlap_mm1MinAdjOverlapMeasure hQ hmu hW₀_meas hW₀_law hW₀_indep n) ht

end StationaryTransforms

end IsMM1Queue

end LaplaceAndMGF

/-! ### 5. Stationary Product-Space Witness and Numerical Benchmarks -/

section StationaryWitnessAndBenchmarks

/-- Concrete inhabitation on `mm1StationaryPathMeasure lam mu` (`0 < lam < mu`): at every step
`n : ℕ`, the canonical coordinate minimum adjacent overlap has law
`mm1MinAdjOverlapMeasure lam mu`. -/
theorem hasLaw_minAdjOverlap_mm1StationaryPathMeasure {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : lam < mu) (n : ℕ) :
    HasLaw (fun p : ℝ × (ℕ → ℝ × ℝ) ↦
        minAdjOverlap p.1 (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) n)
      (mm1MinAdjOverlapMeasure lam mu) (mm1StationaryPathMeasure lam mu) := by
  have hprob := isProbabilityMeasure_mm1StationaryPathMeasure hlam hmu
  exact IsMM1Queue.hasLaw_minAdjOverlap_mm1MinAdjOverlapMeasure
    (isMM1Queue_mm1StationaryPathMeasure hlam hmu) hmu measurable_fst
    (hasLaw_fst_mm1StationaryPathMeasure hlam hmu)
    (indepFun_fst_snd_mm1StationaryPathMeasure hlam hmu) n

/-- Concrete benchmark at `(lam, mu) = (1 / 2, 1)` (right panel of `\label{fig:min_1}`):
zero-overlap atom `2 / 3`, mean `2 / 3`, variance `20 / 9`, and Laplace transform at `θ = 1 / 2`
equal to `5 / 6`. -/
theorem mm1MinAdjOverlapMeasure_half_one_stats :
    (mm1MinAdjOverlapMeasure (1 / 2) 1).real {0} = 2 / 3 ∧
      (∫ x, x ∂mm1MinAdjOverlapMeasure (1 / 2) 1) = 2 / 3 ∧
      variance id (mm1MinAdjOverlapMeasure (1 / 2) 1) = 20 / 9 ∧
      mgf id (mm1MinAdjOverlapMeasure (1 / 2) 1) (-1 / 2) = 5 / 6 := by
  have hlam : (0 : ℝ) < 1 / 2 := by norm_num
  have hmu : (1 / 2 : ℝ) < 1 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mm1MinAdjOverlapMeasure_real_singleton_zero hlam hmu]; norm_num
  · rw [integral_id_mm1MinAdjOverlapMeasure hlam hmu]; norm_num
  · rw [variance_id_mm1MinAdjOverlapMeasure hlam hmu]; norm_num
  · rw [mgf_id_mm1MinAdjOverlapMeasure hlam hmu (by norm_num : (-1 / 2 : ℝ) < 1 - 1 / 2)]; norm_num

/-- Concrete benchmark at `(lam, mu) = (4 / 5, 1)` (left panel of `\label{fig:min_1}`):
zero-overlap atom `13 / 45`, mean `32 / 9`, variance `1856 / 81`, and Laplace transform at
`θ = 4 / 5` equal to `97 / 225`. -/
theorem mm1MinAdjOverlapMeasure_four_fifths_one_stats :
    (mm1MinAdjOverlapMeasure (4 / 5) 1).real {0} = 13 / 45 ∧
      (∫ x, x ∂mm1MinAdjOverlapMeasure (4 / 5) 1) = 32 / 9 ∧
      variance id (mm1MinAdjOverlapMeasure (4 / 5) 1) = 1856 / 81 ∧
      mgf id (mm1MinAdjOverlapMeasure (4 / 5) 1) (-4 / 5) = 97 / 225 := by
  have hlam : (0 : ℝ) < 4 / 5 := by norm_num
  have hmu : (4 / 5 : ℝ) < 1 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mm1MinAdjOverlapMeasure_real_singleton_zero hlam hmu]; norm_num
  · rw [integral_id_mm1MinAdjOverlapMeasure hlam hmu]; norm_num
  · rw [variance_id_mm1MinAdjOverlapMeasure hlam hmu]; norm_num
  · rw [mgf_id_mm1MinAdjOverlapMeasure hlam hmu (by norm_num : (-4 / 5 : ℝ) < 1 - 4 / 5)]; norm_num

/-- Critical-boundary degeneracy at `lam = mu = 1`: `mm1MinAdjOverlapMeasure 1 1` vanishes and is
not a probability measure. -/
theorem mm1MinAdjOverlapMeasure_critical_one_one :
    mm1MinAdjOverlapMeasure 1 1 = 0 ∧ ¬ IsProbabilityMeasure (mm1MinAdjOverlapMeasure 1 1) := by
  refine ⟨mm1MinAdjOverlapMeasure_of_le le_rfl, fun h ↦ ?_⟩
  have huniv := h.measure_univ
  rw [mm1MinAdjOverlapMeasure_of_le le_rfl] at huniv; simp at huniv

end StationaryWitnessAndBenchmarks

end Papers.arxiv_2311_04387
