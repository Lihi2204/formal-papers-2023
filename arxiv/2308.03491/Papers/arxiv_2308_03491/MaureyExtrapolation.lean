module
/-
Source paper attribution (adapted work):
Authors: M. G. Cabrera-Padilla, A. Jiménez-Vargas, D. Ruiz-Casternado.
Title: "p-Summing Bloch mappings on the complex unit disc", arXiv:2308.03491 (v2),
https://arxiv.org/abs/2308.03491. Copyright © 2023 the authors; licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
Section 5). Adapted: AI-generated Lean 4 formalization; no author endorsement implied.
-/

public import Papers.arxiv_2308_03491.PietschFactorization

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Maurey Extrapolation for $p$-Summing Bloch Mappings

Formalizes Section 1.6 (`Theorem 1.8`) of `arXiv:2308.03491v2` under
standard Lean axioms: for $1 < p < q < \infty$, if
$\Pi_q^{\widehat{\mathcal{B}}}(\mathbb{D}, \ell_q) =
\Pi_p^{\widehat{\mathcal{B}}}(\mathbb{D}, \ell_q)$, then
$\Pi_q^{\widehat{\mathcal{B}}}(\mathbb{D}, X) = \Pi_1^{\widehat{\mathcal{B}}}(\mathbb{D}, X)$
for every complex normed space $X$.

## Main declarations

* `maurey_extrapolation` (`Theorem 1.8`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.03491v2`) Section 1.6
(lines 523–617; Theorem 1.8 lines 527–617).

## Formalization notes

* In `arXiv:2308.03491v2`, Section 1.6, proof of Theorem 1.8 (`\label{Pietsch3}`, lines 571–579),
  the interpolation weight uses $p = \theta \cdot 1 + (1 - \theta) q$ instead of
  $1/p = \theta + (1 - \theta)/q$; `maurey_extrapolation` uses the corrected Littlewood weight
  $\theta = (1/p - 1/q)/(1 - 1/q)$.
-/

public section

namespace Papers.arxiv_2308_03491

open Complex Filter Metric MeasureTheory Set Topology
open scoped BigOperators CompactlySupported ENNReal NNReal Real

private lemma one_sub_sq_pos_pm {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]

private lemma toReal_pos_pm {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) : 0 < p.toReal :=
  zero_lt_one.trans_le (by simpa using ENNReal.toReal_mono hp (Fact.out : (1 : ℝ≥0∞) ≤ p))

private lemma continuous_finset_sum_pm {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_pm {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_pm {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_pm s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_norm_deriv_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (μ : Measure WeakStarBlochUnitBall) [IsFiniteMeasure μ]
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Integrable (fun g : WeakStarBlochUnitBall ↦ ‖deriv g.val z‖ ^ p.toReal) μ := by
  have hr := toReal_pos_pm hp
  have hcont : Continuous (fun g : WeakStarBlochUnitBall ↦ ‖deriv g.val z‖ ^ p.toReal) :=
    (WeakStarBlochUnitBall.continuous_norm_deriv hz).rpow_const (fun _ ↦ Or.inr hr.le)
  have hpos := one_sub_sq_pos_pm hz
  refine Integrable.mono' (integrable_const (((1 - ‖z‖ ^ 2)⁻¹) ^ p.toReal))
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  refine Real.rpow_le_rpow (norm_nonneg _) ?_ hr.le
  rw [← one_div, le_div_iff₀' hpos]
  simpa using (g.val.one_sub_sq_mul_norm_deriv_le_norm hz).trans g.norm_le_one

private lemma norm_lp_rpow_eq_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (φ : Lp ℂ p μ) :
    ‖φ‖ ^ p.toReal = ∫ ω, ‖φ ω‖ ^ p.toReal ∂μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hr : 0 < p.toReal := toReal_pos_pm hp
  rw [Lp.norm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (Lp.memLp φ).aestronglyMeasurable,
    ENNReal.toReal_rpow, ← ENNReal.rpow_mul,
    one_div_mul_cancel hr.ne', ENNReal.rpow_one,
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _)
      ((continuous_id.rpow_const fun _ ↦ Or.inr hr.le).comp_aestronglyMeasurable
        (Lp.memLp φ).aestronglyMeasurable.norm)]
  congr 1; refine lintegral_congr fun ω ↦ ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le]

private noncomputable def myLpTopToLpCLM {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ ∞ μ →L[ℂ] Lp ℂ p μ :=
  let hφ_mem (φ : Lp ℂ ∞ μ) : MemLp (⇑φ) p μ := (Lp.memLp φ).mono_exponent le_top
  let toLM : Lp ℂ ∞ μ →ₗ[ℂ] Lp ℂ p μ :=
    { toFun := fun φ ↦ (hφ_mem φ).toLp φ
      map_add' := fun φ ψ ↦ by
        ext1
        refine ((MemLp.coeFn_toLp (hφ_mem (φ + ψ))).trans (Lp.coeFn_add φ ψ)).trans ?_
        filter_upwards [MemLp.coeFn_toLp (hφ_mem φ), MemLp.coeFn_toLp (hφ_mem ψ),
          Lp.coeFn_add ((hφ_mem φ).toLp φ) ((hφ_mem ψ).toLp ψ)] with ω h1 h2 h3
        rw [h3, Pi.add_apply, Pi.add_apply, h1, h2]
      map_smul' := fun c φ ↦ by
        ext1
        refine ((MemLp.coeFn_toLp (hφ_mem (c • φ))).trans (Lp.coeFn_smul c φ)).trans ?_
        filter_upwards [MemLp.coeFn_toLp (hφ_mem φ),
          Lp.coeFn_smul c ((hφ_mem φ).toLp φ)] with ω h1 h2
        rw [RingHom.id_apply, h2, Pi.smul_apply, Pi.smul_apply, h1] }
  toLM.mkContinuous 1 fun φ ↦ by
    change ‖(hφ_mem φ).toLp φ‖ ≤ 1 * ‖φ‖
    rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (hφ_mem φ))]
    have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (f := (φ : Ω → ℂ)) (p := p) (q := ∞) le_top (Lp.memLp φ).aestronglyMeasurable
    simp only [measure_univ, ENNReal.one_rpow, mul_one] at hle
    exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top φ).ne hle

private lemma isPSummingBloch_postcomp_myLpTopToLpCLM
    (μ : Measure WeakStarBlochUnitBall) [IsProbabilityMeasure μ]
    (h : NormBlochSpace (Lp ℂ ∞ μ))
    (hderiv : ∀ {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1),
      deriv h z = (continuous_memLp_top_pm μ (evalContinuousMap hz)).toLp (evalContinuousMap hz))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    IsPSummingBloch p (NormBlochSpace.postcompCLM (myLpTopToLpCLM μ p) h) ∧
      pSummingBlochConst p (NormBlochSpace.postcompCLM (myLpTopToLpCLM μ p) h) ≤ 1 := by
  have hr := toReal_pos_pm hp
  let hp_map : NormBlochSpace (Lp ℂ p μ) := NormBlochSpace.postcompCLM (myLpTopToLpCLM μ p) h
  have hae_deriv {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
      ⇑(deriv hp_map z) =ᵐ[μ] ⇑(evalContinuousMap hz) := by
    rw [NormBlochSpace.deriv_postcompCLM_of_mem (myLpTopToLpCLM μ p) h hz, hderiv hz]
    exact (MemLp.coeFn_toLp ((Lp.memLp _).mono_exponent le_top)).trans
      (MemLp.coeFn_toLp (continuous_memLp_top_pm μ (evalContinuousMap hz)))
  have hnorm_rpow {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
      ‖deriv hp_map z‖ ^ p.toReal = ∫ g : WeakStarBlochUnitBall, ‖deriv g.val z‖ ^ p.toReal ∂μ := by
    rw [norm_lp_rpow_eq_integral μ hp (deriv hp_map z)]
    refine integral_congr_ae ?_
    filter_upwards [hae_deriv hz] with g hg
    rw [hg, evalContinuousMap_apply]
  have hb : IsPSummingBlochBound p hp_map 1 := by
    refine isPSummingBlochBound_iff.mpr ⟨zero_le_one, fun n lam z ↦ ?_⟩
    rw [one_mul, pSummingLHS_of_ne_top hp]
    have hint_i (i : Fin n) : Integrable
        (fun g : WeakStarBlochUnitBall ↦ (‖lam i‖ * ‖deriv g.val (z i)‖) ^ p.toReal) μ := by
      have hterm :
          (fun g : WeakStarBlochUnitBall ↦ (‖lam i‖ * ‖deriv g.val (z i)‖) ^ p.toReal) =
          fun g : WeakStarBlochUnitBall ↦ ‖lam i‖ ^ p.toReal * ‖deriv g.val (z i)‖ ^ p.toReal :=
        funext fun g ↦ Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
      rw [hterm]
      exact (integrable_norm_deriv_rpow hp μ (z i).2).const_mul _
    have hint_sum : Integrable
        (fun g : WeakStarBlochUnitBall ↦
          ∑ i : Fin n, (‖lam i‖ * ‖deriv g.val (z i)‖) ^ p.toReal) μ :=
      integrable_finset_sum_pm Finset.univ fun i _ ↦ hint_i i
    have hsum_eq :
        ∑ i : Fin n, (‖lam i‖ * ‖deriv hp_map (z i)‖) ^ p.toReal =
          ∫ g : WeakStarBlochUnitBall,
            ∑ i : Fin n, (‖lam i‖ * ‖deriv g.val (z i)‖) ^ p.toReal ∂μ := by
      rw [integral_finset_sum_pm Finset.univ fun i _ ↦ hint_i i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _), hnorm_rpow (z i).2]
      have hterm :
          (fun g : WeakStarBlochUnitBall ↦ (‖lam i‖ * ‖deriv g.val (z i)‖) ^ p.toReal) =
          fun g : WeakStarBlochUnitBall ↦ ‖lam i‖ ^ p.toReal * ‖deriv g.val (z i)‖ ^ p.toReal :=
        funext fun g ↦ Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
      rw [hterm, integral_const_mul]
    have hint_le : ∫ g : WeakStarBlochUnitBall,
        ∑ i : Fin n, (‖lam i‖ * ‖deriv g.val (z i)‖) ^ p.toReal ∂μ ≤
          pSummingRHS p lam z ^ p.toReal := by
      have hpt (g : WeakStarBlochUnitBall) :
          ∑ i : Fin n, (‖lam i‖ * ‖deriv g.val (z i)‖) ^ p.toReal ≤
            pSummingRHS p lam z ^ p.toReal := by
        have h1 := pSummingLHS_le_pSummingRHS p lam z g.norm_le_one
        rw [pSummingLHS_of_ne_top hp] at h1
        have h2 := Real.rpow_le_rpow
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _) h1 hr.le
        rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
          one_div_mul_cancel hr.ne', Real.rpow_one] at h2
      exact (integral_mono_ae hint_sum (integrable_const _)
        (Filter.Eventually.of_forall hpt)).trans_eq (by simp)
    calc
      (∑ i : Fin n, (‖lam i‖ * ‖deriv hp_map (z i)‖) ^ p.toReal) ^ (1 / p.toReal)
          ≤ (pSummingRHS p lam z ^ p.toReal) ^ (1 / p.toReal) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
              (hsum_eq ▸ hint_le) (div_nonneg zero_le_one hr.le)
      _ = pSummingRHS p lam z := by
            rw [← Real.rpow_mul (pSummingRHS_nonneg p lam z),
              mul_one_div_cancel hr.ne', Real.rpow_one]
  exact ⟨isPSummingBloch_iff.mpr ⟨hp_map.differentiableOn, 1, hb⟩,
    pSummingBlochConst_le_of_bound hb⟩

private def IsPietschBlochDominatedAux {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (p : ℝ≥0∞) (f : ℂ → X) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∃ (μ : Measure WeakStarBlochUnitBall), IsProbabilityMeasure μ ∧ μ.Regular ∧
    ∀ z ∈ ball (0 : ℂ) 1,
      ‖deriv f z‖ ≤
        c * (∫ g : WeakStarBlochUnitBall, ‖deriv g.val z‖ ^ p.toReal ∂μ) ^ (1 / p.toReal)

private lemma isPSummingBlochBound_of_pietschAux {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {f : ℂ → X} {c : ℝ} (hc : IsPietschBlochDominatedAux p f c) :
    IsPSummingBlochBound p f c := by
  rcases hc with ⟨hc0, μ, hprob, _, hdom⟩
  have hr := toReal_pos_pm hp
  refine isPSummingBlochBound_iff.mpr ⟨hc0, fun n lam z ↦ ?_⟩
  rw [pSummingLHS_of_ne_top hp]
  have hint_i (i : Fin n) : Integrable
      (fun g : WeakStarBlochUnitBall ↦ (‖lam i‖ * ‖deriv g.val (z i)‖) ^ p.toReal) μ := by
    have hterm :
        (fun g : WeakStarBlochUnitBall ↦ (‖lam i‖ * ‖deriv g.val (z i)‖) ^ p.toReal) =
        fun g : WeakStarBlochUnitBall ↦ ‖lam i‖ ^ p.toReal * ‖deriv g.val (z i)‖ ^ p.toReal :=
      funext fun g ↦ Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
    rw [hterm]
    exact (integrable_norm_deriv_rpow hp μ (z i).2).const_mul _
  have hint_sum : Integrable
      (fun g : WeakStarBlochUnitBall ↦
        ∑ i : Fin n, (‖lam i‖ * ‖deriv g.val (z i)‖) ^ p.toReal) μ :=
    integrable_finset_sum_pm Finset.univ fun i _ ↦ hint_i i
  have hsum_le : ∑ i : Fin n, (‖lam i‖ * ‖deriv f (z i)‖) ^ p.toReal ≤
      c ^ p.toReal * ∫ g : WeakStarBlochUnitBall,
        ∑ i : Fin n, (‖lam i‖ * ‖deriv g.val (z i)‖) ^ p.toReal ∂μ := by
    rw [integral_finset_sum_pm Finset.univ fun i _ ↦ hint_i i, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hint_nn : 0 ≤ ∫ g : WeakStarBlochUnitBall, ‖deriv g.val (z i)‖ ^ p.toReal ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hpt_i : ‖lam i‖ * ‖deriv f (z i)‖ ≤
        c * (‖lam i‖ * (∫ g : WeakStarBlochUnitBall, ‖deriv g.val (z i)‖ ^ p.toReal ∂μ) ^
          (1 / p.toReal)) := by
      calc
        ‖lam i‖ * ‖deriv f (z i)‖
            ≤ ‖lam i‖ * (c * (∫ g : WeakStarBlochUnitBall, ‖deriv g.val (z i)‖ ^ p.toReal ∂μ) ^
                (1 / p.toReal)) :=
              mul_le_mul_of_nonneg_left (hdom (z i).1 (z i).2) (norm_nonneg _)
        _ = c * (‖lam i‖ * (∫ g : WeakStarBlochUnitBall, ‖deriv g.val (z i)‖ ^ p.toReal ∂μ) ^
              (1 / p.toReal)) := by ring
    calc
      (‖lam i‖ * ‖deriv f (z i)‖) ^ p.toReal
          ≤ (c * (‖lam i‖ * (∫ g : WeakStarBlochUnitBall, ‖deriv g.val (z i)‖ ^ p.toReal ∂μ) ^
              (1 / p.toReal))) ^ p.toReal :=
            Real.rpow_le_rpow (by positivity) hpt_i hr.le
      _ = c ^ p.toReal * (‖lam i‖ ^ p.toReal *
            ∫ g : WeakStarBlochUnitBall, ‖deriv g.val (z i)‖ ^ p.toReal ∂μ) := by
            rw [Real.mul_rpow hc0 (by positivity),
              Real.mul_rpow (norm_nonneg _) (Real.rpow_nonneg hint_nn _),
              ← Real.rpow_mul hint_nn, one_div_mul_cancel hr.ne', Real.rpow_one]
      _ = c ^ p.toReal *
            ∫ g : WeakStarBlochUnitBall, (‖lam i‖ * ‖deriv g.val (z i)‖) ^ p.toReal ∂μ := by
            congr 1
            have hterm :
                (fun g : WeakStarBlochUnitBall ↦
                  (‖lam i‖ * ‖deriv g.val (z i)‖) ^ p.toReal) =
                fun g : WeakStarBlochUnitBall ↦
                  ‖lam i‖ ^ p.toReal * ‖deriv g.val (z i)‖ ^ p.toReal :=
              funext fun g ↦ Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
            rw [hterm, integral_const_mul]
  have hint_le_rhs : ∫ g : WeakStarBlochUnitBall,
      ∑ i : Fin n, (‖lam i‖ * ‖deriv g.val (z i)‖) ^ p.toReal ∂μ ≤
        pSummingRHS p lam z ^ p.toReal := by
    have hpt (g : WeakStarBlochUnitBall) :
        ∑ i : Fin n, (‖lam i‖ * ‖deriv g.val (z i)‖) ^ p.toReal ≤
          pSummingRHS p lam z ^ p.toReal := by
      have h1 := pSummingLHS_le_pSummingRHS p lam z g.norm_le_one
      rw [pSummingLHS_of_ne_top hp] at h1
      have h2 := Real.rpow_le_rpow
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _) h1 hr.le
      rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
        one_div_mul_cancel hr.ne', Real.rpow_one] at h2
    calc
      ∫ g : WeakStarBlochUnitBall, ∑ i : Fin n, (‖lam i‖ * ‖deriv g.val (z i)‖) ^ p.toReal ∂μ
          ≤ ∫ _ : WeakStarBlochUnitBall, pSummingRHS p lam z ^ p.toReal ∂μ :=
            integral_mono_ae hint_sum (integrable_const _) (Filter.Eventually.of_forall hpt)
      _ = pSummingRHS p lam z ^ p.toReal := by simp
  calc
    (∑ i : Fin n, (‖lam i‖ * ‖deriv f (z i)‖) ^ p.toReal) ^ (1 / p.toReal)
        ≤ (c ^ p.toReal * pSummingRHS p lam z ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
            (hsum_le.trans (mul_le_mul_of_nonneg_left hint_le_rhs (Real.rpow_nonneg hc0 _)))
            (div_nonneg zero_le_one hr.le)
    _ = c * pSummingRHS p lam z := by
          rw [Real.mul_rpow (Real.rpow_nonneg hc0 _)
              (Real.rpow_nonneg (pSummingRHS_nonneg p lam z) _),
            ← Real.rpow_mul hc0, ← Real.rpow_mul (pSummingRHS_nonneg p lam z),
            mul_one_div_cancel hr.ne', Real.rpow_one, Real.rpow_one]

private lemma pietsch_domination_of_isPSummingBlochAux {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {f : ℂ → X} (hf : IsPSummingBloch p f) :
    IsPietschBlochDominatedAux p f (pSummingBlochConst p f) := by
  classical
  have hr := toReal_pos_pm hp
  set c₀ : ℝ := pSummingBlochConst p f
  have hc₀_nn : 0 ≤ c₀ := pSummingBlochConst_nonneg p f
  rcases hc₀_nn.eq_or_lt with hc₀_zero | hc₀_pos
  · let K := WeakStarBlochUnitBall
    let Λ₁ : (K →C_c ℝ) →ₚ[ℝ] ℝ :=
      { toFun := fun φ ↦ φ default
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        monotone' := fun _ _ h ↦ h default }
    let μ₀ : Measure K := RealRMK.rieszMeasure Λ₁
    have hμ₀_prob : IsProbabilityMeasure μ₀ := by
      refine ⟨?_⟩
      let oneC : K →C_c ℝ := ⟨1, HasCompactSupport.of_compactSpace _⟩
      have hint1 : ∫ g : K, oneC g ∂μ₀ = 1 := RealRMK.integral_rieszMeasure Λ₁ oneC
      have hmeas_one : ∫ g : K, oneC g ∂μ₀ = μ₀.real Set.univ := by simp [oneC]
      rw [hmeas_one, measureReal_def] at hint1
      exact (ENNReal.toReal_eq_one_iff _).mp hint1
    refine ⟨hc₀_nn, μ₀, hμ₀_prob, inferInstance, fun z hz ↦ ?_⟩
    have hfz0 : ‖deriv f z‖ = 0 := by
      have h1 := one_sub_sq_mul_norm_deriv_le_pSummingBlochConst hf hz
      have hpos := one_sub_sq_pos_pm hz
      nlinarith [norm_nonneg (deriv f z)]
    rw [hfz0, ← hc₀_zero, zero_mul]
  · let K := WeakStarBlochUnitBall
    let U : Set C(K, ℝ) := {φ : C(K, ℝ) | ∀ g : K, 0 < φ g}
    have hU_open : IsOpen U := by
      rw [Metric.isOpen_iff]
      intro φ hφ
      obtain ⟨gmin, _, hgmin⟩ :=
        isCompact_univ.exists_isMinOn Set.univ_nonempty φ.continuous.continuousOn
      have hmin_pos : 0 < φ gmin := hφ gmin
      refine ⟨φ gmin / 2, half_pos hmin_pos, fun ψ hψ g ↦ ?_⟩
      have hdist : ‖ψ - φ‖ < φ gmin / 2 := dist_eq_norm ψ φ ▸ hψ
      have hpt : |ψ g - φ g| < φ gmin / 2 :=
        (ContinuousMap.norm_coe_le_norm (ψ - φ) g).trans_lt hdist
      have hge : φ gmin ≤ φ g := hgmin (Set.mem_univ g)
      linarith [(abs_lt.mp hpt).1]
    have hU_conv : Convex ℝ U := by
      intro φ₁ hφ₁ φ₂ hφ₂ a b ha hb hab g
      rcases ha.eq_or_lt with rfl | ha_pos
      · rw [zero_add] at hab; subst hab; simpa using hφ₂ g
      · have h1 : 0 < a * φ₁ g := mul_pos ha_pos (hφ₁ g)
        have h2 : 0 ≤ b * φ₂ g := mul_nonneg hb (hφ₂ g).le
        change 0 < a * φ₁ g + b * φ₂ g; linarith
    let Φ (n : ℕ) (lam : Fin n → ℂ) (z : Fin n → ball (0 : ℂ) 1) : C(K, ℝ) :=
      { toFun := fun g : K ↦
          c₀⁻¹ ^ p.toReal * ∑ i : Fin n, (‖lam i‖ * ‖deriv f (z i)‖) ^ p.toReal -
            ∑ i : Fin n, (‖lam i‖ * ‖deriv g.val (z i)‖) ^ p.toReal
        continuous_toFun :=
          continuous_const.sub (continuous_finset_sum_pm Finset.univ fun i _ ↦
            (continuous_const.mul
              (WeakStarBlochUnitBall.continuous_norm_deriv (z i).2)).rpow_const
                (fun _ ↦ Or.inr hr.le)) }
    let S : Set C(K, ℝ) :=
      {ψ : C(K, ℝ) | ∃ (n : ℕ) (lam : Fin n → ℂ) (z : Fin n → ball (0 : ℂ) 1), ψ = Φ n lam z}
    have hS_conv : Convex ℝ S := by
      rintro _ ⟨n₁, lam₁, z₁, rfl⟩ _ ⟨n₂, lam₂, z₂, rfl⟩ a b ha hb hab
      let lam₃ : Fin (n₁ + n₂) → ℂ := Fin.addCases
        (fun i ↦ ((a ^ (1 / p.toReal) : ℝ) : ℂ) * lam₁ i)
        (fun j ↦ ((b ^ (1 / p.toReal) : ℝ) : ℂ) * lam₂ j)
      let z₃ : Fin (n₁ + n₂) → ball (0 : ℂ) 1 := Fin.addCases z₁ z₂
      refine ⟨n₁ + n₂, lam₃, z₃, ContinuousMap.ext fun g ↦ ?_⟩
      change a * (Φ n₁ lam₁ z₁ g) + b * (Φ n₂ lam₂ z₂ g) = Φ (n₁ + n₂) lam₃ z₃ g
      dsimp only [Φ, ContinuousMap.coe_mk]
      have hterm1' (x : Fin n₁ → ℝ) (hx : ∀ i, 0 ≤ x i) :
          ∑ i : Fin n₁, (‖lam₃ (Fin.castAdd n₂ i)‖ * x i) ^ p.toReal =
            a * ∑ i : Fin n₁, (‖lam₁ i‖ * x i) ^ p.toReal := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [lam₃]
        rw [Fin.addCases_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg ha _), mul_assoc,
          Real.mul_rpow (Real.rpow_nonneg ha _) (mul_nonneg (norm_nonneg _) (hx i)),
          ← Real.rpow_mul ha, one_div_mul_cancel hr.ne', Real.rpow_one]
      have hterm2' (y : Fin n₂ → ℝ) (hy : ∀ j, 0 ≤ y j) :
          ∑ j : Fin n₂, (‖lam₃ (Fin.natAdd n₁ j)‖ * y j) ^ p.toReal =
            b * ∑ j : Fin n₂, (‖lam₂ j‖ * y j) ^ p.toReal := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [lam₃]
        rw [Fin.addCases_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hb _), mul_assoc,
          Real.mul_rpow (Real.rpow_nonneg hb _) (mul_nonneg (norm_nonneg _) (hy j)),
          ← Real.rpow_mul hb, one_div_mul_cancel hr.ne', Real.rpow_one]
      have hsum_g :
          ∑ i : Fin (n₁ + n₂), (‖lam₃ i‖ * ‖deriv g.val (z₃ i)‖) ^ p.toReal =
            a * ∑ i : Fin n₁, (‖lam₁ i‖ * ‖deriv g.val (z₁ i)‖) ^ p.toReal +
            b * ∑ j : Fin n₂, (‖lam₂ j‖ * ‖deriv g.val (z₂ j)‖) ^ p.toReal := by
        rw [Fin.sum_univ_add]
        have hl : (∑ i : Fin n₁,
            (‖lam₃ (Fin.castAdd n₂ i)‖ * ‖deriv g.val (z₃ (Fin.castAdd n₂ i))‖) ^ p.toReal) =
            a * ∑ i : Fin n₁, (‖lam₁ i‖ * ‖deriv g.val (z₁ i)‖) ^ p.toReal := by
          simp_rw [show ∀ i : Fin n₁, z₃ (Fin.castAdd n₂ i) = z₁ i from
            fun i ↦ Fin.addCases_left i]
          exact hterm1' _ (fun _ ↦ norm_nonneg _)
        have hr2 : (∑ j : Fin n₂,
            (‖lam₃ (Fin.natAdd n₁ j)‖ * ‖deriv g.val (z₃ (Fin.natAdd n₁ j))‖) ^ p.toReal) =
            b * ∑ j : Fin n₂, (‖lam₂ j‖ * ‖deriv g.val (z₂ j)‖) ^ p.toReal := by
          simp_rw [show ∀ j : Fin n₂, z₃ (Fin.natAdd n₁ j) = z₂ j from
            fun j ↦ Fin.addCases_right j]
          exact hterm2' _ (fun _ ↦ norm_nonneg _)
        rw [hl, hr2]
      have hsum_f :
          ∑ i : Fin (n₁ + n₂), (‖lam₃ i‖ * ‖deriv f (z₃ i)‖) ^ p.toReal =
            a * ∑ i : Fin n₁, (‖lam₁ i‖ * ‖deriv f (z₁ i)‖) ^ p.toReal +
            b * ∑ j : Fin n₂, (‖lam₂ j‖ * ‖deriv f (z₂ j)‖) ^ p.toReal := by
        rw [Fin.sum_univ_add]
        have hl : (∑ i : Fin n₁,
            (‖lam₃ (Fin.castAdd n₂ i)‖ * ‖deriv f (z₃ (Fin.castAdd n₂ i))‖) ^ p.toReal) =
            a * ∑ i : Fin n₁, (‖lam₁ i‖ * ‖deriv f (z₁ i)‖) ^ p.toReal := by
          simp_rw [show ∀ i : Fin n₁, z₃ (Fin.castAdd n₂ i) = z₁ i from
            fun i ↦ Fin.addCases_left i]
          exact hterm1' _ (fun _ ↦ norm_nonneg _)
        have hr2 : (∑ j : Fin n₂,
            (‖lam₃ (Fin.natAdd n₁ j)‖ * ‖deriv f (z₃ (Fin.natAdd n₁ j))‖) ^ p.toReal) =
            b * ∑ j : Fin n₂, (‖lam₂ j‖ * ‖deriv f (z₂ j)‖) ^ p.toReal := by
          simp_rw [show ∀ j : Fin n₂, z₃ (Fin.natAdd n₁ j) = z₂ j from
            fun j ↦ Fin.addCases_right j]
          exact hterm2' _ (fun _ ↦ norm_nonneg _)
        rw [hl, hr2]
      rw [hsum_g, hsum_f]; ring
    have hdisj : Disjoint S U := by
      rw [Set.disjoint_left]
      rintro _ ⟨n, lam, z, rfl⟩ hmemU
      let H : C(K, ℝ) :=
        { toFun := fun g : K ↦ ∑ i : Fin n, (‖lam i‖ * ‖deriv g.val (z i)‖) ^ p.toReal
          continuous_toFun := continuous_finset_sum_pm Finset.univ fun i _ ↦
            (continuous_const.mul
              (WeakStarBlochUnitBall.continuous_norm_deriv (z i).2)).rpow_const
                (fun _ ↦ Or.inr hr.le) }
      obtain ⟨gmax, _, hgmax⟩ :=
        isCompact_univ.exists_isMaxOn Set.univ_nonempty H.continuous.continuousOn
      have hstrict :
          H gmax < c₀⁻¹ ^ p.toReal * ∑ i : Fin n, (‖lam i‖ * ‖deriv f (z i)‖) ^ p.toReal := by
        have h1 := hmemU gmax
        dsimp only [Φ, H, ContinuousMap.coe_mk] at h1 ⊢
        linarith
      have hrhs_le_H : pSummingRHS p lam z ^ p.toReal ≤ H gmax := by
        have hHmax_nn : 0 ≤ H gmax :=
          Finset.sum_nonneg (s := Finset.univ)
            (f := fun i : Fin n ↦ (‖lam i‖ * ‖deriv gmax.val (z i)‖) ^ p.toReal)
            fun _ _ ↦ by positivity
        have hrhs_le : pSummingRHS p lam z ≤ H gmax ^ (1 / p.toReal) := by
          rw [pSummingRHS_def]
          refine ciSup_le fun g ↦ ?_
          rw [pSummingLHS_of_ne_top hp]
          exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
            (hgmax (Set.mem_univ (WeakStarBlochUnitBall.ofClosedBall g)))
            (div_nonneg zero_le_one hr.le)
        have h2 := Real.rpow_le_rpow (pSummingRHS_nonneg p lam z) hrhs_le hr.le
        rwa [← Real.rpow_mul hHmax_nn, one_div_mul_cancel hr.ne', Real.rpow_one] at h2
      have hdom :=
        (isPSummingBlochBound_iff.mp (isPSummingBlochBound_pSummingBlochConst hf)).2 n lam z
      rw [pSummingLHS_of_ne_top hp] at hdom
      have hdom_rpow := Real.rpow_le_rpow
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _) hdom hr.le
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
        one_div_mul_cancel hr.ne', Real.rpow_one,
        Real.mul_rpow hc₀_nn (pSummingRHS_nonneg p lam z)] at hdom_rpow
      have hmul :=
        mul_le_mul_of_nonneg_left hdom_rpow (Real.rpow_nonneg (inv_nonneg.mpr hc₀_nn) p.toReal)
      rw [← mul_assoc, ← Real.mul_rpow (inv_nonneg.mpr hc₀_nn) hc₀_nn,
        inv_mul_cancel₀ hc₀_pos.ne', Real.one_rpow, one_mul] at hmul
      linarith
    obtain ⟨Λ, u, hU_lt, hS_ge⟩ := geometric_hahn_banach_open hU_conv hU_open hS_conv hdisj.symm
    have h0_mem : (0 : C(K, ℝ)) ∈ S :=
      ⟨0, fun _ ↦ 0, fun _ ↦ ⟨0, mem_ball_self zero_lt_one⟩, ContinuousMap.ext fun g ↦ by
        simp [Φ]⟩
    have hu_le_zero : u ≤ 0 := by
      have h1 := hS_ge 0 h0_mem; rw [map_zero] at h1; exact h1
    have hΛ_nonpos_of_nonneg : ∀ φ : C(K, ℝ), (∀ g : K, 0 ≤ φ g) → Λ φ ≤ u := by
      intro φ hφ
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hε_pos : 0 < ε / (|Λ 1| + 1) := div_pos hε (by positivity)
      have hmem : φ + (ε / (|Λ 1| + 1)) • (1 : C(K, ℝ)) ∈ U := fun g ↦ by
        change 0 < φ g + (ε / (|Λ 1| + 1)) * 1; linarith [hφ g]
      have hlt := (hU_lt _ hmem).le
      rw [map_add, map_smul, smul_eq_mul] at hlt
      have hbound : -(ε / (|Λ 1| + 1) * Λ 1) ≤ ε := by
        calc
          -(ε / (|Λ 1| + 1) * Λ 1) = (ε / (|Λ 1| + 1)) * (-Λ 1) := by ring
          _ ≤ (ε / (|Λ 1| + 1)) * |Λ 1| :=
            mul_le_mul_of_nonneg_left (neg_le_abs _) hε_pos.le
          _ ≤ (ε / (|Λ 1| + 1)) * (|Λ 1| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
          _ = ε := div_mul_cancel₀ _ (by positivity)
      linarith
    have hnegΛ1_pos : 0 < -Λ 1 := by
      have h1 : Λ 1 < u := hU_lt (1 : C(K, ℝ)) (fun _ ↦ zero_lt_one)
      linarith
    have hS_nonneg : ∀ ψ ∈ S, 0 ≤ Λ ψ := by
      rintro _ ⟨n, lam, z, rfl⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have ht_pos : 0 < (|u| + 1) / ε := div_pos (by positivity) hε
      let lam_t : Fin n → ℂ := fun i ↦ ((((|u| + 1) / ε) ^ (1 / p.toReal) : ℝ) : ℂ) * lam i
      have hscale : ((|u| + 1) / ε) • Φ n lam z = Φ n lam_t z := by
        refine ContinuousMap.ext fun g ↦ ?_
        change ((|u| + 1) / ε) * (Φ n lam z g) = Φ n lam_t z g
        dsimp only [Φ, ContinuousMap.coe_mk]
        have hterm (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
            ∑ i : Fin n, (‖lam_t i‖ * x i) ^ p.toReal =
              ((|u| + 1) / ε) * ∑ i : Fin n, (‖lam i‖ * x i) ^ p.toReal := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [lam_t]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _),
            mul_assoc,
            Real.mul_rpow (Real.rpow_nonneg ht_pos.le _) (mul_nonneg (norm_nonneg _) (hx i)),
            ← Real.rpow_mul ht_pos.le, one_div_mul_cancel hr.ne', Real.rpow_one]
        rw [hterm _ (fun _ ↦ norm_nonneg _), hterm _ (fun _ ↦ norm_nonneg _)]; ring
      have hge := hS_ge (Φ n lam_t z) ⟨n, lam_t, z, rfl⟩
      rw [← hscale, map_smul, smul_eq_mul] at hge
      have hmul := mul_le_mul_of_nonneg_left hge (div_nonneg hε.le (by positivity : 0 ≤ |u| + 1))
      have hcancel : ε / (|u| + 1) * ((|u| + 1) / ε * Λ (Φ n lam z)) = Λ (Φ n lam z) := by
        field_simp [hε.ne', (by positivity : |u| + 1 ≠ 0)]
      have hbound : -ε ≤ ε / (|u| + 1) * u := by
        calc
          -ε = ε / (|u| + 1) * (-(|u| + 1)) := by field_simp [(by positivity : |u| + 1 ≠ 0)]
          _ ≤ ε / (|u| + 1) * (-|u|) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ ≤ ε / (|u| + 1) * u := mul_le_mul_of_nonneg_left (neg_abs_le u) (by positivity)
      linarith
    let Λ_pos : (K →C_c ℝ) →ₚ[ℝ] ℝ :=
      { toFun := fun φ ↦ (-Λ 1)⁻¹ * (-Λ φ.toContinuousMap)
        map_add' := fun φ ψ ↦ by
          change (-Λ 1)⁻¹ * (-Λ (φ.toContinuousMap + ψ.toContinuousMap)) = _
          rw [map_add]; ring
        map_smul' := fun r φ ↦ by
          change (-Λ 1)⁻¹ * (-Λ (r • φ.toContinuousMap)) =
            r * ((-Λ 1)⁻¹ * (-Λ φ.toContinuousMap))
          rw [map_smul, smul_eq_mul]; ring
        monotone' := fun φ ψ hφψ ↦ by
          change (-Λ 1)⁻¹ * (-Λ φ.toContinuousMap) ≤ (-Λ 1)⁻¹ * (-Λ ψ.toContinuousMap)
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hnegΛ1_pos.le)
          have hsub : Λ (ψ.toContinuousMap - φ.toContinuousMap) ≤ u :=
            hΛ_nonpos_of_nonneg _ fun g ↦ sub_nonneg.mpr (hφψ g)
          rw [map_sub] at hsub
          linarith }
    let μ : Measure K := RealRMK.rieszMeasure Λ_pos
    have hμ_prob : IsProbabilityMeasure μ := by
      refine ⟨?_⟩
      let oneC : K →C_c ℝ := ⟨1, HasCompactSupport.of_compactSpace _⟩
      have hint1 : ∫ g : K, oneC g ∂μ = 1 := by
        rw [RealRMK.integral_rieszMeasure Λ_pos oneC]
        change (-Λ 1)⁻¹ * (-Λ 1) = 1
        exact inv_mul_cancel₀ hnegΛ1_pos.ne'
      have hmeas_one : ∫ g : K, oneC g ∂μ = μ.real Set.univ := by simp [oneC]
      rw [hmeas_one, measureReal_def] at hint1
      exact (ENNReal.toReal_eq_one_iff _).mp hint1
    refine ⟨hc₀_nn, μ, hμ_prob, inferInstance, fun z hz ↦ ?_⟩
    let ψz : K →C_c ℝ :=
      ⟨Φ 1 (fun _ ↦ 1) (fun _ ↦ ⟨z, hz⟩), HasCompactSupport.of_compactSpace _⟩
    have hint_ψz : 0 ≥ ∫ g : K, ψz g ∂μ := by
      rw [RealRMK.integral_rieszMeasure Λ_pos ψz]
      change (-Λ 1)⁻¹ * (-Λ (Φ 1 (fun _ ↦ 1) (fun _ ↦ ⟨z, hz⟩))) ≤ 0
      have hnonneg := hS_nonneg _ ⟨1, fun _ ↦ 1, fun _ ↦ ⟨z, hz⟩, rfl⟩
      nlinarith [inv_nonneg.mpr hnegΛ1_pos.le]
    have hψz_eq : (ψz : K → ℝ) =
        fun g : K ↦ c₀⁻¹ ^ p.toReal * ‖deriv f z‖ ^ p.toReal - ‖deriv g.val z‖ ^ p.toReal :=
      funext fun g ↦ by simp [ψz, Φ]
    have hint_diff :
        ∫ g : K, (c₀⁻¹ ^ p.toReal * ‖deriv f z‖ ^ p.toReal -
          ‖deriv g.val z‖ ^ p.toReal) ∂μ ≤ 0 := by
      simpa [hψz_eq] using hint_ψz
    rw [integral_sub (integrable_const _) (integrable_norm_deriv_rpow hp μ hz),
      integral_const, probReal_univ, one_smul] at hint_diff
    have hint_nn : 0 ≤ ∫ g : K, ‖deriv g.val z‖ ^ p.toReal ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hrpow_le :
        ‖deriv f z‖ ^ p.toReal ≤ c₀ ^ p.toReal * ∫ g : K, ‖deriv g.val z‖ ^ p.toReal ∂μ := by
      have h1 :
          c₀⁻¹ ^ p.toReal * ‖deriv f z‖ ^ p.toReal ≤ ∫ g : K, ‖deriv g.val z‖ ^ p.toReal ∂μ := by
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hc₀_nn p.toReal)
      rwa [← mul_assoc, ← Real.mul_rpow hc₀_nn (inv_nonneg.mpr hc₀_nn),
        mul_inv_cancel₀ hc₀_pos.ne', Real.one_rpow, one_mul] at h2
    calc
      ‖deriv f z‖ = (‖deriv f z‖ ^ p.toReal) ^ (1 / p.toReal) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr.ne', Real.rpow_one]
      _ ≤ (c₀ ^ p.toReal * ∫ g : K, ‖deriv g.val z‖ ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hrpow_le
            (div_nonneg zero_le_one hr.le)
      _ = c₀ * (∫ g : K, ‖deriv g.val z‖ ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hc₀_nn _) hint_nn,
            ← Real.rpow_mul hc₀_nn, mul_one_div_cancel hr.ne', Real.rpow_one]

private lemma bounded_inverse_pSumming_lp {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q)
    (heq : {f : NormBlochSpace (lp (fun _ : ℕ ↦ ℂ) q) | IsPSummingBloch q f} =
      {f : NormBlochSpace (lp (fun _ : ℕ ↦ ℂ) q) | IsPSummingBloch p f}) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : NormBlochSpace (lp (fun _ : ℕ ↦ ℂ) q),
      IsPSummingBloch q f →
        IsPSummingBloch p f ∧ pSummingBlochConst p f ≤ c * pSummingBlochConst q f := by
  let ℓq := lp (fun _ : ℕ ↦ ℂ) q
  have hmem_p (g : NormPSummingBlochSpace q ℓq) : IsPSummingBloch p g.toNormBlochSpace := by
    have hg : g.toNormBlochSpace ∈ {f : NormBlochSpace ℓq | IsPSummingBloch q f} :=
      g.isPSummingBloch
    rwa [heq] at hg
  let E : NormPSummingBlochSpace p ℓq ≃ₗ[ℂ] NormPSummingBlochSpace q ℓq :=
    { toFun := fun f ↦ ⟨f.toNormBlochSpace, (isPSummingBloch_of_le hpq f.isPSummingBloch).1⟩
      invFun := fun g ↦ ⟨g.toNormBlochSpace, hmem_p g⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let E_clm : NormPSummingBlochSpace p ℓq →L[ℂ] NormPSummingBlochSpace q ℓq :=
    E.toLinearMap.mkContinuous 1 fun f ↦ by
      rw [one_mul]
      exact (isPSummingBloch_of_le hpq f.isPSummingBloch).2
  let E_cle : NormPSummingBlochSpace p ℓq ≃L[ℂ] NormPSummingBlochSpace q ℓq :=
    ContinuousLinearEquiv.ofBijective E_clm
      (LinearMap.ker_eq_bot.mpr E.injective) (LinearMap.range_eq_top.mpr E.surjective)
  let c : ℝ := ‖(E_cle.symm : NormPSummingBlochSpace q ℓq →L[ℂ] NormPSummingBlochSpace p ℓq)‖ + 1
  refine ⟨c, by positivity, fun f hfq ↦ ?_⟩
  have hfp : IsPSummingBloch p f := hmem_p ⟨f, hfq⟩
  refine ⟨hfp, ?_⟩
  have hbound :=
    (E_cle.symm : NormPSummingBlochSpace q ℓq →L[ℂ] NormPSummingBlochSpace p ℓq).le_opNorm ⟨f, hfq⟩
  have heq_symm : E_cle.symm ⟨f, hfq⟩ = (⟨f, hfp⟩ : NormPSummingBlochSpace p ℓq) :=
    E_cle.injective (E_cle.apply_symm_apply ⟨f, hfq⟩)
  change ‖E_cle.symm ⟨f, hfq⟩‖ ≤ _ at hbound
  rw [heq_symm, NormPSummingBlochSpace.norm_def, NormPSummingBlochSpace.norm_def] at hbound
  have hnn : 0 ≤ pSummingBlochConst q f := pSummingBlochConst_nonneg q f
  calc
    pSummingBlochConst p f
        ≤ ‖(E_cle.symm : NormPSummingBlochSpace q ℓq →L[ℂ] NormPSummingBlochSpace p ℓq)‖ *
            pSummingBlochConst q f := hbound
    _ ≤ c * pSummingBlochConst q f := by dsimp [c]; nlinarith

private lemma geom_tail_rpow_le {x : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n)
    (hsum : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * x n))
    {α : ℝ} (hα : 0 < α) (N : ℕ) :
    (∑ n ∈ Finset.range N, (((1 / 2 : ℝ) ^ (n + 1) * x (n + 1)) ^ α) ^ (1 / α)) ^ α ≤
      (2 * ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * x n) ^ α := by
  have ht (n : ℕ) : (((1 / 2 : ℝ) ^ (n + 1) * x (n + 1)) ^ α) ^ (1 / α) =
      (1 / 2 : ℝ) ^ (n + 1) * x (n + 1) := by
    rw [← Real.rpow_mul (mul_nonneg (by positivity) (hx (n + 1))),
      mul_one_div_cancel hα.ne', Real.rpow_one]
  simp_rw [ht]
  have hshift : ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) * x (n + 1) =
      2 * ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 2) * x (n + 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [show n + 2 = n + 1 + 1 from rfl, pow_succ']; ring
  have hsub : ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 2) * x (n + 1) ≤
      ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * x n := by
    have h1 := hsum.sum_le_tsum (Finset.range (N + 1))
      (fun k _ ↦ mul_nonneg (by positivity) (hx k))
    rw [Finset.sum_range_succ'] at h1
    have h0 : 0 ≤ (1 / 2 : ℝ) ^ (0 + 1) * x 0 := mul_nonneg (by positivity) (hx 0)
    linarith
  exact Real.rpow_le_rpow
    (Finset.sum_nonneg fun n _ ↦ mul_nonneg (by positivity) (hx (n + 1))) (by linarith) hα.le

/-- **Theorem 1.8 (`\label{Pietsch3}`, Maurey Extrapolation)**: Let `1 < p < q < ∞`. If
`Π_q^{\widehat{\mathcal{B}}}(𝔻, ℓ_q) = Π_p^{\widehat{\mathcal{B}}}(𝔻, ℓ_q)`, then
`Π_q^{\widehat{\mathcal{B}}}(𝔻, X) = Π_1^{\widehat{\mathcal{B}}}(𝔻, X)` for every complex normed
space `X`. -/
theorem maurey_extrapolation {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hpq : p < q) (hq : q ≠ ∞)
    (heq : {f : NormBlochSpace (lp (fun _ : ℕ ↦ ℂ) q) | IsPSummingBloch q f} =
      {f : NormBlochSpace (lp (fun _ : ℕ ↦ ℂ) q) | IsPSummingBloch p f}) :
    ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (f : ℂ → X),
      IsPSummingBloch q f ↔ IsPSummingBloch 1 f := by
  have hp : p ≠ ∞ := ne_top_of_lt (lt_of_lt_of_le hpq le_top)
  have hp_pos : 0 < p.toReal := toReal_pos_pm hp
  have hq_pos : 0 < q.toReal := toReal_pos_pm hq
  have hp1_real : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).mpr hp1
  have hpq_real : p.toReal < q.toReal := (ENNReal.toReal_lt_toReal hp hq).mpr hpq
  have hq1_real : 1 < q.toReal := hp1_real.trans hpq_real
  obtain ⟨c, hc_pos, hc_spec⟩ := bounded_inverse_pSumming_lp hpq.le heq
  have hsucc : ∀ (μ : Measure WeakStarBlochUnitBall) [IsProbabilityMeasure μ],
      ∃ (ν : Measure WeakStarBlochUnitBall), IsProbabilityMeasure ν ∧ ν.Regular ∧
        ∀ z ∈ ball (0 : ℂ) 1,
          (∫ g : WeakStarBlochUnitBall, ‖deriv g.val z‖ ^ q.toReal ∂μ) ^ (1 / q.toReal) ≤
            c * (∫ g : WeakStarBlochUnitBall, ‖deriv g.val z‖ ^ p.toReal ∂ν) ^ (1 / p.toReal) := by
    intro μ hμ_prob
    obtain ⟨hμ, hμ_deriv, _, _, _, _⟩ := exists_bloch_primitive_Lp_top μ
    obtain ⟨hq_ps, hq_const⟩ := isPSummingBloch_postcomp_myLpTopToLpCLM μ hμ hμ_deriv q hq
    let hq_map : NormBlochSpace (Lp ℂ q μ) := NormBlochSpace.postcompCLM (myLpTopToLpCLM μ q) hμ
    have hp_bound : IsPSummingBlochBound p hq_map c := by
      refine isPSummingBlochBound_iff.mpr ⟨hc_pos.le, fun n lam z ↦ ?_⟩
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      let ε : ℝ := δ / (c * pSummingRHS p lam z + 1)
      have hε : 0 < ε := div_pos hδ (by have := pSummingRHS_nonneg p lam z; positivity)
      obtain ⟨U, hU_norm, hU_approx⟩ :=
        exists_contractive_lp_approx_of_mem_Lp μ hq (fun i : Fin n ↦ deriv hq_map (z i)) hε
      let Uhq : NormBlochSpace (lp (fun _ : ℕ ↦ ℂ) q) := NormBlochSpace.postcompCLM U hq_map
      have hUhq_q := isPSummingBloch_postcompCLM U hq_ps
      obtain ⟨hUhq_p, hUhq_c⟩ := hc_spec Uhq hUhq_q.1
      have hUhq_c_le : pSummingBlochConst p Uhq ≤ c := by
        have h1 : pSummingBlochConst q Uhq ≤ 1 := hUhq_q.2.trans
          ((mul_le_mul hU_norm hq_const (pSummingBlochConst_nonneg q hq_map) zero_le_one).trans_eq
            (one_mul 1))
        nlinarith
      have hlhs_le : pSummingLHS p lam z hq_map ≤ (1 + ε) * pSummingLHS p lam z Uhq := by
        rw [pSummingLHS_of_ne_top hp, pSummingLHS_of_ne_top hp]
        have hpt (i : Fin n) :
            (‖lam i‖ * ‖deriv hq_map (z i)‖) ^ p.toReal ≤
              (1 + ε) ^ p.toReal * (‖lam i‖ * ‖deriv Uhq (z i)‖) ^ p.toReal := by
          have hd_i : deriv Uhq (z i) = U (deriv hq_map (z i)) :=
            NormBlochSpace.deriv_postcompCLM_of_mem U hq_map (z i).2
          have h1 : ‖lam i‖ * ‖deriv hq_map (z i)‖ ≤
              (1 + ε) * (‖lam i‖ * ‖deriv Uhq (z i)‖) := by
            rw [hd_i]; nlinarith [hU_approx i, norm_nonneg (lam i)]
          exact (Real.rpow_le_rpow (by positivity) h1 hp_pos.le).trans_eq
            (Real.mul_rpow (by positivity) (by positivity))
        calc
          (∑ i : Fin n, (‖lam i‖ * ‖deriv hq_map (z i)‖) ^ p.toReal) ^ (1 / p.toReal)
              ≤ (∑ i : Fin n,
                  (1 + ε) ^ p.toReal * (‖lam i‖ * ‖deriv Uhq (z i)‖) ^ p.toReal) ^ (1 / p.toReal) :=
                Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
                  (Finset.sum_le_sum fun i _ ↦ hpt i) (div_nonneg zero_le_one hp_pos.le)
          _ = (1 + ε) *
                (∑ i : Fin n, (‖lam i‖ * ‖deriv Uhq (z i)‖) ^ p.toReal) ^ (1 / p.toReal) := by
                rw [← Finset.mul_sum,
                  Real.mul_rpow (Real.rpow_nonneg (by positivity) _)
                    (Finset.sum_nonneg fun _ _ ↦ by positivity),
                  ← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      have hUhq_dom :=
        (isPSummingBlochBound_iff.mp (isPSummingBlochBound_pSummingBlochConst hUhq_p)).2 n lam z
      have hrhs_nn := pSummingRHS_nonneg p lam z
      have hcomb : pSummingLHS p lam z hq_map ≤ (1 + ε) * (c * pSummingRHS p lam z) :=
        hlhs_le.trans (mul_le_mul_of_nonneg_left
          (hUhq_dom.trans (mul_le_mul_of_nonneg_right hUhq_c_le hrhs_nn)) (by positivity))
      have hε_err : ε * (c * pSummingRHS p lam z) ≤ δ := by
        dsimp [ε]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
      linarith
    have hq_map_p : IsPSummingBloch p hq_map :=
      isPSummingBloch_iff.mpr ⟨hq_map.differentiableOn, c, hp_bound⟩
    have hq_map_const : pSummingBlochConst p hq_map ≤ c :=
      pSummingBlochConst_le_of_bound hp_bound
    obtain ⟨_, ν, hν_prob, hν_reg, hν_dom⟩ :=
      pietsch_domination_of_isPSummingBlochAux hp hq_map_p
    refine ⟨ν, hν_prob, hν_reg, fun z hz ↦ ?_⟩
    have hae_deriv : ⇑(deriv hq_map z) =ᵐ[μ] ⇑(evalContinuousMap hz) := by
      rw [NormBlochSpace.deriv_postcompCLM_of_mem (myLpTopToLpCLM μ q) hμ hz, hμ_deriv hz]
      exact (MemLp.coeFn_toLp ((Lp.memLp _).mono_exponent le_top)).trans
        (MemLp.coeFn_toLp (continuous_memLp_top_pm μ (evalContinuousMap hz)))
    have hnorm_q :
        (∫ g : WeakStarBlochUnitBall, ‖deriv g.val z‖ ^ q.toReal ∂μ) ^ (1 / q.toReal) =
          ‖deriv hq_map z‖ := by
      have hint_eq : ∫ g : WeakStarBlochUnitBall, ‖deriv g.val z‖ ^ q.toReal ∂μ =
          ‖deriv hq_map z‖ ^ q.toReal := by
        rw [norm_lp_rpow_eq_integral μ hq (deriv hq_map z)]
        refine integral_congr_ae ?_
        filter_upwards [hae_deriv] with g hg
        rw [hg, evalContinuousMap_apply]
      rw [hint_eq, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    rw [hnorm_q]
    exact (hν_dom z hz).trans (mul_le_mul_of_nonneg_right hq_map_const
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _))
  intro X _ _ f
  refine ⟨fun hfq ↦ ?_, fun hf1 ↦ (isPSummingBloch_of_le (Fact.out : (1 : ℝ≥0∞) ≤ q) hf1).1⟩
  have hfq_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1) := (isPSummingBloch_iff.mp hfq).1
  let fn : NormBlochSpace X :=
    NormBlochSpace.mkOfDifferentiableOn (fun z ↦ f z - f 0)
      (hfq_diff.sub (differentiableOn_const _)) (sub_self _)
      (satisfiesVectorBlochBound_iff.mpr ⟨pSummingBlochConst q f, fun z hz ↦ by
        rw [deriv_sub_const]; exact one_sub_sq_mul_norm_deriv_le_pSummingBlochConst hfq hz⟩)
  have hfn_deriv {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : deriv fn z = deriv f z := by
    dsimp only [fn]
    rw [NormBlochSpace.deriv_mkOfDifferentiableOn_of_mem _ _ _ _ hz, deriv_sub_const]
  have hfn_q : IsPSummingBloch q fn := by
    refine isPSummingBloch_iff.mpr ⟨fn.differentiableOn, pSummingBlochConst q f,
      isPSummingBlochBound_iff.mpr ⟨pSummingBlochConst_nonneg q f, fun n lam z ↦ ?_⟩⟩
    have hlhs : pSummingLHS q lam z fn = pSummingLHS q lam z f := by
      simp [pSummingLHS_of_ne_top hq, hfn_deriv (z _).2]
    rw [hlhs]
    exact (isPSummingBlochBound_iff.mp (isPSummingBlochBound_pSummingBlochConst hfq)).2 n lam z
  let c₀ : ℝ := pSummingBlochConst q fn
  obtain ⟨hc₀_nn, μ₀, hμ₀_prob, hμ₀_reg, hμ₀_dom⟩ :=
    pietsch_domination_of_isPSummingBlochAux hq hfn_q
  let Step := Σ' (ν : Measure WeakStarBlochUnitBall), IsProbabilityMeasure ν ∧ ν.Regular
  have hstep_fn (s : Step) :
      ∃ s' : Step, ∀ z ∈ ball (0 : ℂ) 1,
        (∫ g : WeakStarBlochUnitBall, ‖deriv g.val z‖ ^ q.toReal ∂s.1) ^ (1 / q.toReal) ≤
          c * (∫ g : WeakStarBlochUnitBall, ‖deriv g.val z‖ ^ p.toReal ∂s'.1) ^ (1 / p.toReal) := by
    have : IsProbabilityMeasure s.1 := s.2.1
    obtain ⟨ν, hν_prob, hν_reg, hν_le⟩ := hsucc s.1
    exact ⟨⟨ν, hν_prob, hν_reg⟩, hν_le⟩
  choose next hnext using hstep_fn
  let seq : ℕ → Step := Nat.rec ⟨μ₀, hμ₀_prob, hμ₀_reg⟩ (fun _ s ↦ next s)
  let μ_seq : ℕ → Measure WeakStarBlochUnitBall := fun n ↦ (seq n).1
  have hprob_seq : ∀ n, IsProbabilityMeasure (μ_seq n) := fun n ↦ (seq n).2.1
  have hreg_seq : ∀ n, (μ_seq n).Regular := fun n ↦ (seq n).2.2
  let lamMeas : Measure WeakStarBlochUnitBall := geometricMixtureMeasure μ_seq
  set θ : ℝ := (1 / p.toReal - 1 / q.toReal) / (1 - 1 / q.toReal)
  have hinv_qp : 1 / q.toReal < 1 / p.toReal := one_div_lt_one_div_of_lt hp_pos hpq_real
  have hinv_p1 : 1 / p.toReal < 1 := (div_lt_one hp_pos).mpr hp1_real
  have hinv_q1 : 1 / q.toReal < 1 := hinv_qp.trans hinv_p1
  have hθ0 : 0 < θ := div_pos (sub_pos.mpr hinv_qp) (sub_pos.mpr hinv_q1)
  have hθ1 : θ < 1 := (div_lt_one (sub_pos.mpr hinv_q1)).mpr (by linarith)
  have h1θ0 : 0 < 1 - θ := sub_pos.mpr hθ1
  let C : ℝ := c₀ * (2 * (2 * c) ^ (1 / θ))
  have hdom1 : IsPietschBlochDominatedAux 1 f C := by
    refine ⟨by positivity, lamMeas, isProbabilityMeasure_geometricMixtureMeasure μ_seq,
      regular_geometricMixtureMeasure μ_seq, fun z hz ↦ ?_⟩
    let φ (g : WeakStarBlochUnitBall) : ℝ := ‖deriv g.val z‖
    have hφ_cont : Continuous φ := WeakStarBlochUnitBall.continuous_norm_deriv hz
    have hφ_nn (g : WeakStarBlochUnitBall) : 0 ≤ φ g := norm_nonneg _
    have hφ_bdd (g : WeakStarBlochUnitBall) : φ g ≤ (1 - ‖z‖ ^ 2)⁻¹ := by
      dsimp [φ]
      rw [← one_div, le_div_iff₀' (one_sub_sq_pos_pm hz)]
      simpa using (g.val.one_sub_sq_mul_norm_deriv_le_norm hz).trans g.norm_le_one
    let A (n : ℕ) : ℝ := (∫ g : WeakStarBlochUnitBall, φ g ^ q.toReal ∂(μ_seq n)) ^ (1 / q.toReal)
    let B (n : ℕ) : ℝ := ∫ g : WeakStarBlochUnitBall, φ g ∂(μ_seq n)
    have hA_nn (n : ℕ) : 0 ≤ A n :=
      Real.rpow_nonneg (integral_nonneg fun g ↦ Real.rpow_nonneg (hφ_nn g) _) _
    have hB_nn (n : ℕ) : 0 ≤ B n := integral_nonneg hφ_nn
    have hA_le_M (n : ℕ) : A n ≤ (1 - ‖z‖ ^ 2)⁻¹ := by
      have : IsProbabilityMeasure (μ_seq n) := hprob_seq n
      have hint_le : ∫ g : WeakStarBlochUnitBall, φ g ^ q.toReal ∂(μ_seq n) ≤
          ((1 - ‖z‖ ^ 2)⁻¹) ^ q.toReal := by
        have hint : Integrable (fun g : WeakStarBlochUnitBall ↦ φ g ^ q.toReal) (μ_seq n) :=
          integrable_norm_deriv_rpow hq (μ_seq n) hz
        exact (integral_mono_ae hint (integrable_const _) (Filter.Eventually.of_forall fun g ↦
          Real.rpow_le_rpow (hφ_nn g) (hφ_bdd g) hq_pos.le)).trans_eq (by simp)
      exact (Real.rpow_le_rpow (integral_nonneg fun g ↦ Real.rpow_nonneg (hφ_nn g) _)
        hint_le (div_nonneg zero_le_one hq_pos.le)).trans_eq
        (by rw [← Real.rpow_mul (inv_nonneg.mpr (one_sub_sq_pos_pm hz).le),
          mul_one_div_cancel hq_pos.ne', Real.rpow_one])
    have hB_le_M (n : ℕ) : B n ≤ (1 - ‖z‖ ^ 2)⁻¹ := by
      have : IsProbabilityMeasure (μ_seq n) := hprob_seq n
      have hint : Integrable φ (μ_seq n) :=
        Integrable.mono' (integrable_const ((1 - ‖z‖ ^ 2)⁻¹)) hφ_cont.aestronglyMeasurable
          (Filter.Eventually.of_forall fun g ↦ by
            rw [Real.norm_of_nonneg (hφ_nn g)]; exact hφ_bdd g)
      exact (integral_mono_ae hint (integrable_const _)
        (Filter.Eventually.of_forall hφ_bdd)).trans_eq (by simp)
    have hgeom_sum : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
      have h := (summable_geometric_of_lt_one (by positivity)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ)
      exact h.congr fun n ↦ by rw [pow_succ']
    have hsumA : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * A n) :=
      .of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) (hA_nn n))
        (fun n ↦ mul_le_mul_of_nonneg_left (hA_le_M n) (by positivity))
        (hgeom_sum.mul_right ((1 - ‖z‖ ^ 2)⁻¹))
    have hsumB : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * B n) :=
      .of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) (hB_nn n))
        (fun n ↦ mul_le_mul_of_nonneg_left (hB_le_M n) (by positivity))
        (hgeom_sum.mul_right ((1 - ‖z‖ ^ 2)⁻¹))
    set SA : ℝ := ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * A n
    set SB : ℝ := ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * B n
    have hSA_nn : 0 ≤ SA := tsum_nonneg fun n ↦ mul_nonneg (by positivity) (hA_nn n)
    have hSB_nn : 0 ≤ SB := tsum_nonneg fun n ↦ mul_nonneg (by positivity) (hB_nn n)
    have hSB_eq : SB = ∫ g : WeakStarBlochUnitBall, φ g ∂lamMeas :=
      (integral_geometricMixtureMeasure μ_seq hφ_cont hφ_nn).symm
    have hstep_AB (n : ℕ) : A n ≤ c * (B (n + 1) ^ θ * A (n + 1) ^ (1 - θ)) := by
      have : IsProbabilityMeasure (μ_seq (n + 1)) := hprob_seq (n + 1)
      have h1 := hnext (seq n) z hz
      have h2 := rpow_integral_rpow_le (μ_seq (n + 1)) hp1_real hpq_real rfl
        hφ_cont.aemeasurable hφ_nn hφ_bdd
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hc_pos.le)
    have hsum_RHS : Summable (fun n : ℕ ↦
        c * ((1 / 2 : ℝ) ^ (n + 1) * (B (n + 1) ^ θ * A (n + 1) ^ (1 - θ)))) :=
      .of_nonneg_of_le (fun n ↦ by
          have := hB_nn (n + 1); have := hA_nn (n + 1); positivity)
        (fun n ↦ by
          have h1 := Real.rpow_le_rpow (hB_nn (n + 1)) (hB_le_M (n + 1)) hθ0.le
          have h2 := Real.rpow_le_rpow (hA_nn (n + 1)) (hA_le_M (n + 1)) h1θ0.le
          have h3 : B (n + 1) ^ θ * A (n + 1) ^ (1 - θ) ≤ (1 - ‖z‖ ^ 2)⁻¹ :=
            (mul_le_mul h1 h2 (Real.rpow_nonneg (hA_nn (n + 1)) _)
              (Real.rpow_nonneg (inv_nonneg.mpr (one_sub_sq_pos_pm hz).le) _)).trans_eq
              (by rw [← Real.rpow_add' (inv_nonneg.mpr (one_sub_sq_pos_pm hz).le)
                (by linarith), add_sub_cancel, Real.rpow_one])
          calc
            c * ((1 / 2 : ℝ) ^ (n + 1) * (B (n + 1) ^ θ * A (n + 1) ^ (1 - θ)))
                ≤ c * ((1 / 2 : ℝ) ^ (n + 1) * (1 - ‖z‖ ^ 2)⁻¹) := by gcongr
            _ = (1 / 2 : ℝ) ^ (n + 1) * (c * (1 - ‖z‖ ^ 2)⁻¹) := by ring)
        (hgeom_sum.mul_right (c * (1 - ‖z‖ ^ 2)⁻¹))
    have hSA_le_tsum : SA ≤
        ∑' n : ℕ, c * ((1 / 2 : ℝ) ^ (n + 1) * (B (n + 1) ^ θ * A (n + 1) ^ (1 - θ))) :=
      hsumA.tsum_le_tsum (fun n ↦
        (mul_le_mul_of_nonneg_left (hstep_AB n) (by positivity)).trans_eq (by ring)) hsum_RHS
    have hr1_gt : 1 < 1 / θ := (one_lt_div hθ0).mpr hθ1
    have hconj : (1 / θ).HolderConjugate (1 / (1 - θ)) :=
      Real.holderConjugate_iff.mpr ⟨hr1_gt, by
        field_simp [hθ0.ne', h1θ0.ne']; ring⟩
    have hpart_le (N : ℕ) :
        ∑ n ∈ Finset.range N,
          c * ((1 / 2 : ℝ) ^ (n + 1) * (B (n + 1) ^ θ * A (n + 1) ^ (1 - θ))) ≤
          (2 * c) * SB ^ θ * SA ^ (1 - θ) := by
      rw [← Finset.mul_sum]
      let u (n : ℕ) : ℝ := ((1 / 2 : ℝ) ^ (n + 1) * B (n + 1)) ^ θ
      let v (n : ℕ) : ℝ := ((1 / 2 : ℝ) ^ (n + 1) * A (n + 1)) ^ (1 - θ)
      have hterm_uv (n : ℕ) :
          (1 / 2 : ℝ) ^ (n + 1) * (B (n + 1) ^ θ * A (n + 1) ^ (1 - θ)) = u n * v n := by
        dsimp [u, v]
        rw [Real.mul_rpow (by positivity) (hB_nn (n + 1)),
          Real.mul_rpow (by positivity) (hA_nn (n + 1))]
        calc
          (1 / 2 : ℝ) ^ (n + 1) * (B (n + 1) ^ θ * A (n + 1) ^ (1 - θ))
              = ((1 / 2 : ℝ) ^ (n + 1)) ^ (θ + (1 - θ)) *
                  (B (n + 1) ^ θ * A (n + 1) ^ (1 - θ)) := by simp
          _ = (((1 / 2 : ℝ) ^ (n + 1)) ^ θ * B (n + 1) ^ θ) *
                (((1 / 2 : ℝ) ^ (n + 1)) ^ (1 - θ) * A (n + 1) ^ (1 - θ)) := by
                rw [Real.rpow_add (by positivity)]; ring
      simp_rw [hterm_uv]
      have hhold := Real.inner_le_Lp_mul_Lq (Finset.range N) u v hconj
      have hu_sum : (∑ n ∈ Finset.range N, |u n| ^ (1 / θ)) ^ (1 / (1 / θ)) ≤ (2 * SB) ^ θ := by
        have ht (n : ℕ) : |u n| = ((1 / 2 : ℝ) ^ (n + 1) * B (n + 1)) ^ θ :=
          abs_of_nonneg (Real.rpow_nonneg (mul_nonneg (by positivity) (hB_nn (n + 1))) _)
        have h1θ : 1 / (1 / θ) = θ := by field_simp [hθ0.ne']
        simp_rw [ht, h1θ]
        exact geom_tail_rpow_le hB_nn hsumB hθ0 N
      have hv_sum :
          (∑ n ∈ Finset.range N, |v n| ^ (1 / (1 - θ))) ^ (1 / (1 / (1 - θ))) ≤
            (2 * SA) ^ (1 - θ) := by
        have ht (n : ℕ) : |v n| = ((1 / 2 : ℝ) ^ (n + 1) * A (n + 1)) ^ (1 - θ) :=
          abs_of_nonneg (Real.rpow_nonneg (mul_nonneg (by positivity) (hA_nn (n + 1))) _)
        have h11θ : 1 / (1 / (1 - θ)) = 1 - θ := by field_simp [h1θ0.ne']
        simp_rw [ht, h11θ]
        exact geom_tail_rpow_le hA_nn hsumA h1θ0 N
      calc
        c * ∑ n ∈ Finset.range N, u n * v n
            ≤ c * ((2 * SB) ^ θ * (2 * SA) ^ (1 - θ)) :=
              mul_le_mul_of_nonneg_left
                (hhold.trans (mul_le_mul hu_sum hv_sum
                  (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)
                  (Real.rpow_nonneg (by positivity) _)))
                hc_pos.le
        _ = (2 * c) * SB ^ θ * SA ^ (1 - θ) := by
              rw [Real.mul_rpow zero_le_two hSB_nn, Real.mul_rpow zero_le_two hSA_nn]
              have h2pow : (2 : ℝ) ^ θ * (2 : ℝ) ^ (1 - θ) = 2 := by
                rw [← Real.rpow_add zero_lt_two, add_sub_cancel, Real.rpow_one]
              calc
                c * ((2 ^ θ * SB ^ θ) * (2 ^ (1 - θ) * SA ^ (1 - θ)))
                    = c * ((2 ^ θ * 2 ^ (1 - θ)) * (SB ^ θ * SA ^ (1 - θ))) := by ring
                _ = (2 * c) * SB ^ θ * SA ^ (1 - θ) := by rw [h2pow]; ring
    have hSA_quad : SA ≤ (2 * c) * SB ^ θ * SA ^ (1 - θ) := by
      refine hSA_le_tsum.trans (hsum_RHS.tsum_le_of_sum_le fun s ↦ ?_)
      refine (Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)))
        fun i _ _ ↦ by have := hB_nn (i + 1); have := hA_nn (i + 1); positivity).trans
        (hpart_le _)
    have hA0_le : A 0 ≤ 2 * (2 * c) ^ (1 / θ) * SB := by
      rcases hSA_nn.eq_or_lt with hSA0 | hSA_pos
      · have hterm0 : (1 / 2 : ℝ) ^ (0 + 1) * A 0 ≤ SA := by
          dsimp only [SA]
          exact hsumA.le_tsum 0 (fun n _ ↦ mul_nonneg (by positivity) (hA_nn n))
        have hA0_zero : A 0 = 0 := by linarith [hA_nn 0]
        rw [hA0_zero]; positivity
      · have hsplit : SA = SA ^ θ * SA ^ (1 - θ) := by
          rw [← Real.rpow_add hSA_pos, add_sub_cancel, Real.rpow_one]
        conv_lhs at hSA_quad => rw [hsplit]
        have hpow_θ : SA ^ θ ≤ (2 * c) * SB ^ θ :=
          le_of_mul_le_mul_right hSA_quad (Real.rpow_pos_of_pos hSA_pos _)
        have hSA_le_SB : SA ≤ (2 * c) ^ (1 / θ) * SB := by
          calc
            SA = (SA ^ θ) ^ (1 / θ) := by
                  rw [← Real.rpow_mul hSA_nn, mul_one_div_cancel hθ0.ne', Real.rpow_one]
            _ ≤ ((2 * c) * SB ^ θ) ^ (1 / θ) :=
                  Real.rpow_le_rpow (Real.rpow_nonneg hSA_nn _) hpow_θ (by positivity)
            _ = (2 * c) ^ (1 / θ) * SB := by
                  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hSB_nn _),
                    ← Real.rpow_mul hSB_nn, mul_one_div_cancel hθ0.ne', Real.rpow_one]
        have hterm0 : (1 / 2 : ℝ) * A 0 ≤ SA := by
          dsimp only [SA]
          simpa using hsumA.le_tsum 0 (fun n _ ↦ mul_nonneg (by positivity) (hA_nn n))
        linarith
    have hfz_dom : ‖deriv f z‖ ≤ c₀ * A 0 := by
      rw [← hfn_deriv hz]; exact hμ₀_dom z hz
    calc
      ‖deriv f z‖ ≤ c₀ * (2 * (2 * c) ^ (1 / θ) * SB) :=
            hfz_dom.trans (mul_le_mul_of_nonneg_left hA0_le hc₀_nn)
      _ = C * (∫ g : WeakStarBlochUnitBall, ‖deriv g.val z‖ ^ (1 : ℝ≥0∞).toReal ∂lamMeas) ^
            (1 / (1 : ℝ≥0∞).toReal) := by
            simp [C, hSB_eq, φ]; ring
  exact isPSummingBloch_iff.mpr
    ⟨hfq_diff, C, isPSummingBlochBound_of_pietschAux ENNReal.one_ne_top hdom1⟩

end Papers.arxiv_2308_03491
