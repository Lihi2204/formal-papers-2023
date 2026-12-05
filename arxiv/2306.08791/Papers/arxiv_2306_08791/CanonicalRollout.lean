module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mevan Wijewardena, Michael J. Neely, "A
   Two-Player Resource-Sharing Game with Asymmetric Information", arXiv:2306.08791 (v3),
   https://arxiv.org/abs/2306.08791. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2306_08791.DriftPlusPenalty
public import Papers.arxiv_2306_08791.Errata
public import Papers.arxiv_2306_08791.ExplicitZeroInfo
public import Papers.arxiv_2306_08791.MirrorDescentZeroInfo
public import Papers.arxiv_2306_08791.PotentialGame
public import Papers.arxiv_2306_08791.SinglePrivateInfo

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Canonical i.i.d. Rollout Space and Joint Intended-Domain Non-Vacuity

Constructs Kolmogorov's canonical infinite product rollout space for any base resource-sharing game
`(P, μ, W)` — eliminating external rollout probability-space binders from Theorem `lemma:perf_eval`
and Lemma `lemma:bregman_a_0` — and verifies joint intended-domain non-vacuity of all main results
of `arXiv:2306.08791v3` (`main_v3.tex`) on concrete multi-resource
continuous uniform `[0, 1)` reward models where `A, B, C, AB` are simultaneously nonempty.

## Main declarations

- `Papers.«arxiv-2306.08791».CanonicalRolloutSpace`,
  `Papers.«arxiv-2306.08791».canonicalRolloutMeasure`,
  `Papers.«arxiv-2306.08791».canonicalWSeq`, `Papers.«arxiv-2306.08791».canonicalUASeq`,
  `Papers.«arxiv-2306.08791».canonicalOmegaSeq`
- `Papers.«arxiv-2306.08791».algo1_worstCase_perf_eval_canonical`,
  `Papers.«arxiv-2306.08791».algo1_eps_optimal_canonical`
- `Papers.«arxiv-2306.08791».mdTraj_avg_worstCaseObj_ge_canonical`,
  `Papers.«arxiv-2306.08791».mdTraj_eps_optimal_canonical`
- `Papers.«arxiv-2306.08791».UnifGameSpace`, `Papers.«arxiv-2306.08791».unifGameMeasure`,
  `Papers.«arxiv-2306.08791».unifGameW`, `Papers.«arxiv-2306.08791».unifGameUA`,
  `Papers.«arxiv-2306.08791».unifGameUB`
- `Papers.«arxiv-2306.08791».fourClassGame_joint_nonvacuity`,
  `Papers.«arxiv-2306.08791».zeroPrivateInfo_md_nonvacuity`,
  `Papers.«arxiv-2306.08791».singlePrivateInfo_cdf_nonvacuity`

## Source correspondence

- `main_v3.tex` Section 3 (`\label{thm:pot_f}`, line 181), Section 4 (`\label{lemma:4}`,
  `\label{lemma:perf_eval}`), and Appendix H (`\label{lemma:bregman_a_0}`, `\label{col:3_1}`,
  `\label{col:3_2}`): canonical rollout instantiation and concrete continuous-reward verification.
-/

public section

namespace Papers.arxiv_2306_08791

open MeasureTheory ProbabilityTheory Finset

/-! ### 1. Canonical Infinite Product Rollout Space for Any Base Game -/

private noncomputable def unifUnitRealMeasure : Measure ℝ :=
  volume.restrict (Set.Ico (0 : ℝ) 1)

private lemma isProbabilityMeasure_unifUnitRealMeasure :
    IsProbabilityMeasure unifUnitRealMeasure := by
  refine ⟨?_⟩
  rw [unifUnitRealMeasure, Measure.restrict_apply_univ, Real.volume_Ico]
  norm_num

/-- Canonical i.i.d. rollout sample space `ℕ → ℝ × Ω` over a base sample space `Ω`. -/
abbrev CanonicalRolloutSpace (Ω : Type*) := ℕ → ℝ × Ω

/-- Infinite product probability measure `∏_{s : ℕ} (Unif[0, 1) × μ)` on
`CanonicalRolloutSpace Ω`. -/
noncomputable def canonicalRolloutMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    Measure (CanonicalRolloutSpace Ω) :=
  have _ : IsProbabilityMeasure unifUnitRealMeasure := isProbabilityMeasure_unifUnitRealMeasure
  Measure.infinitePi fun _ : ℕ ↦ unifUnitRealMeasure.prod μ

/-- Reward sequence `W_k(s + 1)(ω) = W k (ω s).2` on `CanonicalRolloutSpace Ω`. -/
def canonicalWSeq {n : ℕ} {Ω : Type*} (W : Fin n → Ω → ℝ) (s : ℕ) (k : Fin n)
    (ω : CanonicalRolloutSpace Ω) : ℝ := W k (ω s).2

/-- Auxiliary uniform randomization sequence `U^A(s + 1)(ω) = (ω s).1`. -/
def canonicalUASeq {Ω : Type*} (s : ℕ) (ω : CanonicalRolloutSpace Ω) : ℝ := (ω s).1

/-- Worst-case weight sequence `Ω_k(s + 1)(ω) = worstCaseOmega P μ W z k (ω s).2` for Algorithm 2.
-/
noncomputable def canonicalOmegaSeq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (z : P.AB → ℝ)
    (s : ℕ) (k : Fin n) (ω : CanonicalRolloutSpace Ω) : ℝ :=
  worstCaseOmega P μ W z k (ω s).2

/-- `canonicalRolloutMeasure μ` is a probability measure whenever `μ` is. -/
instance isProbabilityMeasure_canonicalRolloutMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (canonicalRolloutMeasure μ) := by
  have _ : IsProbabilityMeasure unifUnitRealMeasure := isProbabilityMeasure_unifUnitRealMeasure
  rw [canonicalRolloutMeasure]
  infer_instance

private lemma map_eval_canonicalRolloutMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : ℕ) :
    (canonicalRolloutMeasure μ).map (fun ω : CanonicalRolloutSpace Ω ↦ ω s) =
      unifUnitRealMeasure.prod μ := by
  have _ : IsProbabilityMeasure unifUnitRealMeasure := isProbabilityMeasure_unifUnitRealMeasure
  simpa only [canonicalRolloutMeasure] using
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ unifUnitRealMeasure.prod μ) s

/-- Measurability of `canonicalWSeq`. -/
theorem measurable_canonicalWSeq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {W : Fin n → Ω → ℝ} (hW : ∀ k, Measurable (W k)) (s : ℕ) (k : Fin n) :
    Measurable (canonicalWSeq W s k) :=
  (hW k).comp (measurable_snd.comp (measurable_pi_apply s))

/-- Measurability of `canonicalUASeq`. -/
theorem measurable_canonicalUASeq {Ω : Type*} [MeasurableSpace Ω] (s : ℕ) :
    Measurable (canonicalUASeq (Ω := Ω) s) :=
  measurable_fst.comp (measurable_pi_apply s)

/-- Pointwise nonnegativity of `canonicalWSeq`. -/
theorem canonicalWSeq_nonneg {n : ℕ} {Ω : Type*} {W : Fin n → Ω → ℝ}
    (hW : ∀ k ω, 0 ≤ W k ω) (s : ℕ) (k : Fin n) (ω : CanonicalRolloutSpace Ω) :
    0 ≤ canonicalWSeq W s k ω := hW k (ω s).2

/-- Each rollout vector `canonicalWSeq W s` has the same law under `canonicalRolloutMeasure μ` as
`W` under `μ`. -/
theorem canonicalWSeq_ident {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {W : Fin n → Ω → ℝ}
    (hW : ∀ k, Measurable (W k)) (s : ℕ) :
    (canonicalRolloutMeasure μ).map (fun ω (k : Fin n) ↦ canonicalWSeq W s k ω) =
      μ.map (fun ω (k : Fin n) ↦ W k ω) := by
  have _ : IsProbabilityMeasure unifUnitRealMeasure := isProbabilityMeasure_unifUnitRealMeasure
  have hWm : Measurable (fun a : Ω ↦ fun k : Fin n ↦ W k a) := Measurable.of_eval hW
  change (canonicalRolloutMeasure μ).map
      (((fun a : Ω ↦ fun k : Fin n ↦ W k a) ∘ Prod.snd) ∘ fun ω ↦ ω s) = _
  rw [← Measure.map_map (hWm.comp measurable_snd) (measurable_pi_apply s),
    map_eval_canonicalRolloutMeasure, ← Measure.map_map hWm measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul]

/-- Each `canonicalUASeq s` is uniformly distributed on `[0, 1)`. -/
theorem isUniformUnit_canonicalUASeq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : ℕ) :
    IsUniformUnit (canonicalRolloutMeasure μ) (canonicalUASeq s) := by
  have _ : IsProbabilityMeasure unifUnitRealMeasure := isProbabilityMeasure_unifUnitRealMeasure
  rw [isUniformUnit_iff]
  change (canonicalRolloutMeasure μ).map (Prod.fst ∘ fun ω ↦ ω s) = _
  rw [← Measure.map_map measurable_fst (measurable_pi_apply s), map_eval_canonicalRolloutMeasure,
    Measure.map_fst_prod, measure_univ, one_smul, unifUnitRealMeasure]

/-- Mutual independence across time `s : ℕ` of `(canonicalUASeq s, canonicalWSeq W s)`. -/
theorem iIndepFun_canonicalRollout {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {W : Fin n → Ω → ℝ}
    (hW : ∀ k, Measurable (W k)) :
    iIndepFun (fun s ω ↦ (canonicalUASeq s ω, fun k : Fin n ↦ canonicalWSeq W s k ω))
      (canonicalRolloutMeasure μ) := by
  have _ : IsProbabilityMeasure unifUnitRealMeasure := isProbabilityMeasure_unifUnitRealMeasure
  have hstep : ∀ s : ℕ, Measurable (fun p : ℝ × Ω ↦ (p.1, fun k : Fin n ↦ W k p.2)) :=
    fun _ ↦ measurable_fst.prodMk ((Measurable.of_eval hW).comp measurable_snd)
  simpa only [canonicalRolloutMeasure, canonicalUASeq, canonicalWSeq] using
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ unifUnitRealMeasure.prod μ) hstep

/-- Within-step independence between `canonicalUASeq s` and `canonicalWSeq W s`. -/
theorem indepFun_canonicalStep {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {W : Fin n → Ω → ℝ}
    (hW : ∀ k, Measurable (W k)) (s : ℕ) :
    IndepFun (canonicalUASeq s) (fun ω (k : Fin n) ↦ canonicalWSeq W s k ω)
      (canonicalRolloutMeasure μ) := by
  have _ : IsProbabilityMeasure unifUnitRealMeasure := isProbabilityMeasure_unifUnitRealMeasure
  have hWm : Measurable (fun a : Ω ↦ fun k : Fin n ↦ W k a) := Measurable.of_eval hW
  let g2 : ℝ × Ω → Fin n → ℝ := fun p k ↦ W k p.2
  have hg2 : Measurable g2 := Measurable.of_eval fun k ↦ (hW k).comp measurable_snd
  have hprod : IndepFun Prod.fst g2 (unifUnitRealMeasure.prod μ) := indepFun_prod measurable_id hWm
  have hm1 : Measurable (canonicalUASeq (Ω := Ω) s) := measurable_canonicalUASeq s
  have hm2 : Measurable (fun ω : CanonicalRolloutSpace Ω ↦ fun k : Fin n ↦ canonicalWSeq W s k ω) :=
    Measurable.of_eval (measurable_canonicalWSeq hW s)
  rw [indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable]
  have hprod_eq := (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    hg2.aemeasurable).mp hprod
  have hmap := map_eval_canonicalRolloutMeasure μ s
  have hpair : (canonicalRolloutMeasure μ).map
      (fun ω ↦ (canonicalUASeq s ω, fun k : Fin n ↦ canonicalWSeq W s k ω)) =
      (unifUnitRealMeasure.prod μ).map (fun p : ℝ × Ω ↦ (p.1, g2 p)) := by
    change (canonicalRolloutMeasure μ).map
      ((fun p : ℝ × Ω ↦ (p.1, g2 p)) ∘ fun ω : CanonicalRolloutSpace Ω ↦ ω s) = _
    rw [← Measure.map_map (measurable_fst.prodMk hg2) (measurable_pi_apply s), hmap]
  have hf1 : (canonicalRolloutMeasure μ).map (canonicalUASeq s) =
      (unifUnitRealMeasure.prod μ).map Prod.fst := by
    change (canonicalRolloutMeasure μ).map (Prod.fst ∘ fun ω : CanonicalRolloutSpace Ω ↦ ω s) = _
    rw [← Measure.map_map measurable_fst (measurable_pi_apply s), hmap]
  have hf2 : (canonicalRolloutMeasure μ).map (fun ω k ↦ canonicalWSeq W s k ω) =
      (unifUnitRealMeasure.prod μ).map g2 := by
    change (canonicalRolloutMeasure μ).map (g2 ∘ fun ω : CanonicalRolloutSpace Ω ↦ ω s) = _
    rw [← Measure.map_map hg2 (measurable_pi_apply s), hmap]
  rw [hpair, hf1, hf2]
  exact hprod_eq

/-- Rollout-free finite-horizon guarantee of Algorithm 1 (`Theorem lemma:perf_eval`) stated
directly on `canonicalRolloutMeasure μ` without external rollout-space hypotheses. -/
theorem algo1_worstCase_perf_eval_canonical {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    (hW_meas : ∀ k, Measurable (W k)) (hW_sq : ∀ k, Integrable (fun ω ↦ W k ω ^ 2) μ)
    {UA : Ω → ℝ} (hUA_unif : IsUniformUnit μ UA)
    (hUA_indep : IndepFun UA (fun ω (j : Fin n) ↦ W j ω) μ) (hUA_meas : Measurable UA)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) {V α : ℝ} (hV : 0 < V) (hα : 0 < α) (hVα : V ^ 2 ≤ α)
    {qpStar : (P.A → ℝ) × (Fin n → ℝ)} (hqpStar : qpStar ∈ achievableSet P μ W UA z)
    (T : ℕ) [NeZero T] :
    worstCaseObj P μ W z (mergedMoment P qpStar.1 qpStar.2) -
        algo1D1 P μ W z / V - V * algo1D2 P μ W z / (16 * α) -
        α * algo1D3 P μ W z / (V * (T : ℝ)) -
        (3 / (2 * (T : ℝ))) * ∑ k ∈ P.A,
          (Real.sqrt α + condMeanReward P μ W z k * (2 * Real.sqrt 2 * Real.sqrt α + 1)) -
        (3 / (2 * (T : ℝ))) * ∑ k ∈ P.Ac,
          (condMeanReward P μ W z k ^ 2 * Real.sqrt α +
            condMeanReward P μ W z k * (2 * Real.sqrt 2 * Real.sqrt α + 1)) ≤
      algo1MixedUtilityA P μ hW UA hz V α (canonicalRolloutMeasure μ) (canonicalWSeq W) T :=
  algo1_worstCase_perf_eval P μ hW hW_meas hW_sq hUA_unif hUA_indep hUA_meas hz V α
    (canonicalRolloutMeasure μ) (canonicalWSeq W) canonicalUASeq
    (measurable_canonicalWSeq hW_meas) measurable_canonicalUASeq (canonicalWSeq_nonneg hW)
    (canonicalWSeq_ident μ hW_meas) (isUniformUnit_canonicalUASeq μ)
    (iIndepFun_canonicalRollout μ hW_meas) (indepFun_canonicalStep μ hW_meas)
    hV hα hVα hqpStar T

/-- Rollout-free `ε`-optimality corollary of Algorithm 1 on `canonicalRolloutMeasure μ`. -/
theorem algo1_eps_optimal_canonical {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    (hW_meas : ∀ k, Measurable (W k)) (hW_sq : ∀ k, Integrable (fun ω ↦ W k ω ^ 2) μ)
    {UA : Ω → ℝ} (hUA_unif : IsUniformUnit μ UA)
    (hUA_indep : IndepFun UA (fun ω (j : Fin n) ↦ W j ω) μ) (hUA_meas : Measurable UA)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k)
    {qpStar : (P.A → ℝ) × (Fin n → ℝ)} (hqpStar : qpStar ∈ achievableSet P μ W UA z)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let V := algo1ParamC1 P μ W z / ε
    let α := V ^ 2
    let T := Nat.ceil (algo1ParamC3 P μ W z / ε ^ 2)
    let _ : NeZero T := ⟨(Nat.ceil_pos.mpr
      (div_pos (algo1ParamC3_pos P μ hW hz) (sq_pos_of_pos hε))).ne'⟩
    worstCaseObj P μ W z (mergedMoment P qpStar.1 qpStar.2) - ε ≤
      algo1MixedUtilityA P μ hW UA hz V α (canonicalRolloutMeasure μ) (canonicalWSeq W) T :=
  algo1_eps_optimal_of_params P μ hW hW_meas hW_sq hUA_unif hUA_indep hUA_meas hz
    (canonicalRolloutMeasure μ) (canonicalWSeq W) canonicalUASeq
    (measurable_canonicalWSeq hW_meas) measurable_canonicalUASeq (canonicalWSeq_nonneg hW)
    (canonicalWSeq_ident μ hW_meas) (isUniformUnit_canonicalUASeq μ)
    (iIndepFun_canonicalRollout μ hW_meas) (indepFun_canonicalStep μ hW_meas)
    hqpStar hε hε1

private lemma measurable_worstCaseOmega_coord {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) {W : Fin n → Ω → ℝ}
    (hW : ∀ k, Measurable (W k)) (z : P.AB → ℝ) (k : Fin n) :
    Measurable (worstCaseOmega P μ W z k) := by
  change Measurable (fun ω ↦ worstCaseOmega P μ W z k ω)
  simp only [worstCaseOmega_def]; split_ifs <;>
    [exact measurable_const; exact hW k; exact measurable_const]

/-- Rollout-free guarantee of Algorithm 2 (`Lemma lemma:bregman_a_0`) on
`canonicalRolloutMeasure μ`. -/
theorem mdTraj_avg_worstCaseObj_ge_canonical {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hA : P.A = ∅) {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    (hWm : ∀ k, Measurable (W k)) (hWi : ∀ k, Integrable (W k) μ)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k)
    (hΩ2 : Integrable (fun ω ↦ (Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin n ↦ |worstCaseOmega P μ W z j ω|)) ^ 2) μ)
    {α : ℝ} (hα : 0 < α) {pStar : Fin n → ℝ} (hpStar : pStar ∈ probSimplexSet n)
    {T : ℕ} (hT : 0 < T) :
    -(2 * (Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin n ↦ |condMeanReward P μ W z j|)) ^ 2 +
        (1 / 2 : ℝ) * ∫ ω, (Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin n ↦ |worstCaseOmega P μ W z j ω|)) ^ 2 ∂μ) / (2 * α) -
      (α / (T : ℝ)) * Real.log (n : ℝ) ≤
      (∫ ω, worstCaseObj P μ W z
        ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T,
          mdTraj α (condMeanReward P μ W z)
            (fun s j ↦ canonicalOmegaSeq P μ W z s j ω) t) ∂(canonicalRolloutMeasure μ)) -
      worstCaseObj P μ W z pStar := by
  have _ : IsProbabilityMeasure unifUnitRealMeasure := isProbabilityMeasure_unifUnitRealMeasure
  have hΩm : ∀ k, Measurable (worstCaseOmega P μ W z k) :=
    measurable_worstCaseOmega_coord P μ hWm z
  let Ωvec : Ω → Fin n → ℝ := fun a j ↦ worstCaseOmega P μ W z j a
  have hΩvec : Measurable Ωvec := Measurable.of_eval hΩm
  have hωm : ∀ t k, Measurable (canonicalOmegaSeq P μ W z t k) :=
    fun t k ↦ (hΩm k).comp (measurable_snd.comp (measurable_pi_apply t))
  have hDist : ∀ t : ℕ, (canonicalRolloutMeasure μ).map
      (fun ω j ↦ canonicalOmegaSeq P μ W z t j ω) =
      μ.map (fun ω j ↦ worstCaseOmega P μ W z j ω) := fun t ↦ by
    change (canonicalRolloutMeasure μ).map ((Ωvec ∘ Prod.snd) ∘ fun ω ↦ ω t) = _
    rw [← Measure.map_map (hΩvec.comp measurable_snd) (measurable_pi_apply t),
      map_eval_canonicalRolloutMeasure, ← Measure.map_map hΩvec measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hIndepAll : iIndepFun (fun t ω (j : Fin n) ↦ canonicalOmegaSeq P μ W z t j ω)
      (canonicalRolloutMeasure μ) :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ unifUnitRealMeasure.prod μ)
      (X := fun _ (p : ℝ × Ω) (j : Fin n) ↦ worstCaseOmega P μ W z j p.2)
      (fun _ ↦ hΩvec.comp measurable_snd)
  have hIndep : ∀ t : ℕ, IndepFun (fun ω j ↦ canonicalOmegaSeq P μ W z t j ω)
      (fun ω (s : Fin t) (j : Fin n) ↦ canonicalOmegaSeq P μ W z s.1 j ω)
      (canonicalRolloutMeasure μ) := fun t ↦ by
    have h := (hIndepAll.indepFun_finset {t} (Finset.range t)
      (Finset.disjoint_singleton_left.mpr (by simp))
      (fun s ↦ Measurable.of_eval (hωm s))).comp
      (measurable_pi_apply (⟨t, Finset.mem_singleton_self t⟩ : ({t} : Finset ℕ)))
      (Measurable.of_eval fun s : Fin t ↦
        measurable_pi_apply (⟨s.1, Finset.mem_range.mpr s.2⟩ : Finset.range t))
    exact h
  exact mdTraj_avg_worstCaseObj_ge P μ hA hW hWm hWi hz hΩ2 (canonicalRolloutMeasure μ)
    hωm hDist hIndep hα hpStar hT

/-- Rollout-free `O(ε)` optimality rate of Algorithm 2 on `canonicalRolloutMeasure μ`. -/
theorem mdTraj_eps_optimal_canonical {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hA : P.A = ∅) {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    (hWm : ∀ k, Measurable (W k)) (hWi : ∀ k, Integrable (W k) μ)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k)
    (hΩ2 : Integrable (fun ω ↦ (Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin n ↦ |worstCaseOmega P μ W z j ω|)) ^ 2) μ)
    {pStar : Fin n → ℝ} (hpStar : pStar ∈ probSimplexSet n)
    {ε c₁ c₂ α : ℝ} (hε : 0 < ε) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hα_eq : α = c₁ / ε) {T : ℕ} (hT : 0 < T) (hT_ge : c₂ / ε ^ 2 ≤ (T : ℝ)) :
    -((2 * (Finset.univ.sup' Finset.univ_nonempty
            (fun j : Fin n ↦ |condMeanReward P μ W z j|)) ^ 2 +
          (1 / 2 : ℝ) * ∫ ω, (Finset.univ.sup' Finset.univ_nonempty
            (fun j : Fin n ↦ |worstCaseOmega P μ W z j ω|)) ^ 2 ∂μ) / (2 * c₁) +
        (c₁ / c₂) * Real.log (n : ℝ)) * ε ≤
      (∫ ω, worstCaseObj P μ W z
        ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T,
          mdTraj α (condMeanReward P μ W z)
            (fun s j ↦ canonicalOmegaSeq P μ W z s j ω) t) ∂(canonicalRolloutMeasure μ)) -
      worstCaseObj P μ W z pStar := by
  have hα : 0 < α := by rw [hα_eq]; positivity
  have hmain := mdTraj_avg_worstCaseObj_ge_canonical P μ hA hW hWm hWi hz hΩ2 hα hpStar hT
  have hTR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (Nat.succ_le_of_lt (NeZero.pos n)))
  set C : ℝ := 2 * (Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin n ↦ |condMeanReward P μ W z j|)) ^ 2 +
    (1 / 2 : ℝ) * ∫ ω, (Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin n ↦ |worstCaseOmega P μ W z j ω|)) ^ 2 ∂μ
  have h1 : C / (2 * α) = (C / (2 * c₁)) * ε := by
    rw [hα_eq]; have hε0 : ε ≠ 0 := hε.ne'; have hc₁0 : c₁ ≠ 0 := hc₁.ne'; field_simp
  have h2 : (α / (T : ℝ)) * Real.log (n : ℝ) ≤ ((c₁ / c₂) * Real.log (n : ℝ)) * ε := by
    have hdiv : α / (T : ℝ) ≤ (c₁ / c₂) * ε := by
      rw [hα_eq, div_le_iff₀ hTR]
      calc c₁ / ε = (c₁ / c₂) * ε * (c₂ / ε ^ 2) := by
            have hε0 : ε ≠ 0 := hε.ne'; have hc₂0 : c₂ ≠ 0 := hc₂.ne'; field_simp
        _ ≤ (c₁ / c₂) * ε * (T : ℝ) := mul_le_mul_of_nonneg_left hT_ge (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hdiv hlog_nn]
  rw [neg_div] at hmain; linarith [hmain]

/-! ### 2. Concrete Multi-Resource Continuous-Reward Game & Joint Non-Vacuity -/

/-- Sample space `[0, 1)^{n + 2}` carrying `n` independent continuous `Unif[0, 1)` rewards and
two independent randomization variables `(U^A, U^B)`. -/
abbrev UnifGameSpace (n : ℕ) := Fin (n + 2) → Set.Ico (0 : ℝ) 1

/-- Product uniform probability measure on `UnifGameSpace n`. -/
noncomputable def unifGameMeasure (n : ℕ) : Measure (UnifGameSpace n) :=
  Measure.pi fun _ ↦ volume.comap Subtype.val

private lemma isProbabilityMeasure_comap_Ico :
    IsProbabilityMeasure (volume.comap (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ)) := by
  refine ⟨?_⟩
  rw [comap_subtype_coe_apply measurableSet_Ico, Set.image_univ, Subtype.range_coe, Real.volume_Ico]
  norm_num

/-- `unifGameMeasure n` is a probability measure on `UnifGameSpace n`. -/
instance isProbabilityMeasure_unifGameMeasure (n : ℕ) :
    IsProbabilityMeasure (unifGameMeasure n) := by
  have _ : IsProbabilityMeasure (volume.comap (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ)) :=
    isProbabilityMeasure_comap_Ico
  rw [unifGameMeasure]; infer_instance

/-- Continuous `Unif[0, 1)` reward vector on `UnifGameSpace n`. -/
def unifGameW (n : ℕ) (k : Fin n) (ω : UnifGameSpace n) : ℝ :=
  (ω ⟨k.1, by omega⟩).1

/-- Player A's `Unif[0, 1)` randomization variable on `UnifGameSpace n`. -/
def unifGameUA (n : ℕ) (ω : UnifGameSpace n) : ℝ :=
  (ω ⟨n, by omega⟩).1

/-- Player B's `Unif[0, 1)` randomization variable on `UnifGameSpace n`. -/
def unifGameUB (n : ℕ) (ω : UnifGameSpace n) : ℝ :=
  (ω ⟨n + 1, by omega⟩).1

/-- Pointwise nonnegativity of `unifGameW`. -/
theorem unifGameW_nonneg (n : ℕ) (k : Fin n) (ω : UnifGameSpace n) :
    0 ≤ unifGameW n k ω := (ω ⟨k.1, by omega⟩).2.1

private lemma unifGameW_le_one (n : ℕ) (k : Fin n) (ω : UnifGameSpace n) :
    unifGameW n k ω ≤ 1 := (ω ⟨k.1, by omega⟩).2.2.le

/-- Coordinatewise measurability of `unifGameW`. -/
theorem measurable_unifGameW (n : ℕ) (k : Fin n) : Measurable (unifGameW n k) :=
  measurable_subtype_coe.comp (measurable_pi_apply (⟨k.1, by omega⟩ : Fin (n + 2)))

/-- Measurability of `unifGameUA`. -/
theorem measurable_unifGameUA (n : ℕ) : Measurable (unifGameUA n) :=
  measurable_subtype_coe.comp (measurable_pi_apply (⟨n, by omega⟩ : Fin (n + 2)))

/-- Measurability of `unifGameUB`. -/
theorem measurable_unifGameUB (n : ℕ) : Measurable (unifGameUB n) :=
  measurable_subtype_coe.comp (measurable_pi_apply (⟨n + 1, by omega⟩ : Fin (n + 2)))

private lemma integrable_unifGameW (n : ℕ) (k : Fin n) :
    Integrable (unifGameW n k) (unifGameMeasure n) :=
  Integrable.of_bound (measurable_unifGameW n k).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (unifGameW_nonneg n k ω)]; exact unifGameW_le_one n k ω)

private lemma integrable_sq_unifGameW (n : ℕ) (k : Fin n) :
    Integrable (fun ω ↦ unifGameW n k ω ^ 2) (unifGameMeasure n) :=
  Integrable.of_bound ((measurable_unifGameW n k).pow_const 2).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [unifGameW_nonneg n k ω, unifGameW_le_one n k ω])

private lemma isUniformUnit_unifGameCoord (n : ℕ) (i : Fin (n + 2)) :
    IsUniformUnit (unifGameMeasure n) (fun ω : UnifGameSpace n ↦ (ω i).1) := by
  let ν : Measure (Set.Ico (0 : ℝ) 1) := volume.comap Subtype.val
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_comap_Ico
  rw [isUniformUnit_iff]
  change (unifGameMeasure n).map (Subtype.val ∘ fun ω : UnifGameSpace n ↦ ω i) =
    volume.restrict (Set.Ico (0 : ℝ) 1)
  rw [← Measure.map_map measurable_subtype_coe (measurable_pi_apply i), unifGameMeasure,
    (measurePreserving_eval (fun _ : Fin (n + 2) ↦ ν) i).map_eq,
    map_comap_subtype_coe measurableSet_Ico]

private lemma isUniformUnit_unifGameUA (n : ℕ) :
    IsUniformUnit (unifGameMeasure n) (unifGameUA n) :=
  isUniformUnit_unifGameCoord n ⟨n, by omega⟩

private lemma indepFun_unifGameUA_W (n : ℕ) :
    IndepFun (unifGameUA n) (fun ω (j : Fin n) ↦ unifGameW n j ω) (unifGameMeasure n) := by
  let ν : Measure (Set.Ico (0 : ℝ) 1) := volume.comap Subtype.val
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_comap_Ico
  have hpi : iIndepFun (fun (i : Fin (n + 2)) (ω : UnifGameSpace n) ↦ (ω i).1)
      (unifGameMeasure n) :=
    iIndepFun_pi (μ := fun _ : Fin (n + 2) ↦ ν)
      (X := fun (_ : Fin (n + 2)) (x : Set.Ico (0 : ℝ) 1) ↦ x.1)
      (fun _ ↦ measurable_subtype_coe.aemeasurable)
  let sA : Finset (Fin (n + 2)) := {⟨n, by omega⟩}
  let sW : Finset (Fin (n + 2)) := Finset.univ.image fun j : Fin n ↦ ⟨j.1, by omega⟩
  have hdisj : Disjoint sA sW := by
    rw [Finset.disjoint_singleton_left, Finset.mem_image]; rintro ⟨j, _, hj⟩
    have hv := congrArg Fin.val hj; dsimp only at hv; omega
  have h := (hpi.indepFun_finset sA sW hdisj (fun _ ↦ measurable_subtype_coe.comp
      (measurable_pi_apply _))).comp
    (measurable_pi_apply (⟨⟨n, by omega⟩, Finset.mem_singleton_self _⟩ : sA))
    (Measurable.of_eval fun j : Fin n ↦ measurable_pi_apply
      (⟨⟨j.1, by omega⟩, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩ : sW))
  exact h

/-- Joint intended-domain non-vacuity on `P = canonicalPartition 1 1 1 1` (`n = 4`, with all four
information sets `A, B, C, AB` nonempty and continuous `Unif[0, 1)` rewards): verifies exact
potential structure (`thm:pot_f`), finite-step `ε`-Nash equilibrium attainment, convexity and
nonemptiness of `achievableSet` (`lemma:4`), and `ε`-optimality of Algorithm 1
(`lemma:perf_eval`). -/
theorem fourClassGame_joint_nonvacuity {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let P := canonicalPartition 1 1 1 1
    let μ := unifGameMeasure 4
    let W := unifGameW 4
    let UA := unifGameUA 4
    let UB := unifGameUB 4
    let z : P.AB → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let hz : ∀ k : P.AB, 0 ≤ z k := fun _ ↦ by norm_num
    let gA₀ : StrategyA P := StrategyA.ofPure P (fun _ _ ↦ 0) measurable_const
    let gB₀ : StrategyB P := StrategyB.ofPure P (fun _ _ ↦ 0) measurable_const
    let x₀ : ∀ i, PlayerStrategy P i := fun
      | ⟨0, _⟩ => gA₀
      | ⟨1, _⟩ => gB₀
    let qp₀ : (P.A → ℝ) × (Fin 4 → ℝ) :=
      (fun j ↦ rewardMassA P μ W UA gA₀ z j.1, probA P μ W UA gA₀ z)
    P.A.Nonempty ∧ P.B.Nonempty ∧ P.C.Nonempty ∧ P.AB.Nonempty ∧
      GameTheory.IsExactPotential (condUtilityProfile P μ W UA UB z)
        (fun x ↦ potentialFun P μ W UA UB (x 0) (x 1) z) ∧
      GameTheory.IsEpsNashEquilibriumOn (fun _ ↦ Set.univ)
        (condUtilityProfile P μ W UA UB z) ε
        (iterBestResponseSeq P μ W UA UB (measurable_unifGameW 4) (measurable_unifGameUA 4)
          (measurable_unifGameUB 4) z ε x₀
          (Nat.floor ((2 * ∑ k : Fin 4, condMeanReward P μ W z k) / ε))) ∧
      Convex ℝ (achievableSet P μ W UA z) ∧
      qp₀ ∈ achievableSet P μ W UA z ∧
      (let V := algo1ParamC1 P μ W z / ε
       let α := V ^ 2
       let T := Nat.ceil (algo1ParamC3 P μ W z / ε ^ 2)
       let _ : NeZero T := ⟨(Nat.ceil_pos.mpr
         (div_pos (algo1ParamC3_pos P μ (unifGameW_nonneg 4) hz)
           (sq_pos_of_pos hε))).ne'⟩
       worstCaseObj P μ W z (mergedMoment P qp₀.1 qp₀.2) - ε ≤
         algo1MixedUtilityA P μ (unifGameW_nonneg 4) UA hz V α
           (canonicalRolloutMeasure μ) (canonicalWSeq W) T) := by
  intro P μ W UA UB z hz gA₀ gB₀ x₀ qp₀
  have hAn : P.A.Nonempty := ⟨0, by simp [P, canonicalPartition_A]⟩
  have hBn : P.B.Nonempty := ⟨1, by simp [P, canonicalPartition_B]⟩
  have hCn : P.C.Nonempty := ⟨2, by simp [P, canonicalPartition_C]⟩
  have hABn : P.AB.Nonempty := ⟨3, by simp [P, canonicalPartition_AB]⟩
  have hqp₀ : qp₀ ∈ achievableSet P μ W UA z :=
    (mem_achievableSet_iff P μ W UA z qp₀).mpr ⟨gA₀, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨hAn, hBn, hCn, hABn,
    isExactPotential_potentialFun P μ W UA UB z,
    iterBestResponseSeq_isEpsNashEquilibriumOn_floor P (measurable_unifGameW 4)
      (measurable_unifGameUA 4) (measurable_unifGameUB 4) (integrable_unifGameW 4)
      (unifGameW_nonneg 4) hz hε x₀,
    convex_achievableSet P μ (isUniformUnit_unifGameUA 4) (indepFun_unifGameUA_W 4)
      (measurable_unifGameUA 4) (measurable_unifGameW 4) (integrable_unifGameW 4) z,
    hqp₀,
    algo1_eps_optimal_canonical P μ (unifGameW_nonneg 4) (measurable_unifGameW 4)
      (integrable_sq_unifGameW 4) (isUniformUnit_unifGameUA 4) (indepFun_unifGameUA_W 4)
      (measurable_unifGameUA 4) hz hqp₀ hε hε1⟩

/-- Joint intended-domain non-vacuity of the `a = 0` simplex characterization (`lemma:4`) and
mirror-descent `O(ε)` rate (`lemma:bregman_a_0`) on `canonicalPartition 0 1 1 1` (`n = 3`). -/
theorem zeroPrivateInfo_md_nonvacuity {ε : ℝ} (hε : 0 < ε) :
    let P := canonicalPartition 0 1 1 1
    let μ := unifGameMeasure 3
    let W := unifGameW 3
    let UA := unifGameUA 3
    let z : P.AB → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let pStar : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
    let T := max 1 (Nat.ceil (1 / ε ^ 2))
    P.A = ∅ ∧ P.B.Nonempty ∧ P.C.Nonempty ∧ P.AB.Nonempty ∧
      achievableSet P μ W UA z = Set.univ ×ˢ probSimplexSet 3 ∧
      pStar ∈ probSimplexSet 3 ∧
      -((2 * (Finset.univ.sup' Finset.univ_nonempty
              (fun j : Fin 3 ↦ |condMeanReward P μ W z j|)) ^ 2 +
            (1 / 2 : ℝ) * ∫ ω, (Finset.univ.sup' Finset.univ_nonempty
              (fun j : Fin 3 ↦ |worstCaseOmega P μ W z j ω|)) ^ 2 ∂μ) / 2 +
          Real.log 3) * ε ≤
        (∫ ω, worstCaseObj P μ W z
          ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T,
            mdTraj (1 / ε) (condMeanReward P μ W z)
              (fun s j ↦ canonicalOmegaSeq P μ W z s j ω) t) ∂(canonicalRolloutMeasure μ)) -
        worstCaseObj P μ W z pStar := by
  intro P μ W UA z pStar T
  have hA : P.A = ∅ := by ext k; simp [P, canonicalPartition_A]
  have hBn : P.B.Nonempty := ⟨0, by simp [P, canonicalPartition_B]⟩
  have hCn : P.C.Nonempty := ⟨1, by simp [P, canonicalPartition_C]⟩
  have hABn : P.AB.Nonempty := ⟨2, by simp [P, canonicalPartition_AB]⟩
  have hz : ∀ k : P.AB, 0 ≤ z k := fun _ ↦ by norm_num
  have hpStar : pStar ∈ probSimplexSet 3 := by
    rw [mem_probSimplexSet_iff, isProbDist_iff]
    exact ⟨fun _ ↦ by norm_num [pStar], by norm_num [pStar, Fin.sum_univ_three]⟩
  have hΩm : Measurable (fun ω ↦ (Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin 3 ↦ |worstCaseOmega P μ W z j ω|)) ^ 2) := by
    have hsup : Measurable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin 3 ↦ |worstCaseOmega P μ W z j ω|)) := by
      convert Finset.measurable_sup' Finset.univ_nonempty
        (f := fun j ω ↦ |worstCaseOmega P μ W z j ω|)
        (fun j _ ↦ continuous_abs.measurable.comp
          (measurable_worstCaseOmega_coord P μ (measurable_unifGameW 3) z j)) using 1
      ext ω; simp [Finset.sup'_apply]
    exact hsup.pow_const 2
  have hΩ2 : Integrable (fun ω ↦ (Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin 3 ↦ |worstCaseOmega P μ W z j ω|)) ^ 2) μ := by
    refine Integrable.of_bound hΩm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    have hbd : ∀ j : Fin 3, |worstCaseOmega P μ W z j ω| ≤ 1 := fun j ↦ by
      rw [worstCaseOmega_def]; split_ifs with h1 h2
      · norm_num
      · rw [abs_of_nonneg (unifGameW_nonneg 3 j ω)]; exact unifGameW_le_one 3 j ω
      · rw [abs_of_nonneg (condMeanReward_nonneg P μ (unifGameW_nonneg 3) hz j)]
        by_cases hjAB : j ∈ P.AB
        · rw [condMeanReward_of_mem_AB _ _ _ _ hjAB]; norm_num [z]
        · rw [condMeanReward_of_notMem_AB _ _ _ _ hjAB]
          exact (integral_mono (integrable_unifGameW 3 j) (integrable_const 1)
            (unifGameW_le_one 3 j)).trans_eq (by simp)
    have hsup_le : Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin 3 ↦ |worstCaseOmega P μ W z j ω|) ≤ 1 :=
      Finset.sup'_le _ _ fun j _ ↦ hbd j
    have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin 3 ↦ |worstCaseOmega P μ W z j ω|) :=
      le_trans (abs_nonneg _)
        (Finset.le_sup' (fun j : Fin 3 ↦ |worstCaseOmega P μ W z j ω|) (Finset.mem_univ 0))
    rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith
  have hT : 0 < T := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hT_ge : 1 / ε ^ 2 ≤ (T : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have hmd := mdTraj_eps_optimal_canonical P μ hA (unifGameW_nonneg 3) (measurable_unifGameW 3)
    (integrable_unifGameW 3) hz hΩ2 hpStar hε one_pos one_pos rfl hT hT_ge
  simp only [mul_one, div_one, one_mul] at hmd
  exact ⟨hA, hBn, hCn, hABn,
    achievableSet_eq_univ_prod_probSimplexSet_of_A_eq_empty P μ hA (isUniformUnit_unifGameUA 3)
      (measurable_unifGameUA 3) (measurable_unifGameW 3) z,
    hpStar, hmd⟩

/-- Joint intended-domain non-vacuity of the `a = 1` continuous-CDF characterization
(`col:3_1`–`col:3_2` and `(P5)`) on `canonicalPartition 1 1 0 0` (`n = 2`) with `W_0 ~ Unif[0, 1)`.
-/
theorem singlePrivateInfo_cdf_nonvacuity :
    let P := canonicalPartition 1 1 0 0
    let μ := unifGameMeasure 2
    let W := unifGameW 2
    let UA := unifGameUA 2
    let z : P.AB → ℝ := fun _ ↦ 0
    let p : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    P.A = {0} ∧ Continuous (cdf (μ.map (W 0))) ∧
      (fun _ ↦ condTailMass μ W 0 (p 0), p) ∈ achievableSet P μ W UA z ∧
      (IsMaxOn
          (fun q ↦ worstCaseObj P μ W z (mergedMoment P (fun _ ↦ condTailMass μ W 0 (q 0)) q))
          (probSimplexSet 2) p ↔
        (fun _ ↦ condTailMass μ W 0 (p 0), p) ∈ achievableSet P μ W UA z ∧
          IsMaxOn (fun qp : (P.A → ℝ) × (Fin 2 → ℝ) ↦
            worstCaseObj P μ W z (mergedMoment P qp.1 qp.2))
            (achievableSet P μ W UA z) (fun _ ↦ condTailMass μ W 0 (p 0), p)) := by
  intro P μ W UA z p
  have hA : P.A = {0} := by
    ext k; fin_cases k <;> simp [P, canonicalPartition_A]
  have hMap : μ.map (W 0) = volume.restrict (Set.Ico (0 : ℝ) 1) :=
    isUniformUnit_iff.mp (isUniformUnit_unifGameCoord 2 0)
  have hProb : IsProbabilityMeasure (μ.map (W 0)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_unifGameW 2 0).aemeasurable).mpr
      inferInstance
  have hNoAtoms : NullSingletonClass (μ.map (W 0)) := ⟨fun x ↦ by
    rw [hMap, Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton⟩
  have hF_cont : Continuous (cdf (μ.map (W 0))) := Measure.continuous_cdf_of_noAtoms (μ.map (W 0))
  have hp : p ∈ probSimplexSet 2 := by
    rw [mem_probSimplexSet_iff, isProbDist_iff]
    exact ⟨fun _ ↦ by norm_num [p], by norm_num [p, Fin.sum_univ_two]⟩
  have hIndep0 : IndepFun UA (W 0) μ := by
    have h := (indepFun_unifGameUA_W 2).comp measurable_id (measurable_pi_apply 0)
    exact h
  exact ⟨hA, hF_cont,
    condTailMass_mem_achievableSet P μ W UA z hA (isUniformUnit_unifGameUA 2) hIndep0
      (measurable_unifGameUA 2) (measurable_unifGameW 2 0) hF_cont hp,
    isMaxOn_worstCaseObj_p5_iff P μ hA (unifGameW_nonneg 2) (measurable_unifGameW 2)
      (integrable_unifGameW 2) (fun _ ↦ le_rfl) (isUniformUnit_unifGameUA 2) hIndep0
      (measurable_unifGameUA 2) hF_cont hp⟩

end Papers.arxiv_2306_08791
