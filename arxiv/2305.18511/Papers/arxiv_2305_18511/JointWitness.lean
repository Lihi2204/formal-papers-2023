module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyra Gan, Esmaeil Keyvanshokooh, Xueqing
   Liu, Susan Murphy, "Contextual Bandits with Budgeted Information Reveal", arXiv:2305.18511
   (v1), https://arxiv.org/abs/2305.18511. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18511.KnownContextRegret
public import Papers.arxiv_2305_18511.PartialContext
public import Papers.arxiv_2305_18511.UnknownContextRegret
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.Independence.CondExp
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Contextual Bandits with Budgeted Information Reveal: Joint Stochastic Witness

This module constructs a genuine filtered infinite-product probability space `(WitnessOmega K,
witnessMeasure p)` supporting i.i.d. contexts `S_t ~ p`, independent uniform reveal couplings
`O_t ~ Bernoulli(o_t)`, and conditionally `1`-sub-Gaussian noise `η_t`, and establishes the
end-to-end joint satisfiability theorem `exists_joint_stochastic_witness` on `nondegenerateBandit`
(`K = 3`, `A = 3`, `d = 2`, `T = 2`, `B = 7`, `W = 1`, `L = 2`, `δ = 1 / 2`, `beta0 = 1`) for all
main bounds of Algorithms 3 and 4 under standard Lean axioms.

## Main declarations
- `WitnessSlot`, `WitnessAtom`, `WitnessOmega`, `witnessMeasure`, `witnessPre`, `witnessCtx`,
  `witnessActAt`, `witnessFiltration`: reusable filtered infinite-product probability space.
- `witnessS`, `witnessU`, `witnessEta`, `coupledReveal`, `coupledReveal_condExp`: i.i.d. context,
  uniform random threshold, Rademacher noise, and coupled reveal Bernoulli processes.
- `alg3Prefix_congr_lt`, `alg3RevealProb_congr_lt`, `alg4Prefix_congr_lt`,
  `alg4RevealProb_congr_lt`: strict causal non-anticipation congruences for Algorithms 3 and 4.
- `witnessAlg3Reveal`, `witnessAlg3Reveal_spec`, `witnessAlg4Reveal`, `witnessAlg4Reveal_spec`:
  general coupled Bernoulli reveal processes and specs for Algorithms 3 and 4.
- `exists_joint_stochastic_witness`: joint satisfiability witness on `nondegenerateBandit`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2305_18511

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix ProbabilityTheory RealInnerProductSpace

/-! ### 1. Filtered Product Probability Space and Coupled Bernoulli Reveals -/

section ProductSpace

/-- Coordinate slot within each round: context arrival, uniform threshold, or reward noise. -/
inductive WitnessSlot where
  | ctx
  | unif
  | noise
  deriving DecidableEq

/-- Non-dependent coordinate sample type `Fin K ⊕ ℝ ⊕ Bool` for the infinite-product space. -/
abbrev WitnessAtom (K : ℕ) : Type := Fin K ⊕ ℝ ⊕ Bool

/-- Infinite-product sample space indexed by round and coordinate slot. -/
abbrev WitnessOmega (K : ℕ) : Type := (ℕ × WitnessSlot) → WitnessAtom K

/-- Finite discrete context measure `∑ k, p_k δ_k` on `Fin K`. -/
noncomputable def witnessCtxMeasure {K : ℕ} (p : Fin K → ℝ) : Measure (Fin K) :=
  Measure.sum fun k : Fin K ↦ ENNReal.ofReal (p k) • Measure.dirac k

lemma isProbabilityMeasure_witnessCtxMeasure {K : ℕ} {p : Fin K → ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) :
    IsProbabilityMeasure (witnessCtxMeasure p) := by
  refine ⟨?_⟩
  rw [witnessCtxMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hp0 k), hp1, ENNReal.ofReal_one]

/-- Uniform probability measure on `(0, 1]` used for coupled Bernoulli reveals. -/
noncomputable def witnessUnifMeasure : Measure ℝ :=
  volume.restrict (Set.Ioc (0 : ℝ) 1)

lemma isProbabilityMeasure_witnessUnifMeasure :
    IsProbabilityMeasure witnessUnifMeasure := by
  refine ⟨?_⟩
  rw [witnessUnifMeasure, Measure.restrict_apply_univ, Real.volume_Ioc]
  simp

/-- Symmetric Rademacher noise measure on `Bool` (`true ↦ 1`, `false ↦ -1`). -/
noncomputable def witnessNoiseMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

lemma isProbabilityMeasure_witnessNoiseMeasure :
    IsProbabilityMeasure witnessNoiseMeasure := by
  refine ⟨?_⟩
  simp only [witnessNoiseMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
    one_div]
  exact ENNReal.inv_two_add_inv_two

/-- Coordinate marginal measure on `WitnessAtom K` for slot `(t, s)`. -/
noncomputable def witnessFactorMeasure {K : ℕ} (p : Fin K → ℝ) :
    ℕ × WitnessSlot → Measure (WitnessAtom K)
  | (_, .ctx) => (witnessCtxMeasure p).map Sum.inl
  | (_, .unif) => witnessUnifMeasure.map (Sum.inr ∘ Sum.inl)
  | (_, .noise) => witnessNoiseMeasure.map (Sum.inr ∘ Sum.inr)

lemma isProbabilityMeasure_witnessFactor {K : ℕ} {p : Fin K → ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) (q : ℕ × WitnessSlot) :
    IsProbabilityMeasure (witnessFactorMeasure p q) := by
  have : IsProbabilityMeasure (witnessCtxMeasure p) :=
    isProbabilityMeasure_witnessCtxMeasure hp0 hp1
  have : IsProbabilityMeasure witnessUnifMeasure := isProbabilityMeasure_witnessUnifMeasure
  have : IsProbabilityMeasure witnessNoiseMeasure := isProbabilityMeasure_witnessNoiseMeasure
  rcases q with ⟨_, s⟩
  cases s
  · refine ⟨by rw [witnessFactorMeasure, Measure.map_apply measurable_inl MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  · refine ⟨by rw [witnessFactorMeasure,
      Measure.map_apply (measurable_inr.comp measurable_inl) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  · refine ⟨by rw [witnessFactorMeasure,
      Measure.map_apply (measurable_inr.comp measurable_inr) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- Product probability measure on `WitnessOmega K` with context marginal `p`. -/
noncomputable def witnessMeasure {K : ℕ} (p : Fin K → ℝ) : Measure (WitnessOmega K) :=
  Measure.infinitePi (witnessFactorMeasure p)

lemma isProbabilityMeasure_witnessMeasure {K : ℕ} {p : Fin K → ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) :
    IsProbabilityMeasure (witnessMeasure p) := by
  have : ∀ q, IsProbabilityMeasure (witnessFactorMeasure p q) :=
    isProbabilityMeasure_witnessFactor hp0 hp1
  rw [witnessMeasure]
  infer_instance

private def decodeCtx {K : ℕ} [NeZero K] : WitnessAtom K → Fin K :=
  Sum.elim id (fun _ ↦ 0)

private def decodeUnif {K : ℕ} : WitnessAtom K → ℝ :=
  Sum.elim (fun _ ↦ 0) (Sum.elim id (fun _ ↦ 0))

private def decodeEta {K : ℕ} : WitnessAtom K → ℝ :=
  Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) (fun b ↦ if b then 1 else -1))

private lemma measurable_decodeCtx {K : ℕ} [NeZero K] :
    Measurable (decodeCtx (K := K)) :=
  measurable_id.sumElim measurable_const

private lemma measurable_decodeUnif {K : ℕ} :
    Measurable (decodeUnif (K := K)) :=
  measurable_const.sumElim (measurable_id.sumElim measurable_const)

private lemma measurable_decodeEta {K : ℕ} :
    Measurable (decodeEta (K := K)) :=
  measurable_const.sumElim (measurable_const.sumElim Measurable.of_discrete)

/-- Context process `S_t` extracted from `WitnessOmega K`. -/
def witnessS {K : ℕ} [NeZero K] (t : ℕ) (ω : WitnessOmega K) : Fin K :=
  decodeCtx (ω (t, .ctx))

/-- Uniform reveal threshold `U_t ∈ (0, 1]` extracted from `WitnessOmega K`. -/
def witnessU {K : ℕ} (t : ℕ) (ω : WitnessOmega K) : ℝ :=
  decodeUnif (ω (t, .unif))

/-- Conditionally `1`-sub-Gaussian symmetric Rademacher noise `η_t` extracted from
`WitnessOmega K`. -/
def witnessEta {K : ℕ} (t : ℕ) (ω : WitnessOmega K) : ℝ :=
  decodeEta (ω (t, .noise))

private def setPre (t : ℕ) : Set (ℕ × WitnessSlot) :=
  {q | q.1 < t}

private def setCtx (t : ℕ) : Set (ℕ × WitnessSlot) :=
  {q | q.1 < t ∨ (q.1 = t ∧ q.2 = .ctx)}

private def setAct (t : ℕ) : Set (ℕ × WitnessSlot) :=
  {q | q.1 < t ∨ (q.1 = t ∧ q.2 ≠ .noise)}

private def witnessCoord {K : ℕ} (q : ℕ × WitnessSlot) (ω : WitnessOmega K) : WitnessAtom K :=
  ω q

/-- Pre-decision `σ`-algebra `ℱ_pre t` generated by all rounds `< t`. -/
@[instance_reducible]
noncomputable def witnessPre (K t : ℕ) : MeasurableSpace (WitnessOmega K) :=
  TauCeti.Probability.blockSigma (witnessCoord (K := K)) (setPre t)

/-- Context-arrival `σ`-algebra `ℱ_ctx t` generated by rounds `< t` and `S_t`. -/
@[instance_reducible]
noncomputable def witnessCtx (K t : ℕ) : MeasurableSpace (WitnessOmega K) :=
  TauCeti.Probability.blockSigma (witnessCoord (K := K)) (setCtx t)

/-- Post-action `σ`-algebra `ℱ_act t` generated by rounds `< t`, `S_t`, and `U_t`. -/
@[instance_reducible]
noncomputable def witnessActAt (K t : ℕ) : MeasurableSpace (WitnessOmega K) :=
  TauCeti.Probability.blockSigma (witnessCoord (K := K)) (setAct t)

lemma witness_pre_le_ctx (K t : ℕ) : witnessPre K t ≤ witnessCtx K t :=
  TauCeti.Probability.blockSigma_mono fun _ h ↦ Or.inl h

lemma witness_ctx_le_act (K t : ℕ) : witnessCtx K t ≤ witnessActAt K t :=
  TauCeti.Probability.blockSigma_mono fun _ h ↦ by
    rcases h with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simp [h2]⟩

lemma witness_act_le_pre_succ (K t : ℕ) : witnessActAt K t ≤ witnessPre K (t + 1) :=
  TauCeti.Probability.blockSigma_mono fun _ h ↦ by
    rcases h with h1 | ⟨h1, _⟩
    · exact Nat.lt_succ_of_lt h1
    · exact h1 ▸ Nat.lt_succ_self t

lemma witness_act_le_top (K t : ℕ) :
    witnessActAt K t ≤ (inferInstance : MeasurableSpace (WitnessOmega K)) :=
  TauCeti.Probability.blockSigma_le (setAct t) fun q _ ↦ measurable_pi_apply q

/-- Action filtration `ℱ_act` on `WitnessOmega K`. -/
noncomputable def witnessFiltration (K : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (WitnessOmega K)) where
  seq := witnessActAt K
  mono' := monotone_nat_of_le_succ fun t ↦
    (witness_act_le_pre_succ K t).trans
      ((witness_pre_le_ctx K (t + 1)).trans (witness_ctx_le_act K _))
  le' := witness_act_le_top K

@[simp]
lemma witnessFiltration_apply (K t : ℕ) : witnessFiltration K t = witnessActAt K t := by
  rfl

lemma witness_ctx_le_filtration (K t : ℕ) : witnessCtx K t ≤ witnessFiltration K t :=
  witness_ctx_le_act K t

lemma witness_filtration_le_pre_succ (K t : ℕ) :
    witnessFiltration K t ≤ witnessPre K (t + 1) :=
  witness_act_le_pre_succ K t

lemma measurable_witnessS {K : ℕ} [NeZero K] (t : ℕ) :
    Measurable[witnessCtx K t] (witnessS (K := K) t) :=
  measurable_decodeCtx.comp (TauCeti.Probability.measurable_blockSigma_of_mem
    (Z := witnessCoord (K := K)) (S := setCtx t) (i := (t, WitnessSlot.ctx))
    (Or.inr ⟨rfl, rfl⟩))

lemma measurable_witnessU {K : ℕ} (t : ℕ) :
    Measurable[witnessActAt K t] (witnessU (K := K) t) :=
  measurable_decodeUnif.comp (TauCeti.Probability.measurable_blockSigma_of_mem
    (Z := witnessCoord (K := K)) (S := setAct t) (i := (t, WitnessSlot.unif))
    (Or.inr ⟨rfl, by intro h; cases h⟩))

lemma measurable_witnessEta {K : ℕ} (t : ℕ) :
    Measurable[witnessPre K (t + 1)] (witnessEta (K := K) t) :=
  measurable_decodeEta.comp (TauCeti.Probability.measurable_blockSigma_of_mem
    (Z := witnessCoord (K := K)) (S := setPre (t + 1)) (i := (t, WitnessSlot.noise))
    (Nat.lt_succ_self t))

lemma iIndepFun_witnessS {K : ℕ} [NeZero K] {p : Fin K → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hp1 : ∑ k, p k = 1) :
    iIndepFun (witnessS (K := K)) (witnessMeasure p) := by
  have : ∀ q, IsProbabilityMeasure (witnessFactorMeasure p q) :=
    isProbabilityMeasure_witnessFactor hp0 hp1
  have hZ : iIndepFun (fun t : ℕ ↦ fun ω : WitnessOmega K ↦ ω (t, WitnessSlot.ctx))
      (witnessMeasure p) :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (witnessFactorMeasure p)).precomp
      (g := fun t : ℕ ↦ (t, WitnessSlot.ctx)) fun _ _ h ↦ (Prod.mk.inj h).1
  exact hZ.comp (fun _ ↦ decodeCtx) fun _ ↦ measurable_decodeCtx

lemma measureReal_witnessS_eq {K : ℕ} [NeZero K] {p : Fin K → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hp1 : ∑ k, p k = 1) (t : ℕ) (k : Fin K) :
    (witnessMeasure p).real {ω | witnessS t ω = k} = p k := by
  have : ∀ q, IsProbabilityMeasure (witnessFactorMeasure p q) :=
    isProbabilityMeasure_witnessFactor hp0 hp1
  have hmap : (witnessMeasure p).map (witnessS (K := K) t) = witnessCtxMeasure p := by
    rw [show witnessS (K := K) t =
          decodeCtx ∘ (fun ω : WitnessOmega K ↦ ω (t, WitnessSlot.ctx)) from rfl,
      ← Measure.map_map measurable_decodeCtx (measurable_pi_apply (t, WitnessSlot.ctx)),
      witnessMeasure, Measure.infinitePi_map_eval (witnessFactorMeasure p) (t, WitnessSlot.ctx),
      witnessFactorMeasure, Measure.map_map measurable_decodeCtx measurable_inl]
    simp [decodeCtx]
  have hm : Measurable (witnessS (K := K) t) :=
    measurable_decodeCtx.comp (measurable_pi_apply (t, WitnessSlot.ctx))
  have hset : {ω : WitnessOmega K | witnessS t ω = k} = witnessS t ⁻¹' {k} := rfl
  rw [measureReal_def, hset, ← Measure.map_apply hm (measurableSet_singleton k), hmap,
    witnessCtxMeasure, Measure.sum_apply _ (measurableSet_singleton k), tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton k),
    Set.indicator_singleton]
  rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj]) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  simp [ENNReal.toReal_ofReal (hp0 k)]

lemma ae_witnessU_mem_Ioc {K : ℕ} {p : Fin K → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1)
    (t : ℕ) :
    ∀ᵐ ω ∂witnessMeasure p, witnessU t ω ∈ Set.Ioc (0 : ℝ) 1 := by
  have : ∀ q, IsProbabilityMeasure (witnessFactorMeasure p q) :=
    isProbabilityMeasure_witnessFactor hp0 hp1
  have hm : Measurable (witnessU (K := K) t) :=
    measurable_decodeUnif.comp (measurable_pi_apply (t, WitnessSlot.unif))
  have hmap : (witnessMeasure p).map (witnessU (K := K) t) = witnessUnifMeasure := by
    rw [show witnessU (K := K) t =
          decodeUnif ∘ (fun ω : WitnessOmega K ↦ ω (t, WitnessSlot.unif)) from rfl,
      ← Measure.map_map measurable_decodeUnif (measurable_pi_apply (t, WitnessSlot.unif)),
      witnessMeasure, Measure.infinitePi_map_eval (witnessFactorMeasure p) (t, WitnessSlot.unif),
      witnessFactorMeasure,
      Measure.map_map measurable_decodeUnif (measurable_inr.comp measurable_inl)]
    simp [decodeUnif, Function.comp_def]
  rw [ae_iff]
  have hpre : {ω : WitnessOmega K | witnessU t ω ∉ Set.Ioc (0 : ℝ) 1} =
      witnessU t ⁻¹' (Set.Ioc (0 : ℝ) 1)ᶜ := rfl
  rw [hpre, ← Measure.map_apply hm measurableSet_Ioc.compl, hmap, witnessUnifMeasure,
    Measure.restrict_apply measurableSet_Ioc.compl]
  simp

private lemma indep_witnessU_ctx {K : ℕ} {p : Fin K → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hp1 : ∑ k, p k = 1) (t : ℕ) :
    Indep (MeasurableSpace.comap (witnessU (K := K) t) inferInstance) (witnessCtx K t)
      (witnessMeasure p) := by
  have : ∀ q, IsProbabilityMeasure (witnessFactorMeasure p q) :=
    isProbabilityMeasure_witnessFactor hp0 hp1
  have hdisj : Disjoint {(t, WitnessSlot.unif)} (setCtx t) := by
    rw [Set.disjoint_singleton_left]
    rintro (h | ⟨_, h⟩)
    · exact Nat.lt_irrefl t h
    · cases h
  have hind := TauCeti.Probability.indep_blockSigma_of_disjoint
    (TauCeti.Probability.iIndepFun_eval_infinitePi (witnessFactorMeasure p))
    (fun q ↦ measurable_pi_apply q) hdisj
  have hU_le : MeasurableSpace.comap (witnessU (K := K) t) inferInstance ≤
      TauCeti.Probability.blockSigma (witnessCoord (K := K)) {(t, WitnessSlot.unif)} :=
    Measurable.comap_le (measurable_decodeUnif.comp
      (TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := witnessCoord (K := K)) (S := {(t, WitnessSlot.unif)}) (i := (t, WitnessSlot.unif))
        rfl))
  exact indep_of_indep_of_le_left hind hU_le

private lemma indep_witnessEta_act {K : ℕ} {p : Fin K → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hp1 : ∑ k, p k = 1) (t : ℕ) :
    Indep (MeasurableSpace.comap (witnessEta (K := K) t) inferInstance) (witnessActAt K t)
      (witnessMeasure p) := by
  have : ∀ q, IsProbabilityMeasure (witnessFactorMeasure p q) :=
    isProbabilityMeasure_witnessFactor hp0 hp1
  have hdisj : Disjoint {(t, WitnessSlot.noise)} (setAct t) := by
    rw [Set.disjoint_singleton_left]
    rintro (h | ⟨_, h⟩)
    · exact Nat.lt_irrefl t h
    · exact h rfl
  have hind := TauCeti.Probability.indep_blockSigma_of_disjoint
    (TauCeti.Probability.iIndepFun_eval_infinitePi (witnessFactorMeasure p))
    (fun q ↦ measurable_pi_apply q) hdisj
  have hE_le : MeasurableSpace.comap (witnessEta (K := K) t) inferInstance ≤
      TauCeti.Probability.blockSigma (witnessCoord (K := K)) {(t, WitnessSlot.noise)} :=
    Measurable.comap_le (measurable_decodeEta.comp
      (TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := witnessCoord (K := K)) (S := {(t, WitnessSlot.noise)}) (i := (t, WitnessSlot.noise))
        rfl))
  exact indep_of_indep_of_le_left hind hE_le

lemma isCondSubgaussianSeq_witnessEta {K : ℕ} {p : Fin K → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hp1 : ∑ k, p k = 1) :
    IsCondSubgaussian (witnessFiltration K) (witnessMeasure p) (witnessEta (K := K)) 1 := by
  have : ∀ q, IsProbabilityMeasure (witnessFactorMeasure p q) :=
    isProbabilityMeasure_witnessFactor hp0 hp1
  have : IsProbabilityMeasure (witnessMeasure p) := isProbabilityMeasure_witnessMeasure hp0 hp1
  rw [isCondSubgaussian_iff]
  intro k
  refine ⟨(measurable_witnessEta k).mono
      ((witness_pre_le_ctx K (k + 1)).trans (witness_ctx_le_act K (k + 1))) le_rfl,
    fun α ↦ ⟨?_, ?_⟩⟩
  · have hmeas : Measurable (fun ω : WitnessOmega K ↦ Real.exp (α * witnessEta k ω)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul
        (measurable_decodeEta.comp (measurable_pi_apply (k, WitnessSlot.noise))))
    refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.exp |α|) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    rcases h : ω (k, WitnessSlot.noise) with _ | _ | b
    · simp [witnessEta, decodeEta, h]
    · simp [witnessEta, decodeEta, h]
    · cases b
      · simp [witnessEta, decodeEta, h, neg_le_abs]
      · simp [witnessEta, decodeEta, h, le_abs_self]
  · have hmeas_exp : StronglyMeasurable[MeasurableSpace.comap (witnessEta (K := K) k) inferInstance]
        (fun ω ↦ Real.exp (α * witnessEta k ω)) :=
      ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).comp
        (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have hE_meas : Measurable (witnessEta (K := K) k) :=
      measurable_decodeEta.comp (measurable_pi_apply (k, WitnessSlot.noise))
    have hce := condExp_indep_eq hE_meas.comap_le (witness_act_le_top K k) hmeas_exp
      (indep_witnessEta_act hp0 hp1 k)
    have hmap : (witnessMeasure p).map (fun ω : WitnessOmega K ↦ ω (k, WitnessSlot.noise)) =
        witnessNoiseMeasure.map (Sum.inr ∘ Sum.inr) := by
      rw [witnessMeasure,
        Measure.infinitePi_map_eval (witnessFactorMeasure p) (k, WitnessSlot.noise),
        witnessFactorMeasure]
    have hint_eq : ∫ ω, Real.exp (α * witnessEta k ω) ∂witnessMeasure p = Real.cosh α := by
      have hm_f : Measurable (fun x : WitnessAtom K ↦ Real.exp (α * decodeEta x)) :=
        Real.continuous_exp.measurable.comp (measurable_const.mul measurable_decodeEta)
      have heq1 : ∫ ω, Real.exp (α * witnessEta k ω) ∂witnessMeasure p =
          ∫ x, Real.exp (α * decodeEta x) ∂((witnessMeasure p).map
            fun ω : WitnessOmega K ↦ ω (k, WitnessSlot.noise)) :=
        (integral_map (μ := witnessMeasure p)
          (φ := fun ω : WitnessOmega K ↦ ω (k, WitnessSlot.noise))
          (f := fun x : WitnessAtom K ↦ Real.exp (α * decodeEta x))
          (measurable_pi_apply (k, WitnessSlot.noise)).aemeasurable
          hm_f.aestronglyMeasurable).symm
      rw [heq1, hmap, integral_map (measurable_inr.comp measurable_inr).aemeasurable
        hm_f.aestronglyMeasurable]
      simp only [Function.comp_def, decodeEta, Sum.elim_inr]
      rw [witnessNoiseMeasure, integral_add_measure, integral_smul_measure, integral_smul_measure]
      · simp [Real.cosh_eq]
        ring
      · exact (integrable_dirac (by simp)).smul_measure (by simp)
      · exact (integrable_dirac (by simp)).smul_measure (by simp)
    filter_upwards [hce] with ω hω
    change (witnessMeasure p)[fun ω ↦ Real.exp (α * witnessEta k ω) | witnessActAt K k] ω ≤ _
    rw [hω, hint_eq]
    simpa using Real.cosh_le_exp_half_sq α

/-- Coupled binary reveal sequence `O_t = 𝟙{U_t ≤ stepProb(O_{< t}, t)}` on `WitnessOmega K`. -/
noncomputable def coupledReveal {K : ℕ}
    (stepProb : (ℕ → WitnessOmega K → ℝ) → ℕ → WitnessOmega K → ℝ) :
    ℕ → WitnessOmega K → ℝ
  | 0, ω => if witnessU 0 ω ≤ stepProb (fun _ _ ↦ 0) 0 ω then 1 else 0
  | t + 1, ω =>
      let prev := fun k ω' ↦ if k < t + 1 then coupledReveal stepProb k ω' else 0
      if witnessU (t + 1) ω ≤ stepProb prev (t + 1) ω then 1 else 0

lemma coupledReveal_bin {K : ℕ}
    (stepProb : (ℕ → WitnessOmega K → ℝ) → ℕ → WitnessOmega K → ℝ)
    (t : ℕ) (ω : WitnessOmega K) :
    coupledReveal stepProb t ω = 0 ∨ coupledReveal stepProb t ω = 1 := by
  cases t <;> rw [coupledReveal] <;> split_ifs <;> simp

lemma coupledReveal_measurable_cond {K : ℕ}
    (stepProb : (ℕ → WitnessOmega K → ℝ) → ℕ → WitnessOmega K → ℝ)
    (h_congr : ∀ O₁ O₂ t ω, (∀ k < t, O₁ k ω = O₂ k ω) → stepProb O₁ t ω = stepProb O₂ t ω)
    (h_meas : ∀ O t, (∀ k < t, Measurable[witnessActAt K k] (O k)) →
      Measurable[witnessCtx K t] (stepProb O t)) :
    (∀ t, Measurable[witnessActAt K t] (coupledReveal stepProb t)) ∧
      (∀ t ω, coupledReveal stepProb t ω =
        if witnessU t ω ≤ stepProb (coupledReveal stepProb) t ω then 1 else 0) := by
  have hrec : ∀ t, Measurable[witnessActAt K t] (coupledReveal stepProb t) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      cases t with
      | zero =>
        have hfun : coupledReveal stepProb 0 = fun ω ↦
            if witnessU 0 ω ≤ stepProb (fun _ _ ↦ 0) 0 ω then (1 : ℝ) else 0 :=
          funext fun ω ↦ by rw [coupledReveal]
        rw [hfun]
        have hp : Measurable[witnessCtx K 0] (stepProb (fun _ _ ↦ 0) 0) :=
          h_meas _ 0 fun _ hk ↦ absurd hk (Nat.not_lt_zero _)
        exact Measurable.ite
          (measurableSet_le (measurable_witnessU 0) (hp.mono (witness_ctx_le_act K 0) le_rfl))
          measurable_const measurable_const
      | succ t =>
        let prev : ℕ → WitnessOmega K → ℝ := fun k ω' ↦
          if k < t + 1 then coupledReveal stepProb k ω' else 0
        have hfun : coupledReveal stepProb (t + 1) = fun ω ↦
            if witnessU (t + 1) ω ≤ stepProb prev (t + 1) ω then (1 : ℝ) else 0 :=
          funext fun ω ↦ by rw [coupledReveal]
        rw [hfun]
        have hp : Measurable[witnessCtx K (t + 1)] (stepProb prev (t + 1)) :=
          h_meas prev (t + 1) fun k hk ↦ by
            have hpk : prev k = coupledReveal stepProb k := funext fun ω' ↦ by
              dsimp only [prev]; split_ifs; rfl
            rw [hpk]
            exact ih k hk
        exact Measurable.ite
          (measurableSet_le (measurable_witnessU (t + 1))
            (hp.mono (witness_ctx_le_act K (t + 1)) le_rfl))
          measurable_const measurable_const
  refine ⟨hrec, fun t ω ↦ ?_⟩
  cases t with
  | zero =>
    rw [coupledReveal,
      h_congr (fun _ _ ↦ 0) (coupledReveal stepProb) 0 ω fun _ hk ↦ absurd hk (Nat.not_lt_zero _)]
  | succ t =>
    rw [coupledReveal,
      h_congr (fun k ω' ↦ if k < t + 1 then coupledReveal stepProb k ω' else 0)
        (coupledReveal stepProb) (t + 1) ω fun k hk ↦ by simp [hk]]

lemma coupledReveal_condExp {K : ℕ} {p : Fin K → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1)
    (stepProb : (ℕ → WitnessOmega K → ℝ) → ℕ → WitnessOmega K → ℝ)
    (h_congr : ∀ O₁ O₂ t ω, (∀ k < t, O₁ k ω = O₂ k ω) → stepProb O₁ t ω = stepProb O₂ t ω)
    (h_meas : ∀ O t, (∀ k < t, Measurable[witnessActAt K k] (O k)) →
      Measurable[witnessCtx K t] (stepProb O t))
    (h_prob : ∀ t ω, stepProb (coupledReveal stepProb) t ω ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) :
    (witnessMeasure p)[coupledReveal stepProb t | witnessCtx K t] =ᵐ[witnessMeasure p]
      stepProb (coupledReveal stepProb) t := by
  have : ∀ q, IsProbabilityMeasure (witnessFactorMeasure p q) :=
    isProbabilityMeasure_witnessFactor hp0 hp1
  have : IsProbabilityMeasure (witnessMeasure p) := isProbabilityMeasure_witnessMeasure hp0 hp1
  obtain ⟨hm_rec, heq⟩ := coupledReveal_measurable_cond stepProb h_congr h_meas
  let q : WitnessOmega K → ℝ := stepProb (coupledReveal stepProb) t
  have hq_meas : Measurable[witnessCtx K t] q :=
    h_meas (coupledReveal stepProb) t fun k _ ↦ hm_rec k
  let f : ℝ × ℝ → ℝ := fun xy ↦ if xy.2 ≤ xy.1 then 1 else 0
  have hf_meas : StronglyMeasurable f :=
    (Measurable.ite (measurableSet_le measurable_snd measurable_fst) measurable_const
      measurable_const).stronglyMeasurable
  have hctx_le : witnessCtx K t ≤ (inferInstance : MeasurableSpace (WitnessOmega K)) :=
    (witness_ctx_le_act K t).trans (witness_act_le_top K t)
  have hU_meas : Measurable (witnessU (K := K) t) :=
    measurable_decodeUnif.comp (measurable_pi_apply (t, WitnessSlot.unif))
  have hO_eq : coupledReveal stepProb t = fun ω ↦ f (q ω, witnessU t ω) :=
    funext fun ω ↦ heq t ω
  have hint : Integrable (fun ω ↦ f (q ω, witnessU t ω)) (witnessMeasure p) := by
    have hm_comp : Measurable (fun ω ↦ f (q ω, witnessU t ω)) := by
      rw [← hO_eq]
      exact (hm_rec t).mono (witness_act_le_top K t) le_rfl
    refine Integrable.of_bound hm_comp.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    dsimp only [f]
    split_ifs <;> simp
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hctx_le hq_meas hU_meas (indep_witnessU_ctx hp0 hp1 t) hf_meas hint
  have hmap : (witnessMeasure p).map (witnessU (K := K) t) = witnessUnifMeasure := by
    rw [show witnessU (K := K) t =
          decodeUnif ∘ (fun ω : WitnessOmega K ↦ ω (t, WitnessSlot.unif)) from rfl,
      ← Measure.map_map measurable_decodeUnif (measurable_pi_apply (t, WitnessSlot.unif)),
      witnessMeasure, Measure.infinitePi_map_eval (witnessFactorMeasure p) (t, WitnessSlot.unif),
      witnessFactorMeasure,
      Measure.map_map measurable_decodeUnif (measurable_inr.comp measurable_inl)]
    simp [decodeUnif, Function.comp_def]
  have hint_unif : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ∫ u, f (r, u) ∂witnessUnifMeasure = r := fun r hr ↦ by
    have hset : (fun u : ℝ ↦ f (r, u)) = Set.indicator (Set.Iic r) (fun _ ↦ (1 : ℝ)) := by
      ext u
      simp [f, Set.indicator_apply]
    have hinter : Set.Iic r ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 r := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hr.2⟩⟩
    rw [hset, witnessUnifMeasure, integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, hinter, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hr.1), sub_zero]
  filter_upwards [hce] with ω hω
  rw [hO_eq]
  refine hω.trans ?_
  rw [hmap]
  exact hint_unif (q ω) (h_prob t ω)

end ProductSpace

/-! ### 2. Strict Causal Non-Anticipation Congruences -/

section CausalCongruence

lemma alg3Prefix_congr_lt {Ω : Type*} {K A d : ℕ} [NeZero A]
    (M : LinearContextualBandit K A d) (B W δ : ℝ) (beta0 : ℕ → ℝ) (S : ℕ → Ω → Fin K)
    (O₁ O₂ : ℕ → Ω → ℝ) (η : ℕ → Ω → ℝ) :
    ∀ t ω, (∀ k < t, O₁ k ω = O₂ k ω) →
      alg3Prefix M B W δ beta0 S O₁ η t ω = alg3Prefix M B W δ beta0 S O₂ η t ω
  | 0, _, _ => by simp [alg3Prefix_zero]
  | t + 1, ω, h => by
    have ih := alg3Prefix_congr_lt M B W δ beta0 S O₁ O₂ η t ω fun k hk ↦ h k (Nat.lt_succ_of_lt hk)
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [alg3Prefix_succ_fst, alg3Action_def, alg3TildePrimePair_def, alg3HatPair_def,
        alg3TildeV_def, alg3TildeThetaBar_def, alg3TildeRadius_def, alg3HatV_def,
        alg3HatThetaBar_def, alg3HatRadius_def, ih, h t (Nat.lt_succ_self t)]
    · simp only [alg3Prefix_succ_pd, alg3PDStep_def, alg3TildePair_def, alg3HatPair_def,
        alg3TildePrimePair_def, alg3TildeV_def, alg3TildeThetaBar_def, alg3TildeRadius_def,
        alg3HatV_def, alg3HatThetaBar_def, alg3HatRadius_def, ih]
    · simp only [alg3Prefix_succ_lastIdx, h t (Nat.lt_succ_self t), ih]

lemma alg3RevealProb_congr_lt {Ω : Type*} {K A d : ℕ} [NeZero A]
    (M : LinearContextualBandit K A d) (B W δ : ℝ) (beta0 : ℕ → ℝ) (S : ℕ → Ω → Fin K)
    (O₁ O₂ : ℕ → Ω → ℝ) (η : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) (h : ∀ k < t, O₁ k ω = O₂ k ω) :
    alg3RevealProb M B W δ beta0 S O₁ η t ω = alg3RevealProb M B W δ beta0 S O₂ η t ω := by
  have hpre := alg3Prefix_congr_lt M B W δ beta0 S O₁ O₂ η t ω h
  simp only [alg3RevealProb_def, alg3PDStep_def, alg3TildePair_def, alg3HatPair_def,
    alg3TildePrimePair_def, alg3TildeV_def, alg3TildeThetaBar_def, alg3TildeRadius_def,
    alg3HatV_def, alg3HatThetaBar_def, alg3HatRadius_def, hpre]

lemma alg4Prefix_congr_lt {Ω : Type*} {K A d : ℕ} [NeZero K] [NeZero A]
    (M : LinearContextualBandit K A d) (T : ℕ) (B W δ : ℝ) (beta0 : ℕ → ℝ) (S : ℕ → Ω → Fin K)
    (O₁ O₂ : ℕ → Ω → ℝ) (η : ℕ → Ω → ℝ) :
    ∀ t ω, (∀ k < t, O₁ k ω = O₂ k ω) →
      alg4Prefix M T B W δ beta0 S O₁ η t ω = alg4Prefix M T B W δ beta0 S O₂ η t ω
  | 0, _, _ => by simp [alg4Prefix_zero]
  | t + 1, ω, h => by
    have ih := alg4Prefix_congr_lt M T B W δ beta0 S O₁ O₂ η t ω
      fun k hk ↦ h k (Nat.lt_succ_of_lt hk)
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [alg4Prefix_succ_fst, alg4Action_def, alg4TildePrimePair_def, alg4HatTuple_def,
        alg4TildeV_def, alg4TildeThetaBar_def, alg4TildeRadius_def, alg4HatV_def,
        alg4HatThetaBar_def, alg4HatRadius_def, alg4HatPHat_def, alg4HatZeta_def,
        ih, h t (Nat.lt_succ_self t)]
    · simp only [alg4Prefix_succ_pd, alg4PDStep_def, alg4TildeTuple_def, alg4HatTuple_def,
        alg4TildePrimePair_def, alg4TildeV_def, alg4TildeThetaBar_def, alg4TildeRadius_def,
        alg4HatV_def, alg4HatThetaBar_def, alg4HatRadius_def, alg4HatPHat_def, alg4HatZeta_def, ih]
    · simp only [alg4Prefix_succ_lastIdx, h t (Nat.lt_succ_self t), ih]

lemma alg4RevealProb_congr_lt {Ω : Type*} {K A d : ℕ} [NeZero K] [NeZero A]
    (M : LinearContextualBandit K A d) (T : ℕ) (B W δ : ℝ) (beta0 : ℕ → ℝ) (S : ℕ → Ω → Fin K)
    (O₁ O₂ : ℕ → Ω → ℝ) (η : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) (h : ∀ k < t, O₁ k ω = O₂ k ω) :
    alg4RevealProb M T B W δ beta0 S O₁ η t ω = alg4RevealProb M T B W δ beta0 S O₂ η t ω := by
  have hpre := alg4Prefix_congr_lt M T B W δ beta0 S O₁ O₂ η t ω h
  simp only [alg4RevealProb_def, alg4PDStep_def, alg4TildeTuple_def, alg4HatTuple_def,
    alg4TildePrimePair_def, alg4TildeV_def, alg4TildeThetaBar_def, alg4TildeRadius_def,
    alg4HatV_def, alg4HatThetaBar_def, alg4HatRadius_def, alg4HatPHat_def, alg4HatZeta_def, hpre]

end CausalCongruence

/-! ### 3. Shared Witness Helpers and General Coupled Reveal Processes -/

section WitnessHelpers

lemma ucbBestAction_fin_two {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (thetaBar : EuclideanSpace ℝ (Fin d)) (r : ℝ) (v : Fin 2 → EuclideanSpace ℝ (Fin d)) :
    ucbBestAction V thetaBar r v =
      if ucbIndex V thetaBar r v 0 < ucbIndex V thetaBar r v 1 then 1 else 0 := by
  classical
  rw [ucbBestAction_def, Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_zero]
  simp

lemma sup'_fin_two (f : Fin 2 → ℝ) :
    (Finset.univ.sup' Finset.univ_nonempty f) = max (f 0) (f 1) := by
  refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ ?_) ?_
  · fin_cases a
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1))

lemma finset_min'_singleton_eq {S : Finset ℝ} (hS : S.Nonempty) {c : ℝ}
    (hs : S = {c}) : S.min' hS = c := by
  subst hs
  simp

lemma integral_comp_witnessS_zero {K : ℕ} [NeZero K] {p : Fin K → ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) (f : Fin K → ℝ) :
    ∫ ω, f (witnessS 0 ω) ∂witnessMeasure p = ∑ k : Fin K, p k * f k := by
  have : ∀ q, IsProbabilityMeasure (witnessFactorMeasure p q) :=
    isProbabilityMeasure_witnessFactor hp0 hp1
  have : IsProbabilityMeasure (witnessMeasure p) := isProbabilityMeasure_witnessMeasure hp0 hp1
  have hmS : Measurable (witnessS (K := K) 0) :=
    (measurable_witnessS 0).mono ((witness_ctx_le_act K 0).trans (witness_act_le_top K 0)) le_rfl
  have hfn : (fun ω : WitnessOmega K ↦ f (witnessS 0 ω)) = fun ω ↦
      ∑ k : Fin K, {ω : WitnessOmega K | witnessS 0 ω = k}.indicator (fun _ ↦ f k) ω := by
    ext ω
    simp [Set.indicator_apply]
  have hint : ∀ k : Fin K,
      Integrable ({ω : WitnessOmega K | witnessS 0 ω = k}.indicator fun _ ↦ f k)
        (witnessMeasure p) := fun k ↦
    (integrable_const (f k)).indicator (hmS (measurableSet_singleton k))
  rw [hfn, integral_finsetSum _ fun k _ ↦ hint k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmeas : MeasurableSet {ω : WitnessOmega K | witnessS 0 ω = k} :=
    hmS (measurableSet_singleton k)
  rw [integral_indicator hmeas, setIntegral_const, smul_eq_mul,
    measureReal_witnessS_eq hp0 hp1 0 k]

lemma inv_diagonal_of_ne_zero {d : ℕ} {D : Fin d → ℝ} (hD : ∀ i, D i ≠ 0) :
    (Matrix.diagonal D)⁻¹ = Matrix.diagonal fun i ↦ (D i)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i
  exact mul_inv_cancel₀ (hD i)

lemma quadNormSq_diagonal {d : ℕ} (D : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.quadNormSq (Matrix.diagonal D) v = ∑ i : Fin d, D i * v i ^ 2 := by
  rw [Matrix.quadNormSq_def, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  change v.ofLp i * (D i * v.ofLp i) = D i * v i ^ 2
  ring

lemma zeroEta_isCondSubgaussianSeq {K : ℕ} {p : Fin K → ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) :
    IsCondSubgaussian (witnessFiltration K) (witnessMeasure p) (fun _ _ ↦ 0) 1 := by
  have : ∀ q, IsProbabilityMeasure (witnessFactorMeasure p q) :=
    isProbabilityMeasure_witnessFactor hp0 hp1
  have : IsProbabilityMeasure (witnessMeasure p) := isProbabilityMeasure_witnessMeasure hp0 hp1
  rw [isCondSubgaussian_iff]
  intro k
  refine ⟨measurable_const, fun α ↦ ⟨integrable_const _, ?_⟩⟩
  simp only [mul_zero, Real.exp_zero]
  rw [condExp_const ((witnessFiltration K).le k) (1 : ℝ)]
  filter_upwards with ω
  exact Real.one_le_exp (by positivity)

lemma linearBandit_clairvoyant_one_eq_uStar {K A d : ℕ}
    (M : LinearContextualBandit K A d) (s : Fin 1 → Fin K) {B : ℝ} (hB : 1 ≤ B) :
    clairvoyantRewardOptVal M 1 B s = max (M.uStar (s 0)) M.vStar := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  refine le_antisymm ?_ ?_
  · refine clairvoyantRewardOptVal_le M hB0 fun o ho ↦ ?_
    rw [clairvoyantRewardObj_eq_sum, Fin.sum_univ_one]
    have ho01 := ho.1 0
    have h1 : o 0 * M.uStar (s 0) + (1 - o 0) * M.vStar ≤
        o 0 * max (M.uStar (s 0)) M.vStar + (1 - o 0) * max (M.uStar (s 0)) M.vStar :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ho01.1)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr ho01.2))
    linarith
  · rcases le_total M.vStar (M.uStar (s 0)) with hv | hv
    · rw [max_eq_left hv]
      have ho : IsClairvoyantFeasible 1 B (fun _ ↦ 1) :=
        ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, by simpa using hB⟩
      have hge := clairvoyantRewardObj_le_clairvoyantRewardOptVal M ho (s := s)
      simpa [clairvoyantRewardObj_eq_sum] using hge
    · rw [max_eq_right hv]
      have ho := isClairvoyantFeasible_zero_of_nonneg (T := 1) hB0
      have hge := clairvoyantRewardObj_le_clairvoyantRewardOptVal M ho (s := s)
      simpa [clairvoyantRewardObj_eq_sum] using hge

lemma linearBandit_clairvoyant_le_one {K A d T : ℕ} [NeZero A]
    (M : LinearContextualBandit K A d)
    (hReward : ∀ k a, inner ℝ M.thetaStar (M.phi k a) ∈ Set.Icc (0 : ℝ) 1)
    (s : Fin T → Fin K) (B : ℝ) (hB : 0 ≤ B) :
    clairvoyantRewardOptVal M T B s ≤ (T : ℝ) := by
  refine clairvoyantRewardOptVal_le M hB fun o ho ↦ ?_
  rw [clairvoyantRewardObj_eq_sum]
  calc ∑ t : Fin T, (o t * M.uStar (s t) + (1 - o t) * M.vStar)
      ≤ ∑ _ : Fin T, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ by
        have ho01 := ho.1 t
        have hu := M.uStar_mem_Icc_of_unit_rewards hReward (s t)
        have hv := M.vStar_mem_Icc_of_unit_rewards hReward
        nlinarith [ho01.1, ho01.2, hu.1, hu.2, hv.1, hv.2]
    _ = T := by simp

end WitnessHelpers

section WitnessCoupledReveals

/-- Coupled Bernoulli reveal sequence for Algorithm 3 on `WitnessOmega K`. -/
noncomputable def witnessAlg3Reveal {K A d : ℕ} [NeZero K] [NeZero A]
    (M : LinearContextualBandit K A d) (B W δ : ℝ) (beta0 : ℕ → ℝ)
    (η : ℕ → WitnessOmega K → ℝ) : ℕ → WitnessOmega K → ℝ :=
  coupledReveal fun O t ω ↦ alg3RevealProb M B W δ beta0 witnessS O η t ω

/-- Adaptedness, threshold representation, binarity, and conditional-expectation specification for
`witnessAlg3Reveal`. -/
lemma witnessAlg3Reveal_spec {K A d : ℕ} [NeZero K] [NeZero A]
    (M : LinearContextualBandit K A d) (B : ℝ) (hB : 0 < B) (W δ : ℝ)
    {beta0 : ℕ → ℝ} (hβ : ∀ t, 0 ≤ beta0 t) {η : ℕ → WitnessOmega K → ℝ}
    (hη : ∀ t, Measurable[witnessPre K (t + 1)] (η t)) :
    let O := witnessAlg3Reveal M B W δ beta0 η
    (∀ t, Measurable[witnessFiltration K t] (O t)) ∧
      (∀ t ω, O t ω =
        if witnessU t ω ≤ alg3RevealProb M B W δ beta0 witnessS O η t ω then 1 else 0) ∧
      (∀ t ω, O t ω = 0 ∨ O t ω = 1) ∧
      (∀ t, (witnessMeasure M.pStar)[O t | witnessCtx K t] =ᵐ[witnessMeasure M.pStar]
        alg3RevealProb M B W δ beta0 witnessS O η t) := by
  let sp : (ℕ → WitnessOmega K → ℝ) → ℕ → WitnessOmega K → ℝ := fun O t ω ↦
    alg3RevealProb M B W δ beta0 witnessS O η t ω
  have hc : ∀ O₁ O₂ t ω, (∀ k < t, O₁ k ω = O₂ k ω) → sp O₁ t ω = sp O₂ t ω :=
    fun O₁ O₂ t ω h ↦ alg3RevealProb_congr_lt M B W δ beta0 witnessS O₁ O₂ η t ω h
  have hm : ∀ O t, (∀ k < t, Measurable[witnessActAt K k] (O k)) →
      Measurable[witnessCtx K t] (sp O t) := by
    intro O t hO
    let O' : ℕ → WitnessOmega K → ℝ := fun k ω ↦ if k < t then O k ω else 0
    have hO' : ∀ k, Measurable[witnessFiltration K k] (O' k) := fun k ↦ by
      rw [witnessFiltration_apply]; dsimp only [O']; split_ifs with hk
      · exact hO k hk
      · exact measurable_const
    rw [show sp O t = sp O' t from funext fun ω ↦ hc O O' t ω fun k hk ↦ by simp [O', hk]]
    exact (alg3_measurable (witness_pre_le_ctx K) (witness_ctx_le_filtration K)
      (witness_filtration_le_pre_succ K) M B W δ beta0 measurable_witnessS hO' hη t
      ).2.2.2.2.2.2.2.2.2.1
  have hmc := coupledReveal_measurable_cond sp hc hm
  exact ⟨fun t ↦ by rw [witnessFiltration_apply]; exact hmc.1 t, hmc.2, coupledReveal_bin sp,
    coupledReveal_condExp M.pStar_nonneg M.pStar_sum_one sp hc hm fun t ω ↦
      ⟨(alg3Prefix_pd_invariants M hB W δ hβ witnessS _ η t ω).2.2.2.1,
       (alg3Prefix_pd_invariants M hB W δ hβ witnessS _ η t ω).2.2.2.2.1⟩⟩

/-- Coupled Bernoulli reveal sequence for Algorithm 4 on `WitnessOmega K`. -/
noncomputable def witnessAlg4Reveal {K A d : ℕ} [NeZero K] [NeZero A]
    (M : LinearContextualBandit K A d) (T : ℕ) (B W δ : ℝ) (beta0 : ℕ → ℝ)
    (η : ℕ → WitnessOmega K → ℝ) : ℕ → WitnessOmega K → ℝ :=
  coupledReveal fun O t ω ↦ alg4RevealProb M T B W δ beta0 witnessS O η t ω

/-- Adaptedness, threshold representation, binarity, and conditional-expectation specification for
`witnessAlg4Reveal`. -/
lemma witnessAlg4Reveal_spec {K A d : ℕ} [NeZero K] [NeZero A]
    (M : LinearContextualBandit K A d) (T : ℕ) (B : ℝ) (hB : 0 < B) (W δ : ℝ)
    {beta0 : ℕ → ℝ} (hβ : ∀ t, 0 ≤ beta0 t) {η : ℕ → WitnessOmega K → ℝ}
    (hη : ∀ t, Measurable[witnessPre K (t + 1)] (η t)) :
    let O := witnessAlg4Reveal M T B W δ beta0 η
    (∀ t, Measurable[witnessFiltration K t] (O t)) ∧
      (∀ t ω, O t ω =
        if witnessU t ω ≤ alg4RevealProb M T B W δ beta0 witnessS O η t ω then 1 else 0) ∧
      (∀ t ω, O t ω = 0 ∨ O t ω = 1) ∧
      (∀ t, (witnessMeasure M.pStar)[O t | witnessCtx K t] =ᵐ[witnessMeasure M.pStar]
        alg4RevealProb M T B W δ beta0 witnessS O η t) := by
  let sp : (ℕ → WitnessOmega K → ℝ) → ℕ → WitnessOmega K → ℝ := fun O t ω ↦
    alg4RevealProb M T B W δ beta0 witnessS O η t ω
  have hc : ∀ O₁ O₂ t ω, (∀ k < t, O₁ k ω = O₂ k ω) → sp O₁ t ω = sp O₂ t ω :=
    fun O₁ O₂ t ω h ↦ alg4RevealProb_congr_lt M T B W δ beta0 witnessS O₁ O₂ η t ω h
  have hm : ∀ O t, (∀ k < t, Measurable[witnessActAt K k] (O k)) →
      Measurable[witnessCtx K t] (sp O t) := by
    intro O t hO
    let O' : ℕ → WitnessOmega K → ℝ := fun k ω ↦ if k < t then O k ω else 0
    have hO' : ∀ k, Measurable[witnessFiltration K k] (O' k) := fun k ↦ by
      rw [witnessFiltration_apply]; dsimp only [O']; split_ifs with hk
      · exact hO k hk
      · exact measurable_const
    rw [show sp O t = sp O' t from funext fun ω ↦ hc O O' t ω fun k hk ↦ by simp [O', hk]]
    exact (alg4_measurable (witness_pre_le_ctx K) (witness_ctx_le_filtration K)
      (witness_filtration_le_pre_succ K) M T B W δ beta0 measurable_witnessS hO' hη t
      ).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmc := coupledReveal_measurable_cond sp hc hm
  exact ⟨fun t ↦ by rw [witnessFiltration_apply]; exact hmc.1 t, hmc.2, coupledReveal_bin sp,
    coupledReveal_condExp M.pStar_nonneg M.pStar_sum_one sp hc hm fun t ω ↦
      ⟨(alg4Prefix_pd_invariants M T hB W δ hβ witnessS _ η t ω).2.2.2.1,
       (alg4Prefix_pd_invariants M T hB W δ hβ witnessS _ η t ω).2.2.2.2.1⟩⟩

end WitnessCoupledReveals

/-! ### 4. Joint Stochastic Non-Vacuity Witness on `nondegenerateBandit` -/

section JointStochasticWitness

/-- End-to-end joint stochastic non-vacuity witness on `nondegenerateBandit` (`K = 3, A = 3, d = 2`)
with horizon `T = 2`, reveal budget `B = 7 > 2 |A|`, `W = 1`, `L = 2`, `δ = 1 / 2`, and
`beta0 = fun _ ↦ 1`: constructs a genuine filtered infinite-product probability space supporting
i.i.d. contexts `S_t ~ p^*`, conditionally `1`-sub-Gaussian noise `η_t`, and coupled Bernoulli
reveal processes `O₃, O₄` jointly instantiating all main concentration, bandit learning loss,
and regret theorems of Algorithms 3 and 4. -/
theorem exists_joint_stochastic_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ_pre ℱ_ctx : ℕ → MeasurableSpace Ω)
      (ℱ_act : Filtration ℕ mΩ) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : ℕ → Ω → Fin 3) (O₃ O₄ η : ℕ → Ω → ℝ),
      (∀ t, ℱ_pre t ≤ ℱ_ctx t) ∧
      (∀ t, ℱ_ctx t ≤ ℱ_act t) ∧
      (∀ t, ℱ_act t ≤ ℱ_pre (t + 1)) ∧
      (∀ t, Measurable[ℱ_ctx t] (S t)) ∧
      iIndepFun S P ∧
      (∀ t k, P.real {ω | S t ω = k} = nondegenerateBandit.pStar k) ∧
      (∀ t, Measurable[ℱ_pre (t + 1)] (η t)) ∧
      IsCondSubgaussian ℱ_act P η 1 ∧
      (∀ t, Measurable[ℱ_act t] (O₃ t)) ∧
      (∀ t ω, O₃ t ω = 0 ∨ O₃ t ω = 1) ∧
      (∀ t, P[O₃ t | ℱ_ctx t] =ᵐ[P]
        alg3RevealProb nondegenerateBandit 7 1 (1 / 2) (fun _ ↦ 1) S O₃ η t) ∧
      (∀ t, Measurable[ℱ_act t] (O₄ t)) ∧
      (∀ t ω, O₄ t ω = 0 ∨ O₄ t ω = 1) ∧
      (∀ t, P[O₄ t | ℱ_ctx t] =ᵐ[P]
        alg4RevealProb nondegenerateBandit 2 7 1 (1 / 2) (fun _ ↦ 1) S O₄ η t) ∧
      P.real (alg3GoodEvent nondegenerateBandit 2 7 1 (1 / 2) (fun _ ↦ 1) S O₃ η)ᶜ ≤ 1 / 2 ∧
      ∫ ω, alg3BanditLoss nondegenerateBandit 2 7 1 (1 / 2) (fun _ ↦ 1) S O₃ η ω ∂P ≤
        Real.sqrt (8 * 2 * 2 * alg3Gamma 2 2 1 2 (1 / 2) ^ 2 *
          Real.log (((2 : ℝ) + 2 * 1 ^ 2 * 2 ^ 2) / 2)) +
        1 * ∑ t : Fin 2, ∫ ω, alg3BetaFinal nondegenerateBandit 7 1 (1 / 2)
          (fun _ ↦ 1) S O₃ η t.1 ω ∂P +
        2 * alg3Gamma 2 2 1 2 (1 / 2) *
          ∫ ω, alg3CovariateMismatch nondegenerateBandit 2 7 1 (1 / 2) (fun _ ↦ 1) S O₃ η ω ∂P +
        (2 : ℝ) * (1 / 2) ∧
      ∫ ω, alg3Regret nondegenerateBandit 2 7 1 (1 / 2) (fun _ ↦ 1) S O₃ η ω ∂P ≤
        Real.sqrt (8 * 2 * 2 * alg3Gamma 2 2 1 2 (1 / 2) ^ 2 *
          Real.log (((2 : ℝ) + 2 * 1 ^ 2 * 2 ^ 2) / 2)) +
        1 * ∑ t : Fin 2, ∫ ω, alg3BetaFinal nondegenerateBandit 7 1 (1 / 2)
          (fun _ ↦ 1) S O₃ η t.1 ω ∂P +
        2 * alg3Gamma 2 2 1 2 (1 / 2) *
          ∫ ω, alg3CovariateMismatch nondegenerateBandit 2 7 1 (1 / 2) (fun _ ↦ 1) S O₃ η ω ∂P +
        (2 : ℝ) * (1 / 2) +
        (1 - nondegenerateBandit.etaMinPos * (1 - 1 / (1 + 1 / (7 : ℝ)) ^ (7 : ℝ))) *
          ∫ ω, clairvoyantRewardOptVal nondegenerateBandit 2 7 (fun t ↦ S t.1 ω) ∂P +
        ∫ ω, (alg2AuxValue nondegenerateBandit 2 7 1 (1 / 2) (fun _ ↦ 1) S O₃ η ω -
          alg3AuxValue nondegenerateBandit 2 S O₃ ω) ∂P ∧
      P.real (alg4GoodEvent nondegenerateBandit 2 7 1 (1 / 2) (fun _ ↦ 1) S O₄ η)ᶜ ≤
        3 * (1 / 2) ∧
      ∫ ω, alg4BanditLoss nondegenerateBandit 2 7 1 (1 / 2) (fun _ ↦ 1) S O₄ η ω ∂P ≤
        Real.sqrt (8 * 2 * 2 * alg3Gamma 2 2 1 2 (1 / 2) ^ 2 *
          Real.log (((2 : ℝ) + 2 * 1 ^ 2 * 2 ^ 2) / 2)) +
        1 * ∑ t : Fin 2, ∫ ω, alg4BetaFinal nondegenerateBandit 2 7 1 (1 / 2)
          (fun _ ↦ 1) S O₄ η t.1 ω ∂P +
        2 * alg3Gamma 2 2 1 2 (1 / 2) *
          ∫ ω, alg4CovariateMismatch nondegenerateBandit 2 7 1 (1 / 2) (fun _ ↦ 1) S O₄ η ω ∂P +
        (6 + 4 * alg3Gamma 2 2 1 2 (1 / 2)) * 1 * 2 *
          ∫ ω, alg4ZetaSum nondegenerateBandit 2 (1 / 2) S ω ∂P +
        3 * (1 + 2 * 1 * 2) * 2 * (1 / 2) := by
  let p := nondegenerateBandit.pStar
  have hp0 : ∀ k, 0 ≤ p k := nondegenerateBandit.pStar_nonneg
  have hp1 : ∑ k, p k = 1 := nondegenerateBandit.pStar_sum_one
  let P : Measure (WitnessOmega 3) := witnessMeasure p
  have : IsProbabilityMeasure P := isProbabilityMeasure_witnessMeasure hp0 hp1
  let O₃ := witnessAlg3Reveal nondegenerateBandit 7 1 (1 / 2) (fun _ ↦ 1) witnessEta
  let O₄ := witnessAlg4Reveal nondegenerateBandit 2 7 1 (1 / 2) (fun _ ↦ 1) witnessEta
  obtain ⟨hO3_m, _, hO3_bin, hO3_cond⟩ := witnessAlg3Reveal_spec nondegenerateBandit 7
    (by norm_num) 1 (1 / 2) (fun _ ↦ zero_le_one) measurable_witnessEta
  obtain ⟨hO4_m, _, hO4_bin, hO4_cond⟩ := witnessAlg4Reveal_spec nondegenerateBandit 2 7
    (by norm_num) 1 (1 / 2) (fun _ ↦ zero_le_one) measurable_witnessEta
  have hS_ind := iIndepFun_witnessS hp0 hp1
  have hS_dist := measureReal_witnessS_eq hp0 hp1
  have hη_sub := isCondSubgaussianSeq_witnessEta hp0 hp1
  refine ⟨WitnessOmega 3, inferInstance, witnessPre 3, witnessCtx 3, witnessFiltration 3, P,
    inferInstance, witnessS, O₃, O₄, witnessEta, witness_pre_le_ctx 3, witness_ctx_le_act 3,
    witness_act_le_pre_succ 3, measurable_witnessS, hS_ind, hS_dist, measurable_witnessEta, hη_sub,
    hO3_m, hO3_bin, hO3_cond, hO4_m, hO4_bin, hO4_cond, ?_, ?_, ?_, ?_, ?_⟩
  · exact alg3_good_event_compl_le nondegenerateBandit 2 7 1 (1 / 2) (fun _ ↦ 1) witnessS O₃
      witnessEta (witness_pre_le_ctx 3) (witness_ctx_le_act 3) (witness_act_le_pre_succ 3)
      measurable_witnessS hO3_m measurable_witnessEta hη_sub one_pos (by norm_num)
      nondegenerateBandit_norm_theta_le
  · exact alg3_bandit_learning_loss_le (witness_pre_le_ctx 3) (witness_ctx_le_act 3)
      (witness_act_le_pre_succ 3) nondegenerateBandit 2 (by norm_num) 1 2 (1 / 2)
      (fun _ ↦ zero_le_one) measurable_witnessS hO3_m measurable_witnessEta hη_sub hO3_bin
      hO3_cond one_pos (by norm_num) nondegenerateBandit_norm_theta_le
      nondegenerateBandit_norm_phi_le nondegenerateBandit_reward_mem_Icc
  · exact alg3_regret_le nondegenerateBandit 2 7 1 (1 / 2) (fun _ ↦ 1) witnessS O₃ witnessEta
      (witness_pre_le_ctx 3) (witness_ctx_le_act 3) (witness_act_le_pre_succ 3) (by norm_num)
      (fun _ ↦ zero_le_one) measurable_witnessS hO3_m measurable_witnessEta hη_sub hO3_bin
      hO3_cond one_pos (by norm_num) nondegenerateBandit_norm_theta_le
      nondegenerateBandit_norm_phi_le nondegenerateBandit_reward_mem_Icc
  · exact alg4_good_event_compl_le (witness_pre_le_ctx 3) (witness_ctx_le_act 3)
      (witness_act_le_pre_succ 3) nondegenerateBandit 7 1 (1 / 2) (fun _ ↦ 1)
      measurable_witnessS hO4_m measurable_witnessEta hη_sub hS_ind hS_dist one_pos
      (by norm_num) (by norm_num) nondegenerateBandit_norm_theta_le
  · exact alg4_bandit_context_learning_loss_le (witness_pre_le_ctx 3) (witness_ctx_le_act 3)
      (witness_act_le_pre_succ 3) nondegenerateBandit (by norm_num) one_pos (by norm_num)
      (by norm_num) (fun _ ↦ zero_le_one) measurable_witnessS hO4_m measurable_witnessEta hη_sub
      hS_ind hS_dist hO4_bin hO4_cond nondegenerateBandit_norm_theta_le
      nondegenerateBandit_norm_phi_le nondegenerateBandit_reward_mem_Icc

end JointStochasticWitness

end Papers.arxiv_2305_18511

end
