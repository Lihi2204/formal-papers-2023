module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naren Sarayu Manoj, Nathan Srebro,
   "Interpolation Learning With Minimum Description Length", arXiv:2302.07263 (v1),
   https://arxiv.org/abs/2302.07263v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2302_07263.InfoTheoryBounds
public import Papers.arxiv_2302_07263.LearningSetup
public import Papers.arxiv_2302_07263.OracleLanguage

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Asymmetric-Noise Counterexample Model for Corollary

Constructs the asymmetric-noise source distribution `asymmetricNoiseSource` and Bayes-optimal
program `erratum_firstBitProg` satisfying every literal hypothesis of Corollary
(`paper_results.tex:72`, `arXiv:2302.07263v1`), including label consistency, subexponential
quenched prefix length, and conditional independence `Y ⟂ X | h★(X)`.

## Main declarations
* `erratum_uniformSeq`, `asymmetricNoiseSource`, `erratum_firstBitProg`
* `erratum_nonAtomicMarginal_asymmetricNoiseSource`, `erratum_labelConsistent_asymmetricNoiseSource`
* `erratum_popError_firstBitProg`, `erratum_isBayesPredictor_firstBitProg`
* `erratum_condFactorization_asymmetricNoiseSource`, `erratum_condIndepFun_asymmetricNoiseSource`
* `erratum_integrable_logb_disambigPrefixLen`, `erratum_tendsto_logb_quenchedPrefixLen_div`

## Source correspondence
`paper_results.tex` (, lines 72–74,
`arXiv:2302.07263v1`).

## Formalization Notes
* `paper_results.tex` (, lines 72–74): `asymmetricNoiseSource` satisfies
  `Y ⟂ X | h★(X)` while having input-dependent flip noise (`0` on `X₀ = 0`, `1/4` on `X₀ = 1`).
-/

public section

namespace Papers.arxiv_2302_07263

open Computability InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

section ErratumAsymmetricModel

/-- Uniform i.i.d. `Ber(1/2)` product measure on infinite bit-streams `ℕ → Bool`. -/
noncomputable def erratum_uniformSeq : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩

lemma erratum_uniformSeq_def : erratum_uniformSeq = Measure.infinitePi fun _ : ℕ ↦
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ := by rfl

/-- `erratum_uniformSeq` is a probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasureErratumUniformSeq :
    IsProbabilityMeasure erratum_uniformSeq := by rw [erratum_uniformSeq_def]; infer_instance

/-- Asymmetric-noise distribution on `(ℕ → Bool) × Bool` (`paper_results.tex:72`,
`arXiv:2302.07263v1`): `X ~ Ber(1/2)^⊗ℕ`, `Y = 0` when `X₀ = 0`, and `Y ~ Ber(3/4)` when
`X₀ = 1`. -/
noncomputable def asymmetricNoiseSource : Measure ((ℕ → Bool) × Bool) :=
  (erratum_uniformSeq.prod
    (ProbabilityTheory.bernoulliMeasure true false ⟨3 / 4, by norm_num⟩)).map
    (fun p ↦ (p.1, p.1 0 && p.2))

lemma asymmetricNoiseSource_def :
    asymmetricNoiseSource =
      (erratum_uniformSeq.prod
        (ProbabilityTheory.bernoulliMeasure true false ⟨3 / 4, by norm_num⟩)).map
        (fun p ↦ (p.1, p.1 0 && p.2)) := by rfl

private lemma erratum_m_bit0 : Measurable fun x : ℕ → Bool ↦ x 0 := measurable_pi_apply 0

/-- Measurability of `{x : ℕ → Bool | x 0 = b}`. -/
lemma erratum_mset_bit0 (b : Bool) : MeasurableSet {x : ℕ → Bool | x 0 = b} :=
  erratum_m_bit0 (measurableSet_singleton b)

/-- Measurability of `{xy : (ℕ → Bool) × Bool | xy.1 0 = b}`. -/
lemma erratum_mset_xy0 (b : Bool) : MeasurableSet {xy : (ℕ → Bool) × Bool | xy.1 0 = b} :=
  (erratum_m_bit0.comp measurable_fst) (measurableSet_singleton b)

private lemma measurable_asymmetricMap :
    Measurable fun p : (ℕ → Bool) × Bool ↦ (p.1, p.1 0 && p.2) :=
  measurable_fst.prodMk <| (Measurable.of_discrete (α := Bool × Bool) (f := fun q ↦
    q.1 && q.2)).comp ((erratum_m_bit0.comp measurable_fst).prodMk measurable_snd)

/-- `asymmetricNoiseSource` is a probability measure on `(ℕ → Bool) × Bool`. -/
instance instIsProbabilityMeasureAsymmetricNoiseSource :
    IsProbabilityMeasure asymmetricNoiseSource :=
  ⟨by rw [asymmetricNoiseSource_def, Measure.map_apply measurable_asymmetricMap MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

private lemma fst_asymmetricNoiseSource : asymmetricNoiseSource.fst = erratum_uniformSeq := by
  rw [Measure.fst, asymmetricNoiseSource_def,
    Measure.map_map measurable_fst measurable_asymmetricMap]; exact Measure.fst_prod

/-- Total valid oracle program reading and returning the first input bit `x 0`. -/
noncomputable def erratum_firstBitProg : List Bool :=
  encodeCompactProg (ofComputablePrefixFn (Primrec.list_head?.to_comp.comp Computable.snd)) []

lemma erratum_firstBitProg_def : erratum_firstBitProg =
    encodeCompactProg (ofComputablePrefixFn (Primrec.list_head?.to_comp.comp Computable.snd)) [] :=
  by rfl

/-- `erratum_firstBitProg` halts with `Part.some (x 0)` on every oracle `x : ℕ → Bool`. -/
theorem erratum_evalOracleProg_firstBitProg (x : ℕ → Bool) :
    evalOracleProg erratum_firstBitProg x = Part.some (x 0) := by
  rw [erratum_firstBitProg_def, evalOracleProg_encodeCompactProg_ofComputablePrefixFn,
    Part.eq_some_iff]
  have hdom : (Nat.rfindOpt fun s ↦ (prefixBits s x).head?).Dom :=
    Nat.rfindOpt_dom.mpr ⟨1, x 0, by simp [prefixBits_def]⟩
  refine ⟨hdom, ?_⟩
  rcases Nat.rfindOpt_spec (Part.get_mem hdom) with ⟨_ | k, hs⟩
  · simp [prefixBits_def] at hs
  · exact Option.some.inj (hs.symm.trans (by simp [prefixBits_def]))

/-- `erratum_firstBitProg` is a total valid oracle program. -/
theorem erratum_isTotalProg_firstBitProg : IsTotalProg erratum_firstBitProg :=
  ⟨by rw [erratum_firstBitProg_def]; exact encodeCompactProg_mem_validOracleProg _ _,
    fun x ↦ by rw [erratum_evalOracleProg_firstBitProg x]; trivial⟩

/-- Boolean evaluation of `erratum_firstBitProg` equals `x 0` on every input `x`. -/
@[simp] theorem erratum_evalProgBool_firstBitProg (x : ℕ → Bool) :
    evalProgBool erratum_firstBitProg x = x 0 :=
  evalProgBool_eq_some (erratum_evalOracleProg_firstBitProg x)

private lemma bernoulliMeasure_singleton_eq {p : ℝ} (hp : p ∈ Icc 0 1) (y : Bool) :
    (ProbabilityTheory.bernoulliMeasure true false ⟨p, hp⟩) {y} =
      ENNReal.ofReal (if y then p else 1 - p) := by
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  cases y <;> [rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false)
      Bool.false_ne_true.symm rfl];
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl
      Bool.false_ne_true]] <;> simp

private lemma erratum_uniformSeq_cylinder {k : ℕ} (v : Fin k → Bool) :
    erratum_uniformSeq {x : ℕ → Bool | ∀ j : Fin k, x j = v j} = (1 / 2 : ℝ≥0∞) ^ k := by
  let t : ℕ → Set Bool := fun n ↦ if h : n < k then {v ⟨n, h⟩} else univ
  rw [show {x : ℕ → Bool | ∀ j : Fin k, x j = v j} = Set.pi (Finset.range k) t by
      ext x; simp only [mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range, t]
      exact ⟨fun hx n hn ↦ by simpa [hn] using hx ⟨n, hn⟩,
        fun hx ⟨n, hn⟩ ↦ by simpa [hn] using hx n hn⟩,
    erratum_uniformSeq_def, Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete]
  have hfac : ∀ n ∈ Finset.range k,
      (ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩) (t n) = 1 / 2 :=
    fun n hn ↦ by
      dsimp only [t]; rw [dite_eq_left_of_eq_true (eq_true (Finset.mem_range.mp hn)),
        bernoulliMeasure_singleton_eq]
      cases v ⟨n, Finset.mem_range.mp hn⟩ <;> norm_num [ENNReal.ofReal_div_of_pos]
  rw [Finset.prod_congr rfl hfac, Finset.prod_const, Finset.card_range]

/-- Probability `1 / 2` of the first bit under `erratum_uniformSeq`. -/
lemma erratum_uniformSeq_bit0 (b : Bool) :
    erratum_uniformSeq {x : ℕ → Bool | x 0 = b} = 1 / 2 ∧
      erratum_uniformSeq.real {x : ℕ → Bool | x 0 = b} = 1 / 2 := by
  have hm : erratum_uniformSeq {x : ℕ → Bool | x 0 = b} = 1 / 2 := by
    rw [show {x : ℕ → Bool | x 0 = b} = {x | ∀ j : Fin 1, x j = b} by ext; simp,
      erratum_uniformSeq_cylinder (fun _ : Fin 1 ↦ b), pow_one]
  exact ⟨hm, by rw [Measure.real, hm]; norm_num⟩

private lemma mset_prefixBits_eq (k : ℕ) :
    MeasurableSet {q : (ℕ → Bool) × (ℕ → Bool) | prefixBits k q.1 = prefixBits k q.2} := by
  have mp : Measurable fun x : ℕ → Bool ↦ prefixBits k x :=
    (show (fun x : ℕ → Bool ↦ prefixBits k x) = fun x ↦ List.ofFn fun i : Fin k ↦ x i from
      funext fun x ↦ prefixBits_def k x) ▸ (Measurable.of_discrete (α := Fin k → Bool)
        (f := List.ofFn)).comp (measurable_pi_iff.2 fun i : Fin k ↦ measurable_pi_apply i.1)
  exact ((mp.comp measurable_fst).prodMk (mp.comp measurable_snd))
    (MeasurableSet.of_discrete (s := {p : List Bool × List Bool | p.1 = p.2}))

private lemma prod_uniformSeq_prefixBits_eq (k : ℕ) :
    (erratum_uniformSeq.prod erratum_uniformSeq)
      {q : (ℕ → Bool) × (ℕ → Bool) | prefixBits k q.1 = prefixBits k q.2} = (1 / 2 : ℝ≥0∞) ^ k := by
  rw [Measure.prod_apply (mset_prefixBits_eq k)]
  simp_rw [preimage_ofPred_eq, fun x : ℕ → Bool ↦ show erratum_uniformSeq
      {y | prefixBits k x = prefixBits k y} = (1 / 2 : ℝ≥0∞) ^ k by
    rw [show {y : ℕ → Bool | prefixBits k x = prefixBits k y} = {y | ∀ i : Fin k, y i = x i} by
      ext y; simp [prefixBits_def, List.ofFn_inj, funext_iff, eq_comm]]
    exact erratum_uniformSeq_cylinder fun i : Fin k ↦ x i]; simp

/-- The input marginal of `asymmetricNoiseSource` is non-atomic. -/
theorem erratum_nonAtomicMarginal_asymmetricNoiseSource :
    NonAtomicMarginal asymmetricNoiseSource := by
  rw [nonAtomicMarginal_iff, fst_asymmetricNoiseSource]
  refine le_antisymm (ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (1 / 2 : ℝ≥0∞) < 1)) (Filter.Eventually.of_forall fun k ↦
    (measure_mono fun q (hq : q ∈ {q : (ℕ → Bool) × (ℕ → Bool) | q.1 = q.2}) ↦
      show prefixBits k q.1 = prefixBits k q.2 by rw [mem_ofPred_eq.mp hq]).trans_eq
      (prod_uniformSeq_prefixBits_eq k))) bot_le

/-- `asymmetricNoiseSource` is label-consistent. -/
theorem erratum_labelConsistent_asymmetricNoiseSource :
    LabelConsistent asymmetricNoiseSource :=
  erratum_nonAtomicMarginal_asymmetricNoiseSource.labelConsistent

/-- Joint event probability formula under `asymmetricNoiseSource`. -/
lemma erratum_asymmetric_apply {E : Set (ℕ → Bool)} (hE : MeasurableSet E) (b y : Bool) :
    asymmetricNoiseSource {xy : (ℕ → Bool) × Bool | xy.1 0 = b ∧ xy.1 ∈ E ∧ xy.2 = y} =
      erratum_uniformSeq ({x | x 0 = b} ∩ E) *
        (if b = false then (if y = false then 1 else 0)
         else (if y = true then (3 : ℝ≥0∞) / 4 else 1 / 4)) := by
  let η : Measure Bool := ProbabilityTheory.bernoulliMeasure true false ⟨3 / 4, by norm_num⟩
  have hpre : (fun p : (ℕ → Bool) × Bool ↦ (p.1, p.1 0 && p.2)) ⁻¹'
      {xy | xy.1 0 = b ∧ xy.1 ∈ E ∧ xy.2 = y} = ({x | x 0 = b} ∩ E) ×ˢ {z : Bool | (b && z) = y} :=
    Set.ext fun ⟨x, z⟩ ↦ by
      simp only [mem_preimage, mem_ofPred_eq, mem_prod, mem_inter_iff]
      exact ⟨fun ⟨h0, hE', hz⟩ ↦ ⟨⟨h0, hE'⟩, h0 ▸ hz⟩,
        fun ⟨⟨h0, hE'⟩, hz⟩ ↦ ⟨h0, hE', h0.symm ▸ hz⟩⟩
  have hmeas : MeasurableSet {xy : (ℕ → Bool) × Bool | xy.1 0 = b ∧ xy.1 ∈ E ∧ xy.2 = y} := by
    rw [show {xy : (ℕ → Bool) × Bool | xy.1 0 = b ∧ xy.1 ∈ E ∧ xy.2 = y} =
      {xy | xy.1 0 = b} ∩ (Prod.fst ⁻¹' E ∩ Prod.snd ⁻¹' {y}) by ext ⟨x, z⟩; simp]
    exact (erratum_mset_xy0 b).inter ((measurable_fst hE).inter
      (measurable_snd (measurableSet_singleton y)))
  rw [asymmetricNoiseSource_def]; change Measure.map _ (erratum_uniformSeq.prod η) _ = _
  rw [Measure.map_apply measurable_asymmetricMap hmeas, hpre, Measure.prod_prod]; congr 1
  cases b <;> cases y <;> [
    rw [show {z : Bool | (false && z) = false} = univ by ext; simp, measure_univ];
    rw [show {z : Bool | (false && z) = true} = ∅ by ext; simp, measure_empty];
    (rw [show {z : Bool | (true && z) = false} = {false} by ext; simp];
      exact (bernoulliMeasure_singleton_eq (p := 3 / 4) (by norm_num) false).trans (by
        norm_num [ENNReal.ofReal_div_of_pos]));
    (rw [show {z : Bool | (true && z) = true} = {true} by ext; simp];
      exact (bernoulliMeasure_singleton_eq (p := 3 / 4) (by norm_num) true).trans (by
        norm_num [ENNReal.ofReal_div_of_pos]))] <;> simp

/-- Real-valued joint event probability formula under `asymmetricNoiseSource`. -/
lemma erratum_asymmetric_real {E : Set (ℕ → Bool)} (hE : MeasurableSet E) (b y : Bool) :
    asymmetricNoiseSource.real {xy : (ℕ → Bool) × Bool | xy.1 0 = b ∧ xy.1 ∈ E ∧ xy.2 = y} =
      erratum_uniformSeq.real ({x | x 0 = b} ∩ E) *
        (if b = false then (if y = false then 1 else 0)
         else (if y = true then (3 : ℝ) / 4 else 1 / 4)) := by
  rw [Measure.real, erratum_asymmetric_apply hE b y, ENNReal.toReal_mul]
  congr 1; cases b <;> cases y <;> norm_num

/-- Real-valued marginal probability of `(X₀, Y) = (b, y)` under `asymmetricNoiseSource`. -/
lemma erratum_asymmetric_real_univ (b y : Bool) :
    asymmetricNoiseSource.real {xy : (ℕ → Bool) × Bool | xy.1 0 = b ∧ xy.2 = y} =
      (1 / 2 : ℝ) * (if b = false then (if y = false then 1 else 0)
         else (if y = true then (3 : ℝ) / 4 else 1 / 4)) := by
  have h := erratum_asymmetric_real MeasurableSet.univ b y
  rw [inter_univ, (erratum_uniformSeq_bit0 b).2] at h; simpa using h

/-- Real-valued marginal probability of `X₀ = b` under `asymmetricNoiseSource`. -/
lemma erratum_asymmetric_real_x0 (b : Bool) :
    asymmetricNoiseSource.real {xy : (ℕ → Bool) × Bool | xy.1 0 = b} = 1 / 2 := by
  rw [show {xy : (ℕ → Bool) × Bool | xy.1 0 = b} = Prod.fst ⁻¹' {x | x 0 = b} from rfl,
    Measure.real, ← Measure.map_apply measurable_fst (erratum_mset_bit0 b),
    show asymmetricNoiseSource.map Prod.fst = asymmetricNoiseSource.fst from rfl,
    fst_asymmetricNoiseSource, ← Measure.real_def, (erratum_uniformSeq_bit0 b).2]

/-- Partition of `{x | x 0 = b}` by the value of a measurable Boolean function `f x`. -/
lemma erratum_split_bit (b : Bool) {f : (ℕ → Bool) → Bool} (hf : Measurable f) :
    erratum_uniformSeq.real {x : ℕ → Bool | x 0 = b ∧ f x = false} +
      erratum_uniformSeq.real {x : ℕ → Bool | x 0 = b ∧ f x = true} = 1 / 2 := by
  have hdisj : Disjoint {x : ℕ → Bool | x 0 = b ∧ f x = false} {x | x 0 = b ∧ f x = true} :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ by
      simp only [mem_ofPred_eq] at h1 h2; exact Bool.false_ne_true (h1.2.symm.trans h2.2)
  rw [← measureReal_union hdisj ((erratum_mset_bit0 b).inter (hf (measurableSet_singleton true))),
    show {x : ℕ → Bool | x 0 = b ∧ f x = false} ∪ {x | x 0 = b ∧ f x = true} = {x | x 0 = b} by
      ext x; cases h : f x <;> simp [h], (erratum_uniformSeq_bit0 b).2]

/-- Population error formula for measurable predictors under `asymmetricNoiseSource`. -/
lemma erratum_popErrorFn {f : (ℕ → Bool) → Bool} (hf : Measurable f) :
    popErrorFn asymmetricNoiseSource f =
      erratum_uniformSeq.real {x | x 0 = false ∧ f x = true} +
        (1 / 2 : ℝ) * erratum_uniformSeq.real {x | x 0 = true ∧ f x = false} + 1 / 8 := by
  let S (b f0 y : Bool) : Set ((ℕ → Bool) × Bool) :=
    {xy | xy.1 0 = b ∧ xy.1 ∈ {x | f x = f0} ∧ xy.2 = y}
  have hS (b f0 y : Bool) : MeasurableSet (S b f0 y) := by
    rw [show S b f0 y = {xy | xy.1 0 = b} ∩ (Prod.fst ⁻¹' {x | f x = f0} ∩ Prod.snd ⁻¹' {y}) by
      ext ⟨x, z⟩; simp [S]]
    exact (erratum_mset_xy0 b).inter ((measurable_fst (hf (measurableSet_singleton f0))).inter
      (measurable_snd (measurableSet_singleton y)))
  have hSr (b f0 y : Bool) : asymmetricNoiseSource.real (S b f0 y) =
      erratum_uniformSeq.real {x | x 0 = b ∧ f x = f0} *
        (if b = false then (if y = false then 1 else 0)
         else (if y = true then (3 : ℝ) / 4 else 1 / 4)) :=
    erratum_asymmetric_real (hf (measurableSet_singleton f0)) b y
  have hd12 : Disjoint (S false true false ∪ S true false true) (S true true false) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ by
      rcases h1 with h | h <;> simp_all [S]
  have hd3 : Disjoint ((S false true false ∪ S true false true) ∪ S true true false)
      (S false false true) := Set.disjoint_left.2 fun _ h1 h2 ↦ by
    rcases h1 with (h | h) | h <;> simp_all [S]
  have hd0 : Disjoint (S false true false) (S true false true) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ by
      simp only [S, mem_ofPred_eq] at h1 h2; exact Bool.false_ne_true (h1.1.symm.trans h2.1)
  rw [popErrorFn_def, show {xy : (ℕ → Bool) × Bool | f xy.1 ≠ xy.2} =
      ((S false true false ∪ S true false true) ∪ S true true false) ∪ S false false true by
      ext ⟨x, y⟩; simp only [S, mem_ofPred_eq, mem_union]
      cases hx : x 0 <;> cases hf0 : f x <;> cases hy : y <;> simp_all,
    measureReal_union hd3 (hS _ _ _), measureReal_union hd12 (hS _ _ _),
    measureReal_union hd0 (hS _ _ _), hSr, hSr, hSr, hSr]
  norm_num; linarith [erratum_split_bit true hf]

/-- `erratum_firstBitProg` has population error `1 / 8 < 1 / 2` under `asymmetricNoiseSource`. -/
theorem erratum_popError_firstBitProg :
    popError asymmetricNoiseSource erratum_firstBitProg = 1 / 8 := by
  rw [popError_def, erratum_popErrorFn (measurable_evalProgBool _)]
  simp only [erratum_evalProgBool_firstBitProg]
  rw [show {x : ℕ → Bool | x 0 = false ∧ x 0 = true} = ∅ by ext; simp,
    show {x : ℕ → Bool | x 0 = true ∧ x 0 = false} = ∅ by ext; simp, measureReal_empty]; ring

/-- `erratum_firstBitProg` is a Bayes-optimal predictor for `asymmetricNoiseSource`. -/
theorem erratum_isBayesPredictor_firstBitProg :
    IsBayesPredictor asymmetricNoiseSource (evalProgBool erratum_firstBitProg) := by
  refine isBayesPredictor_iff.mpr ⟨measurable_evalProgBool _, fun f hf ↦ ?_⟩
  rw [← popError_def, erratum_popError_firstBitProg, erratum_popErrorFn hf]
  linarith [measureReal_nonneg (μ := erratum_uniformSeq) (s := {x | x 0 = false ∧ f x = true}),
    measureReal_nonneg (μ := erratum_uniformSeq) (s := {x | x 0 = true ∧ f x = false})]

/-- Explicit conditional factorization `Y ⟂ X | h★(X)` under `asymmetricNoiseSource`. -/
theorem erratum_condFactorization_asymmetricNoiseSource (b : Bool) {E : Set (ℕ → Bool)}
    (hE : MeasurableSet E) (y : Bool) :
    asymmetricNoiseSource
        {xy | evalProgBool erratum_firstBitProg xy.1 = b ∧ xy.1 ∈ E ∧ xy.2 = y} *
      asymmetricNoiseSource {xy | evalProgBool erratum_firstBitProg xy.1 = b} =
    asymmetricNoiseSource {xy | evalProgBool erratum_firstBitProg xy.1 = b ∧ xy.1 ∈ E} *
      asymmetricNoiseSource {xy | evalProgBool erratum_firstBitProg xy.1 = b ∧ xy.2 = y} := by
  simp only [erratum_evalProgBool_firstBitProg]
  have hfst {A : Set (ℕ → Bool)} (hA : MeasurableSet A) :
      asymmetricNoiseSource (Prod.fst ⁻¹' A) = erratum_uniformSeq A := by
    rw [← Measure.map_apply measurable_fst hA]; exact congrArg (· A) fst_asymmetricNoiseSource
  have hY := erratum_asymmetric_apply MeasurableSet.univ b y; rw [inter_univ] at hY
  rw [erratum_asymmetric_apply hE b y, show {xy : (ℕ → Bool) × Bool | xy.1 0 = b ∧ xy.1 ∈ E} =
      Prod.fst ⁻¹' ({x | x 0 = b} ∩ E) from rfl, hfst ((erratum_mset_bit0 b).inter hE),
    show {xy : (ℕ → Bool) × Bool | xy.1 0 = b} = Prod.fst ⁻¹' {x | x 0 = b} from rfl,
    hfst (erratum_mset_bit0 b), show {xy : (ℕ → Bool) × Bool | xy.1 0 = b ∧ xy.2 = y} =
      {xy | xy.1 0 = b ∧ xy.1 ∈ univ ∧ xy.2 = y} by ext; simp, hY]; ring

/-- Measure-theoretic conditional independence `Y ⟂ᵢ[h★(X)] X` (`CondIndepFun`) under
`asymmetricNoiseSource`. -/
theorem erratum_condIndepFun_asymmetricNoiseSource :
    ProbabilityTheory.CondIndepFun
      (MeasurableSpace.comap
        (fun xy : (ℕ → Bool) × Bool ↦ evalProgBool erratum_firstBitProg xy.1) inferInstance)
      (Measurable.comap_le ((measurable_evalProgBool erratum_firstBitProg).comp
        (measurable_fst : Measurable (Prod.fst : (ℕ → Bool) × Bool → _))))
      (Prod.fst : (ℕ → Bool) × Bool → ℕ → Bool)
      (Prod.snd : (ℕ → Bool) × Bool → Bool)
      asymmetricNoiseSource := by
  classical
  let h0 : (ℕ → Bool) × Bool → Bool := fun xy ↦ evalProgBool erratum_firstBitProg xy.1
  have hm' : MeasurableSpace.comap h0 inferInstance ≤
      (inferInstance : MeasurableSpace ((ℕ → Bool) × Bool)) :=
    ((measurable_evalProgBool erratum_firstBitProg).comp measurable_fst).comap_le
  rw [ProbabilityTheory.condIndepFun_iff _ hm' Prod.fst Prod.snd measurable_fst measurable_snd]
  rintro _ _ ⟨E, hE, rfl⟩ ⟨F, -, rfl⟩
  let qY (F' : Set Bool) (b : Bool) : ℝ := if b = false then (if false ∈ F' then 1 else 0)
    else (if true ∈ F' then 3 / 4 else 0) + (if false ∈ F' then 1 / 4 else 0)
  have hmeas_b (b : Bool) (E' : Set (ℕ → Bool)) (F' : Set Bool) (hE' : MeasurableSet E') :
      asymmetricNoiseSource.real ({xy | xy.1 0 = b} ∩ (Prod.fst ⁻¹' E' ∩ Prod.snd ⁻¹' F')) =
        erratum_uniformSeq.real ({x | x 0 = b} ∩ E') * qY F' b := by
    let T (y : Bool) := if y ∈ F' then
      {xy : (ℕ → Bool) × Bool | xy.1 0 = b ∧ xy.1 ∈ E' ∧ xy.2 = y} else ∅
    have hdisj : Disjoint (T true) (T false) := by
      dsimp [T]; split_ifs
      · exact Set.disjoint_left.2 fun _ h1 h2 ↦ by
          simp only [mem_ofPred_eq] at h1 h2; exact Bool.false_ne_true (h2.2.2.symm.trans h1.2.2)
      · exact disjoint_empty _
      · exact empty_disjoint _
      · exact empty_disjoint _
    have hTf : MeasurableSet (T false) := by
      dsimp [T]; split_ifs
      · rw [show {xy : (ℕ → Bool) × Bool | xy.1 0 = b ∧ xy.1 ∈ E' ∧ xy.2 = false} =
          {xy | xy.1 0 = b} ∩ (Prod.fst ⁻¹' E' ∩ Prod.snd ⁻¹' {false}) by ext ⟨x, z⟩; simp]
        exact (erratum_mset_xy0 b).inter ((measurable_fst hE').inter
          (measurable_snd (measurableSet_singleton false)))
      · exact .empty
    rw [show {xy | xy.1 0 = b} ∩ (Prod.fst ⁻¹' E' ∩ Prod.snd ⁻¹' F') = T true ∪ T false by
        ext ⟨x, y⟩; cases y <;> simp [T] <;> tauto, measureReal_union hdisj hTf]
    dsimp [T]; cases b <;> by_cases ht : true ∈ F' <;> by_cases hf' : false ∈ F' <;>
      simp [ht, hf', qY, erratum_asymmetric_real hE']; ring
  let ν : ((ℕ → Bool) × Bool → ℝ) → ((ℕ → Bool) × Bool → ℝ) :=
    MeasureTheory.condExp (MeasurableSpace.comap h0 inferInstance) asymmetricNoiseSource
  have hcond (E' : Set (ℕ → Bool)) (F' : Set Bool) (hE' : MeasurableSet E') :
      (fun xy ↦ (2 * erratum_uniformSeq.real ({x | x 0 = h0 xy} ∩ E')) * qY F' (h0 xy))
        =ᵐ[asymmetricNoiseSource]
          ν ((Prod.fst ⁻¹' E' ∩ Prod.snd ⁻¹' F').indicator (fun _ ↦ 1)) := by
    let g := fun xy ↦ (2 * erratum_uniformSeq.real ({x | x 0 = h0 xy} ∩ E')) * qY F' (h0 xy)
    have hg_sm : StronglyMeasurable[MeasurableSpace.comap h0 inferInstance] g :=
      ((Measurable.of_discrete : Measurable fun b : Bool ↦ (2 * erratum_uniformSeq.real
        ({x | x 0 = b} ∩ E')) * qY F' b).comp (comap_measurable h0)).stronglyMeasurable
    have hEF := (measurable_fst hE').inter (measurable_snd (MeasurableSet.of_discrete (s := F')))
    have h1i : Integrable ((Prod.fst ⁻¹' E' ∩ Prod.snd ⁻¹' F').indicator (fun _ ↦ (1 : ℝ)))
        asymmetricNoiseSource := (integrable_const (1 : ℝ)).indicator hEF
    have hg_int : Integrable g asymmetricNoiseSource :=
      Integrable.of_bound (hg_sm.mono hm').aestronglyMeasurable 1 (ae_of_all _ fun xy ↦ by
        have hu := (measureReal_mono (inter_subset_left : {x | x 0 = h0 xy} ∩ E' ⊆ _)).trans_eq
          (erratum_uniformSeq_bit0 (h0 xy)).2
        have hq : qY F' (h0 xy) ∈ Icc (0 : ℝ) 1 := by
          dsimp [qY]; cases h0 xy <;> split_ifs <;> norm_num
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) measureReal_nonneg) hq.1)]
        nlinarith [hu, hq.1, hq.2, measureReal_nonneg (μ := erratum_uniformSeq)
          (s := {x | x 0 = h0 xy} ∩ E')])
    refine ae_eq_condExp_of_forall_setIntegral_eq hm' h1i (fun _ _ _ ↦ hg_int.integrableOn) ?_
      hg_sm.aestronglyMeasurable
    rintro _ ⟨S, -, rfl⟩ _
    let B (b : Bool) : Set ((ℕ → Bool) × Bool) := if b ∈ S then {xy | xy.1 0 = b} else ∅
    have hB (b : Bool) : ∫ xy in B b, g xy ∂asymmetricNoiseSource = ∫ xy in B b,
        (Prod.fst ⁻¹' E' ∩ Prod.snd ⁻¹' F').indicator (fun _ ↦ (1 : ℝ)) xy
          ∂asymmetricNoiseSource := by
      by_cases hb : b ∈ S; swap; · simp [B, hb]
      simp only [B, hb, ↓reduceIte]
      rw [setIntegral_congr_fun (erratum_mset_xy0 b)
          (g := fun _ ↦ 2 * erratum_uniformSeq.real ({x | x 0 = b} ∩ E') * qY F' b)
          fun xy (hxy : xy.1 0 = b) ↦ by simp [g, h0, hxy],
        setIntegral_const, smul_eq_mul, erratum_asymmetric_real_x0 b, setIntegral_indicator hEF,
        setIntegral_const, smul_eq_mul, mul_one, hmeas_b b E' F' hE']; ring
    have hd : Disjoint (B true) (B false) := Set.disjoint_left.2 fun ⟨x, _⟩ h1 h2 ↦ by
      dsimp [B] at h1 h2; split_ifs at h1 h2 <;> simp_all
    have hmB : MeasurableSet (B false) := by
      dsimp [B]; split_ifs
      · exact erratum_mset_xy0 false
      · exact .empty
    rw [show h0 ⁻¹' S = B true ∪ B false by ext ⟨x, y⟩; cases hx : x 0 <;> simp [B, h0, hx],
      setIntegral_union hd hmB hg_int.integrableOn hg_int.integrableOn,
      setIntegral_union hd hmB h1i.integrableOn h1i.integrableOn, hB true, hB false]
  have hq_univ (b : Bool) : qY univ b = 1 := by cases b <;> simp [qY]; norm_num
  have hu_univ (b : Bool) : 2 * erratum_uniformSeq.real {x | x 0 = b} = 1 := by
    rw [(erratum_uniformSeq_bit0 b).2]; norm_num
  filter_upwards [hcond E F hE, hcond E univ hE, hcond univ F MeasurableSet.univ] with xy h12 h1 h2
  simp only [preimage_univ, inter_univ, univ_inter] at h1 h2
  change ν ((Prod.fst ⁻¹' E ∩ Prod.snd ⁻¹' F).indicator (fun _ ↦ (1 : ℝ))) xy =
    ν ((Prod.fst ⁻¹' E).indicator (fun _ ↦ (1 : ℝ))) xy *
    ν ((Prod.snd ⁻¹' F).indicator (fun _ ↦ (1 : ℝ))) xy
  rw [← h12, ← h1, ← h2, hq_univ, hu_univ]; ring

/-- Lebesgue integral bound `∫⁻ b(S) ≤ 2 m^2` under `asymmetricNoiseSource`. -/
lemma erratum_lintegral_disambigPrefixLen_le (m : ℕ) :
    ∫⁻ S, (disambigPrefixLen S : ℝ≥0∞) ∂(iidSampleMeasure asymmetricNoiseSource m) ≤
      2 * ((m * m : ℕ) : ℝ≥0∞) := by
  classical
  let P := iidSampleMeasure asymmetricNoiseSource m
  have hm (k : ℕ) : MeasurableSet {S' : Fin m → (ℕ → Bool) × Bool | k < disambigPrefixLen S'} :=
    measurable_disambigPrefixLen (MeasurableSet.of_discrete : MeasurableSet (Ioi k))
  have htail (k : ℕ) : P {S | k < disambigPrefixLen S} ≤
      ((m * m : ℕ) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ k := by
    let E (q : Fin m × Fin m) : Set (Fin m → (ℕ → Bool) × Bool) :=
      if q.1 = q.2 then ∅ else {S | prefixBits k (S q.1).1 = prefixBits k (S q.2).1}
    refine (measure_mono fun S hS ↦ ?_).trans ((measure_biUnion_finset_le Finset.univ E).trans ?_)
    · have hnd := (disambiguates_iff.not).mp fun hd ↦ Nat.not_lt.mpr (disambigPrefixLen_le hd) hS
      push Not at hnd; rcases hnd with ⟨i, j, hp, hne⟩
      exact mem_biUnion (Finset.mem_univ (i, j))
        (by simp [E, show i ≠ j from fun h ↦ hne (by rw [h]), hp])
    · refine (Finset.sum_le_sum fun ⟨i, j⟩ _ ↦ ?_).trans_eq (show
          (∑ _q : Fin m × Fin m, (1 / 2 : ℝ≥0∞) ^ k) =
            ((m * m : ℕ) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ k by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc])
      by_cases hij : i = j; · simp [E, hij]
      have hpair : MeasurePreserving (fun S : Fin m → (ℕ → Bool) × Bool ↦ ((S i).1, (S j).1))
          P (erratum_uniformSeq.prod erratum_uniformSeq) :=
        (MeasurePreserving.prod ⟨measurable_fst, fst_asymmetricNoiseSource⟩
          ⟨measurable_fst, fst_asymmetricNoiseSource⟩).comp
          (iidSampleMeasure_def (D := asymmetricNoiseSource) (m := m) ▸
            TauCeti.measurePreserving_eval_pair _ hij)
      simp only [E, hij, ↓reduceIte]
      rw [show {S | prefixBits k (S i).1 = prefixBits k (S j).1} =
          (fun S : Fin m → (ℕ → Bool) × Bool ↦ ((S i).1, (S j).1)) ⁻¹'
            {q | prefixBits k q.1 = prefixBits k q.2} from rfl,
        hpair.measure_preimage (mset_prefixBits_eq k).nullMeasurableSet,
        prod_uniformSeq_prefixBits_eq]
  calc ∫⁻ S, (disambigPrefixLen S : ℝ≥0∞) ∂P
      = ∫⁻ S, ∑' k : ℕ, {S' | k < disambigPrefixLen S'}.indicator 1 S ∂P :=
        lintegral_congr fun S ↦ by
          rw [tsum_eq_sum (s := Finset.range (disambigPrefixLen S)) fun k hk ↦ by
              simp [Finset.mem_range.not.mp hk],
            Finset.sum_congr rfl fun k hk ↦ Set.indicator_of_mem (Finset.mem_range.mp hk) _,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul, Pi.one_apply, mul_one]
    _ = ∑' k : ℕ, ∫⁻ S, {S' | k < disambigPrefixLen S'}.indicator 1 S ∂P :=
        lintegral_tsum fun k ↦ (measurable_const.indicator (hm k)).aemeasurable
    _ ≤ ∑' k : ℕ, ((m * m : ℕ) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ k :=
        tsum_le_tsum fun k ↦ (lintegral_indicator_one (hm k)).trans_le (htail k)
    _ = 2 * ((m * m : ℕ) : ℝ≥0∞) := by
        rw [ENNReal.tsum_mul_left]; simp only [one_div]; rw [ENNReal.tsum_geometric_two, mul_comm]

/-- Integrability of `disambigPrefixLen S` under `asymmetricNoiseSource`. -/
lemma erratum_integrable_disambigPrefixLen (m : ℕ) :
    Integrable (fun S ↦ (disambigPrefixLen S : ℝ)) (iidSampleMeasure asymmetricNoiseSource m) :=
  ⟨((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp
    measurable_disambigPrefixLen).aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_eNorm, lintegral_congr fun S ↦
      (by simp : ‖(disambigPrefixLen S : ℝ)‖ₑ = (disambigPrefixLen S : ℝ≥0∞))]
    exact (erratum_lintegral_disambigPrefixLen_le m).trans_lt
      (ENNReal.mul_lt_top (by norm_num) (ENNReal.natCast_ne_top _).lt_top)⟩

/-- `log₂ (disambigPrefixLen S)` is integrable under `asymmetricNoiseSource` for every `m ≥ 1`. -/
theorem erratum_integrable_logb_disambigPrefixLen {m : ℕ} (_hm : 1 ≤ m) :
    Integrable (fun S ↦ Real.logb 2 (disambigPrefixLen S : ℝ))
      (iidSampleMeasure asymmetricNoiseSource m) := by
  refine ((erratum_integrable_disambigPrefixLen m).div_const (Real.log 2)).mono'
    ((Measurable.of_discrete : Measurable fun n : ℕ ↦ Real.logb 2 (n : ℝ)).comp
      measurable_disambigPrefixLen).aestronglyMeasurable (ae_of_all _ fun S ↦ ?_)
  rcases Nat.eq_zero_or_pos (disambigPrefixLen S) with h0 | hpos; · simp [h0]
  have hx : (1 : ℝ) ≤ (disambigPrefixLen S : ℝ) := by exact_mod_cast hpos
  rw [Real.norm_of_nonneg (Real.logb_nonneg (by norm_num) hx), Real.logb]
  exact div_le_div_of_nonneg_right
    (by linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hx)])
    (Real.log_pos (by norm_num)).le

/-- Asymptotic convergence `(a * log₂ m + b) / m → 0` as `m → ∞`. -/
lemma erratum_tendsto_logb_lin_div (a b : ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ (a * Real.logb 2 (m : ℝ) + b) / m) Filter.atTop (nhds 0) := by
  have h := ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).const_mul (a / Real.log 2)).add
    (by simpa [div_eq_mul_inv, mul_comm] using tendsto_one_div_atTop_nhds_zero_nat.const_mul b)
  simp only [mul_zero, add_zero] at h
  exact h.congr' (Filter.eventually_atTop.mpr ⟨1, fun m _ ↦ by simp [Real.logb]; ring⟩)

/-- The quenched disambiguation prefix length of `asymmetricNoiseSource` satisfies
`log₂ (quenchedPrefixLen m) / m → 0` as `m → ∞`. -/
theorem erratum_tendsto_logb_quenchedPrefixLen_div :
    Filter.Tendsto (fun m : ℕ ↦ Real.logb 2 (quenchedPrefixLen asymmetricNoiseSource m) / m)
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (erratum_tendsto_logb_lin_div 2 1) (Filter.eventually_atTop.mpr ⟨2, fun m hm ↦ div_nonneg
      (Real.logb_nonneg (by norm_num) (one_le_quenchedPrefixLen
        (ae_one_le_disambigPrefixLen_of_nonAtomicMarginal
          erratum_nonAtomicMarginal_asymmetricNoiseSource hm))) (Nat.cast_nonneg m)⟩)
    (Filter.eventually_atTop.mpr ⟨2, fun m hm ↦ ?_⟩)
  have h1 := ae_one_le_disambigPrefixLen_of_nonAtomicMarginal
    erratum_nonAtomicMarginal_asymmetricNoiseSource hm
  have hint := erratum_integrable_disambigPrefixLen m
  have hint_le : ∫ S, (disambigPrefixLen S : ℝ) ∂(iidSampleMeasure asymmetricNoiseSource m) ≤
      2 * (m : ℝ) * m := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
      hint.aestronglyMeasurable, lintegral_congr fun S ↦ ENNReal.ofReal_natCast _]
    simpa [mul_assoc] using ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num)
      (ENNReal.natCast_ne_top _)) (erratum_lintegral_disambigPrefixLen_le m)
  have hint_pos : 0 < ∫ S, (disambigPrefixLen S : ℝ) ∂(iidSampleMeasure asymmetricNoiseSource m) :=
    lt_of_lt_of_le zero_lt_one <| by
      have hmono := integral_mono_ae (integrable_const (1 : ℝ)) hint
        (h1.mono fun _ hS ↦ by dsimp only; exact_mod_cast hS)
      simpa [probReal_univ] using hmono
  have hm_pos : (0 : ℝ) < m := by positivity
  refine div_le_div_of_nonneg_right ((logb_quenchedPrefixLen_le_logb_expectation h1 hint).trans
    ((Real.logb_le_logb_of_le (by norm_num) hint_pos hint_le).trans_eq ?_)) (Nat.cast_nonneg m)
  rw [Real.logb_mul (by positivity) hm_pos.ne', Real.logb_mul two_ne_zero hm_pos.ne',
    Real.logb_self_eq_one (by norm_num)]; ring

end ErratumAsymmetricModel

end Papers.arxiv_2302_07263

end
