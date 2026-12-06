module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Ciszewski, Jakob Söhl, Ton Leenen,
   Bart van Trigt, Geurt Jongbloed, "Testing for no effect in regression problems: a permutation
   approach", arXiv:2305.02685 (v1), https://arxiv.org/abs/2305.02685v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02685.PermutationInvariance

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Counterexamples to Literal Propositions 1 and 2 (`arXiv:2305.02685v1`)

Constructs an explicit, finite-support i.i.d. regression counterexample demonstrating that
Propositions 1 and 2 of
Ciszewski, Söhl, Leenen, van Trigt, and Jongbloed (`arXiv:2305.02685v1`) do not hold as literally
stated when conditioning on $(P_n^X, P_n^Y)$ under $H_0 : Y \perp (f(X))_{f \in \mathcal{F}}$
alone (without either conditioning on $(P_n^{\mathcal{F}(X)}, P_n^Y)$ or assuming $Y \perp X$):

- **Counterexample model**: Let $n = 2$, $\mathcal{X} = \mathrm{Fin}\,2 \times \mathrm{Fin}\,2$,
  and $(U, W) \sim \mathrm{Unif}(\mathrm{Fin}\,2 \times \mathrm{Fin}\,2)$ with
  $X = (U, U \oplus W)$ and $Y = U \in \{0, 1\}$, on the product sample space
  $\Omega = (\mathrm{Fin}\,2 \times \mathrm{Fin}\,2)^2$ equipped with the uniform probability
  measure $\mu$. Take the singleton function class $\mathcal{F} = \{f_0\}$ where
  $f_0(x_1, x_2) = x_2$.
- **Null hypothesis holds (`counterexample_regressionNullHypothesis`)**: Under the single-trial
  law $\nu$, $f_0(X) = U \oplus W$ is independent of $Y = U$, so
  $H_0 : Y \perp (f(X))_{f \in \mathcal{F}}$ holds (`counterexample_isIIDSample` verifies that
  $Z_0, Z_1$ are i.i.d. with law $\nu$).
- **Refutation of literal Proposition 1 (`not_literal_prop1_condDistrib_pair`,
  `not_literal_prop1_condDistrib_family`)**: On the positive-probability conditioning atom
  $(P_2^X, P_2^Y) = \big(\frac{1}{2}\delta_{(0,0)} + \frac{1}{2}\delta_{(1,1)},\,
  \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1\big)$ (which occurs with probability $1/8 > 0$),
  $(f_0(X_0), Y_0) \in \{(0, 0), (1, 1)\}$ almost surely under $\tau = 1$, whereas
  $(f_0(X_0), Y_{\mathrm{swap}(0)}) \in \{(0, 1), (1, 0)\}$ almost surely under
  $\tau = \mathrm{swap}(0, 1)$. Thus the conditional distributions given $(P_2^X, P_2^Y)$
  disagree on a set of strictly positive pushforward measure.
- **Refutation of literal Proposition 2 (`not_literal_prop2_condDistrib_rSquared`)**: For the
  empirical risk minimizer $\hat{f} = f_0 \in \mathcal{F}$, on the same positive-probability
  conditioning atom, $R^2$ equals $1$ for $\tau = 1$ and $-3$ for $\tau = \mathrm{swap}(0, 1)$,
  so the conditional distribution of $R^2$ given $(P_2^X, P_2^Y)$ depends on $\tau$.

## Source correspondence

- `main.tex` (`arXiv:2305.02685v1`, Section 2.2):
  - Proposition 1: `not_literal_prop1_condDistrib_pair`,
    `not_literal_prop1_condDistrib_family`.
  - Proposition 2: `not_literal_prop2_condDistrib_rSquared`.

## Formalization Notes

See `README.md#formalization-notes` for full discussion and `PermutationInvariance.lean`
(`repaired_prop1_*`, `repaired_prop2_*`) for the repaired theorems.
-/

public section

namespace Papers.arxiv_2305_02685

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

/-! ### 1. Finite Two-Trial XOR Counterexample Construction -/

section CounterexampleModel

/-- Finite sample space $\Omega = (\mathrm{Fin}\,2 \times \mathrm{Fin}\,2)^2$ for two i.i.d.
trials of $(U, W) \in \mathrm{Fin}\,2 \times \mathrm{Fin}\,2$. -/
@[nolint defsWithUnderscore] abbrev CounterexampleSampleSpace := (Fin 2 × Fin 2) × (Fin 2 × Fin 2)

/-- Uniform probability measure $\mu$ on $\Omega = (\mathrm{Fin}\,2 \times \mathrm{Fin}\,2)^2$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def counterexampleMeasure : Measure CounterexampleSampleSpace :=
  uniformOn Set.univ

lemma counterexampleMeasure_def :
    counterexampleMeasure = uniformOn (Set.univ : Set CounterexampleSampleSpace) :=
  rfl

/-- `counterexampleMeasure` is a probability measure. -/
instance isProbabilityMeasure_counterexampleMeasure :
    IsProbabilityMeasure counterexampleMeasure := by
  rw [counterexampleMeasure_def, Finset.coe_univ.symm,
    Finset.uniformOn_coe_finset_eq_uniformOfFinset]
  infer_instance

/-- Single-trial transformation $(u, w) \mapsto (X(u, w), Y(u, w))$ with
$X(u, w) = (u, u \oplus w)$ and $Y(u, w) = u \in \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
def counterexampleTrial (uw : Fin 2 × Fin 2) : (Fin 2 × Fin 2) × ℝ :=
  ((uw.1, if uw.1 = uw.2 then (0 : Fin 2) else 1), (uw.1.val : ℝ))

lemma counterexampleTrial_def (uw : Fin 2 × Fin 2) :
    counterexampleTrial uw =
      ((uw.1, if uw.1 = uw.2 then (0 : Fin 2) else 1), (uw.1.val : ℝ)) :=
  rfl

/-- Single-trial law $\nu$ of $(X, Y)$ obtained by pushing forward the uniform distribution on
$\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$ along `counterexampleTrial`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def counterexampleTrialLaw : Measure ((Fin 2 × Fin 2) × ℝ) :=
  (uniformOn (Set.univ : Set (Fin 2 × Fin 2))).map counterexampleTrial

lemma counterexampleTrialLaw_def :
    counterexampleTrialLaw =
      (uniformOn (Set.univ : Set (Fin 2 × Fin 2))).map counterexampleTrial :=
  rfl

/-- `counterexampleTrialLaw` is a probability measure. -/
instance isProbabilityMeasure_counterexampleTrialLaw :
    IsProbabilityMeasure counterexampleTrialLaw := by
  rw [counterexampleTrialLaw_def, Finset.coe_univ.symm,
    Finset.uniformOn_coe_finset_eq_uniformOfFinset]
  refine ⟨?_⟩
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, Set.preimage_univ,
    measure_univ]

/-- Two-trial sample $Z : \mathrm{Fin}\,2 \to \Omega \to (\mathrm{Fin}\,2 \times \mathrm{Fin}\,2)
\times \mathbb{R}$ applying `counterexampleTrial` to the two coordinates of $\omega \in \Omega$. -/
@[expose, nolint defsWithUnderscore]
def counterexampleSample (i : Fin 2) (ω : CounterexampleSampleSpace) :
    (Fin 2 × Fin 2) × ℝ :=
  counterexampleTrial (if i = 0 then ω.1 else ω.2)

lemma counterexampleSample_def (i : Fin 2) (ω : CounterexampleSampleSpace) :
    counterexampleSample i ω = counterexampleTrial (if i = 0 then ω.1 else ω.2) :=
  rfl

/-- Predictor function $f_0(x_1, x_2) = (x_2 : \mathbb{R})$ extracting the XOR bit $u \oplus w$. -/
@[expose, nolint defsWithUnderscore]
def counterexamplePredictor (x : Fin 2 × Fin 2) : ℝ :=
  (x.2.val : ℝ)

lemma counterexamplePredictor_def (x : Fin 2 × Fin 2) :
    counterexamplePredictor x = (x.2.val : ℝ) :=
  rfl

/-- Singleton predictor class $\mathcal{F} = \{f_0\}$. -/
@[expose, nolint defsWithUnderscore]
def counterexampleClass : Set ((Fin 2 × Fin 2) → ℝ) :=
  {counterexamplePredictor}

lemma counterexampleClass_def :
    counterexampleClass = {counterexamplePredictor} :=
  rfl

private lemma uniformOn_prod_univ {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β] :
    (uniformOn (Set.univ : Set α)).prod (uniformOn (Set.univ : Set β)) =
      uniformOn (Set.univ : Set (α × β)) := by
  cases nonempty_fintype α
  cases nonempty_fintype β
  refine Measure.ext_of_singleton fun ab ↦ ?_
  rcases ab with ⟨a, b⟩
  have : Nonempty α := ⟨a⟩
  have : Nonempty β := ⟨b⟩
  have h1 : IsProbabilityMeasure (uniformOn (Set.univ : Set α)) := by
    rw [Finset.coe_univ.symm, Finset.uniformOn_coe_finset_eq_uniformOfFinset]
    infer_instance
  have h2 : IsProbabilityMeasure (uniformOn (Set.univ : Set β)) := by
    rw [Finset.coe_univ.symm, Finset.uniformOn_coe_finset_eq_uniformOfFinset]
    infer_instance
  nth_rw 1 [← Set.singleton_prod_singleton]
  rw [Measure.prod_prod]
  have hα : (uniformOn (Set.univ : Set α)) {a} = (Fintype.card α : ℝ≥0∞)⁻¹ := by
    rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
    simp
  have hβ : (uniformOn (Set.univ : Set β)) {b} = (Fintype.card β : ℝ≥0∞)⁻¹ := by
    rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
    simp
  have hαβ : (uniformOn (Set.univ : Set (α × β))) {(a, b)} = (Fintype.card (α × β) : ℝ≥0∞)⁻¹ := by
    rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
    simp
  rw [hα, hβ, hαβ, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]

/-- `counterexampleSample` is an i.i.d. sample of size $2$ with single-trial law
`counterexampleTrialLaw` under `counterexampleMeasure`. -/
theorem counterexample_isIIDSample :
    IsIIDSample counterexampleSample counterexampleTrialLaw counterexampleMeasure := by
  rw [isIIDSample_iff]
  refine ⟨?_, fun _ ↦ measurable_of_countable _, ?_⟩
  · let μ₀ : Measure (Fin 2 × Fin 2) := uniformOn Set.univ
    have hμ₀ : IsProbabilityMeasure μ₀ := by
      dsimp only [μ₀]
      rw [Finset.coe_univ.symm, Finset.uniformOn_coe_finset_eq_uniformOfFinset]
      infer_instance
    have hprod : counterexampleMeasure = μ₀.prod μ₀ := uniformOn_prod_univ.symm
    have hind_coord : IndepFun (Prod.fst : CounterexampleSampleSpace → Fin 2 × Fin 2)
        Prod.snd (μ₀.prod μ₀) := by
      rw [indepFun_iff_measure_inter_preimage_eq_mul]
      intro s t _ _
      have hinter : (Prod.fst ⁻¹' s) ∩ (Prod.snd ⁻¹' t) = s ×ˢ t := by
        ext p
        simp
      have hfst : (Prod.fst ⁻¹' s : Set CounterexampleSampleSpace) = s ×ˢ Set.univ := by
        ext p
        simp
      have hsnd : (Prod.snd ⁻¹' t : Set CounterexampleSampleSpace) = Set.univ ×ˢ t := by
        ext p
        simp
      rw [hinter, hfst, hsnd, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
        measure_univ, mul_one, one_mul]
    have hind_trial : IndepFun (counterexampleTrial ∘ Prod.fst)
        (counterexampleTrial ∘ Prod.snd) counterexampleMeasure := by
      rw [hprod]
      exact hind_coord.comp (measurable_of_countable _) (measurable_of_countable _)
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s f hf
    by_cases h0 : (0 : Fin 2) ∈ s
    · by_cases h1 : (1 : Fin 2) ∈ s
      · have hs : s = {0, 1} := by
          ext i
          fin_cases i <;> simp [h0, h1]
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        rw [hs, Finset.prod_pair h01]
        simp only [Finset.mem_insert, Finset.mem_singleton, Set.iInter_iInter_eq_or_left,
          Set.iInter_iInter_eq_left]
        exact indepFun_iff_measure_inter_preimage_eq_mul.1 hind_trial
          (f 0) (f 1) (hf 0 (hs ▸ by simp)) (hf 1 (hs ▸ by simp))
      · have hs : s = {0} := by
          ext i
          fin_cases i <;> simp [h0, h1]
        rw [hs]
        simp
    · by_cases h1 : (1 : Fin 2) ∈ s
      · have hs : s = {1} := by
          ext i
          fin_cases i <;> simp [h0, h1]
        rw [hs]
        simp
      · have hs : s = ∅ := by
          ext i
          fin_cases i <;> simp [h0, h1]
        rw [hs]
        simp
  · intro i
    let μ₀ : Measure (Fin 2 × Fin 2) := uniformOn Set.univ
    have hμ₀ : IsProbabilityMeasure μ₀ := by
      dsimp only [μ₀]
      rw [Finset.coe_univ.symm, Finset.uniformOn_coe_finset_eq_uniformOfFinset]
      infer_instance
    have hprod : counterexampleMeasure = μ₀.prod μ₀ := uniformOn_prod_univ.symm
    fin_cases i
    · change Measure.map (counterexampleSample 0) counterexampleMeasure = counterexampleTrialLaw
      have heq : counterexampleSample 0 = counterexampleTrial ∘ Prod.fst := rfl
      rw [heq, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
        hprod, Measure.map_fst_prod, measure_univ, one_smul]
      rfl
    · change Measure.map (counterexampleSample 1) counterexampleMeasure = counterexampleTrialLaw
      have heq : counterexampleSample 1 = counterexampleTrial ∘ Prod.snd := rfl
      rw [heq, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
        hprod, Measure.map_snd_prod, measure_univ, one_smul]
      rfl

/-- Under `counterexampleTrialLaw`, the null hypothesis
$H_0 : Y \perp (f(X))_{f \in \mathcal{F}}$ holds because $Y = U$ is independent of
$f_0(X) = U \oplus W$. -/
theorem counterexample_regressionNullHypothesis :
    RegressionNullHypothesis counterexampleClass Prod.fst Prod.snd counterexampleTrialLaw := by
  classical
  have heval_meas : Measurable (fun p : (Fin 2 × Fin 2) × ℝ ↦ evalFamily counterexampleClass p.1) :=
    measurable_evalFamily_comp counterexampleClass Prod.fst
      fun f _ ↦ (measurable_of_countable f).comp measurable_fst
  rw [regressionNullHypothesis_iff,
    indepFun_iff_map_prod_eq_prod_map_map measurable_snd.aemeasurable heval_meas.aemeasurable]
  rw [counterexampleTrialLaw_def,
    Measure.map_map (measurable_snd.prodMk heval_meas) (measurable_of_countable _),
    Measure.map_map measurable_snd (measurable_of_countable _),
    Measure.map_map heval_meas (measurable_of_countable _)]
  let μ₀ : Measure (Fin 2 × Fin 2) := uniformOn Set.univ
  have hμ₀ : IsProbabilityMeasure μ₀ := by
    dsimp only [μ₀]
    rw [Finset.coe_univ.symm, Finset.uniformOn_coe_finset_eq_uniformOfFinset]
    infer_instance
  let Y₀ : Fin 2 × Fin 2 → ℝ := Prod.snd ∘ counterexampleTrial
  let F₀ : Fin 2 × Fin 2 → counterexampleClass → ℝ :=
    (fun p ↦ evalFamily counterexampleClass p.1) ∘ counterexampleTrial
  have hY₀_meas : Measurable Y₀ := measurable_of_countable _
  have hF₀_meas : Measurable F₀ :=
    measurable_evalFamily_comp counterexampleClass (Prod.fst ∘ counterexampleTrial)
      fun f _ ↦ measurable_of_countable (f ∘ Prod.fst ∘ counterexampleTrial)
  have hpair_meas : Measurable (fun uw ↦ (Y₀ uw, F₀ uw)) := hY₀_meas.prodMk hF₀_meas
  change μ₀.map (fun uw ↦ (Y₀ uw, F₀ uw)) = (μ₀.map Y₀).prod (μ₀.map F₀)
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply hpair_meas hS, Measure.prod_apply hS]
  dsimp only [μ₀]
  rw [Finset.coe_univ.symm, Finset.uniformOn_coe_finset_eq_uniformOfFinset]
  have hS_prod : ∀ uw : Fin 2 × Fin 2,
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin 2 × Fin 2))).map F₀
        (Prod.mk (Y₀ uw) ⁻¹' S) =
        ∑ uv ∈ (Finset.univ : Finset (Fin 2 × Fin 2)),
          if (Y₀ uw, F₀ uv) ∈ S then (4 : ℝ≥0∞)⁻¹ else 0 := by
    intro uw
    have hpre : MeasurableSet (Prod.mk (Y₀ uw) ⁻¹' S) := hS.preimage measurable_prodMk_left
    rw [Measure.map_apply hF₀_meas hpre, Measure.uniformOfFinset_apply]
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Set.mem_preimage,
      Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      ENNReal.div_eq_inv_mul, Finset.mul_sum]
    norm_num
  rw [lintegral_map (measurable_measure_prodMk_left hS) hY₀_meas, lintegral_fintype]
  simp only [Measure.uniformOfFinset_apply, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    hS_prod, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ENNReal.div_eq_inv_mul, Finset.mul_sum]
  norm_num
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Y₀, F₀, Function.comp_apply,
    counterexampleTrial_def, ↓reduceIte, zero_ne_one, one_ne_zero, Fin.val_zero, Fin.val_one,
    Nat.cast_zero, Nat.cast_one]
  have hev00 : evalFamily counterexampleClass (0, 0) = evalFamily counterexampleClass (1, 0) := by
    ext f
    have hf : f.1 = counterexamplePredictor := Set.mem_singleton_iff.1 f.2
    simp [hf, counterexamplePredictor_def]
  have hev01 : evalFamily counterexampleClass (0, 1) = evalFamily counterexampleClass (1, 1) := by
    ext f
    have hf : f.1 = counterexamplePredictor := Set.mem_singleton_iff.1 f.2
    simp [hf, counterexamplePredictor_def]
  have hhalf : (4 : ℝ≥0∞)⁻¹ * 4 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  rw [hev00, hev01]
  ring_nf
  simp only [mul_assoc, hhalf, mul_one]

end CounterexampleModel

/-! ### 2. Refutation of Literal Propositions 1 and 2 -/

section CounterexampleProofs

/-- First canonical sample configuration $\omega_1 = ((0, 0), (1, 0)) \in \Omega$. -/
@[expose, nolint defsWithUnderscore] def omegaOne : CounterexampleSampleSpace := ((0, 0), (1, 0))

/-- Second canonical sample configuration $\omega_2 = ((1, 0), (0, 0)) \in \Omega$. -/
@[expose, nolint defsWithUnderscore] def omegaTwo : CounterexampleSampleSpace := ((1, 0), (0, 0))

instance instFiniteCounterexampleClass : Finite counterexampleClass :=
  Set.finite_singleton counterexamplePredictor

instance instCountableCounterexampleClass : Countable counterexampleClass :=
  instFiniteCounterexampleClass.to_countable

private instance subsingleton_counterexampleClass : Subsingleton counterexampleClass :=
  ⟨fun ⟨_, hf⟩ ⟨_, hg⟩ ↦
    Subtype.ext ((Set.mem_singleton_iff.1 hf).trans (Set.mem_singleton_iff.1 hg).symm)⟩

private instance discreteMeasurableSpace_counterexampleClass :
    DiscreteMeasurableSpace counterexampleClass where
  forall_measurableSet s := by
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · exact MeasurableSet.empty
    · have huniv : s = Set.univ := Set.eq_univ_of_forall fun y ↦ by
        have : y = x := Subsingleton.elim y x
        rwa [this]
      rw [huniv]
      exact MeasurableSet.univ

private lemma measurable_empiricalPredictorPair {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {n : ℕ} [NeZero n] {X : Fin n → Ω → 𝒳} {Y : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) :
    Measurable (fun ω ↦ (empiricalPredictorMeasure X ω, empiricalResponseMeasure Y ω)) :=
  (measurable_empiricalPredictorMeasure hX).prodMk (measurable_empiricalResponseMeasure hY)

/-- Reference empirical predictor measure
$P_2^X = \frac{1}{2}\delta_{(0,0)} + \frac{1}{2}\delta_{(1,1)}$ realized at
$\omega_1 = ((0, 0), (1, 0))$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def counterexampleRefPredMeasure : ProbabilityMeasure (Fin 2 × Fin 2) :=
  empiricalPredictorMeasure (fun i ω ↦ (counterexampleSample i ω).1) omegaOne

/-- Reference empirical response measure $P_2^Y = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$
realized at $\omega_1 = ((0, 0), (1, 0))$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def counterexampleRefRespMeasure : ProbabilityMeasure ℝ :=
  empiricalResponseMeasure (fun i ω ↦ (counterexampleSample i ω).2) omegaOne

private noncomputable def counterexampleCondPair (ω : CounterexampleSampleSpace) :
    ProbabilityMeasure (Fin 2 × Fin 2) × ProbabilityMeasure ℝ :=
  (empiricalPredictorMeasure (fun i ω' ↦ (counterexampleSample i ω').1) ω,
    empiricalResponseMeasure (fun i ω' ↦ (counterexampleSample i ω').2) ω)

private lemma measurableSet_singleton_refPred :
    MeasurableSet ({counterexampleRefPredMeasure} : Set (ProbabilityMeasure (Fin 2 × Fin 2))) := by
  have heq : ({counterexampleRefPredMeasure} : Set (ProbabilityMeasure (Fin 2 × Fin 2))) =
      ⋂ x : Fin 2 × Fin 2, {μ : ProbabilityMeasure (Fin 2 × Fin 2) |
        (μ : Measure (Fin 2 × Fin 2)) {x} =
          (counterexampleRefPredMeasure : Measure (Fin 2 × Fin 2)) {x}} := by
    ext μ
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ by subst h; intro _; rfl, fun h ↦ ?_⟩
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.ext_of_singleton h
  rw [heq]
  exact MeasurableSet.iInter fun x ↦
    ((Measure.measurable_coe (MeasurableSet.singleton x)).comp measurable_subtype_coe)
      (MeasurableSet.singleton _)

private lemma measurableSet_singleton_refResp :
    MeasurableSet ({counterexampleRefRespMeasure} : Set (ProbabilityMeasure ℝ)) := by
  have href0 : (counterexampleRefRespMeasure : Measure ℝ) {(0 : ℝ)} = (2 : ℝ≥0∞)⁻¹ := by
    rw [counterexampleRefRespMeasure, empiricalResponseMeasure_def,
      TauCeti.Probability.empiricalMeasureOfFintype_apply (MeasurableSet.singleton _)]
    simp [Fin.sum_univ_two, omegaOne, counterexampleSample, counterexampleTrial]
  have href1 : (counterexampleRefRespMeasure : Measure ℝ) {(1 : ℝ)} = (2 : ℝ≥0∞)⁻¹ := by
    rw [counterexampleRefRespMeasure, empiricalResponseMeasure_def,
      TauCeti.Probability.empiricalMeasureOfFintype_apply (MeasurableSet.singleton _)]
    simp [Fin.sum_univ_two, omegaOne, counterexampleSample, counterexampleTrial]
  have heq : ({counterexampleRefRespMeasure} : Set (ProbabilityMeasure ℝ)) =
      {ν : ProbabilityMeasure ℝ | (ν : Measure ℝ) {(0 : ℝ)} = (2 : ℝ≥0∞)⁻¹} ∩
      {ν : ProbabilityMeasure ℝ | (ν : Measure ℝ) {(1 : ℝ)} = (2 : ℝ≥0∞)⁻¹} := by
    ext ν
    simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ by subst h; exact ⟨href0, href1⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
    apply ProbabilityMeasure.toMeasure_injective
    let K : Set ℝ := {(0 : ℝ), (1 : ℝ)}
    have hK : MeasurableSet K := (MeasurableSet.singleton (1 : ℝ)).insert (0 : ℝ)
    have h01 : (0 : ℝ) ≠ 1 := by norm_num
    have hK_eq : K = {(0 : ℝ)} ∪ {(1 : ℝ)} := by
      ext y
      simp only [K, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    have hpair : ∀ μ : Measure ℝ, μ {(0 : ℝ)} = (2 : ℝ≥0∞)⁻¹ → μ {(1 : ℝ)} = (2 : ℝ≥0∞)⁻¹ →
        μ K = 1 := by
      intro μ hμ0 hμ1
      rw [hK_eq, measure_union (Set.disjoint_singleton.2 h01) (MeasurableSet.singleton _), hμ0, hμ1,
        ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    have hcompl_zero : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], μ K = 1 → μ (Kᶜ) = 0 := by
      intro μ _ hμK
      rw [prob_compl_eq_one_sub hK, hμK, tsub_self]
    refine Measure.ext fun S _ ↦ ?_
    rw [← measure_inter_add_sdiff S hK, ← measure_inter_add_sdiff S hK]
    have hdiff1 : (ν : Measure ℝ) (S \ K) = 0 :=
      measure_mono_null (Set.sdiff_subset_compl S K) (hcompl_zero _ (hpair _ h0 h1))
    have hdiff2 : (counterexampleRefRespMeasure : Measure ℝ) (S \ K) = 0 :=
      measure_mono_null (Set.sdiff_subset_compl S K) (hcompl_zero _ (hpair _ href0 href1))
    rw [hdiff1, hdiff2, add_zero, add_zero]
    by_cases h0S : (0 : ℝ) ∈ S
    · by_cases h1S : (1 : ℝ) ∈ S
      · have hSK : S ∩ K = K := by
          ext y
          simp only [K, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨_, h⟩
            exact h
          · rintro (rfl | rfl)
            · exact ⟨h0S, Or.inl rfl⟩
            · exact ⟨h1S, Or.inr rfl⟩
        rw [hSK, hpair _ h0 h1, hpair _ href0 href1]
      · have hSK : S ∩ K = {(0 : ℝ)} := by
          ext y
          simp only [K, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hy, rfl | rfl⟩
            · rfl
            · exact False.elim (h1S hy)
          · rintro rfl
            exact ⟨h0S, Or.inl rfl⟩
        rw [hSK, h0, href0]
    · by_cases h1S : (1 : ℝ) ∈ S
      · have hSK : S ∩ K = {(1 : ℝ)} := by
          ext y
          simp only [K, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hy, rfl | rfl⟩
            · exact False.elim (h0S hy)
            · rfl
          · rintro rfl
            exact ⟨h1S, Or.inr rfl⟩
        rw [hSK, h1, href1]
      · have hSK : S ∩ K = ∅ := by
          ext y
          simp only [K, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨hy, rfl | rfl⟩ <;> contradiction
        rw [hSK, measure_empty, measure_empty]
  rw [heq]
  exact (((Measure.measurable_coe (MeasurableSet.singleton (0 : ℝ))).comp measurable_subtype_coe)
    (MeasurableSet.singleton _)).inter
    (((Measure.measurable_coe (MeasurableSet.singleton (1 : ℝ))).comp measurable_subtype_coe)
      (MeasurableSet.singleton _))

private lemma measurableSet_singleton_refAtom :
    MeasurableSet ({(counterexampleRefPredMeasure, counterexampleRefRespMeasure)} :
      Set (ProbabilityMeasure (Fin 2 × Fin 2) × ProbabilityMeasure ℝ)) := by
  rw [← Set.singleton_prod_singleton]
  exact measurableSet_singleton_refPred.prod measurableSet_singleton_refResp

private lemma predMeasure_omegaOne :
    empiricalPredictorMeasure (fun i ω ↦ (counterexampleSample i ω).1) omegaOne =
      counterexampleRefPredMeasure :=
  rfl

private lemma respMeasure_omegaOne :
    empiricalResponseMeasure (fun i ω ↦ (counterexampleSample i ω).2) omegaOne =
      counterexampleRefRespMeasure :=
  rfl

private lemma predMeasure_omegaTwo :
    empiricalPredictorMeasure (fun i ω ↦ (counterexampleSample i ω).1) omegaTwo =
      counterexampleRefPredMeasure := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [counterexampleRefPredMeasure, empiricalPredictorMeasure_def,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fin.sum_univ_two, omegaOne,
    omegaTwo, counterexampleSample, counterexampleTrial, ↓reduceIte, one_ne_zero]
  rw [add_comm]

private lemma respMeasure_omegaTwo :
    empiricalResponseMeasure (fun i ω ↦ (counterexampleSample i ω).2) omegaTwo =
      counterexampleRefRespMeasure := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [counterexampleRefRespMeasure, empiricalResponseMeasure_def,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fin.sum_univ_two, omegaOne,
    omegaTwo, counterexampleSample, counterexampleTrial, ↓reduceIte, one_ne_zero,
    Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
  rw [add_comm]

private lemma predMeasure_apply_zero_zero_iff (ω : CounterexampleSampleSpace) :
    ((empiricalPredictorMeasure (fun i ω' ↦ (counterexampleSample i ω').1) ω :
      Measure (Fin 2 × Fin 2)) {(0, 0)}) = (2 : ℝ≥0∞)⁻¹ ↔
      (ω.1 = (0, 0) ∧ ω.2 ≠ (0, 0)) ∨ (ω.1 ≠ (0, 0) ∧ ω.2 = (0, 0)) := by
  rw [empiricalPredictorMeasure_def,
    TauCeti.Probability.empiricalMeasureOfFintype_apply (MeasurableSet.singleton _)]
  simp only [Fintype.card_fin, Nat.cast_ofNat, Set.indicator_apply, Set.mem_singleton_iff,
    Pi.one_apply, Fin.sum_univ_two]
  have h0_ne : (0 : ℝ≥0∞) ≠ (2 : ℝ≥0∞)⁻¹ := by
    intro h
    have h2 := congrArg (· * (2 : ℝ≥0∞)) h
    rw [zero_mul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)] at h2
    exact zero_ne_one h2
  have h1_ne : (2 : ℝ≥0∞)⁻¹ * (1 + 1) ≠ (2 : ℝ≥0∞)⁻¹ := by
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
    intro h
    have h2 := congrArg (· * (2 : ℝ≥0∞)) h
    rw [one_mul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)] at h2
    norm_num at h2
  rcases ω with ⟨⟨u₁, w₁⟩, ⟨u₂, w₂⟩⟩
  fin_cases u₁ <;> fin_cases w₁ <;> fin_cases u₂ <;> fin_cases w₂ <;>
    simp [counterexampleSample, counterexampleTrial, h0_ne, h1_ne]

private lemma predMeasure_apply_one_one_iff (ω : CounterexampleSampleSpace) :
    ((empiricalPredictorMeasure (fun i ω' ↦ (counterexampleSample i ω').1) ω :
      Measure (Fin 2 × Fin 2)) {(1, 1)}) = (2 : ℝ≥0∞)⁻¹ ↔
      (ω.1 = (1, 0) ∧ ω.2 ≠ (1, 0)) ∨ (ω.1 ≠ (1, 0) ∧ ω.2 = (1, 0)) := by
  rw [empiricalPredictorMeasure_def,
    TauCeti.Probability.empiricalMeasureOfFintype_apply (MeasurableSet.singleton _)]
  simp only [Fintype.card_fin, Nat.cast_ofNat, Set.indicator_apply, Set.mem_singleton_iff,
    Pi.one_apply, Fin.sum_univ_two]
  have h0_ne : (0 : ℝ≥0∞) ≠ (2 : ℝ≥0∞)⁻¹ := by
    intro h
    have h2 := congrArg (· * (2 : ℝ≥0∞)) h
    rw [zero_mul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)] at h2
    exact zero_ne_one h2
  have h1_ne : (2 : ℝ≥0∞)⁻¹ * (1 + 1) ≠ (2 : ℝ≥0∞)⁻¹ := by
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
    intro h
    have h2 := congrArg (· * (2 : ℝ≥0∞)) h
    rw [one_mul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)] at h2
    norm_num at h2
  rcases ω with ⟨⟨u₁, w₁⟩, ⟨u₂, w₂⟩⟩
  fin_cases u₁ <;> fin_cases w₁ <;> fin_cases u₂ <;> fin_cases w₂ <;>
    simp [counterexampleSample, counterexampleTrial, h0_ne, h1_ne]

private lemma empiricalPair_preimage_eq :
    counterexampleCondPair ⁻¹'
      {(counterexampleRefPredMeasure, counterexampleRefRespMeasure)} =
      {omegaOne, omegaTwo} := by
  ext ω
  simp only [counterexampleCondPair, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff,
    Prod.mk.injEq]
  refine ⟨fun ⟨hp, _⟩ ↦ ?_, ?_⟩
  · have h00 : ((empiricalPredictorMeasure (fun i ω' ↦ (counterexampleSample i ω').1) ω :
        Measure (Fin 2 × Fin 2)) {(0, 0)}) = (2 : ℝ≥0∞)⁻¹ := by
      rw [hp, ← predMeasure_omegaOne]
      exact (predMeasure_apply_zero_zero_iff omegaOne).2 (Or.inl ⟨rfl, by decide⟩)
    have h11 : ((empiricalPredictorMeasure (fun i ω' ↦ (counterexampleSample i ω').1) ω :
        Measure (Fin 2 × Fin 2)) {(1, 1)}) = (2 : ℝ≥0∞)⁻¹ := by
      rw [hp, ← predMeasure_omegaOne]
      exact (predMeasure_apply_one_one_iff omegaOne).2 (Or.inr ⟨by decide, rfl⟩)
    have hm1 := (predMeasure_apply_zero_zero_iff ω).1 h00
    have hm2 := (predMeasure_apply_one_one_iff ω).1 h11
    rcases ω with ⟨uw₁, uw₂⟩
    rcases hm1 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;>
      rcases hm2 with ⟨h, _⟩ | ⟨_, h⟩ <;> simp_all [omegaOne, omegaTwo]
  · rintro (rfl | rfl)
    · exact ⟨predMeasure_omegaOne, respMeasure_omegaOne⟩
    · exact ⟨predMeasure_omegaTwo, respMeasure_omegaTwo⟩

/-- The conditioning atom `(counterexampleRefPredMeasure, counterexampleRefRespMeasure)` has
strictly positive probability $1/8 > 0$ under `counterexampleMeasure`. -/
theorem counterexample_conditioningAtom_measure_eq :
    (counterexampleMeasure.map fun ω ↦
      (empiricalPredictorMeasure (fun i ω' ↦ (counterexampleSample i ω').1) ω,
       empiricalResponseMeasure (fun i ω' ↦ (counterexampleSample i ω').2) ω))
      {(counterexampleRefPredMeasure, counterexampleRefRespMeasure)} = (8 : ℝ≥0∞)⁻¹ := by
  change (counterexampleMeasure.map counterexampleCondPair)
    {(counterexampleRefPredMeasure, counterexampleRefRespMeasure)} = (8 : ℝ≥0∞)⁻¹
  have hm : Measurable counterexampleCondPair :=
    measurable_empiricalPredictorPair (fun _ ↦ measurable_of_countable _)
      (fun _ ↦ measurable_of_countable _)
  rw [Measure.map_apply hm measurableSet_singleton_refAtom, empiricalPair_preimage_eq,
    counterexampleMeasure_def, Finset.coe_univ.symm,
    Finset.uniformOn_coe_finset_eq_uniformOfFinset, Measure.uniformOfFinset_apply]
  have hne : omegaOne ≠ omegaTwo := by decide
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  norm_num
  have hfilter : (Finset.univ.filter fun x : CounterexampleSampleSpace ↦
      x = omegaOne ∨ x = omegaTwo) = {omegaOne, omegaTwo} := by
    ext x
    simp
  rw [hfilter, Finset.card_pair hne]
  simp only [Nat.cast_ofNat, ENNReal.div_eq_inv_mul]
  rw [show (16 : ℝ≥0∞) = 2 * 8 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    mul_right_comm, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

private lemma measure_inter_eq_of_condDistrib_ae_eq {Ω β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [MeasurableSpace γ] [StandardBorelSpace γ]
    [Nonempty γ] {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → β} {Y₁ Y₂ : Ω → γ}
    (hX : Measurable X) (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    (hae : condDistrib Y₁ X μ =ᵐ[μ.map X] condDistrib Y₂ X μ)
    {x₀ : β} (hx₀_meas : MeasurableSet ({x₀} : Set β)) (hx₀ : μ (X ⁻¹' {x₀}) ≠ 0)
    {B : Set γ} (hB : MeasurableSet B) :
    μ (X ⁻¹' {x₀} ∩ Y₁ ⁻¹' B) = μ (X ⁻¹' {x₀} ∩ Y₂ ⁻¹' B) := by
  classical
  have hx₀_map : (μ.map X) {x₀} ≠ 0 := by
    rwa [Measure.map_apply hX hx₀_meas]
  have hnot_mem : x₀ ∉ {x : β | condDistrib Y₁ X μ x ≠ condDistrib Y₂ X μ x} := by
    intro hmem
    exact hx₀_map (measure_mono_null (Set.singleton_subset_iff.2 hmem) hae)
  have hker_eq : condDistrib Y₁ X μ x₀ = condDistrib Y₂ X μ x₀ := by
    simpa only [Set.mem_ofPred_eq, not_not] using hnot_mem
  have hrect : ∀ Y : Ω → γ, Measurable Y →
      μ (X ⁻¹' {x₀} ∩ Y ⁻¹' B) = ((μ.map X) {x₀}) * condDistrib Y X μ x₀ B := by
    intro Y hY
    have hpre : (fun ω ↦ (X ω, Y ω)) ⁻¹' ({x₀} ×ˢ B) = X ⁻¹' {x₀} ∩ Y ⁻¹' B := by
      ext ω
      simp
    rw [← hpre, ← Measure.map_apply (hX.prodMk hY) (hx₀_meas.prod hB),
      ← compProd_map_condDistrib hX.aemeasurable hY.aemeasurable,
      Measure.compProd_apply (hx₀_meas.prod hB)]
    have hind : ∀ x : β, condDistrib Y X μ x (Prod.mk x ⁻¹' ({x₀} ×ˢ B)) =
        ({x₀} : Set β).indicator (fun _ ↦ condDistrib Y X μ x₀ B) x := by
      intro x
      by_cases hx : x = x₀
      · subst hx
        simp
      · simp [hx]
    simp_rw [hind]
    rw [lintegral_indicator_const hx₀_meas, mul_comm]
  rw [hrect Y₁ hY₁, hrect Y₂ hY₂, hker_eq]

private lemma not_condDistrib_ae_eq_of_refAtom_sep {γ : Type*} [MeasurableSpace γ]
    [StandardBorelSpace γ] [Nonempty γ]
    {Y₁ Y₂ : CounterexampleSampleSpace → γ}
    (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    {B : Set γ} (hB : MeasurableSet B)
    (h₁ : ∀ ω ∈ ({omegaOne, omegaTwo} : Set CounterexampleSampleSpace), Y₁ ω ∉ B)
    (h₂ : ∀ ω ∈ ({omegaOne, omegaTwo} : Set CounterexampleSampleSpace), Y₂ ω ∈ B) :
    ¬ (condDistrib Y₁ counterexampleCondPair counterexampleMeasure
        =ᵐ[counterexampleMeasure.map counterexampleCondPair]
      condDistrib Y₂ counterexampleCondPair counterexampleMeasure) := by
  intro hae
  have hX_meas : Measurable counterexampleCondPair :=
    measurable_empiricalPredictorPair (fun _ ↦ measurable_of_countable _)
      (fun _ ↦ measurable_of_countable _)
  have hx₀ : counterexampleMeasure
      (counterexampleCondPair ⁻¹'
        {(counterexampleRefPredMeasure, counterexampleRefRespMeasure)}) ≠ 0 := by
    rw [← Measure.map_apply hX_meas measurableSet_singleton_refAtom]
    change (counterexampleMeasure.map fun ω ↦
      (empiricalPredictorMeasure (fun i ω' ↦ (counterexampleSample i ω').1) ω,
       empiricalResponseMeasure (fun i ω' ↦ (counterexampleSample i ω').2) ω))
      {(counterexampleRefPredMeasure, counterexampleRefRespMeasure)} ≠ 0
    rw [counterexample_conditioningAtom_measure_eq]
    simp [ENNReal.inv_eq_zero]
  have heq := measure_inter_eq_of_condDistrib_ae_eq hX_meas hY₁ hY₂ hae
    measurableSet_singleton_refAtom hx₀ hB
  rw [empiricalPair_preimage_eq] at heq
  have hlhs : ({omegaOne, omegaTwo} : Set CounterexampleSampleSpace) ∩ Y₁ ⁻¹' B = ∅ := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_and]
    exact h₁ ω
  have hrhs : ({omegaOne, omegaTwo} : Set CounterexampleSampleSpace) ∩ Y₂ ⁻¹' B =
      {omegaOne, omegaTwo} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, and_iff_left_iff_imp]
    exact h₂ ω
  rw [hlhs, hrhs, measure_empty] at heq
  exact hx₀ (by rw [empiricalPair_preimage_eq]; exact heq.symm)

/-- **Refutation of Literal Proposition 1 (`main.tex`, line 284, Predictor-Response Pair)**:
Even though `counterexampleSample` is i.i.d. and $H_0$ holds, for $i = 0$ and
$\tau = \mathrm{swap}(0, 1)$, the conditional distribution of $(f_0(X_0), Y_{\tau(0)})$ given
$(P_2^X, P_2^Y)$ is NOT almost surely equal to that of $(f_0(X_0), Y_0)$. -/
theorem not_literal_prop1_condDistrib_pair :
    ¬ (condDistrib
        (fun ω ↦ (counterexamplePredictor (counterexampleSample 0 ω).1,
          (counterexampleSample ((Equiv.swap (0 : Fin 2) 1) 0) ω).2))
        (fun ω ↦ (empiricalPredictorMeasure (fun i ω' ↦ (counterexampleSample i ω').1) ω,
          empiricalResponseMeasure (fun i ω' ↦ (counterexampleSample i ω').2) ω))
        counterexampleMeasure
        =ᵐ[counterexampleMeasure.map (fun ω ↦
          (empiricalPredictorMeasure (fun i ω' ↦ (counterexampleSample i ω').1) ω,
           empiricalResponseMeasure (fun i ω' ↦ (counterexampleSample i ω').2) ω))]
      condDistrib
        (fun ω ↦ (counterexamplePredictor (counterexampleSample 0 ω).1,
          (counterexampleSample 0 ω).2))
        (fun ω ↦ (empiricalPredictorMeasure (fun i ω' ↦ (counterexampleSample i ω').1) ω,
          empiricalResponseMeasure (fun i ω' ↦ (counterexampleSample i ω').2) ω))
        counterexampleMeasure) := by
  let B : Set (ℝ × ℝ) := {((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (1 : ℝ))}
  refine not_condDistrib_ae_eq_of_refAtom_sep (B := B) (measurable_of_countable _)
    (measurable_of_countable _) ((MeasurableSet.singleton _).insert _) ?_ ?_
  · rintro ω (rfl | rfl) <;>
      simp [B, omegaOne, omegaTwo, counterexampleSample, counterexampleTrial,
        counterexamplePredictor]
  · rintro ω (rfl | rfl) <;>
      simp [B, omegaOne, omegaTwo, counterexampleSample, counterexampleTrial,
        counterexamplePredictor]

/-- **Refutation of Literal Proposition 1
(`main.tex`, line 284, Family Form Eq. (2))**:
The conditional distribution of the $\mathcal{F}$-indexed family
$\big((f(X_0), Y_{\tau(0)})\big)_{f \in \mathcal{F}}$ given $(P_2^X, P_2^Y)$ differs between
$\tau = \mathrm{swap}(0, 1)$ and $\tau = 1$ on a set of strictly positive pushforward measure. -/
theorem not_literal_prop1_condDistrib_family :
    ¬ (condDistrib
        (fun ω (f : counterexampleClass) ↦
          (f.1 (counterexampleSample 0 ω).1,
            (counterexampleSample ((Equiv.swap (0 : Fin 2) 1) 0) ω).2))
        (fun ω ↦ (empiricalPredictorMeasure (fun i ω' ↦ (counterexampleSample i ω').1) ω,
          empiricalResponseMeasure (fun i ω' ↦ (counterexampleSample i ω').2) ω))
        counterexampleMeasure
        =ᵐ[counterexampleMeasure.map (fun ω ↦
          (empiricalPredictorMeasure (fun i ω' ↦ (counterexampleSample i ω').1) ω,
           empiricalResponseMeasure (fun i ω' ↦ (counterexampleSample i ω').2) ω))]
      condDistrib
        (fun ω (f : counterexampleClass) ↦
          (f.1 (counterexampleSample 0 ω).1, (counterexampleSample 0 ω).2))
        (fun ω ↦ (empiricalPredictorMeasure (fun i ω' ↦ (counterexampleSample i ω').1) ω,
          empiricalResponseMeasure (fun i ω' ↦ (counterexampleSample i ω').2) ω))
        counterexampleMeasure) := by
  let f₀ : counterexampleClass := ⟨counterexamplePredictor, Set.mem_singleton _⟩
  let B : Set (counterexampleClass → ℝ × ℝ) :=
    {g | g f₀ ∈ ({((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ))}
  refine not_condDistrib_ae_eq_of_refAtom_sep (B := B)
    (measurable_pi_iff.2 fun _ ↦ measurable_of_countable _)
    (measurable_pi_iff.2 fun _ ↦ measurable_of_countable _)
    (((MeasurableSet.singleton _).insert _).preimage (measurable_pi_apply f₀)) ?_ ?_
  · rintro ω (rfl | rfl) <;>
      simp [B, f₀, omegaOne, omegaTwo, counterexampleSample, counterexampleTrial,
        counterexamplePredictor]
  · rintro ω (rfl | rfl) <;>
      simp [B, f₀, omegaOne, omegaTwo, counterexampleSample, counterexampleTrial,
        counterexamplePredictor]

/-- Because `counterexampleClass = {counterexamplePredictor}` is a singleton,
`counterexamplePredictor` is an empirical risk minimizer for every loss function $L$ and dataset
$(x, y)$. -/
theorem counterexamplePredictor_isEmpiricalRiskMinimizer
    (L : ℝ → ℝ → ℝ) (x : Fin 2 → Fin 2 × Fin 2) (y : Fin 2 → ℝ) :
    IsEmpiricalRiskMinimizer counterexampleClass L x y counterexamplePredictor :=
  ⟨Set.mem_singleton _, fun f hf ↦ by
    rw [counterexampleClass_def, Set.mem_singleton_iff] at hf
    subst hf
    exact le_rfl⟩

private lemma sampleRSquared_omegaOne_id :
    sampleRSquared counterexamplePredictor
      (fun i ↦ (counterexampleSample i omegaOne).1)
      (fun i ↦ (counterexampleSample i omegaOne).2) = 1 := by
  rw [sampleRSquared_def, Statistics.sampleMean_def, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [Fintype.card_fin, Nat.cast_ofNat, omegaOne, counterexampleSample,
    counterexampleTrial, counterexamplePredictor, ↓reduceIte, Fin.val_zero, Nat.cast_zero]
  norm_num

private lemma sampleRSquared_omegaTwo_id :
    sampleRSquared counterexamplePredictor
      (fun i ↦ (counterexampleSample i omegaTwo).1)
      (fun i ↦ (counterexampleSample i omegaTwo).2) = 1 := by
  rw [sampleRSquared_def, Statistics.sampleMean_def, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [Fintype.card_fin, Nat.cast_ofNat, omegaTwo, counterexampleSample,
    counterexampleTrial, counterexamplePredictor, ↓reduceIte, one_ne_zero, Fin.val_zero,
    Fin.val_one, Nat.cast_zero, Nat.cast_one]
  norm_num

private lemma sampleRSquared_omegaOne_swap :
    sampleRSquared counterexamplePredictor
      (fun i ↦ (counterexampleSample i omegaOne).1)
      (fun i ↦ (counterexampleSample (Equiv.swap 0 1 i) omegaOne).2) = -3 := by
  rw [sampleRSquared_def, Statistics.sampleMean_def, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [Fintype.card_fin, Nat.cast_ofNat, omegaOne, counterexampleSample,
    counterexampleTrial, counterexamplePredictor, Equiv.swap_apply_left, Equiv.swap_apply_right,
    ↓reduceIte, Fin.val_zero, Nat.cast_zero]
  norm_num

private lemma sampleRSquared_omegaTwo_swap :
    sampleRSquared counterexamplePredictor
      (fun i ↦ (counterexampleSample i omegaTwo).1)
      (fun i ↦ (counterexampleSample (Equiv.swap 0 1 i) omegaTwo).2) = -3 := by
  rw [sampleRSquared_def, Statistics.sampleMean_def, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [Fintype.card_fin, Nat.cast_ofNat, omegaTwo, counterexampleSample,
    counterexampleTrial, counterexamplePredictor, Equiv.swap_apply_left, Equiv.swap_apply_right,
    ↓reduceIte, one_ne_zero, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
  norm_num

/-- **Refutation of Literal Proposition 2**:
Even though `counterexampleSample` is i.i.d., $H_0$ holds, and `counterexamplePredictor` minimizes
empirical risk over $\mathcal{F}$ for every loss function, the conditional distribution of $R^2$
given $(P_2^X, P_2^Y)$ equals $\delta_1$ for $\tau = 1$ and $\delta_{-3}$ for
$\tau = \mathrm{swap}(0, 1)$ on the positive-probability atom
`(counterexampleRefPredMeasure, counterexampleRefRespMeasure)`, hence depends on $\tau$. -/
theorem not_literal_prop2_condDistrib_rSquared :
    ¬ (condDistrib
        (fun ω ↦ sampleRSquared counterexamplePredictor
          (fun i ↦ (counterexampleSample i ω).1)
          (fun i ↦ (counterexampleSample ((Equiv.swap (0 : Fin 2) 1) i) ω).2))
        (fun ω ↦ (empiricalPredictorMeasure (fun i ω' ↦ (counterexampleSample i ω').1) ω,
          empiricalResponseMeasure (fun i ω' ↦ (counterexampleSample i ω').2) ω))
        counterexampleMeasure
        =ᵐ[counterexampleMeasure.map (fun ω ↦
          (empiricalPredictorMeasure (fun i ω' ↦ (counterexampleSample i ω').1) ω,
           empiricalResponseMeasure (fun i ω' ↦ (counterexampleSample i ω').2) ω))]
      condDistrib
        (fun ω ↦ sampleRSquared counterexamplePredictor
          (fun i ↦ (counterexampleSample i ω).1)
          (fun i ↦ (counterexampleSample i ω).2))
        (fun ω ↦ (empiricalPredictorMeasure (fun i ω' ↦ (counterexampleSample i ω').1) ω,
          empiricalResponseMeasure (fun i ω' ↦ (counterexampleSample i ω').2) ω))
        counterexampleMeasure) := by
  refine not_condDistrib_ae_eq_of_refAtom_sep (measurable_of_countable _)
    (measurable_of_countable _) (MeasurableSet.singleton (1 : ℝ)) ?_ ?_
  · rintro ω (rfl | rfl)
    · rw [Set.mem_singleton_iff, sampleRSquared_omegaOne_swap]
      norm_num
    · rw [Set.mem_singleton_iff, sampleRSquared_omegaTwo_swap]
      norm_num
  · rintro ω (rfl | rfl)
    · exact sampleRSquared_omegaOne_id
    · exact sampleRSquared_omegaTwo_id

end CounterexampleProofs

end Papers.arxiv_2305_02685
