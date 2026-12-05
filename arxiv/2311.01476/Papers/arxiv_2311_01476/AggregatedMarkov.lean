module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangyuan Lin, "Applications of the Theory
   of Aggregated Markov Processes in Stochastic Learning Theory", arXiv:2311.01476 (v1),
   https://arxiv.org/abs/2311.01476. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.AggregatedMarkov
public import PaperLib.Probability.MarkovChain.BurkeRosenblattLumpability
public import PaperLib.Probability.MarkovChain.CameronLumpability
public import PaperLib.Probability.MarkovChain.CompleteConnection

/-!
# Aggregated Markov Processes and Random Systems with Complete Connections

This module formalizes Sections 1, 1.1, 2 (Theorem 2.1), and 2.1 (Theorem 2.2) of Fangyuan Lin,
*Applications of the Theory of Aggregated Markov Processes in Stochastic Learning Theory*
(`arXiv:2311.01476v1`) on top of the canonical carriers and general theorems in
`PaperLib.Probability.MarkovChain`:

* `PaperLib.Probability.MarkovChain.CompleteConnection`: Norman's (1968)
  `ProbabilityTheory.RandomSystemCompleteConnection` $((X, \mathscr{B}), (E, \mathscr{G}), P, \mu)$
  together with `stateKernel`, `stateEventKernel`, `stateChainLaw`, `stateEventChainLaw`,
  `stateEventChainLaw_condExp_event`, `stateEventChainLaw_ae_update`, and
  `stateEventChainLaw_map_fst`.
* `PaperLib.Probability.MarkovChain.AggregatedMarkov`: `aggregatedPath`, `aggregatedProcess`,
  `aggregatedChainLaw`, `aggregatedFiltration`, one-to-one preservation of Markovianity and
  filtrations, and the finite non-Markovian aggregated Markov counterexample.
* `PaperLib.Probability.MarkovChain.BurkeRosenblattLumpability`: `IsBurkeRosenblattLumpable`,
  `lumpedKernel`, `stepLumpedKernel`, reachable-support time-inhomogeneous Markovianity, and the
  3-state reachable-lumpable non-homogeneous witness.
* `PaperLib.Probability.MarkovChain.CameronLumpability`: `IsCameronLumpable`,
  `sectionLumpedKernel`, `fstLumpedKernel`, conditional-expectation Markov property on general
  measurable spaces, and the non-atomic continuous product witness.

## Source correspondence

* Section 1 (`main.tex:121-122`): `amp_generally_not_markov`, `one_to_one_filtration_eq_equiv`,
  `one_to_one_filtration_eq_embedding`, `one_to_one_preserves_markov_equiv`,
  `one_to_one_preserves_markov_embedding`, `one_to_one_preserves_markov_injective`.
* Section 1.1 (`main.tex:128-142`): `rscc_update_ae`, `rscc_cond_event_kernel`,
  `rscc_state_marginal_law`, `rscc_isMarkovChain_state`, `rscc_isMarkovChain_stateEvent`,
  `rscc_nonvacuity`.
* Section 2, Theorem 2.1 (`\label{simplest}`, `main.tex:148-162`):
  `theorem2_1_burke_rosenblatt_cond_eq_of_lumpable`, `theorem2_1_burke_rosenblatt_inhomog_cond_eq`,
  `theorem2_1_burke_rosenblatt_of_cond_eq_inhomog`, `theorem2_1_burke_rosenblatt_homogeneous`,
  `theorem2_1_remark1_same_information`, `theorem2_1_remark2_inhomogeneous_witness`.
* Section 2.1, Theorem 2.2 (`main.tex:190-199`):
  `theorem2_2_cameron_cond_eq_chain`, `theorem2_2_cameron_cond_history_eq_fiber`,
  `theorem2_2_cameron_of_section`, `theorem2_2_cameron_fst`, `theorem2_2_continuous_witness`.
-/

public section

noncomputable section

open MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2311_01476

/-! ### Section 1: Aggregated Markov Processes (`main.tex:121-122`) -/

/-- **Section 1, Bullet 1 (`main.tex:121`).** Aggregated Markov processes are generally not Markov:
there exists a finite probability initial measure, a homogeneous Markov kernel on `Fin 3`, and a
surjective many-to-one projection `Fin 3 → Bool` whose aggregated process is neither a homogeneous
nor a time-inhomogeneous Markov chain (nor `IsMarkovChain` relative to its own natural
filtration). -/
theorem amp_generally_not_markov :
    Function.Surjective nonMarkovAmpProj ∧
      (∀ (κ : ℕ → Kernel Bool Bool) [∀ n, IsMarkovKernel (κ n)],
        aggregatedChainLaw nonMarkovAmpInit nonMarkovAmpKernel nonMarkovAmpProj ≠
          inhomogMarkovLaw (nonMarkovAmpInit.map nonMarkovAmpProj) κ) ∧
      (∀ (Q : Kernel Bool Bool) [IsMarkovKernel Q],
        aggregatedChainLaw nonMarkovAmpInit nonMarkovAmpKernel nonMarkovAmpProj ≠
          markovChainLaw (nonMarkovAmpInit.map nonMarkovAmpProj) Q) ∧
      ¬ ∃ (Q : Kernel Bool Bool) (_ : IsMarkovKernel Q),
        IsMarkovChain (aggregatedFiltration nonMarkovAmpProj Measurable.of_discrete)
          (fun n (ω : ℕ → Fin 3) ↦ nonMarkovAmpProj (ω n)) Q
          (markovChainLaw nonMarkovAmpInit nonMarkovAmpKernel) :=
  ⟨surjective_nonMarkovAmpProj,
   aggregatedChainLaw_nonMarkovAmp_ne_inhomogMarkovLaw,
   aggregatedChainLaw_nonMarkovAmp_ne_markovChainLaw,
   not_isMarkovChain_nonMarkovAmp⟩

/-- **Section 1, Bullet 2 (`main.tex:122`, equivalence form).** A one-to-one measurable
equivalence $e : S_Z \simeq_{\mathrm{m}} S_Y$ generates the exact same history filtration as the
underlying chain (`aggregatedFiltration e = Filtration.piLE`). -/
theorem one_to_one_filtration_eq_equiv {S_Z S_Y : Type*} [MeasurableSpace S_Z]
    [MeasurableSpace S_Y] (e : S_Z ≃ᵐ S_Y) :
    aggregatedFiltration e e.measurable = Filtration.piLE :=
  aggregatedFiltration_measurableEquiv_eq_piLE e

/-- **Section 1, Bullet 2 (`main.tex:122`, embedding form).** A measurable embedding
$f : S_Z \to S_Y$ generates the exact same history filtration as the underlying chain. -/
theorem one_to_one_filtration_eq_embedding {S_Z S_Y : Type*} [Nonempty S_Z] [MeasurableSpace S_Z]
    [MeasurableSpace S_Y] {f : S_Z → S_Y} (hf : MeasurableEmbedding f) :
    aggregatedFiltration f hf.measurable = Filtration.piLE :=
  aggregatedFiltration_measurableEmbedding_eq_piLE hf

/-- **Section 1, Bullet 2 (`main.tex:122`).** Under a measurable equivalence $e : S_Z \simeq_m S_Y$,
the aggregated chain has exact Markov path law `markovChainLaw (ν.map e) (equivKernel P e)` and
remains a Markov chain relative to its aggregated history filtration. -/
theorem one_to_one_preserves_markov_equiv {S_Z S_Y : Type*} [MeasurableSpace S_Z]
    [MeasurableSpace S_Y] (ν : Measure S_Z) [IsFiniteMeasure ν] (P : Kernel S_Z S_Z)
    [IsMarkovKernel P] (e : S_Z ≃ᵐ S_Y) :
    aggregatedChainLaw ν P e = markovChainLaw (ν.map e) (equivKernel P e) ∧
      IsMarkovChain (aggregatedFiltration e e.measurable) (fun n (ω : ℕ → S_Z) ↦ e (ω n))
        (equivKernel P e) (markovChainLaw ν P) :=
  ⟨aggregatedChainLaw_measurableEquiv ν P e, isMarkovChain_aggregated_measurableEquiv ν P e⟩

/-- **Section 1, Bullet 2 (`main.tex:122`).** Under any measurable embedding $f : S_Z \to S_Y$
with nonempty $S_Z$, the aggregated chain has exact Markov path law
`markovChainLaw (ν.map f) (embeddingKernel P hf)` and remains a Markov chain. -/
theorem one_to_one_preserves_markov_embedding {S_Z S_Y : Type*} [Nonempty S_Z]
    [MeasurableSpace S_Z] [MeasurableSpace S_Y] (ν : Measure S_Z) [IsFiniteMeasure ν]
    (P : Kernel S_Z S_Z) [IsMarkovKernel P] {f : S_Z → S_Y} (hf : MeasurableEmbedding f) :
    aggregatedChainLaw ν P f = markovChainLaw (ν.map f) (embeddingKernel P hf) ∧
      IsMarkovChain (aggregatedFiltration f hf.measurable) (fun n (ω : ℕ → S_Z) ↦ f (ω n))
        (embeddingKernel P hf) (markovChainLaw ν P) :=
  ⟨aggregatedChainLaw_measurableEmbedding ν P hf,
   isMarkovChain_aggregated_measurableEmbedding ν P hf⟩

/-- **Section 1, Bullet 2 (`main.tex:122`, discrete injective form).** Any injective function
$f : S_Z \to S_Y$ between discrete measurable spaces maps a Markov chain to a Markov chain. -/
theorem one_to_one_preserves_markov_injective {S_Z S_Y : Type*} [Nonempty S_Z]
    [MeasurableSpace S_Z] [MeasurableSpace S_Y] [DiscreteMeasurableSpace S_Z]
    [DiscreteMeasurableSpace S_Y] (ν : Measure S_Z) [IsFiniteMeasure ν] (P : Kernel S_Z S_Z)
    [IsMarkovKernel P] {f : S_Z → S_Y} (hf : Function.Injective f) :
    ∃ (Q : Kernel S_Y S_Y) (_ : IsMarkovKernel Q),
      aggregatedChainLaw ν P f = markovChainLaw (ν.map f) Q ∧
      IsMarkovChain (aggregatedFiltration f Measurable.of_discrete)
        (fun n (ω : ℕ → S_Z) ↦ f (ω n)) Q (markovChainLaw ν P) := by
  let hf_emb : MeasurableEmbedding f :=
    { injective := hf
      measurable := Measurable.of_discrete
      measurableSet_image' := fun _ _ ↦ MeasurableSet.of_discrete }
  exact ⟨embeddingKernel P hf_emb, inferInstance,
    aggregatedChainLaw_measurableEmbedding ν P hf_emb,
    isMarkovChain_aggregated_measurableEmbedding ν P hf_emb⟩

/-! ### Section 1.1: Random Systems with Complete Connections (`main.tex:126-143`) -/

section RandomSystems

variable {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]

/-- **Section 1.1 (`main.tex:137`).** In a `RandomSystemCompleteConnection`, the deterministic
update identity $X_{n+1} = \mu(X_n, E_n)$ holds almost surely under `sys.stateEventChainLaw ν`. -/
theorem rscc_update_ae [MeasurableEq X] (sys : RandomSystemCompleteConnection X E)
    (ν : Measure X) [IsFiniteMeasure ν] (n : ℕ) :
    ∀ᵐ ω ∂(sys.stateEventChainLaw ν), (ω (n + 1)).1 = sys.update (ω n).1 (ω n).2 :=
  sys.stateEventChainLaw_ae_update ν n

/-- **Section 1.1 (`main.tex:139`).** Conditional event-kernel equation
$P(X_n, A) = \mathbb{P}(E_n \in A \mid X_n, E_{n-1}, \dots)$ expressed as conditional
expectation with respect to the pre-event history filtration `stateEventFiltration X E n`. -/
theorem rscc_cond_event_kernel (sys : RandomSystemCompleteConnection X E) (ν : Measure X)
    [IsFiniteMeasure ν] (n : ℕ) {A : Set E} (hA : MeasurableSet A) :
    (sys.stateEventChainLaw ν)[((fun ω : ℕ → X × E ↦ (ω n).2) ⁻¹' A).indicator
        (fun _ : ℕ → X × E ↦ (1 : ℝ)) |
        RandomSystemCompleteConnection.stateEventFiltration X E n] =ᵐ[sys.stateEventChainLaw ν]
      fun ω ↦ (sys.kernel (ω n).1).real A :=
  sys.stateEventChainLaw_condExp_event ν n hA

/-- **Section 1.1 (`main.tex:131-142`).** Under `sys.stateEventChainLaw ν`, the state process
$n \mapsto X_n$ has exact path law `sys.stateChainLaw ν`. -/
theorem rscc_state_marginal_law (sys : RandomSystemCompleteConnection X E) (ν : Measure X)
    [IsFiniteMeasure ν] :
    (sys.stateEventChainLaw ν).map (fun ω n ↦ (ω n).1) = sys.stateChainLaw ν :=
  sys.stateEventChainLaw_map_fst ν

/-- **Section 1.1.** The state sequence $(X_n)$ is a Markov chain with kernel `sys.stateKernel`
under `sys.stateChainLaw ν`. -/
theorem rscc_isMarkovChain_state (sys : RandomSystemCompleteConnection X E) (ν : Measure X)
    [IsFiniteMeasure ν] :
    IsMarkovChain Filtration.piLE (fun n (ω : ℕ → X) ↦ ω n) sys.stateKernel
      (sys.stateChainLaw ν) :=
  sys.isMarkovChain_stateChainLaw ν

/-- **Section 1.1.** The joint state-event sequence $(X_n, E_n)$ is a Markov chain with kernel
`sys.stateEventKernel` under `sys.stateEventChainLaw ν`. -/
theorem rscc_isMarkovChain_stateEvent (sys : RandomSystemCompleteConnection X E) (ν : Measure X)
    [IsFiniteMeasure ν] :
    IsMarkovChain Filtration.piLE (fun n (ω : ℕ → X × E) ↦ ω n) sys.stateEventKernel
      (sys.stateEventChainLaw ν) :=
  sys.isMarkovChain_stateEventChainLaw ν

/-- Concrete nontrivial witness confirming `RandomSystemCompleteConnection` instantiates cleanly on
a two-state non-deterministic toggle system. -/
theorem rscc_nonvacuity :
    Nontrivial Bool ∧
      boolToggleSystem.stateKernel false {true} = 1 / 4 ∧
      (boolToggleSystem.stateEventChainLaw (Measure.dirac false)).map (fun ω n ↦ (ω n).1) =
        boolToggleSystem.stateChainLaw (Measure.dirac false) ∧
      (∀ᵐ ω ∂(boolToggleSystem.stateEventChainLaw (Measure.dirac false)),
        (ω 1).1 = boolToggleSystem.update (ω 0).1 (ω 0).2) :=
  boolToggleSystem_nonvacuity

end RandomSystems

/-! ### Section 2, Theorem 2.1: Burke and Rosenblatt (1958) (`main.tex:148-162`) -/

section Theorem21

variable {S_Z S_Y : Type*} [MeasurableSpace S_Z] [MeasurableSpace S_Y]

/-- **Section 2, Theorem 2.1 forward characterization (`main.tex:155`).** Under
`IsBurkeRosenblattLumpable P f`, for any reachable $z$ at time $n$ and measurable $B$,
$\mathbb{P}(Y_{n+1} \in B \mid Z_n = z) = \mathbb{P}(Y_{n+1} \in B \mid Y_n = f(z))
= \mathbb{P}(Y_{n+1} \in B \mid Z_n \in f^{-1}(\{f(z)\}))$. -/
theorem theorem2_1_burke_rosenblatt_cond_eq_of_lumpable [MeasurableSingletonClass S_Z]
    [MeasurableSingletonClass S_Y] (ν : Measure S_Z) [IsFiniteMeasure ν] (P : Kernel S_Z S_Z)
    [IsMarkovKernel P] {f : S_Z → S_Y} (hf : Measurable f) (hP : IsBurkeRosenblattLumpable P f)
    (n : ℕ) (z : S_Z) {B : Set S_Y} (hB : MeasurableSet B)
    (hz : markovChainLaw ν P {ω | ω n = z} ≠ 0) :
    ((markovChainLaw ν P)[|{ω | ω n = z}]) {ω | f (ω (n + 1)) ∈ B} =
        ((markovChainLaw ν P)[|{ω | f (ω n) = f z}]) {ω | f (ω (n + 1)) ∈ B} ∧
      ((markovChainLaw ν P)[|{ω | f (ω n) = f z}]) {ω | f (ω (n + 1)) ∈ B} =
        ((markovChainLaw ν P)[|{ω | ω n ∈ f ⁻¹' {f z}}]) {ω | f (ω (n + 1)) ∈ B} :=
  burke_rosenblatt_cond_eq_chain ν P hf hP n z hB hz

/-- **Section 2, Theorem 2.1 time-inhomogeneous conditional characterization (`main.tex:155`).**
Inhomogeneous reachable-support version of the Burke–Rosenblatt conditional probability chain. -/
theorem theorem2_1_burke_rosenblatt_inhomog_cond_eq [Countable S_Z] [MeasurableSingletonClass S_Z]
    [MeasurableSingletonClass S_Y] (ν : Measure S_Z) [IsFiniteMeasure ν]
    (η : ℕ → Kernel S_Z S_Z) [∀ n, IsMarkovKernel (η n)] {f : S_Z → S_Y} (hf : Measurable f)
    (n : ℕ)
    (hlump : ∀ z z' : S_Z,
      inhomogMarkovLaw ν η {ω | ω n = z} ≠ 0 →
      inhomogMarkovLaw ν η {ω | ω n = z'} ≠ 0 →
      f z = f z' → (η n z).map f = (η n z').map f)
    (z : S_Z) {B : Set S_Y} (hB : MeasurableSet B)
    (hz : inhomogMarkovLaw ν η {ω | ω n = z} ≠ 0) :
    ((inhomogMarkovLaw ν η)[|{ω | ω n = z}]) {ω | f (ω (n + 1)) ∈ B} =
        ((inhomogMarkovLaw ν η)[|{ω | f (ω n) = f z}]) {ω | f (ω (n + 1)) ∈ B} ∧
      ((inhomogMarkovLaw ν η)[|{ω | f (ω n) = f z}]) {ω | f (ω (n + 1)) ∈ B} =
        ((inhomogMarkovLaw ν η)[|{ω | ω n ∈ f ⁻¹' {f z}}]) {ω | f (ω (n + 1)) ∈ B} :=
  burke_rosenblatt_inhomog_cond_eq_chain ν η hf n hlump z hB hz

/-- **Section 2, Theorem 2.1 (`\label{simplest}`, `main.tex:148-158` & Remark 2).** Let $Z_n$ be
a Markov chain on countable $S_Z$ with transition kernel $P$, and $Y_n = f(Z_n)$ for measurable
$f : S_Z \to S_Y$. Suppose for every time $n$ and every reachable state $z$ at time $n$ that
$\mathbb{P}(Y_{n+1} \in B \mid Z_n = z) = \mathbb{P}(Y_{n+1} \in B \mid Y_n = f(z))$ (which
automatically coincides with $\mathbb{P}(Y_{n+1} \in B \mid Z_n \in f^{-1}(\{f(z)\}))$). Then $Y_n$
is a (possibly time-inhomogeneous) Markov chain with exact Markov path law
`inhomogMarkovLaw (ν.map f) (fun n ↦ stepLumpedKernel (markovChainLaw ν P) (fun _ ↦ P) n f hf)`
and satisfies the aggregated-filtration conditional Markov property at every step $n$. -/
theorem theorem2_1_burke_rosenblatt_of_cond_eq_inhomog [Countable S_Z]
    [MeasurableSingletonClass S_Z] [Nonempty S_Z] [Countable S_Y] [MeasurableSingletonClass S_Y]
    (ν : Measure S_Z) [IsFiniteMeasure ν] (P : Kernel S_Z S_Z) [IsMarkovKernel P]
    {f : S_Z → S_Y} (hf : Measurable f)
    (hcond : ∀ (n : ℕ) (z : S_Z) (B : Set S_Y), MeasurableSet B →
      markovChainLaw ν P {ω | ω n = z} ≠ 0 →
      ((markovChainLaw ν P)[|{ω | ω n = z}]) {ω | f (ω (n + 1)) ∈ B} =
        ((markovChainLaw ν P)[|{ω | f (ω n) = f z}]) {ω | f (ω (n + 1)) ∈ B}) :
    aggregatedChainLaw ν P f =
        inhomogMarkovLaw (ν.map f)
          (fun n ↦ stepLumpedKernel (markovChainLaw ν P) (fun _ ↦ P) n f hf) ∧
      (∀ (n : ℕ) {B : Set S_Y}, MeasurableSet B →
        (markovChainLaw ν P)[((fun ω : ℕ → S_Z ↦ f (ω (n + 1))) ⁻¹' B).indicator 1 |
            aggregatedFiltration f hf n] =ᵐ[markovChainLaw ν P]
          fun ω ↦
            (stepLumpedKernel (markovChainLaw ν P) (fun _ ↦ P) n f hf (f (ω n))).real B) := by
  have hlump : ∀ n (z z' : S_Z),
      markovChainLaw ν P {ω | ω n = z} ≠ 0 →
      markovChainLaw ν P {ω | ω n = z'} ≠ 0 →
      f z = f z' → (P z).map f = (P z').map f := by
    intro n z z' hz hz' hzz'
    ext B hB
    rw [Measure.map_apply hf hB, Measure.map_apply hf hB,
      ← cond_singleton_aggregated_succ_eq ν P hf n z hB hz,
      ← cond_singleton_aggregated_succ_eq ν P hf n z' hB hz',
      hcond n z B hB hz, hcond n z' B hB hz', hzz']
  refine ⟨markovChainLaw_aggregatedPath_inhomog_of_reachable ν P hf hlump, fun n B hB ↦ ?_⟩
  have hconst : markovChainLaw ν P = inhomogMarkovLaw ν (fun _ ↦ P) :=
    (inhomogMarkovLaw_const ν P).symm
  have hce := condExp_indicator_succ_aggregated_of_reachable ν (fun _ ↦ P) hf
    (fun n z z' hz hz' ↦ hlump n z z' (by simpa [← hconst] using hz)
      (by simpa [← hconst] using hz')) n hB
  simpa only [← hconst] using hce

/-- **Section 2, Theorem 2.1 (homogeneous form, `main.tex:148-158`).** Under global
Burke–Rosenblatt lumpability `IsBurkeRosenblattLumpable P f` (with countable discrete $S_Y$ and
nonempty $S_Z$), $Y_n = f(Z_n)$ is a homogeneous Markov chain with lumped kernel
`lumpedKernel P f` relative to both `aggregatedFiltration f hf` and `Filtration.piLE`. -/
theorem theorem2_1_burke_rosenblatt_homogeneous [Nonempty S_Z] [Countable S_Y]
    [MeasurableSingletonClass S_Y] (ν : Measure S_Z) [IsFiniteMeasure ν] (P : Kernel S_Z S_Z)
    [IsMarkovKernel P] {f : S_Z → S_Y} (hf : Measurable f) (hP : IsBurkeRosenblattLumpable P f) :
    aggregatedChainLaw ν P f = markovChainLaw (ν.map f) (lumpedKernel P f hf) ∧
      IsMarkovChain (aggregatedFiltration f hf) (fun n (ω : ℕ → S_Z) ↦ f (ω n))
        (lumpedKernel P f hf) (markovChainLaw ν P) ∧
      IsMarkovChain Filtration.piLE (fun n (ω : ℕ → S_Z) ↦ f (ω n))
        (lumpedKernel P f hf) (markovChainLaw ν P) :=
  ⟨burke_rosenblatt_aggregated_markov ν P hf hP,
   isMarkovChain_aggregated_of_burke_rosenblatt ν P hf hP,
   isMarkovChain_piLE_of_burke_rosenblatt ν P hf hP⟩

/-- **Section 2, Remark 1 (`main.tex:159-160`).** The hypothesis of Theorem 2.1 expresses that
$Y_n$ contains the same information as $Z_n$ for predicting $Y_{n+1}$: conditioning $Y_{n+1} \in B$
on $Z_n = z$ gives the same probability as conditioning on $Y_n = f(z)$, and under full-support
conditional equality `IsBurkeRosenblattLumpable P f` holds. -/
theorem theorem2_1_remark1_same_information [MeasurableSingletonClass S_Z]
    [MeasurableSingletonClass S_Y] (ν : Measure S_Z) [IsFiniteMeasure ν] (P : Kernel S_Z S_Z)
    [IsMarkovKernel P] {f : S_Z → S_Y} (hf : Measurable f) (n : ℕ)
    (hpos : ∀ z : S_Z, markovChainLaw ν P {ω | ω n = z} ≠ 0)
    (hcond : ∀ (z : S_Z) (B : Set S_Y), MeasurableSet B →
      ((markovChainLaw ν P)[|{ω | ω n = z}]) {ω | f (ω (n + 1)) ∈ B} =
        ((markovChainLaw ν P)[|{ω | f (ω n) = f z}]) {ω | f (ω (n + 1)) ∈ B}) :
    IsBurkeRosenblattLumpable P f ∧
      (∀ (m : ℕ) (z : S_Z) {B : Set S_Y}, MeasurableSet B →
        markovChainLaw ν P {ω | ω m = z} ≠ 0 →
        ((markovChainLaw ν P)[|{ω | ω m = z}]) {ω | f (ω (m + 1)) ∈ B} =
          ((markovChainLaw ν P)[|{ω | f (ω m) = f z}]) {ω | f (ω (m + 1)) ∈ B}) := by
  have hP := isBurkeRosenblattLumpable_of_cond_eq ν P hf n hpos hcond
  exact ⟨hP, fun m z B hB hz ↦ (burke_rosenblatt_cond_eq_chain ν P hf hP m z hB hz).1⟩

/-- **Section 2, Remark 2 (`main.tex:161-162`).** The aggregated Markov process $Y$ produced by
Theorem 2.1 need not be time-homogeneous: `inhomogLumpableKernel` with initial measure
`inhomogLumpableInit` and aggregation `inhomogLumpableProj` fails global
`IsBurkeRosenblattLumpable`, satisfies reachable-support lumpability at every $n \in \mathbb{N}$
(hence yields an inhomogeneous Markov path law), yet does not coincide with
`markovChainLaw (inhomogLumpableInit.map inhomogLumpableProj) Q` for any homogeneous kernel $Q$. -/
theorem theorem2_1_remark2_inhomogeneous_witness :
    ¬ IsBurkeRosenblattLumpable inhomogLumpableKernel inhomogLumpableProj ∧
      aggregatedChainLaw inhomogLumpableInit inhomogLumpableKernel inhomogLumpableProj =
        inhomogMarkovLaw (inhomogLumpableInit.map inhomogLumpableProj)
          (fun n ↦ stepLumpedKernel
            (markovChainLaw inhomogLumpableInit inhomogLumpableKernel)
            (fun _ ↦ inhomogLumpableKernel) n inhomogLumpableProj Measurable.of_discrete) ∧
      (∀ (Q : Kernel Bool Bool) [IsMarkovKernel Q],
        aggregatedChainLaw inhomogLumpableInit inhomogLumpableKernel inhomogLumpableProj ≠
          markovChainLaw (inhomogLumpableInit.map inhomogLumpableProj) Q) :=
  ⟨inhomogLumpable_not_isBurkeRosenblattLumpable,
   inhomogLumpable_aggregatedChainLaw_eq_inhomogMarkovLaw,
   inhomogLumpable_aggregatedChainLaw_ne_markovChainLaw⟩

end Theorem21

/-! ### Section 2.1, Theorem 2.2: Cameron (1973) (`main.tex:190-199`) -/

section Theorem22

variable {S_Z S_Y : Type*} [MeasurableSpace S_Z] [MeasurableSpace S_Y]

/-- **Section 2.1, Theorem 2.2 conditional-probability form (`main.tex:192-195`).** On general
(possibly uncountable) measurable spaces with measurable singletons, Cameron $n$-step lumpability
`IsCameronLumpable P f` implies equality of $k$-step conditional distributions given $Z_n = z$,
$Y_n = f(z)$, or $Z_n \in f^{-1}(\{f(z)\})$, as well as invariance under any measurable past event
$E \subseteq \{Y_n = f(z)\}$. -/
theorem theorem2_2_cameron_cond_eq_chain [MeasurableSingletonClass S_Z]
    [MeasurableSingletonClass S_Y] (ν : Measure S_Z) [IsFiniteMeasure ν] (P : Kernel S_Z S_Z)
    [IsMarkovKernel P] {f : S_Z → S_Y} (hf : Measurable f) (hP : IsCameronLumpable P f)
    (n k : ℕ) (z : S_Z) {B : Set S_Y} (hB : MeasurableSet B)
    (hz : markovChainLaw ν P {ω | ω n = z} ≠ 0) :
    ((markovChainLaw ν P)[|{ω | ω n = z}]) {ω | f (ω (n + k)) ∈ B} =
        ((markovChainLaw ν P)[|{ω | f (ω n) = f z}]) {ω | f (ω (n + k)) ∈ B} ∧
      ((markovChainLaw ν P)[|{ω | f (ω n) = f z}]) {ω | f (ω (n + k)) ∈ B} =
        ((markovChainLaw ν P)[|{ω | ω n ∈ f ⁻¹' {f z}}]) {ω | f (ω (n + k)) ∈ B} :=
  hP.cond_eq_chain ν P hf n k z hB hz

/-- **Section 2.1, Theorem 2.2 past-history independence (`main.tex:192-195`).** Conditioning a
future event $\{Y_{n+k} \in B\}$ on any time-$n$ past history event $E \subseteq \{Y_n = f(z)\}$
gives the same conditional probability as conditioning on $\{Y_n = f(z)\}$ alone. -/
theorem theorem2_2_cameron_cond_history_eq_fiber [MeasurableSingletonClass S_Y]
    (ν : Measure S_Z) [IsFiniteMeasure ν] (P : Kernel S_Z S_Z) [IsMarkovKernel P]
    {f : S_Z → S_Y} (hf : Measurable f) (hP : IsCameronLumpable P f) (n k : ℕ) (z : S_Z)
    {E : Set (ℕ → S_Z)} (hE : MeasurableSet[Filtration.piLE n] E)
    (hE_sub : E ⊆ {ω | f (ω n) = f z}) (hE_pos : markovChainLaw ν P E ≠ 0)
    {B : Set S_Y} (hB : MeasurableSet B) :
    ((markovChainLaw ν P)[|E]) {ω | f (ω (n + k)) ∈ B} =
      ((markovChainLaw ν P)[|{ω | f (ω n) = f z}]) {ω | f (ω (n + k)) ∈ B} :=
  hP.cond_history_eq_fiber ν P hf n k z hE hE_sub hE_pos hB

/-- **Section 2.1, Theorem 2.2 with measurable fiber section (`main.tex:192-195`).** On arbitrary
(uncountable or continuous) measurable spaces $S_Z, S_Y$ admitting a measurable section $s : S_Y \to
S_Z$ with $f(s(f(z))) = f(z)$, Cameron lumpability `IsCameronLumpable P f` makes $Y_n = f(Z_n)$ a
Markov chain with kernel `sectionLumpedKernel P f hf s hs`, matching path law and satisfying the
conditional-expectation Markov property. -/
theorem theorem2_2_cameron_of_section (ν : Measure S_Z) [IsFiniteMeasure ν] (P : Kernel S_Z S_Z)
    [IsMarkovKernel P] {f : S_Z → S_Y} (hf : Measurable f) {s : S_Y → S_Z} (hs : Measurable s)
    (hsec : ∀ z : S_Z, f (s (f z)) = f z) (hP : IsCameronLumpable P f) :
    aggregatedChainLaw ν P f = markovChainLaw (ν.map f) (sectionLumpedKernel P f hf s hs) ∧
      IsMarkovChain (aggregatedFiltration f hf) (fun n (ω : ℕ → S_Z) ↦ f (ω n))
        (sectionLumpedKernel P f hf s hs) (markovChainLaw ν P) ∧
      (∀ (n k : ℕ) {g : S_Y → ℝ}, Measurable g → (∃ C : ℝ, ∀ y : S_Y, ‖g y‖ ≤ C) →
        (markovChainLaw ν P)[fun ω : ℕ → S_Z ↦ g (f (ω (n + k))) |
            aggregatedFiltration f hf n] =ᵐ[markovChainLaw ν P]
          (markovChainLaw ν P)[fun ω : ℕ → S_Z ↦ g (f (ω (n + k))) |
            MeasurableSpace.comap (fun ω : ℕ → S_Z ↦ f (ω n)) inferInstance]) :=
  ⟨cameron_aggregated_markov_of_section ν P hf hs hsec hP,
   isMarkovChain_aggregated_of_cameron_of_section ν P hf hs hsec hP,
   fun _ _ _ hg hb ↦
     condExp_add_aggregated_eq_condExp_present_of_cameron_of_section ν P hf hs hsec hP _ _ hg hb⟩

/-- **Section 2.1, Theorem 2.2 coordinate-projection form (`main.tex:192-195`).** On any product
measurable space $S_Y \times S_R$ with reference coordinate $r_0 : S_R$, if $P$ is Cameron lumpable
with respect to `Prod.fst`, then $(Z_n).1$ is a Markov chain with transition kernel
`fstLumpedKernel P r₀`. -/
theorem theorem2_2_cameron_fst {S_R : Type*} [MeasurableSpace S_R] (ν : Measure (S_Y × S_R))
    [IsFiniteMeasure ν] (P : Kernel (S_Y × S_R) (S_Y × S_R)) [IsMarkovKernel P] (r₀ : S_R)
    (hP : IsCameronLumpable P Prod.fst) :
    aggregatedChainLaw ν P Prod.fst = markovChainLaw (ν.map Prod.fst) (fstLumpedKernel P r₀) ∧
      IsMarkovChain (aggregatedFiltration Prod.fst measurable_fst)
        (fun n (ω : ℕ → S_Y × S_R) ↦ (ω n).1) (fstLumpedKernel P r₀) (markovChainLaw ν P) ∧
      (∀ (n k : ℕ) {g : S_Y → ℝ}, Measurable g → (∃ C : ℝ, ∀ y : S_Y, ‖g y‖ ≤ C) →
        (markovChainLaw ν P)[fun ω : ℕ → S_Y × S_R ↦ g (ω (n + k)).1 |
            aggregatedFiltration Prod.fst measurable_fst n] =ᵐ[markovChainLaw ν P]
          (markovChainLaw ν P)[fun ω : ℕ → S_Y × S_R ↦ g (ω (n + k)).1 |
            MeasurableSpace.comap (fun ω : ℕ → S_Y × S_R ↦ (ω n).1) inferInstance]) :=
  ⟨cameron_aggregated_markov_fst ν P r₀ hP,
   isMarkovChain_aggregated_of_cameron_fst ν P r₀ hP,
   fun _ _ _ hg hb ↦
     condExp_add_aggregated_eq_condExp_present_of_cameron_fst ν P r₀ hP _ _ hg hb⟩

/-- **Section 2.1, Theorem 2.2 Remark & continuous non-atomic witness (`main.tex:197-199`).**
Even on an uncountable state space with non-atomic initial measure `continuousPairInit` and
nontrivial fiber dependence (`continuousPairKernel (0, 0) ≠ continuousPairKernel (0, 2)`), what
matters for the future distribution of `Prod.fst (Z_n)` is only `f(z)`, so Cameron lumpability and
Markovianity hold. -/
theorem theorem2_2_continuous_witness :
    NullSingletonClass continuousPairInit ∧
      continuousPairKernel (0, 0) ≠ continuousPairKernel (0, 2) ∧
      IsCameronLumpable continuousPairKernel Prod.fst ∧
      aggregatedChainLaw continuousPairInit continuousPairKernel Prod.fst =
        markovChainLaw unitLeb (fstLumpedKernel continuousPairKernel 0) ∧
      IsMarkovChain (aggregatedFiltration Prod.fst measurable_fst)
        (fun n (ω : ℕ → ℝ × ℝ) ↦ (ω n).1) (fstLumpedKernel continuousPairKernel 0)
        (markovChainLaw continuousPairInit continuousPairKernel) :=
  ⟨nullSingletonClass_continuousPairInit,
   continuousPairKernel_fiber_nontrivial,
   isCameronLumpable_continuousPairKernel,
   aggregatedChainLaw_continuousPair_eq,
   isMarkovChain_continuousPair⟩

end Theorem22

end Papers.arxiv_2311_01476

end
