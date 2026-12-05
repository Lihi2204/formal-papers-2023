module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Legat, Julien M. Hendrickx,
   "Combinatorial Characterization for Global Identifiability of Separable Networks with Partial
   Excitation and Measurement", arXiv:2309.14892 (v1), https://arxiv.org/abs/2309.14892v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14892.Separable

/-!
# Combinatorial Characterization of Identifiability and Parity Cancellation

This module proves the combinatorial characterization of generic global identifiability for
separable networks in terms of nonzero monomial repetitions `r(μ) ≠ 0`, derives the resulting
general-topology necessary condition via the `2n`-node decoupled network, and constructs an
explicit 6-node parity-cancellation sharpness witness under standard Lean axioms.

## Main declarations

* `IsSeparable.isGenericallyGloballyIdentifiable_iff_exists_repetition_ne_zero`,
  `IsSeparable.isGenericallyGloballyIdentifiable_iff_exists_repetition_ne_zero_of_card_eq`,
  `IsSeparable.isGenericallyGloballyIdentifiable_iff_exists_assignation_repetition_ne_zero`,
  `IsSeparable.not_isGenericallyGloballyIdentifiable_iff_forall_repetition_eq_zero`,
  `IsSeparable.combinatorial_identifiability_dichotomy`: full combinatorial characterization and
  dichotomy for separable networks (`r(μ) ≠ 0` for some realizable `μ`).
* `isGenericallyDecoupledIdentifiable_iff_decoupledNetwork_exists_repetition_ne_zero`,
  `IsGenericallyLocallyIdentifiable.exists_decoupled_repetition_ne_zero`,
  `IsGenericallyGloballyIdentifiable.exists_decoupled_repetition_ne_zero`,
  `not_locally_identifiable_at_all_of_forall_decoupled_repetition_eq_zero`: general-topology
  necessary condition via `net.decoupledNetwork`, together with everywhere local and global
  non-identifiability when all decoupled monomial repetitions vanish.
* `bottleneckCancelNet`, `bottleneckCancelWitness`, `bottleneckCancelWitnessAlt`,
  `bottleneckCancelNet_repetition_eq_zero`, `bottleneckCancelNet_parity_cancellation_witness`:
  6-node separable network with `m_∘ = n_B n_C = 2` having a realizable monomial fiber of size 2
  with canceling signs (`+1` and `-1`), giving `r(μ) = 0` for all `μ` and global
  non-identifiability everywhere.

## Source correspondence

From `arXiv:2309.14892v1`:

* Section IV (`4-combi.tex`), Theorem 4.1 (`thm:combinatorial_charac`, lines 142–155):
  `IsSeparable.isGenericallyGloballyIdentifiable_iff_exists_repetition_ne_zero`,
  `IsSeparable.isGenericallyGloballyIdentifiable_iff_exists_repetition_ne_zero_of_card_eq`,
  `IsSeparable.isGenericallyGloballyIdentifiable_iff_exists_assignation_repetition_ne_zero`,
  `IsSeparable.not_isGenericallyGloballyIdentifiable_iff_forall_repetition_eq_zero`.
* Section IV (`4-combi.tex`, lines 159–160), Section I (`1-intro.tex`, lines 91–92), and
  Section V (`6-conclusion.tex`, line 17):
  `isGenericallyDecoupledIdentifiable_iff_decoupledNetwork_exists_repetition_ne_zero`,
  `IsGenericallyLocallyIdentifiable.exists_decoupled_repetition_ne_zero`,
  `IsGenericallyGloballyIdentifiable.exists_decoupled_repetition_ne_zero`,
  `not_genericallyIdentifiable_of_forall_decoupled_repetition_eq_zero`,
  `not_locally_identifiable_at_all_of_forall_decoupled_repetition_eq_zero`.
* Parity-cancellation sharpness witness (`bottleneckCancelNet`):
  `bottleneckCancelNet`, `isSeparable_bottleneckCancelNet`,
  `nonempty_bottleneckCancelNet_bijectivePathCollection`,
  `bottleneckCancelNet_repetition_eq_zero`, `bottleneckCancelNet_parity_cancellation_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory

namespace Papers.arxiv_2309_14892

namespace DynamicalNetwork

/-! ### 1. Theorem 4.1: Combinatorial Characterization for Separable Networks -/

section CombinatorialCharacterization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Nonvanishing of a monomial repetition is independent of the chosen reference assignation. -/
theorem repetition_ne_zero_iff_change_base (net : DynamicalNetwork V)
    (e₁ e₂ : net.Assignation) (μ : net.allEdges →₀ ℕ) :
    net.repetition e₁ μ ≠ 0 ↔ net.repetition e₂ μ ≠ 0 := by
  rw [net.repetition_change_base e₁ e₂ μ, mul_ne_zero_iff]
  exact and_iff_right (assignSign_ne_zero e₁ e₂)

/-- Vanishing of a monomial repetition is independent of the chosen reference assignation. -/
theorem repetition_eq_zero_iff_change_base (net : DynamicalNetwork V)
    (e₁ e₂ : net.Assignation) (μ : net.allEdges →₀ ℕ) :
    net.repetition e₁ μ = 0 ↔ net.repetition e₂ μ = 0 :=
  not_iff_not.mp (net.repetition_ne_zero_iff_change_base e₁ e₂ μ)

private theorem exists_supported_stable_det_ne_zero_iff_stableParam
    (net : DynamicalNetwork V) (e : net.Assignation) :
    (∃ G, net.IsSupported G ∧ IsStableMatrix G ∧ (net.sensitivitySquareMatrix e G).det ≠ 0) ↔
      ∃ par ∈ net.stableParamSet,
        (net.sensitivitySquareMatrix e (net.matrixOfParam par)).det ≠ 0 := by
  constructor
  · rintro ⟨G, hG, hstab, hdet⟩
    refine ⟨net.paramOfMatrix G, ?_, ?_⟩
    · simpa [net.mem_stableParamSet_iff, net.matrixOfParam_paramOfMatrix hG] using hstab
    · simpa [net.matrixOfParam_paramOfMatrix hG] using hdet
  · rintro ⟨par, hpar, hdet⟩
    exact ⟨net.matrixOfParam par, net.isSupported_matrixOfParam par,
      net.mem_stableParamSet_iff.mp hpar, hdet⟩

/-- **Combinatorial characterization of generic global identifiability**: a separable network
admitting a bijective assignation `e` is generically globally identifiable if and only if some
realizable monomial `μ` has nonzero signed repetition `r(μ) ≠ 0`. -/
theorem IsSeparable.isGenericallyGloballyIdentifiable_iff_exists_repetition_ne_zero
    {net : DynamicalNetwork V} (hsep : net.IsSeparable) (e : net.Assignation) :
    net.IsGenericallyGloballyIdentifiable ↔
      ∃ μ : net.allEdges →₀ ℕ, net.IsRealizableMonomial μ ∧ net.repetition e μ ≠ 0 := by
  rw [hsep.isGenericallyGloballyIdentifiable_iff_exists_det_ne_zero e,
    net.exists_supported_stable_det_ne_zero_iff_stableParam e,
    net.exists_stableParam_det_sensitivitySquareMatrix_ne_zero_iff e]

/-- Cardinality-equality form of the combinatorial characterization using the canonical assignation
`net.assignationOfCardEq hm`. -/
theorem IsSeparable.isGenericallyGloballyIdentifiable_iff_exists_repetition_ne_zero_of_card_eq
    {net : DynamicalNetwork V} (hsep : net.IsSeparable)
    (hm : net.numUnknown = net.numExcited * net.numMeasured) :
    net.IsGenericallyGloballyIdentifiable ↔
      ∃ μ : net.allEdges →₀ ℕ,
        net.IsRealizableMonomial μ ∧ net.repetition (net.assignationOfCardEq hm) μ ≠ 0 :=
  hsep.isGenericallyGloballyIdentifiable_iff_exists_repetition_ne_zero
    (net.assignationOfCardEq hm)

/-- Reference-free existential form of the combinatorial characterization on separable networks with
`m_∘ = n_B n_C`. -/
theorem IsSeparable.isGenericallyGloballyIdentifiable_iff_exists_assignation_repetition_ne_zero
    {net : DynamicalNetwork V} (hsep : net.IsSeparable)
    (hm : net.numUnknown = net.numExcited * net.numMeasured) :
    net.IsGenericallyGloballyIdentifiable ↔
      ∃ (e : net.Assignation) (μ : net.allEdges →₀ ℕ),
        net.IsRealizableMonomial μ ∧ net.repetition e μ ≠ 0 := by
  constructor
  · intro hglob
    obtain ⟨μ, hreal, hrep⟩ :=
      (hsep.isGenericallyGloballyIdentifiable_iff_exists_repetition_ne_zero_of_card_eq hm).mp hglob
    exact ⟨net.assignationOfCardEq hm, μ, hreal, hrep⟩
  · rintro ⟨e, μ, hreal, hrep⟩
    exact (hsep.isGenericallyGloballyIdentifiable_iff_exists_repetition_ne_zero e).mpr
      ⟨μ, hreal, hrep⟩

/-- Universal-assignation form of the combinatorial characterization on separable networks with
`m_∘ = n_B n_C`. -/
theorem
    IsSeparable.isGenericallyGloballyIdentifiable_iff_forall_assignation_exists_repetition_ne_zero
    {net : DynamicalNetwork V} (hsep : net.IsSeparable)
    (hm : net.numUnknown = net.numExcited * net.numMeasured) :
    net.IsGenericallyGloballyIdentifiable ↔
      ∀ e : net.Assignation,
        ∃ μ : net.allEdges →₀ ℕ, net.IsRealizableMonomial μ ∧ net.repetition e μ ≠ 0 := by
  refine ⟨fun hglob e ↦ ?_, fun hall ↦ ?_⟩
  · exact (hsep.isGenericallyGloballyIdentifiable_iff_exists_repetition_ne_zero e).mp hglob
  · let e := net.assignationOfCardEq hm
    exact (hsep.isGenericallyGloballyIdentifiable_iff_exists_repetition_ne_zero e).mpr (hall e)

/-- Combinatorial characterization of generic local identifiability on separable networks. -/
theorem IsSeparable.isGenericallyLocallyIdentifiable_iff_exists_repetition_ne_zero
    {net : DynamicalNetwork V} (hsep : net.IsSeparable) (e : net.Assignation) :
    net.IsGenericallyLocallyIdentifiable ↔
      ∃ μ : net.allEdges →₀ ℕ, net.IsRealizableMonomial μ ∧ net.repetition e μ ≠ 0 := by
  rw [hsep.isGenericallyLocallyIdentifiable_iff_isGenericallyGloballyIdentifiable]
  exact hsep.isGenericallyGloballyIdentifiable_iff_exists_repetition_ne_zero e

/-- Cardinality-equality form of the combinatorial characterization of generic local identifiability
on separable networks. -/
theorem IsSeparable.isGenericallyLocallyIdentifiable_iff_exists_repetition_ne_zero_of_card_eq
    {net : DynamicalNetwork V} (hsep : net.IsSeparable)
    (hm : net.numUnknown = net.numExcited * net.numMeasured) :
    net.IsGenericallyLocallyIdentifiable ↔
      ∃ μ : net.allEdges →₀ ℕ,
        net.IsRealizableMonomial μ ∧ net.repetition (net.assignationOfCardEq hm) μ ≠ 0 :=
  hsep.isGenericallyLocallyIdentifiable_iff_exists_repetition_ne_zero (net.assignationOfCardEq hm)

/-- Negative combinatorial characterization: a separable network fails generic global
identifiability if and only if every monomial has repetition `0`. -/
theorem IsSeparable.not_isGenericallyGloballyIdentifiable_iff_forall_repetition_eq_zero
    {net : DynamicalNetwork V} (hsep : net.IsSeparable) (e : net.Assignation) :
    ¬ net.IsGenericallyGloballyIdentifiable ↔ ∀ μ : net.allEdges →₀ ℕ, net.repetition e μ = 0 := by
  have hneg := not_congr (hsep.isGenericallyGloballyIdentifiable_iff_exists_repetition_ne_zero e)
  push Not at hneg
  refine hneg.trans ⟨fun h μ ↦ ?_, fun h μ _ ↦ h μ⟩
  by_cases hreal : net.IsRealizableMonomial μ
  · exact h μ hreal
  · exact net.repetition_eq_zero_of_not_isRealizableMonomial hreal e

/-- Cardinality-equality form of the negative combinatorial characterization on separable
networks. -/
theorem IsSeparable.not_isGenericallyGloballyIdentifiable_iff_forall_repetition_eq_zero_of_card_eq
    {net : DynamicalNetwork V} (hsep : net.IsSeparable)
    (hm : net.numUnknown = net.numExcited * net.numMeasured) :
    ¬ net.IsGenericallyGloballyIdentifiable ↔
      ∀ μ : net.allEdges →₀ ℕ, net.repetition (net.assignationOfCardEq hm) μ = 0 :=
  hsep.not_isGenericallyGloballyIdentifiable_iff_forall_repetition_eq_zero
    (net.assignationOfCardEq hm)

/-- Negative combinatorial characterization restricted to realizable monomials. -/
theorem IsSeparable.not_isGenericallyGloballyIdentifiable_iff_forall_realizable_repetition_eq_zero
    {net : DynamicalNetwork V} (hsep : net.IsSeparable) (e : net.Assignation) :
    ¬ net.IsGenericallyGloballyIdentifiable ↔
      ∀ μ : net.allEdges →₀ ℕ, net.IsRealizableMonomial μ → net.repetition e μ = 0 := by
  rw [hsep.not_isGenericallyGloballyIdentifiable_iff_forall_repetition_eq_zero e]
  refine ⟨fun h μ _ ↦ h μ, fun h μ ↦ ?_⟩
  by_cases hreal : net.IsRealizableMonomial μ
  · exact h μ hreal
  · exact net.repetition_eq_zero_of_not_isRealizableMonomial hreal e

namespace IsSeparable

/-- Cardinality-equality form of the negative combinatorial characterization restricted to
realizable monomials. -/
theorem not_isGenericallyGloballyIdentifiable_iff_forall_realizable_repetition_eq_zero_of_card_eq
    {net : DynamicalNetwork V} (hsep : net.IsSeparable)
    (hm : net.numUnknown = net.numExcited * net.numMeasured) :
    ¬ net.IsGenericallyGloballyIdentifiable ↔
      ∀ μ : net.allEdges →₀ ℕ,
        net.IsRealizableMonomial μ → net.repetition (net.assignationOfCardEq hm) μ = 0 :=
  hsep.not_isGenericallyGloballyIdentifiable_iff_forall_realizable_repetition_eq_zero
    (net.assignationOfCardEq hm)

end IsSeparable

/-- Full combinatorial dichotomy on a separable network: either some realizable monomial has
nonzero repetition and the network is generically globally identifiable, or every monomial has
repetition `0` and the network is neither locally nor globally identifiable everywhere. -/
theorem IsSeparable.combinatorial_identifiability_dichotomy
    {net : DynamicalNetwork V} (hsep : net.IsSeparable) (e : net.Assignation) :
    Xor
      ((∃ μ : net.allEdges →₀ ℕ, net.IsRealizableMonomial μ ∧ net.repetition e μ ≠ 0) ∧
        net.IsGenericallyGloballyIdentifiable)
      ((∀ μ : net.allEdges →₀ ℕ, net.repetition e μ = 0) ∧
        (∀ G, net.IsSupported G → IsStableMatrix G → ¬ net.IsGloballyIdentifiableAt G) ∧
        (∀ G, net.IsSupported G → IsStableMatrix G → ¬ net.IsLocallyIdentifiableAt G)) := by
  rcases hsep.separable_global_identifiability_dichotomy e with
    ⟨⟨_, hglob⟩, hnot⟩ | ⟨⟨hdet0, hnot_glob⟩, hnot⟩
  · have hex : ∃ μ : net.allEdges →₀ ℕ, net.IsRealizableMonomial μ ∧ net.repetition e μ ≠ 0 :=
      (hsep.isGenericallyGloballyIdentifiable_iff_exists_repetition_ne_zero e).mp hglob
    refine Or.inl ⟨⟨hex, hglob⟩, ?_⟩
    rintro ⟨hrep0, _⟩
    obtain ⟨μ, _, hne⟩ := hex
    exact hne (hrep0 μ)
  · have hnot_loc : ∀ G, net.IsSupported G → IsStableMatrix G → ¬ net.IsLocallyIdentifiableAt G :=
      fun G hG hstab hloc ↦
        hnot_glob G hG hstab
          ((hsep.isLocallyIdentifiableAt_iff_isGloballyIdentifiableAt hG hstab).mp hloc)
    have hrep0 : ∀ μ : net.allEdges →₀ ℕ, net.repetition e μ = 0 := by
      rw [← net.forall_stableParam_det_sensitivitySquareMatrix_eq_zero_iff e]
      intro par hpar
      exact hdet0 (net.matrixOfParam par) (net.isSupported_matrixOfParam par)
        (net.mem_stableParamSet_iff.mp hpar)
    refine Or.inr ⟨⟨hrep0, hnot_glob, hnot_loc⟩, ?_⟩
    rintro ⟨_, hglob⟩
    exact hnot ⟨(hsep.isGenericallyGloballyIdentifiable_iff_ae_det_ne_zero e).mp hglob, hglob⟩

/-- Cardinality-equality form of the combinatorial dichotomy on separable networks. -/
theorem IsSeparable.combinatorial_identifiability_dichotomy_of_card_eq
    {net : DynamicalNetwork V} (hsep : net.IsSeparable)
    (hm : net.numUnknown = net.numExcited * net.numMeasured) :
    let e := net.assignationOfCardEq hm
    Xor
      ((∃ μ : net.allEdges →₀ ℕ, net.IsRealizableMonomial μ ∧ net.repetition e μ ≠ 0) ∧
        net.IsGenericallyGloballyIdentifiable)
      ((∀ μ : net.allEdges →₀ ℕ, net.repetition e μ = 0) ∧
        (∀ G, net.IsSupported G → IsStableMatrix G → ¬ net.IsGloballyIdentifiableAt G) ∧
        (∀ G, net.IsSupported G → IsStableMatrix G → ¬ net.IsLocallyIdentifiableAt G)) :=
  hsep.combinatorial_identifiability_dichotomy (net.assignationOfCardEq hm)

/-- Pointwise non-identifiability helper: if every realizable monomial of a separable network has
repetition `0`, then no stable supported matrix is locally or globally identifiable. -/
theorem IsSeparable.not_identifiable_at_all_of_forall_repetition_eq_zero
    {net : DynamicalNetwork V} (hsep : net.IsSeparable) (e : net.Assignation)
    (hrep : ∀ μ : net.allEdges →₀ ℕ, net.IsRealizableMonomial μ → net.repetition e μ = 0)
    {G : Matrix V V ℂ} (hG : net.IsSupported G) (hstab : IsStableMatrix G) :
    ¬ net.IsLocallyIdentifiableAt G ∧ ¬ net.IsGloballyIdentifiableAt G := by
  have hnglob : ¬ net.IsGenericallyGloballyIdentifiable :=
    (hsep.not_isGenericallyGloballyIdentifiable_iff_forall_realizable_repetition_eq_zero e).mpr hrep
  rcases hsep.separable_global_identifiability_dichotomy e with ⟨⟨_, hglob⟩, _⟩ | ⟨⟨_, hno⟩, _⟩
  · exact (hnglob hglob).elim
  · exact ⟨fun hloc ↦ hno G hG hstab
      ((hsep.isLocallyIdentifiableAt_iff_isGloballyIdentifiableAt hG hstab).mp hloc),
      hno G hG hstab⟩

end CombinatorialCharacterization

/-! ### 2. General-Topology Necessary Condition via the Decoupled Network -/

section GeneralTopologyNecessary

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The decoupled network preserves the cardinality relation `m_∘ = n_B n_C`. -/
theorem decoupledNetwork_numUnknown_eq_mul (net : DynamicalNetwork V)
    (hm : net.numUnknown = net.numExcited * net.numMeasured) :
    net.decoupledNetwork.numUnknown =
      net.decoupledNetwork.numExcited * net.decoupledNetwork.numMeasured := by
  simpa using hm

/-- For a network of any topology, generic decoupled identifiability is equivalent to existence
of a realizable monomial with nonzero repetition on its `2n`-node decoupled network. -/
theorem isGenericallyDecoupledIdentifiable_iff_decoupledNetwork_exists_repetition_ne_zero
    (net : DynamicalNetwork V) (e : net.decoupledNetwork.Assignation) :
    net.IsGenericallyDecoupledIdentifiable ↔
      ∃ μ : net.decoupledNetwork.allEdges →₀ ℕ,
        net.decoupledNetwork.IsRealizableMonomial μ ∧ net.decoupledNetwork.repetition e μ ≠ 0 := by
  rw [net.isGenericallyDecoupledIdentifiable_iff_decoupledNetwork]
  exact net.isSeparable_decoupledNetwork
    |>.isGenericallyGloballyIdentifiable_iff_exists_repetition_ne_zero e

/-- Cardinality-equality form of the decoupled-network combinatorial equivalence for arbitrary
network topologies. -/
theorem
    isGenericallyDecoupledIdentifiable_iff_decoupledNetwork_exists_repetition_ne_zero_of_card_eq
    (net : DynamicalNetwork V) (hm : net.numUnknown = net.numExcited * net.numMeasured) :
    net.IsGenericallyDecoupledIdentifiable ↔
      ∃ μ : net.decoupledNetwork.allEdges →₀ ℕ,
        net.decoupledNetwork.IsRealizableMonomial μ ∧
          net.decoupledNetwork.repetition
            (net.decoupledNetwork.assignationOfCardEq (net.decoupledNetwork_numUnknown_eq_mul hm))
            μ ≠ 0 :=
  net.isGenericallyDecoupledIdentifiable_iff_decoupledNetwork_exists_repetition_ne_zero
    (net.decoupledNetwork.assignationOfCardEq (net.decoupledNetwork_numUnknown_eq_mul hm))

/-- Reference-free decoupled-network equivalence for generic decoupled identifiability. -/
theorem isGenericallyDecoupledIdentifiable_iff_exists_decoupled_assignation_repetition_ne_zero
    (net : DynamicalNetwork V) (hm : net.numUnknown = net.numExcited * net.numMeasured) :
    net.IsGenericallyDecoupledIdentifiable ↔
      ∃ (e : net.decoupledNetwork.Assignation) (μ : net.decoupledNetwork.allEdges →₀ ℕ),
        net.decoupledNetwork.IsRealizableMonomial μ ∧ net.decoupledNetwork.repetition e μ ≠ 0 := by
  rw [net.isGenericallyDecoupledIdentifiable_iff_decoupledNetwork]
  exact net.isSeparable_decoupledNetwork
    |>.isGenericallyGloballyIdentifiable_iff_exists_assignation_repetition_ne_zero
      (net.decoupledNetwork_numUnknown_eq_mul hm)

/-- **General-topology necessary condition (local)**: if an arbitrary network is generically
locally identifiable, then its `2n`-node decoupled network admits a realizable monomial with
nonzero repetition. -/
theorem IsGenericallyLocallyIdentifiable.exists_decoupled_repetition_ne_zero
    {net : DynamicalNetwork V} (hloc : net.IsGenericallyLocallyIdentifiable)
    (e : net.decoupledNetwork.Assignation) :
    ∃ μ : net.decoupledNetwork.allEdges →₀ ℕ,
      net.decoupledNetwork.IsRealizableMonomial μ ∧ net.decoupledNetwork.repetition e μ ≠ 0 :=
  (net.isGenericallyDecoupledIdentifiable_iff_decoupledNetwork_exists_repetition_ne_zero e).mp
    hloc.isGenericallyDecoupledIdentifiable

/-- Cardinality-equality form of the general-topology necessary condition for generic local
identifiability. -/
theorem IsGenericallyLocallyIdentifiable.exists_decoupled_repetition_ne_zero_of_card_eq
    {net : DynamicalNetwork V} (hloc : net.IsGenericallyLocallyIdentifiable)
    (hm : net.numUnknown = net.numExcited * net.numMeasured) :
    ∃ μ : net.decoupledNetwork.allEdges →₀ ℕ,
      net.decoupledNetwork.IsRealizableMonomial μ ∧
        net.decoupledNetwork.repetition
          (net.decoupledNetwork.assignationOfCardEq (net.decoupledNetwork_numUnknown_eq_mul hm))
          μ ≠ 0 :=
  hloc.exists_decoupled_repetition_ne_zero
    (net.decoupledNetwork.assignationOfCardEq (net.decoupledNetwork_numUnknown_eq_mul hm))

/-- **General-topology necessary condition (global)**: if an arbitrary network is generically
globally identifiable, then its `2n`-node decoupled network admits a realizable monomial with
nonzero repetition. -/
theorem IsGenericallyGloballyIdentifiable.exists_decoupled_repetition_ne_zero
    {net : DynamicalNetwork V} (hglob : net.IsGenericallyGloballyIdentifiable)
    (e : net.decoupledNetwork.Assignation) :
    ∃ μ : net.decoupledNetwork.allEdges →₀ ℕ,
      net.decoupledNetwork.IsRealizableMonomial μ ∧ net.decoupledNetwork.repetition e μ ≠ 0 :=
  hglob.isGenericallyLocallyIdentifiable.exists_decoupled_repetition_ne_zero e

/-- Cardinality-equality form of the general-topology necessary condition for generic global
identifiability. -/
theorem IsGenericallyGloballyIdentifiable.exists_decoupled_repetition_ne_zero_of_card_eq
    {net : DynamicalNetwork V} (hglob : net.IsGenericallyGloballyIdentifiable)
    (hm : net.numUnknown = net.numExcited * net.numMeasured) :
    ∃ μ : net.decoupledNetwork.allEdges →₀ ℕ,
      net.decoupledNetwork.IsRealizableMonomial μ ∧
        net.decoupledNetwork.repetition
          (net.decoupledNetwork.assignationOfCardEq (net.decoupledNetwork_numUnknown_eq_mul hm))
          μ ≠ 0 :=
  hglob.isGenericallyLocallyIdentifiable.exists_decoupled_repetition_ne_zero_of_card_eq hm

/-- If a network is not generically locally identifiable, then by the local identifiability
dichotomy it is neither locally nor globally identifiable at any stable supported matrix. -/
theorem not_identifiable_at_all_of_not_isGenericallyLocallyIdentifiable
    (net : DynamicalNetwork V) (hnot : ¬ net.IsGenericallyLocallyIdentifiable)
    {G : Matrix V V ℂ} (hG : net.IsSupported G) (hstab : IsStableMatrix G) :
    ¬ net.IsLocallyIdentifiableAt G ∧ ¬ net.IsGloballyIdentifiableAt G := by
  rcases net.network_local_identifiability_dichotomy with
    ⟨⟨_, hloc⟩, _⟩ | ⟨⟨_, hno_loc, hno_glob⟩, _⟩
  · exact (hnot hloc).elim
  · exact ⟨hno_loc G hG hstab, hno_glob G hG hstab⟩

/-- Contrapositive generic non-identifiability for arbitrary topology: if every realizable
monomial of `net.decoupledNetwork` has repetition `0`, then `net` is neither generically locally
identifiable nor generically globally identifiable. -/
theorem not_genericallyIdentifiable_of_forall_realizable_decoupled_repetition_eq_zero
    (net : DynamicalNetwork V) (e : net.decoupledNetwork.Assignation)
    (hrep : ∀ μ : net.decoupledNetwork.allEdges →₀ ℕ,
      net.decoupledNetwork.IsRealizableMonomial μ → net.decoupledNetwork.repetition e μ = 0) :
    ¬ net.IsGenericallyLocallyIdentifiable ∧ ¬ net.IsGenericallyGloballyIdentifiable := by
  have hnot_loc : ¬ net.IsGenericallyLocallyIdentifiable := by
    intro hloc
    obtain ⟨μ, hreal, hne⟩ := hloc.exists_decoupled_repetition_ne_zero e
    exact hne (hrep μ hreal)
  exact ⟨hnot_loc, fun hglob ↦ hnot_loc hglob.isGenericallyLocallyIdentifiable⟩

/-- Contrapositive generic non-identifiability for arbitrary topology when every monomial of
`net.decoupledNetwork` has repetition `0`. -/
theorem not_genericallyIdentifiable_of_forall_decoupled_repetition_eq_zero
    (net : DynamicalNetwork V) (e : net.decoupledNetwork.Assignation)
    (hrep : ∀ μ : net.decoupledNetwork.allEdges →₀ ℕ, net.decoupledNetwork.repetition e μ = 0) :
    ¬ net.IsGenericallyLocallyIdentifiable ∧ ¬ net.IsGenericallyGloballyIdentifiable :=
  net.not_genericallyIdentifiable_of_forall_realizable_decoupled_repetition_eq_zero e
    fun μ _ ↦ hrep μ

/-- Cardinality-equality contrapositive generic non-identifiability when every realizable
monomial of `net.decoupledNetwork` has repetition `0`. -/
theorem not_genericallyIdentifiable_of_forall_realizable_decoupled_repetition_eq_zero_of_card_eq
    (net : DynamicalNetwork V) (hm : net.numUnknown = net.numExcited * net.numMeasured)
    (hrep : ∀ μ : net.decoupledNetwork.allEdges →₀ ℕ,
      net.decoupledNetwork.IsRealizableMonomial μ →
        net.decoupledNetwork.repetition
          (net.decoupledNetwork.assignationOfCardEq (net.decoupledNetwork_numUnknown_eq_mul hm))
          μ = 0) :
    ¬ net.IsGenericallyLocallyIdentifiable ∧ ¬ net.IsGenericallyGloballyIdentifiable :=
  net.not_genericallyIdentifiable_of_forall_realizable_decoupled_repetition_eq_zero
    (net.decoupledNetwork.assignationOfCardEq (net.decoupledNetwork_numUnknown_eq_mul hm)) hrep

/-- Cardinality-equality contrapositive generic non-identifiability when every monomial of
`net.decoupledNetwork` has repetition `0`. -/
theorem not_genericallyIdentifiable_of_forall_decoupled_repetition_eq_zero_of_card_eq
    (net : DynamicalNetwork V) (hm : net.numUnknown = net.numExcited * net.numMeasured)
    (hrep : ∀ μ : net.decoupledNetwork.allEdges →₀ ℕ,
      net.decoupledNetwork.repetition
        (net.decoupledNetwork.assignationOfCardEq (net.decoupledNetwork_numUnknown_eq_mul hm))
        μ = 0) :
    ¬ net.IsGenericallyLocallyIdentifiable ∧ ¬ net.IsGenericallyGloballyIdentifiable :=
  net.not_genericallyIdentifiable_of_forall_realizable_decoupled_repetition_eq_zero_of_card_eq hm
    fun μ _ ↦ hrep μ

/-- Pointwise everywhere non-identifiability for arbitrary topology: if every realizable monomial
of `net.decoupledNetwork` has repetition `0`, then `net` is neither locally nor globally
identifiable at any stable supported matrix `G`. -/
theorem not_locally_identifiable_at_all_of_forall_realizable_decoupled_repetition_eq_zero
    (net : DynamicalNetwork V) (e : net.decoupledNetwork.Assignation)
    (hrep : ∀ μ : net.decoupledNetwork.allEdges →₀ ℕ,
      net.decoupledNetwork.IsRealizableMonomial μ → net.decoupledNetwork.repetition e μ = 0)
    {G : Matrix V V ℂ} (hG : net.IsSupported G) (hstab : IsStableMatrix G) :
    ¬ net.IsLocallyIdentifiableAt G ∧ ¬ net.IsGloballyIdentifiableAt G :=
  net.not_identifiable_at_all_of_not_isGenericallyLocallyIdentifiable
    (net.not_genericallyIdentifiable_of_forall_realizable_decoupled_repetition_eq_zero e hrep).1
    hG hstab

/-- Pointwise everywhere non-identifiability for arbitrary topology when every monomial of
`net.decoupledNetwork` has repetition `0`. -/
theorem not_locally_identifiable_at_all_of_forall_decoupled_repetition_eq_zero
    (net : DynamicalNetwork V) (e : net.decoupledNetwork.Assignation)
    (hrep : ∀ μ : net.decoupledNetwork.allEdges →₀ ℕ, net.decoupledNetwork.repetition e μ = 0)
    {G : Matrix V V ℂ} (hG : net.IsSupported G) (hstab : IsStableMatrix G) :
    ¬ net.IsLocallyIdentifiableAt G ∧ ¬ net.IsGloballyIdentifiableAt G :=
  net.not_locally_identifiable_at_all_of_forall_realizable_decoupled_repetition_eq_zero e
    (fun μ _ ↦ hrep μ) hG hstab

/-- Cardinality-equality form of everywhere non-identifiability when every realizable monomial of
`net.decoupledNetwork` has repetition `0`. -/
theorem not_locally_identifiable_at_all_of_forall_realizable_decoupled_repetition_eq_zero_of_card_eq
    (net : DynamicalNetwork V) (hm : net.numUnknown = net.numExcited * net.numMeasured)
    (hrep : ∀ μ : net.decoupledNetwork.allEdges →₀ ℕ,
      net.decoupledNetwork.IsRealizableMonomial μ →
        net.decoupledNetwork.repetition
          (net.decoupledNetwork.assignationOfCardEq (net.decoupledNetwork_numUnknown_eq_mul hm))
          μ = 0)
    {G : Matrix V V ℂ} (hG : net.IsSupported G) (hstab : IsStableMatrix G) :
    ¬ net.IsLocallyIdentifiableAt G ∧ ¬ net.IsGloballyIdentifiableAt G :=
  net.not_locally_identifiable_at_all_of_forall_realizable_decoupled_repetition_eq_zero
    (net.decoupledNetwork.assignationOfCardEq (net.decoupledNetwork_numUnknown_eq_mul hm))
    hrep hG hstab

/-- Cardinality-equality form of everywhere non-identifiability when every monomial of
`net.decoupledNetwork` has repetition `0`. -/
theorem not_locally_identifiable_at_all_of_forall_decoupled_repetition_eq_zero_of_card_eq
    (net : DynamicalNetwork V) (hm : net.numUnknown = net.numExcited * net.numMeasured)
    (hrep : ∀ μ : net.decoupledNetwork.allEdges →₀ ℕ,
      net.decoupledNetwork.repetition
        (net.decoupledNetwork.assignationOfCardEq (net.decoupledNetwork_numUnknown_eq_mul hm))
        μ = 0)
    {G : Matrix V V ℂ} (hG : net.IsSupported G) (hstab : IsStableMatrix G) :
    ¬ net.IsLocallyIdentifiableAt G ∧ ¬ net.IsGloballyIdentifiableAt G :=
  net.not_locally_identifiable_at_all_of_forall_realizable_decoupled_repetition_eq_zero_of_card_eq
    hm (fun μ _ ↦ hrep μ) hG hstab

end GeneralTopologyNecessary

end DynamicalNetwork

/-! ### 3. Parity-Cancellation Sharpness Witness -/

section ParityCancellationWitness

/-- Six-node bottleneck network demonstrating that existence of bijective path collections does not
suffice for identifiability without nonzero signed repetition `r(μ) ≠ 0`. Here `B = {0}`,
`C = {4, 5}`, `E^∘ = {(0, 1), (0, 2)}`, and `E^• = {(1, 3), (2, 3), (3, 4), (3, 5)}`. -/
def bottleneckCancelNet : DynamicalNetwork (Fin 6) where
  knownEdges := {(1, 3), (2, 3), (3, 4), (3, 5)}
  unknownEdges := {(0, 1), (0, 2)}
  disjoint_edges := by simp
  excitedNodes := {0}
  measuredNodes := {4, 5}

theorem isSeparablePartition_bottleneckCancelNet :
    bottleneckCancelNet.IsSeparablePartition {1, 2, 3, 4, 5} := by
  refine ⟨fun c hc ↦ ?_, fun b hb ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_⟩
  · simp only [bottleneckCancelNet, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> simp
  · simp only [bottleneckCancelNet, Finset.mem_singleton] at hb
    subst hb; simp
  · simp only [bottleneckCancelNet, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp
  · simp only [bottleneckCancelNet, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp

theorem isSeparable_bottleneckCancelNet : bottleneckCancelNet.IsSeparable :=
  ⟨{1, 2, 3, 4, 5}, isSeparablePartition_bottleneckCancelNet⟩

@[simp]
theorem numUnknown_bottleneckCancelNet : bottleneckCancelNet.numUnknown = 2 := by
  simp [bottleneckCancelNet, DynamicalNetwork.numUnknown_def]

@[simp]
theorem numExcited_bottleneckCancelNet : bottleneckCancelNet.numExcited = 1 := by
  simp [bottleneckCancelNet, DynamicalNetwork.numExcited_def]

@[simp]
theorem numMeasured_bottleneckCancelNet : bottleneckCancelNet.numMeasured = 2 := by
  simp [bottleneckCancelNet, DynamicalNetwork.numMeasured_def]

theorem bottleneckCancelNet_numUnknown_eq_mul :
    bottleneckCancelNet.numUnknown =
      bottleneckCancelNet.numExcited * bottleneckCancelNet.numMeasured := by
  simp

private lemma bottleneck_no_incoming_zero (w : Fin 6) :
    (w, 0) ∉ bottleneckCancelNet.allEdges := by
  fin_cases w <;> simp [bottleneckCancelNet, DynamicalNetwork.allEdges_def]

private lemma bottleneck_incoming_one_or_two {w v : Fin 6} (hv : v = 1 ∨ v = 2)
    (h : (w, v) ∈ bottleneckCancelNet.allEdges) : w = 0 := by
  rcases hv with rfl | rfl <;> fin_cases w <;>
    simp [bottleneckCancelNet, DynamicalNetwork.allEdges_def] at h ⊢

private lemma bottleneck_incoming_three {w : Fin 6}
    (h : (w, 3) ∈ bottleneckCancelNet.allEdges) : w = 1 ∨ w = 2 := by
  fin_cases w <;> simp [bottleneckCancelNet, DynamicalNetwork.allEdges_def] at h ⊢

private lemma bottleneck_incoming_four_or_five {w c : Fin 6} (hc : c = 4 ∨ c = 5)
    (h : (w, c) ∈ bottleneckCancelNet.allEdges) : w = 3 := by
  rcases hc with rfl | rfl <;> fin_cases w <;>
    simp [bottleneckCancelNet, DynamicalNetwork.allEdges_def] at h ⊢

private lemma bottleneck_walk_to_zero {u v : Fin 6} (hv : v = 0)
    (p : bottleneckCancelNet.NetworkWalk u v) :
    u = 0 ∧ p.vertices = [0] := by
  cases p with
  | nil =>
    subst hv
    exact ⟨rfl, rfl⟩
  | cons _ e =>
    subst hv
    exact False.elim (bottleneck_no_incoming_zero _ e.down)

private lemma bottleneck_walk_to_one_or_two {u v : Fin 6} (hu : u = 1 ∨ u = 2) (hv : v = 1 ∨ v = 2)
    (p : bottleneckCancelNet.NetworkWalk u v) :
    u = v ∧ p.vertices = [u] := by
  cases p with
  | nil => exact ⟨rfl, rfl⟩
  | cons q e =>
    have hw0 : _ = (0 : Fin 6) := bottleneck_incoming_one_or_two hv e.down
    have hu0 : u = 0 := (bottleneck_walk_to_zero hw0 q).1
    rcases hu with rfl | rfl <;> simp at hu0

private lemma bottleneck_walk_to_three {u v : Fin 6} (hu : u = 1 ∨ u = 2) (hv : v = 3)
    (p : bottleneckCancelNet.NetworkWalk u v) :
    p.vertices = [u, 3] := by
  cases p with
  | nil =>
    subst hv
    simp at hu
  | cons q e =>
    subst hv
    have hw12 : _ = (1 : Fin 6) ∨ _ = (2 : Fin 6) := bottleneck_incoming_three e.down
    have hq := bottleneck_walk_to_one_or_two hu hw12 q
    rw [TauCeti.ArrowWalk.vertices_cons, hq.2, hq.1]
    rfl

private lemma bottleneck_walk_to_four_or_five {u c : Fin 6} (hu : u = 1 ∨ u = 2)
    (hc : c = 4 ∨ c = 5) (p : bottleneckCancelNet.NetworkWalk u c) :
    p.vertices = [u, 3, c] := by
  cases p with
  | nil =>
    rcases hu with h1 | h2 <;> rcases hc with h4 | h5 <;> simp_all
  | cons q e =>
    have hw3 : _ = (3 : Fin 6) := bottleneck_incoming_four_or_five hc e.down
    have hq := bottleneck_walk_to_three hu hw3 q
    rw [TauCeti.ArrowWalk.vertices_cons, hq]
    rfl

private lemma bottleneck_walk_zero_zero_subsingleton (u v : Fin 6) (hv : v = 0) :
    Subsingleton (bottleneckCancelNet.NetworkWalk u v) :=
  ⟨fun p q ↦ TauCeti.ArrowWalk.vertices_injective <| by
    rw [(bottleneck_walk_to_zero hv p).2, (bottleneck_walk_to_zero hv q).2]⟩

private lemma bottleneck_walk_branch_subsingleton (u c : Fin 6) (hu : u = 1 ∨ u = 2)
    (hc : c = 4 ∨ c = 5) :
    Subsingleton (bottleneckCancelNet.NetworkWalk u c) :=
  ⟨fun p q ↦ TauCeti.ArrowWalk.vertices_injective <| by
    rw [bottleneck_walk_to_four_or_five hu hc p, bottleneck_walk_to_four_or_five hu hc q]⟩

private lemma bottleneck_walkEdgeCount_to_zero {u v : Fin 6} (hv : v = 0)
    (p : bottleneckCancelNet.NetworkWalk u v) :
    bottleneckCancelNet.walkEdgeCount p = 0 := by
  cases p with
  | nil => rfl
  | cons _ e =>
    subst hv
    exact False.elim (bottleneck_no_incoming_zero _ e.down)

private lemma bottleneck_unknownEdge_fst_eq_zero (α : bottleneckCancelNet.unknownEdges) :
    α.1.1 = 0 := by
  have h := α.2
  simp only [bottleneckCancelNet, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h <;> simp [h]

private lemma bottleneck_unknownEdge_snd_mem (α : bottleneckCancelNet.unknownEdges) :
    α.1.2 = 1 ∨ α.1.2 = 2 := by
  have h := α.2
  simp only [bottleneckCancelNet, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h <;> simp [h]

private lemma bottleneck_excitedNode_eq_zero (b : bottleneckCancelNet.excitedNodes) :
    b.1 = 0 := by
  simpa [bottleneckCancelNet] using b.2

private lemma bottleneck_measuredNode_mem (c : bottleneckCancelNet.measuredNodes) :
    c.1 = 4 ∨ c.1 = 5 := by
  simpa [bottleneckCancelNet] using c.2

private lemma bottleneck_mem_allEdges_to_three {u : Fin 6} (hu : u = 1 ∨ u = 2) :
    (u, 3) ∈ bottleneckCancelNet.allEdges := by
  rcases hu with rfl | rfl <;> simp [bottleneckCancelNet, DynamicalNetwork.allEdges_def]

private lemma bottleneck_mem_allEdges_from_three {c : Fin 6} (hc : c = 4 ∨ c = 5) :
    (3, c) ∈ bottleneckCancelNet.allEdges := by
  rcases hc with rfl | rfl <;> simp [bottleneckCancelNet, DynamicalNetwork.allEdges_def]

private def bottleneckEdge01 : bottleneckCancelNet.unknownEdges :=
  ⟨(0, 1), by simp [bottleneckCancelNet]⟩

private def bottleneckEdge02 : bottleneckCancelNet.unknownEdges :=
  ⟨(0, 2), by simp [bottleneckCancelNet]⟩

private def bottleneckMeas4 : bottleneckCancelNet.measuredNodes :=
  ⟨4, by simp [bottleneckCancelNet]⟩

private def bottleneckMeas5 : bottleneckCancelNet.measuredNodes :=
  ⟨5, by simp [bottleneckCancelNet]⟩

private lemma bottleneckEdge01_ne_02 : bottleneckEdge01 ≠ bottleneckEdge02 := by
  intro h
  have hv := congrArg (fun x : bottleneckCancelNet.unknownEdges ↦ x.1.2) h
  norm_num [bottleneckEdge01, bottleneckEdge02] at hv

private lemma bottleneckMeas4_ne_5 : bottleneckMeas4 ≠ bottleneckMeas5 := by
  intro h
  have hv := congrArg Subtype.val h
  norm_num [bottleneckMeas4, bottleneckMeas5] at hv

private lemma bottleneck_unknownEdge_eq (α : bottleneckCancelNet.unknownEdges) :
    α = bottleneckEdge01 ∨ α = bottleneckEdge02 := by
  have h := α.2
  simp only [bottleneckCancelNet, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

private lemma bottleneck_measuredNode_eq (c : bottleneckCancelNet.measuredNodes) :
    c = bottleneckMeas4 ∨ c = bottleneckMeas5 := by
  have h := c.2
  simp only [bottleneckCancelNet, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

/-- First bijective path collection on `bottleneckCancelNet`, routing `(0, 1) → 3 → 4` and
`(0, 2) → 3 → 5`. -/
@[no_expose]
def bottleneckCancelWitness : bottleneckCancelNet.BijectivePathCollection where
  startNode _ := ⟨0, by simp [bottleneckCancelNet]⟩
  endNode α := if α.1 = (0, 1) then bottleneckMeas4 else bottleneckMeas5
  prefixWalk α :=
    Eq.rec (motive := fun x _ ↦ bottleneckCancelNet.NetworkWalk 0 x)
      (TauCeti.ArrowWalk.nil 0) (bottleneck_unknownEdge_fst_eq_zero α).symm
  suffixWalk α :=
    TauCeti.ArrowWalk.cons
      (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil α.1.2)
        ⟨bottleneck_mem_allEdges_to_three (bottleneck_unknownEdge_snd_mem α)⟩)
      ⟨bottleneck_mem_allEdges_from_three (bottleneck_measuredNode_mem _)⟩
  bijective := by
    refine ⟨fun α β h ↦ ?_, fun ⟨b, c⟩ ↦ ?_⟩
    · have hc := congrArg Prod.snd h
      dsimp only at hc
      rcases bottleneck_unknownEdge_eq α with rfl | rfl <;>
        rcases bottleneck_unknownEdge_eq β with rfl | rfl
      · rfl
      · simp [bottleneckEdge01, bottleneckEdge02, bottleneckMeas4_ne_5] at hc
      · simp [bottleneckEdge01, bottleneckEdge02, bottleneckMeas4_ne_5.symm] at hc
      · rfl
    · have hb : b = ⟨0, by simp [bottleneckCancelNet]⟩ :=
        Subtype.ext (bottleneck_excitedNode_eq_zero b)
      subst hb
      rcases bottleneck_measuredNode_eq c with rfl | rfl
      · exact ⟨bottleneckEdge01, by simp [bottleneckEdge01]⟩
      · exact ⟨bottleneckEdge02, by simp [bottleneckEdge02]⟩

/-- Second bijective path collection on `bottleneckCancelNet`, routing `(0, 1) → 3 → 5` and
`(0, 2) → 3 → 4`. -/
@[no_expose]
def bottleneckCancelWitnessAlt : bottleneckCancelNet.BijectivePathCollection where
  startNode _ := ⟨0, by simp [bottleneckCancelNet]⟩
  endNode α := if α.1 = (0, 1) then bottleneckMeas5 else bottleneckMeas4
  prefixWalk α :=
    Eq.rec (motive := fun x _ ↦ bottleneckCancelNet.NetworkWalk 0 x)
      (TauCeti.ArrowWalk.nil 0) (bottleneck_unknownEdge_fst_eq_zero α).symm
  suffixWalk α :=
    TauCeti.ArrowWalk.cons
      (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil α.1.2)
        ⟨bottleneck_mem_allEdges_to_three (bottleneck_unknownEdge_snd_mem α)⟩)
      ⟨bottleneck_mem_allEdges_from_three (bottleneck_measuredNode_mem _)⟩
  bijective := by
    refine ⟨fun α β h ↦ ?_, fun ⟨b, c⟩ ↦ ?_⟩
    · have hc := congrArg Prod.snd h
      dsimp only at hc
      rcases bottleneck_unknownEdge_eq α with rfl | rfl <;>
        rcases bottleneck_unknownEdge_eq β with rfl | rfl
      · rfl
      · simp [bottleneckEdge01, bottleneckEdge02, bottleneckMeas4_ne_5.symm] at hc
      · simp [bottleneckEdge01, bottleneckEdge02, bottleneckMeas4_ne_5] at hc
      · rfl
    · have hb : b = ⟨0, by simp [bottleneckCancelNet]⟩ :=
        Subtype.ext (bottleneck_excitedNode_eq_zero b)
      subst hb
      rcases bottleneck_measuredNode_eq c with rfl | rfl
      · exact ⟨bottleneckEdge02, by simp [bottleneckEdge02]⟩
      · exact ⟨bottleneckEdge01, by simp [bottleneckEdge01]⟩

theorem nonempty_bottleneckCancelNet_bijectivePathCollection :
    Nonempty bottleneckCancelNet.BijectivePathCollection :=
  ⟨bottleneckCancelWitness⟩

/-- The unique realizable edge-multiplicity monomial of `bottleneckCancelNet`, assigning
multiplicity `1` to each known edge `(1, 3), (2, 3), (3, 4), (3, 5)`. -/
@[no_expose]
noncomputable def bottleneckCancelMonomial : bottleneckCancelNet.allEdges →₀ ℕ :=
  Finsupp.single ⟨(1, 3), Finset.mem_union_left _ (by simp [bottleneckCancelNet])⟩ 1 +
  Finsupp.single ⟨(2, 3), Finset.mem_union_left _ (by simp [bottleneckCancelNet])⟩ 1 +
  Finsupp.single ⟨(3, 4), Finset.mem_union_left _ (by simp [bottleneckCancelNet])⟩ 1 +
  Finsupp.single ⟨(3, 5), Finset.mem_union_left _ (by simp [bottleneckCancelNet])⟩ 1

private lemma bottleneck_sum_unknownEdges {M : Type*} [AddCommMonoid M]
    (f : bottleneckCancelNet.unknownEdges → M) :
    (∑ α : bottleneckCancelNet.unknownEdges, f α) = f bottleneckEdge01 + f bottleneckEdge02 := by
  have huniv : (Finset.univ : Finset bottleneckCancelNet.unknownEdges) =
      {bottleneckEdge01, bottleneckEdge02} := by
    ext α
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact bottleneck_unknownEdge_eq α
  rw [huniv, Finset.sum_pair bottleneckEdge01_ne_02]

theorem bottleneckCancelWitness_monomial :
    bottleneckCancelWitness.monomial = bottleneckCancelMonomial := by
  have hne : ((0, 2) : Fin 6 × Fin 6) ≠ (0, 1) := by decide
  rw [DynamicalNetwork.BijectivePathCollection.monomial_def, bottleneck_sum_unknownEdges]
  rw [bottleneck_walkEdgeCount_to_zero (bottleneck_unknownEdge_fst_eq_zero bottleneckEdge01)
      (bottleneckCancelWitness.prefixWalk bottleneckEdge01),
    bottleneck_walkEdgeCount_to_zero (bottleneck_unknownEdge_fst_eq_zero bottleneckEdge02)
      (bottleneckCancelWitness.prefixWalk bottleneckEdge02),
    zero_add, zero_add]
  simp only [bottleneckCancelWitness, bottleneckEdge01, bottleneckEdge02, bottleneckMeas4,
    bottleneckMeas5, DynamicalNetwork.walkEdgeCount_cons, DynamicalNetwork.walkEdgeCount_nil,
    zero_add, bottleneckCancelMonomial, hne, ↓reduceIte]
  abel

theorem bottleneckCancelWitnessAlt_monomial :
    bottleneckCancelWitnessAlt.monomial = bottleneckCancelMonomial := by
  have hne : ((0, 2) : Fin 6 × Fin 6) ≠ (0, 1) := by decide
  rw [DynamicalNetwork.BijectivePathCollection.monomial_def, bottleneck_sum_unknownEdges]
  rw [bottleneck_walkEdgeCount_to_zero (bottleneck_unknownEdge_fst_eq_zero bottleneckEdge01)
      (bottleneckCancelWitnessAlt.prefixWalk bottleneckEdge01),
    bottleneck_walkEdgeCount_to_zero (bottleneck_unknownEdge_fst_eq_zero bottleneckEdge02)
      (bottleneckCancelWitnessAlt.prefixWalk bottleneckEdge02),
    zero_add, zero_add]
  simp only [bottleneckCancelWitnessAlt, bottleneckEdge01, bottleneckEdge02, bottleneckMeas4,
    bottleneckMeas5, DynamicalNetwork.walkEdgeCount_cons, DynamicalNetwork.walkEdgeCount_nil,
    zero_add, bottleneckCancelMonomial, hne, ↓reduceIte]
  abel

theorem isRealizableMonomial_bottleneckCancelMonomial :
    bottleneckCancelNet.IsRealizableMonomial bottleneckCancelMonomial :=
  (bottleneckCancelNet.isRealizableMonomial_iff_exists bottleneckCancelMonomial).mpr
    ⟨bottleneckCancelWitness, bottleneckCancelWitness_monomial⟩

theorem bottleneckCancelWitness_ne_alt :
    bottleneckCancelWitness ≠ bottleneckCancelWitnessAlt := by
  intro h
  have he := congrArg
    (fun π : bottleneckCancelNet.BijectivePathCollection ↦ π.endNode bottleneckEdge01) h
  dsimp only [bottleneckCancelWitness, bottleneckCancelWitnessAlt] at he
  simp only [bottleneckEdge01, ↓reduceIte] at he
  exact bottleneckMeas4_ne_5 he

theorem bottleneckCancelWitness_sign_add_alt (e : bottleneckCancelNet.Assignation) :
    bottleneckCancelWitness.sign e + bottleneckCancelWitnessAlt.sign e = 0 := by
  let σ : Equiv.Perm bottleneckCancelNet.unknownEdges :=
    Equiv.swap bottleneckEdge01 bottleneckEdge02
  have hcomp : bottleneckCancelWitnessAlt.assignation.trans e.symm =
      (bottleneckCancelWitness.assignation.trans e.symm) * σ := by
    refine Equiv.ext fun α ↦ ?_
    simp only [Equiv.Perm.mul_apply, Equiv.trans_apply,
      DynamicalNetwork.BijectivePathCollection.assignation_apply]
    apply congrArg e.symm
    refine Prod.ext rfl ?_
    rcases bottleneck_unknownEdge_eq α with rfl | rfl
    · simp [σ, bottleneckCancelWitness, bottleneckCancelWitnessAlt,
        bottleneckEdge01, bottleneckEdge02]
    · simp [σ, bottleneckCancelWitness, bottleneckCancelWitnessAlt,
        bottleneckEdge01, bottleneckEdge02]
  have hsign : bottleneckCancelWitnessAlt.sign e = -bottleneckCancelWitness.sign e := by
    rw [DynamicalNetwork.BijectivePathCollection.sign_def,
      DynamicalNetwork.BijectivePathCollection.sign_def,
      assignSign_def, assignSign_def, hcomp, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap bottleneckEdge01_ne_02]
    simp
  omega

private lemma bottleneck_bijectivePathCollection_ext
    {π₁ π₂ : bottleneckCancelNet.BijectivePathCollection}
    (hs : π₁.startNode = π₂.startNode) (he : π₁.endNode = π₂.endNode) :
    π₁ = π₂ := by
  rcases π₁ with ⟨s₁, e₁, p₁, q₁, b₁⟩
  rcases π₂ with ⟨s₂, e₂, p₂, q₂, b₂⟩
  dsimp at hs he
  subst hs he
  congr 1
  · funext α
    exact @Subsingleton.elim _
      (bottleneck_walk_zero_zero_subsingleton (s₁ α).1 α.1.1 (bottleneck_unknownEdge_fst_eq_zero α))
      (p₁ α) (p₂ α)
  · funext α
    exact @Subsingleton.elim _
      (bottleneck_walk_branch_subsingleton α.1.2 (e₁ α).1
        (bottleneck_unknownEdge_snd_mem α) (bottleneck_measuredNode_mem (e₁ α)))
      (q₁ α) (q₂ α)

theorem bottleneckCancelNet_bijectivePathCollection_eq
    (π : bottleneckCancelNet.BijectivePathCollection) :
    π = bottleneckCancelWitness ∨ π = bottleneckCancelWitnessAlt := by
  have hs1 : π.startNode = bottleneckCancelWitness.startNode := by
    funext α
    exact Subtype.ext (bottleneck_excitedNode_eq_zero (π.startNode α))
  have hs2 : π.startNode = bottleneckCancelWitnessAlt.startNode := by
    funext α
    exact Subtype.ext (bottleneck_excitedNode_eq_zero (π.startNode α))
  have hne : π.endNode bottleneckEdge01 ≠ π.endNode bottleneckEdge02 := by
    intro heq
    have hpair : (π.startNode bottleneckEdge01, π.endNode bottleneckEdge01) =
        (π.startNode bottleneckEdge02, π.endNode bottleneckEdge02) := by
      refine Prod.ext ?_ heq
      exact Subtype.ext ((bottleneck_excitedNode_eq_zero _).trans
        (bottleneck_excitedNode_eq_zero _).symm)
    exact bottleneckEdge01_ne_02 (π.bijective.1 hpair)
  rcases bottleneck_measuredNode_eq (π.endNode bottleneckEdge01) with h1 | h1
  · left
    refine bottleneck_bijectivePathCollection_ext hs1 (funext fun α ↦ ?_)
    rcases bottleneck_unknownEdge_eq α with rfl | rfl
    · simpa [bottleneckCancelWitness, bottleneckEdge01] using h1
    · rcases bottleneck_measuredNode_eq (π.endNode bottleneckEdge02) with h2 | h2
      · exact (hne (h1.trans h2.symm)).elim
      · simpa [bottleneckCancelWitness, bottleneckEdge01, bottleneckEdge02] using h2
  · right
    refine bottleneck_bijectivePathCollection_ext hs2 (funext fun α ↦ ?_)
    rcases bottleneck_unknownEdge_eq α with rfl | rfl
    · simpa [bottleneckCancelWitnessAlt, bottleneckEdge01] using h1
    · rcases bottleneck_measuredNode_eq (π.endNode bottleneckEdge02) with h2 | h2
      · simpa [bottleneckCancelWitnessAlt, bottleneckEdge01, bottleneckEdge02] using h2
      · exact (hne (h1.trans h2.symm)).elim

theorem mem_finsetPathCollectionsWithMonomial_bottleneckCancelMonomial_iff
    (π : bottleneckCancelNet.BijectivePathCollection) :
    π ∈ bottleneckCancelNet.finsetPathCollectionsWithMonomial bottleneckCancelMonomial ↔
      π = bottleneckCancelWitness ∨ π = bottleneckCancelWitnessAlt := by
  rw [bottleneckCancelNet.mem_finsetPathCollectionsWithMonomial_iff]
  constructor
  · intro _
    exact bottleneckCancelNet_bijectivePathCollection_eq π
  · rintro (rfl | rfl)
    · exact bottleneckCancelWitness_monomial
    · exact bottleneckCancelWitnessAlt_monomial

theorem card_finsetPathCollectionsWithMonomial_bottleneckCancelMonomial :
    (bottleneckCancelNet.finsetPathCollectionsWithMonomial bottleneckCancelMonomial).card = 2 := by
  classical
  have hset : bottleneckCancelNet.finsetPathCollectionsWithMonomial bottleneckCancelMonomial =
      {bottleneckCancelWitness, bottleneckCancelWitnessAlt} := by
    ext π
    rw [mem_finsetPathCollectionsWithMonomial_bottleneckCancelMonomial_iff,
      Finset.mem_insert, Finset.mem_singleton]
  rw [hset, Finset.card_pair bottleneckCancelWitness_ne_alt]

/-- Every monomial on `bottleneckCancelNet` has signed repetition `0` due to pairwise parity
cancellation between `bottleneckCancelWitness` and `bottleneckCancelWitnessAlt`. -/
theorem bottleneckCancelNet_repetition_eq_zero
    (e : bottleneckCancelNet.Assignation) (μ : bottleneckCancelNet.allEdges →₀ ℕ) :
    bottleneckCancelNet.repetition e μ = 0 := by
  classical
  by_cases hμ : μ = bottleneckCancelMonomial
  · subst hμ
    have hset : bottleneckCancelNet.finsetPathCollectionsWithMonomial bottleneckCancelMonomial =
        {bottleneckCancelWitness, bottleneckCancelWitnessAlt} := by
      ext π
      rw [mem_finsetPathCollectionsWithMonomial_bottleneckCancelMonomial_iff,
        Finset.mem_insert, Finset.mem_singleton]
    rw [DynamicalNetwork.repetition_def, hset, Finset.sum_pair bottleneckCancelWitness_ne_alt]
    exact bottleneckCancelWitness_sign_add_alt e
  · have hnot : ¬ bottleneckCancelNet.IsRealizableMonomial μ := by
      rw [bottleneckCancelNet.isRealizableMonomial_iff_exists]
      rintro ⟨π, hπ⟩
      rcases bottleneckCancelNet_bijectivePathCollection_eq π with rfl | rfl
      · exact hμ (hπ.symm.trans bottleneckCancelWitness_monomial)
      · exact hμ (hπ.symm.trans bottleneckCancelWitnessAlt_monomial)
    exact bottleneckCancelNet.repetition_eq_zero_of_not_isRealizableMonomial hnot e

theorem not_isGenericallyGloballyIdentifiable_bottleneckCancelNet :
    ¬ bottleneckCancelNet.IsGenericallyGloballyIdentifiable := by
  let e := bottleneckCancelNet.assignationOfCardEq bottleneckCancelNet_numUnknown_eq_mul
  exact (isSeparable_bottleneckCancelNet
    |>.not_isGenericallyGloballyIdentifiable_iff_forall_repetition_eq_zero e).mpr
      (bottleneckCancelNet_repetition_eq_zero e)

theorem not_isGenericallyLocallyIdentifiable_bottleneckCancelNet :
    ¬ bottleneckCancelNet.IsGenericallyLocallyIdentifiable := by
  rw [isSeparable_bottleneckCancelNet
    |>.isGenericallyLocallyIdentifiable_iff_isGenericallyGloballyIdentifiable]
  exact not_isGenericallyGloballyIdentifiable_bottleneckCancelNet

theorem bottleneckCancelNet_not_identifiable_at_all
    {G : Matrix (Fin 6) (Fin 6) ℂ} (hG : bottleneckCancelNet.IsSupported G)
    (hstab : IsStableMatrix G) :
    ¬ bottleneckCancelNet.IsLocallyIdentifiableAt G ∧
      ¬ bottleneckCancelNet.IsGloballyIdentifiableAt G := by
  let e := bottleneckCancelNet.assignationOfCardEq bottleneckCancelNet_numUnknown_eq_mul
  exact isSeparable_bottleneckCancelNet.not_identifiable_at_all_of_forall_repetition_eq_zero e
    (fun μ _ ↦ bottleneckCancelNet_repetition_eq_zero e μ) hG hstab

theorem bottleneckCancelNet_det_sensitivitySquareMatrix_eq_zero
    (e : bottleneckCancelNet.Assignation) {G : Matrix (Fin 6) (Fin 6) ℂ}
    (hG : bottleneckCancelNet.IsSupported G) (hstab : IsStableMatrix G) :
    (bottleneckCancelNet.sensitivitySquareMatrix e G).det = 0 := by
  rcases isSeparable_bottleneckCancelNet.separable_global_identifiability_dichotomy e with
    ⟨⟨_, hglob⟩, _⟩ | ⟨⟨hdet0, _⟩, _⟩
  · exact (not_isGenericallyGloballyIdentifiable_bottleneckCancelNet hglob).elim
  · exact hdet0 G hG hstab

/-- Summary theorem for the 6-node parity-cancellation sharpness witness `bottleneckCancelNet`:
it is separable with `m_∘ = n_B n_C = 2` and admits a realizable monomial fiber of size 2, yet
every monomial has signed repetition `0` so the network is nowhere locally or globally
identifiable. -/
theorem bottleneckCancelNet_parity_cancellation_witness :
    bottleneckCancelNet.IsSeparable ∧
      bottleneckCancelNet.numUnknown =
        bottleneckCancelNet.numExcited * bottleneckCancelNet.numMeasured ∧
      Nonempty bottleneckCancelNet.BijectivePathCollection ∧
      (∃ μ : bottleneckCancelNet.allEdges →₀ ℕ,
        bottleneckCancelNet.IsRealizableMonomial μ) ∧
      (∀ (e : bottleneckCancelNet.Assignation) (μ : bottleneckCancelNet.allEdges →₀ ℕ),
        bottleneckCancelNet.repetition e μ = 0) ∧
      ¬ bottleneckCancelNet.IsGenericallyGloballyIdentifiable ∧
      (∀ G, bottleneckCancelNet.IsSupported G → IsStableMatrix G →
        ¬ bottleneckCancelNet.IsGloballyIdentifiableAt G) :=
  ⟨isSeparable_bottleneckCancelNet, bottleneckCancelNet_numUnknown_eq_mul,
    nonempty_bottleneckCancelNet_bijectivePathCollection,
    ⟨bottleneckCancelMonomial, isRealizableMonomial_bottleneckCancelMonomial⟩,
    bottleneckCancelNet_repetition_eq_zero,
    not_isGenericallyGloballyIdentifiable_bottleneckCancelNet,
    fun _ hG hstab ↦ (bottleneckCancelNet_not_identifiable_at_all hG hstab).2⟩

end ParityCancellationWitness

end Papers.arxiv_2309_14892
