module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans Crauel, Sarah Geiss, Michael
   Scheutzow, "Correction to: Criteria for Strong and Weak Random Attractors", arXiv:2309.00571,
   https://arxiv.org/abs/2309.00571. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Random.RandomAttractor.Criteria
public import PaperLib.Dynamics.Random.RandomAttractor.Defs
public import PaperLib.Dynamics.Random.RandomAttractor.OmegaLimit
public import PaperLib.Dynamics.Random.RandomAttractor.RandomSet
public import TauCeti.Analysis.Normed.Lp.Basic

import PaperLib.SetTheory.Descriptive.UniversalProjective

/-!
# Formalization of Crauel–Geiss–Scheutzow (`arXiv:2309.00571`)

Formalization of Hans Crauel, Sarah Geiss, and Michael Scheutzow, *"Correction to: Criteria for
Strong and Weak Random Attractors"* (`arXiv:2309.00571`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Original formulations and Example 1 counterexample**:
   - Formalizes the original `liminf`-type tail conditions `OriginalTailAbsorptionBounded`
     and `OriginalTailAbsorptionCompact`, together with the $\Omega$-limit variant `(ii)'`
     (`StrongerOmegaLimitAbsorptionBounded`).
   - Formalizes Example 1 on $E = \mathbb{R}$, $\Omega = \mathrm{Unit}$, $\varphi(t, \omega, x)
     = x + t$ (`example1_tail_inclusion_chain`, `example1_not_exists_strongCAttractor`,
     `example1_not_exists_strongBAttractor`, `example1_satisfies_original_thm_3_1_ii`,
     `example1_satisfies_original_thm_3_2_ii`, `example1_satisfies_ii'`), refuting `(ii) → (i)` of
     both original theorems (`not_original_thm_3_1_ii_implies_i`,
     `not_original_thm_3_2_ii_implies_i`) as well as `(ii)' → (i)`
     (`not_stronger_ii'_implies_strongBAttractor`).
2. **Corrected Theorem 3.1 (`theorem_3_1c`) and proof estimates**:
   - Formalizes the corrected three-way equivalence (`theorem_3_1c`) with literal measurable-graph
     random set $K \subseteq E \times \Omega$ in $\mathcal{B}(E) \otimes \overline{\mathcal{F}}$
     (plus Effros/Vietoris variants `theorem_3_1c_effros`) and intermediate proof estimates
     `theorem_3_1c_eq1` and `theorem_3_1c_eq2`.
3. **Remark 1 analysis, Polish RDS counterexample, and repair**:
   - Proves the valid parts of Remark 1: swapped $(\mathcal{B}(E) \otimes \overline{\mathcal{F}})$
     measurability of $\Omega_B$ (`remark1_omegaLimit_swap_graph_measurable`) and of the closed
     tail $\overline{\mathrm{Tail}_B(T, \omega)}$
     (`remark1_closure_pullbackTail_swap_graph_measurable`), the projection complement identity
     (`remark1_compl_pullbackTail_subset_eq_image`), and $\overline{\mathcal{F}}$-measurability
     of $\{\omega \mid \mathrm{Tail}_B(T, \omega) \subseteq C_\varepsilon^\delta\}$
     (`remark1_pullbackTail_subset_nullMeasurable`).
   - Constructs a deterministic continuous RDS on the separable real Hilbert space
     $\ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$ with a bounded closed subset $B$ whose unclosed
     pullback tail $\{(x, \omega) \mid x \in \mathrm{Tail}_B(T, \omega)\}$ is analytic non-Borel
     for every $T \ge 0$ (`remark1_unclosed_pullbackTail_counterexample`,
     `not_remark1_unclosed_pullbackTail_measurable`), and establishes the repaired Remark 1 theorem
     using closures (`remark1_repaired`).
4. **Corrected Theorem 3.2 (`theorem_3_2c`) and domain-authentic witness**:
   - Formalizes the corrected three-way strong $C$-attractor criterion (`theorem_3_2c`,
     `theorem_3_2c_effros`) and jointly witnesses all conditions on the infinite-dimensional
     separable real Hilbert space $\ell^2(\mathbb{N})$ (`witness_expContraction_lp2`).

## Main declarations

- `Papers.arxiv_2309_00571.OriginalTailAbsorptionBounded`,
  `Papers.arxiv_2309_00571.OriginalTailAbsorptionCompact`,
  `Papers.arxiv_2309_00571.StrongerOmegaLimitAbsorptionBounded`,
  `Papers.arxiv_2309_00571.TailCompactAbsorptionBounded`,
  `Papers.arxiv_2309_00571.TailCompactAbsorptionCompact`
- `Papers.arxiv_2309_00571.example1_tail_inclusion_chain`,
  `Papers.arxiv_2309_00571.example1_not_exists_strongCAttractor`,
  `Papers.arxiv_2309_00571.example1_not_exists_strongBAttractor`,
  `Papers.arxiv_2309_00571.not_original_thm_3_1_ii_implies_i`,
  `Papers.arxiv_2309_00571.not_original_thm_3_2_ii_implies_i`,
  `Papers.arxiv_2309_00571.not_stronger_ii'_implies_strongBAttractor`
- `Papers.arxiv_2309_00571.theorem_3_1c_eq1`,
  `Papers.arxiv_2309_00571.theorem_3_1c_eq2`,
  `Papers.arxiv_2309_00571.theorem_3_1c`,
  `Papers.arxiv_2309_00571.theorem_3_1c_effros`
- `Papers.arxiv_2309_00571.remark1_omegaLimit_swap_graph_measurable`,
  `Papers.arxiv_2309_00571.remark1_closure_pullbackTail_swap_graph_measurable`,
  `Papers.arxiv_2309_00571.remark1_compl_pullbackTail_subset_eq_image`,
  `Papers.arxiv_2309_00571.remark1_pullbackTail_subset_nullMeasurable`,
  `Papers.arxiv_2309_00571.remark1_unclosed_pullbackTail_counterexample`,
  `Papers.arxiv_2309_00571.not_remark1_unclosed_pullbackTail_measurable`,
  `Papers.arxiv_2309_00571.remark1_repaired`
- `Papers.arxiv_2309_00571.theorem_3_2c`,
  `Papers.arxiv_2309_00571.theorem_3_2c_effros`,
  `Papers.arxiv_2309_00571.witness_expContraction_lp2`

## Source correspondence

Formalizes `main.tex` (`arXiv:2309.00571`):
- , : original erroneous statements and counterexamples
  `not_original_thm_3_1_ii_implies_i`, `not_original_thm_3_2_ii_implies_i`.
- Example 1 (`main.tex:144–163`): `example1_tail_inclusion_chain`,
  `example1_not_exists_strongCAttractor`, `example1_not_exists_strongBAttractor`,
  `example1_satisfies_original_thm_3_1_ii`, `example1_satisfies_original_thm_3_2_ii`,
  `example1_satisfies_ii'`, `not_stronger_ii'_implies_strongBAttractor`.
-  and , : `theorem_3_1c_eq1`, `theorem_3_1c_eq2`,
  `theorem_3_1c`, `theorem_3_1c_effros`.
- Remark 1 (`main.tex:184–201`): valid projection claims
  `remark1_omegaLimit_swap_graph_measurable`,
  `remark1_compl_pullbackTail_subset_eq_image`, `remark1_pullbackTail_subset_nullMeasurable`;
  discrepancy counterexample `remark1_unclosed_pullbackTail_counterexample` and
  `not_remark1_unclosed_pullbackTail_measurable`; closure repair
  `remark1_closure_pullbackTail_swap_graph_measurable` and `remark1_repaired`.
- : `theorem_3_2c`, `theorem_3_2c_effros`.

## Formalization Notes

Remark 1 (`main.tex:185–188`, `arXiv:2309.00571`) states that
$\{(x, \omega) \mid x \in \bigcup_{t \ge T} \varphi(t, \vartheta_{-t}\omega) B\}$ belongs to
$\mathcal{B}(E) \otimes \overline{\mathcal{F}}$ for all bounded closed subsets $B \subseteq E$.
Without taking the spatial closure in $E$, this graph need only be analytic and can fail to lie in
$\mathcal{B}(E) \otimes \overline{\mathcal{F}}$ (`remark1_unclosed_pullbackTail_counterexample`,
`not_remark1_unclosed_pullbackTail_measurable`). Replacing the unclosed tail by its closure
$\overline{\bigcup_{t \ge T} \varphi(t, \vartheta_{-t}\omega) B}$ yields the intended
$(\mathcal{B}(E) \otimes \overline{\mathcal{F}})$-measurability and preserves the complement
projection conclusion (`remark1_repaired`). See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric PaperLib Set TopologicalSpace
open scoped ENNReal Topology

namespace Papers.arxiv_2309_00571

/-! ### 1. Tail absorption predicates and original formulations -/

section Predicates

/-- The `liminf`-type bounded tail-absorption condition: for every $\varepsilon > 0$ there is
a compact set $C_\varepsilon \subseteq E$ such that for every $\delta > 0$ and bounded closed
$B \subseteq E$, $P\{\omega \mid \bigcup_{s \ge 0} \bigcap_{t \ge s} \varphi(t,
\vartheta_{-t}\omega) B \subseteq C_\varepsilon^\delta\} \ge 1 - \varepsilon$. -/
def OriginalTailAbsorptionBounded {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω) (P : Measure Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : Set E, IsCompact C ∧ ∀ δ : ℝ, 0 < δ →
    ∀ B : Set E, Bornology.IsBounded B → IsClosed B →
      1 - ENNReal.ofReal ε ≤ P {ω |
        (⋃ (s : ℝ) (_ : 0 ≤ s), ⋂ (t : ℝ) (_ : s ≤ t), φ t (ϑ (-t) ω) '' B) ⊆
          Metric.cthickening δ C}

/-- Definitional unfolding of `OriginalTailAbsorptionBounded`. -/
lemma originalTailAbsorptionBounded_def {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω) (P : Measure Ω) :
    OriginalTailAbsorptionBounded φ ϑ P =
      (∀ ε : ℝ, 0 < ε → ∃ C : Set E, IsCompact C ∧ ∀ δ : ℝ, 0 < δ →
        ∀ B : Set E, Bornology.IsBounded B → IsClosed B →
          1 - ENNReal.ofReal ε ≤ P {ω |
            (⋃ (s : ℝ) (_ : 0 ≤ s), ⋂ (t : ℝ) (_ : s ≤ t), φ t (ϑ (-t) ω) '' B) ⊆
              Metric.cthickening δ C}) := rfl

/-- Equivalence characterization of `OriginalTailAbsorptionBounded`. -/
@[simp, grind =]
lemma originalTailAbsorptionBounded_iff {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} :
    OriginalTailAbsorptionBounded φ ϑ P ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : Set E, IsCompact C ∧ ∀ δ : ℝ, 0 < δ →
        ∀ B : Set E, Bornology.IsBounded B → IsClosed B →
          1 - ENNReal.ofReal ε ≤ P {ω |
            (⋃ (s : ℝ) (_ : 0 ≤ s), ⋂ (t : ℝ) (_ : s ≤ t), φ t (ϑ (-t) ω) '' B) ⊆
              Metric.cthickening δ C} := Iff.rfl

/-- The `liminf`-type compact tail-absorption condition: for every $\varepsilon > 0$ there is
a compact set $C_\varepsilon \subseteq E$ such that for every $\delta > 0$ and compact
$B \subseteq E$, $P\{\omega \mid \bigcup_{s \ge 0} \bigcap_{t \ge s} \varphi(t,
\vartheta_{-t}\omega) B \subseteq C_\varepsilon^\delta\} \ge 1 - \varepsilon$. -/
def OriginalTailAbsorptionCompact {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω) (P : Measure Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : Set E, IsCompact C ∧ ∀ δ : ℝ, 0 < δ →
    ∀ B : Set E, IsCompact B →
      1 - ENNReal.ofReal ε ≤ P {ω |
        (⋃ (s : ℝ) (_ : 0 ≤ s), ⋂ (t : ℝ) (_ : s ≤ t), φ t (ϑ (-t) ω) '' B) ⊆
          Metric.cthickening δ C}

/-- Definitional unfolding of `OriginalTailAbsorptionCompact`. -/
lemma originalTailAbsorptionCompact_def {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω) (P : Measure Ω) :
    OriginalTailAbsorptionCompact φ ϑ P =
      (∀ ε : ℝ, 0 < ε → ∃ C : Set E, IsCompact C ∧ ∀ δ : ℝ, 0 < δ →
        ∀ B : Set E, IsCompact B →
          1 - ENNReal.ofReal ε ≤ P {ω |
            (⋃ (s : ℝ) (_ : 0 ≤ s), ⋂ (t : ℝ) (_ : s ≤ t), φ t (ϑ (-t) ω) '' B) ⊆
              Metric.cthickening δ C}) := rfl

/-- Equivalence characterization of `OriginalTailAbsorptionCompact`. -/
@[simp, grind =]
lemma originalTailAbsorptionCompact_iff {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} :
    OriginalTailAbsorptionCompact φ ϑ P ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : Set E, IsCompact C ∧ ∀ δ : ℝ, 0 < δ →
        ∀ B : Set E, IsCompact B →
          1 - ENNReal.ofReal ε ≤ P {ω |
            (⋃ (s : ℝ) (_ : 0 ≤ s), ⋂ (t : ℝ) (_ : s ≤ t), φ t (ϑ (-t) ω) '' B) ⊆
              Metric.cthickening δ C} := Iff.rfl

/-- Random $\Omega$-limit absorption condition `(ii)'`: for every $\varepsilon > 0$ there is a
compact set $C_\varepsilon \subseteq E$ such that for every $\delta > 0$ and bounded closed
$B \subseteq E$, $P\{\omega \mid \Omega_B(\omega) \subseteq C_\varepsilon^\delta\} \ge
1 - \varepsilon$. -/
def StrongerOmegaLimitAbsorptionBounded {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E]
    (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω) (P : Measure Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : Set E, IsCompact C ∧ ∀ δ : ℝ, 0 < δ →
    ∀ B : Set E, Bornology.IsBounded B → IsClosed B →
      1 - ENNReal.ofReal ε ≤ P {ω | Dynamics.randomOmegaLimit φ ϑ B ω ⊆ Metric.cthickening δ C}

/-- Definitional unfolding of `StrongerOmegaLimitAbsorptionBounded`. -/
lemma strongerOmegaLimitAbsorptionBounded_def {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E]
    (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω) (P : Measure Ω) :
    StrongerOmegaLimitAbsorptionBounded φ ϑ P =
      (∀ ε : ℝ, 0 < ε → ∃ C : Set E, IsCompact C ∧ ∀ δ : ℝ, 0 < δ →
        ∀ B : Set E, Bornology.IsBounded B → IsClosed B →
          1 - ENNReal.ofReal ε ≤ P {ω |
            Dynamics.randomOmegaLimit φ ϑ B ω ⊆ Metric.cthickening δ C}) := rfl

/-- Equivalence characterization of `StrongerOmegaLimitAbsorptionBounded`. -/
@[simp, grind =]
lemma strongerOmegaLimitAbsorptionBounded_iff {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} :
    StrongerOmegaLimitAbsorptionBounded φ ϑ P ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : Set E, IsCompact C ∧ ∀ δ : ℝ, 0 < δ →
        ∀ B : Set E, Bornology.IsBounded B → IsClosed B →
          1 - ENNReal.ofReal ε ≤ P {ω |
            Dynamics.randomOmegaLimit φ ϑ B ω ⊆ Metric.cthickening δ C} := Iff.rfl

/-- Uniform compact bounded tail-absorption condition: for every $\varepsilon > 0$ there is a
compact set $C_\varepsilon \subseteq E$ such that for every $\delta > 0$ and bounded closed
$B \subseteq E$, there exists $T > 0$ with
$P\{\omega \mid \mathrm{Tail}_B(T, \omega) \subseteq C_\varepsilon^\delta\} \ge 1 - \varepsilon$.
-/
def TailCompactAbsorptionBounded {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω) (P : Measure Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : Set E, IsCompact C ∧ ∀ δ : ℝ, 0 < δ →
    ∀ B : Set E, Bornology.IsBounded B → IsClosed B → ∃ T : ℝ, 0 < T ∧
      1 - ENNReal.ofReal ε ≤ P {ω | Dynamics.pullbackTail φ ϑ B T ω ⊆ Metric.cthickening δ C}

/-- Definitional unfolding of `TailCompactAbsorptionBounded`. -/
lemma tailCompactAbsorptionBounded_def {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω) (P : Measure Ω) :
    TailCompactAbsorptionBounded φ ϑ P =
      (∀ ε : ℝ, 0 < ε → ∃ C : Set E, IsCompact C ∧ ∀ δ : ℝ, 0 < δ →
        ∀ B : Set E, Bornology.IsBounded B → IsClosed B → ∃ T : ℝ, 0 < T ∧
          1 - ENNReal.ofReal ε ≤
            P {ω | Dynamics.pullbackTail φ ϑ B T ω ⊆ Metric.cthickening δ C}) := rfl

/-- Equivalence characterization of `TailCompactAbsorptionBounded`. -/
@[simp, grind =]
lemma tailCompactAbsorptionBounded_iff {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} :
    TailCompactAbsorptionBounded φ ϑ P ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : Set E, IsCompact C ∧ ∀ δ : ℝ, 0 < δ →
        ∀ B : Set E, Bornology.IsBounded B → IsClosed B → ∃ T : ℝ, 0 < T ∧
          1 - ENNReal.ofReal ε ≤
            P {ω | Dynamics.pullbackTail φ ϑ B T ω ⊆ Metric.cthickening δ C} := Iff.rfl

/-- Uniform compact tail-absorption condition for compact sets: for every $\varepsilon > 0$ there
is a compact set $C_\varepsilon \subseteq E$ such that for every $\delta > 0$ and compact
$B \subseteq E$, there exists $T > 0$ with
$P\{\omega \mid \mathrm{Tail}_B(T, \omega) \subseteq C_\varepsilon^\delta\} \ge 1 - \varepsilon$.
-/
def TailCompactAbsorptionCompact {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω) (P : Measure Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : Set E, IsCompact C ∧ ∀ δ : ℝ, 0 < δ →
    ∀ B : Set E, IsCompact B → ∃ T : ℝ, 0 < T ∧
      1 - ENNReal.ofReal ε ≤ P {ω | Dynamics.pullbackTail φ ϑ B T ω ⊆ Metric.cthickening δ C}

/-- Definitional unfolding of `TailCompactAbsorptionCompact`. -/
lemma tailCompactAbsorptionCompact_def {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω) (P : Measure Ω) :
    TailCompactAbsorptionCompact φ ϑ P =
      (∀ ε : ℝ, 0 < ε → ∃ C : Set E, IsCompact C ∧ ∀ δ : ℝ, 0 < δ →
        ∀ B : Set E, IsCompact B → ∃ T : ℝ, 0 < T ∧
          1 - ENNReal.ofReal ε ≤
            P {ω | Dynamics.pullbackTail φ ϑ B T ω ⊆ Metric.cthickening δ C}) := rfl

/-- Equivalence characterization of `TailCompactAbsorptionCompact`. -/
@[simp, grind =]
lemma tailCompactAbsorptionCompact_iff {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} :
    TailCompactAbsorptionCompact φ ϑ P ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : Set E, IsCompact C ∧ ∀ δ : ℝ, 0 < δ →
        ∀ B : Set E, IsCompact B → ∃ T : ℝ, 0 < T ∧
          1 - ENNReal.ofReal ε ≤
            P {ω | Dynamics.pullbackTail φ ϑ B T ω ⊆ Metric.cthickening δ C} := Iff.rfl

end Predicates

/-! ### 2. Example 1 and refutation of the original formulations -/

section Example1

/-- The trivial one-point metric dynamical system over `Unit` equipped with `Measure.dirac ()`. -/
theorem example1_isMetricDynamicalSystem :
    Dynamics.IsRealMetricDynamicalSystem (fun (_ : ℝ) (ω : Unit) ↦ ω) (Measure.dirac ()) :=
  Dynamics.IsRealMetricDynamicalSystem.trivial_unit

/-- The deterministic translation flow $\varphi(t, \omega, x) = x + t$ on $\mathbb{R}$ over
`Unit` is a continuous RDS. -/
theorem example1_isContinuousRDS :
    Dynamics.IsContinuousRDS (fun (t : ℝ) (_ : Unit) (x : ℝ) ↦ x + t) (fun _ ω ↦ ω) :=
  Dynamics.isContinuousRDS_add_right _

/-- Pullback tail inclusion chain for the translation RDS $\varphi(t, \omega, x) = x + t$ on
$\mathbb{R}$ over `Unit`: for every bounded subset $B \subseteq \mathbb{R}$,
$\bigcup_{T \ge 0} \bigcap_{t \ge T} \varphi(t, \vartheta_{-t}\omega) B \subseteq
\bigcap_{T \ge 0} \bigcup_{t \ge T} \varphi(t, \vartheta_{-t}\omega) B \subseteq
\Omega_B(\omega) = \emptyset$. -/
theorem example1_tail_inclusion_chain {B : Set ℝ} (hB : Bornology.IsBounded B) (ω : Unit) :
    (⋃ (T : ℝ) (_ : 0 ≤ T), ⋂ (t : ℝ) (_ : T ≤ t), (fun x : ℝ ↦ x + t) '' B) ⊆
      (⋂ (T : ℝ) (_ : 0 ≤ T), ⋃ (t : ℝ) (_ : T ≤ t), (fun x : ℝ ↦ x + t) '' B) ∧
    (⋂ (T : ℝ) (_ : 0 ≤ T), ⋃ (t : ℝ) (_ : T ≤ t), (fun x : ℝ ↦ x + t) '' B) ⊆
      Dynamics.randomOmegaLimit (fun (t : ℝ) (_ : Unit) (x : ℝ) ↦ x + t) (fun _ ω ↦ ω) B ω ∧
    Dynamics.randomOmegaLimit (fun (t : ℝ) (_ : Unit) (x : ℝ) ↦ x + t) (fun _ ω ↦ ω) B ω = ∅ := by
  refine ⟨?_, ?_, Dynamics.randomOmegaLimit_add_right (fun _ ω ↦ ω) hB ω⟩
  · intro x hx
    simp only [Set.mem_iUnion, Set.mem_iInter] at hx ⊢
    obtain ⟨T₀, _, hT₀⟩ := hx
    intro T _
    refine ⟨max T₀ T, le_max_right T₀ T, ?_⟩
    exact hT₀ (max T₀ T) (le_max_left T₀ T)
  · intro x hx
    rw [Dynamics.mem_randomOmegaLimit_iff]
    intro T hT
    refine subset_closure ?_
    have hTx := (Set.mem_iInter.mp hx) T
    have hTx' := Set.mem_iInter.mp hTx hT
    obtain ⟨t, ht, b, hb, rfl⟩ := Set.mem_iUnion₂.mp hTx'
    exact Dynamics.mem_pullbackTail_iff.mpr ⟨t, ht, b, hb, rfl⟩

/-- The translation RDS $\varphi(t, \omega, x) = x + t$ on $\mathbb{R}$ over `Unit` admits no
strong $C$-attractor. -/
theorem example1_not_exists_strongCAttractor :
    ¬ ∃ A : Unit → Set ℝ,
      Dynamics.IsStrongCAttractor (fun (t : ℝ) (_ : Unit) (x : ℝ) ↦ x + t)
        (fun _ ω ↦ ω) (Measure.dirac ()) A :=
  Dynamics.not_isStrongCAttractor_add_right_unit

/-- The translation RDS $\varphi(t, \omega, x) = x + t$ on $\mathbb{R}$ over `Unit` admits no
strong $B$-attractor. -/
theorem example1_not_exists_strongBAttractor :
    ¬ ∃ A : Unit → Set ℝ,
      Dynamics.IsStrongBAttractor (fun (t : ℝ) (_ : Unit) (x : ℝ) ↦ x + t)
        (fun _ ω ↦ ω) (Measure.dirac ()) A :=
  Dynamics.not_isStrongBAttractor_add_right_unit

/-- The translation RDS $\varphi(t, \omega, x) = x + t$ on $\mathbb{R}$ over `Unit` satisfies
`StrongerOmegaLimitAbsorptionBounded` (with $C_\varepsilon = \emptyset$). -/
theorem example1_satisfies_ii' :
    StrongerOmegaLimitAbsorptionBounded
      (fun (t : ℝ) (_ : Unit) (x : ℝ) ↦ x + t) (fun _ ω ↦ ω) (Measure.dirac ()) := by
  rw [strongerOmegaLimitAbsorptionBounded_iff]
  intro ε _
  refine ⟨∅, isCompact_empty, fun δ _ B hB _ ↦ ?_⟩
  have hsub : {ω : Unit | Dynamics.randomOmegaLimit (fun (t : ℝ) (_ : Unit) (x : ℝ) ↦ x + t)
      (fun _ ω ↦ ω) B ω ⊆ Metric.cthickening δ (∅ : Set ℝ)} = Set.univ := by
    ext ω
    simp [(example1_tail_inclusion_chain hB ω).2.2]
  rw [hsub, measure_univ]
  exact tsub_le_self

/-- The translation RDS $\varphi(t, \omega, x) = x + t$ on $\mathbb{R}$ over `Unit` satisfies
`OriginalTailAbsorptionBounded`. -/
theorem example1_satisfies_original_thm_3_1_ii :
    OriginalTailAbsorptionBounded
      (fun (t : ℝ) (_ : Unit) (x : ℝ) ↦ x + t) (fun _ ω ↦ ω) (Measure.dirac ()) := by
  rw [originalTailAbsorptionBounded_iff]
  intro ε _
  refine ⟨∅, isCompact_empty, fun δ _ B hB _ ↦ ?_⟩
  have hsub : {ω : Unit |
      (⋃ (s : ℝ) (_ : 0 ≤ s), ⋂ (t : ℝ) (_ : s ≤ t), (fun x : ℝ ↦ x + t) '' B) ⊆
        Metric.cthickening δ (∅ : Set ℝ)} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨h1, h2, h3⟩ := example1_tail_inclusion_chain hB ω
    rw [h3] at h2
    exact (h1.trans h2).trans (Set.empty_subset _)
  rw [hsub, measure_univ]
  exact tsub_le_self

/-- The translation RDS $\varphi(t, \omega, x) = x + t$ on $\mathbb{R}$ over `Unit` satisfies
`OriginalTailAbsorptionCompact`. -/
theorem example1_satisfies_original_thm_3_2_ii :
    OriginalTailAbsorptionCompact
      (fun (t : ℝ) (_ : Unit) (x : ℝ) ↦ x + t) (fun _ ω ↦ ω) (Measure.dirac ()) := by
  rw [originalTailAbsorptionCompact_iff]
  intro ε hε
  obtain ⟨C, hC_cpt, hC⟩ := example1_satisfies_original_thm_3_1_ii ε hε
  exact ⟨C, hC_cpt, fun δ hδ B hB ↦ hC δ hδ B hB.isBounded hB.isClosed⟩

/-- Refutation of `OriginalTailAbsorptionBounded` implying existence of a strong $B$-attractor for
continuous RDSs on Polish metric spaces over metric dynamical systems. -/
theorem not_original_thm_3_1_ii_implies_i :
    ¬ (∀ {Ω E : Type} [MeasurableSpace Ω] [MetricSpace E] [CompleteSpace E] [SeparableSpace E]
        [MeasurableSpace E] [BorelSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω},
        Dynamics.IsContinuousRDS φ ϑ → Dynamics.IsRealMetricDynamicalSystem ϑ P →
        OriginalTailAbsorptionBounded φ ϑ P →
        ∃ A : Ω → Set E, Dynamics.IsStrongBAttractor φ ϑ P A) := by
  intro h
  exact example1_not_exists_strongBAttractor
    (h example1_isContinuousRDS example1_isMetricDynamicalSystem
      example1_satisfies_original_thm_3_1_ii)

/-- Refutation of `OriginalTailAbsorptionCompact` implying existence of a strong $C$-attractor for
continuous RDSs on Polish metric spaces over metric dynamical systems. -/
theorem not_original_thm_3_2_ii_implies_i :
    ¬ (∀ {Ω E : Type} [MeasurableSpace Ω] [MetricSpace E] [CompleteSpace E] [SeparableSpace E]
        [MeasurableSpace E] [BorelSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω},
        Dynamics.IsContinuousRDS φ ϑ → Dynamics.IsRealMetricDynamicalSystem ϑ P →
        OriginalTailAbsorptionCompact φ ϑ P →
        ∃ A : Ω → Set E, Dynamics.IsStrongCAttractor φ ϑ P A) := by
  intro h
  exact example1_not_exists_strongCAttractor
    (h example1_isContinuousRDS example1_isMetricDynamicalSystem
      example1_satisfies_original_thm_3_2_ii)

/-- Refutation of `StrongerOmegaLimitAbsorptionBounded` implying existence of a strong
$B$-attractor for continuous RDSs on Polish metric spaces over metric dynamical systems. -/
theorem not_stronger_ii'_implies_strongBAttractor :
    ¬ (∀ {Ω E : Type} [MeasurableSpace Ω] [MetricSpace E] [CompleteSpace E] [SeparableSpace E]
        [MeasurableSpace E] [BorelSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω},
        Dynamics.IsContinuousRDS φ ϑ → Dynamics.IsRealMetricDynamicalSystem ϑ P →
        StrongerOmegaLimitAbsorptionBounded φ ϑ P →
        ∃ A : Ω → Set E, Dynamics.IsStrongBAttractor φ ϑ P A) := by
  intro h
  exact example1_not_exists_strongBAttractor
    (h example1_isContinuousRDS example1_isMetricDynamicalSystem example1_satisfies_ii')

end Example1

/-! ### 3. Corrected Theorem 3.1 (`thm:3.1c`) and proof estimates -/

section CorrectedTheorem31

private lemma isEffrosMeasurable_null_closure_of_measurableSet_graph
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {K : Set (E × Ω)}
    (hK_meas : @MeasurableSet (E × MeasureTheory.NullMeasurableSpace Ω P) _ K)
    (hK_cpt : ∀ᵐ ω ∂P, IsCompact {x : E | (x, ω) ∈ K}) :
    let K₁ : Ω → Set E := fun ω ↦ closure {x : E | (x, ω) ∈ K}
    @MeasureTheory.IsEffrosMeasurable (MeasureTheory.NullMeasurableSpace Ω P) E _ _ K₁ ∧
      (∀ᵐ ω ∂P, IsCompact (K₁ ω)) ∧
      (K₁ =ᵐ[P] fun ω ↦ {x : E | (x, ω) ∈ K}) := by
  let K₀ : MeasureTheory.NullMeasurableSpace Ω P → Set E := fun ω ↦ {x : E | (x, ω) ∈ K}
  let K₁ : MeasureTheory.NullMeasurableSpace Ω P → Set E := fun ω ↦ closure (K₀ ω)
  have hG : @MeasurableSet (MeasureTheory.NullMeasurableSpace Ω P × E) _
      (SetValuedMap.graph K₀) := by
    have heq : SetValuedMap.graph K₀ =
        (Prod.swap : MeasureTheory.NullMeasurableSpace Ω P × E →
          E × MeasureTheory.NullMeasurableSpace Ω P) ⁻¹' K := by
      ext ⟨ω, x⟩
      exact SetValuedMap.mem_graph_iff
    rw [heq]
    exact (@measurable_swap (MeasureTheory.NullMeasurableSpace Ω P) E _ _) hK_meas
  have : IsFiniteMeasure P.completion := ⟨by
    change P Set.univ < ∞
    exact measure_lt_top P Set.univ⟩
  have hK₀_eff :
      @MeasureTheory.IsEffrosMeasurable (MeasureTheory.NullMeasurableSpace Ω P) E _ _ K₀ :=
    @MeasureTheory.isEffrosMeasurable_of_measurableSet_graph
      (MeasureTheory.NullMeasurableSpace Ω P) E _ _ _ _ _ P.completion _ _ _ hG
  have hK₁_eff :
      @MeasureTheory.IsEffrosMeasurable (MeasureTheory.NullMeasurableSpace Ω P) E _ _ K₁ := by
    intro U hU
    have heq : SetValuedMap.preimage K₁ U = SetValuedMap.preimage K₀ U := by
      ext ω
      simp only [SetValuedMap.mem_preimage_iff, K₁, closure_inter_open_nonempty_iff hU]
    rw [heq]
    exact hK₀_eff U hU
  have h_ae_eq : (fun ω : Ω ↦ closure {x : E | (x, ω) ∈ K}) =ᵐ[P]
      (fun ω : Ω ↦ {x : E | (x, ω) ∈ K}) :=
    hK_cpt.mono fun ω hω ↦ hω.isClosed.closure_eq
  have hK₁_cpt : ∀ᵐ ω ∂P, IsCompact (closure {x : E | (x, ω) ∈ K}) := by
    filter_upwards [hK_cpt, h_ae_eq] with ω hω heq
    rwa [heq]
  exact ⟨hK₁_eff, hK₁_cpt, h_ae_eq⟩

private lemma measurableSet_swap_graph_of_isEffrosMeasurable
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [TopologicalSpace E] [PseudoMetrizableSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E] {A : Ω → Set E}
    (hA_closed : ∀ ω, IsClosed (A ω)) (hA_eff : MeasureTheory.IsEffrosMeasurable A) :
    @MeasurableSet (E × MeasureTheory.NullMeasurableSpace Ω P) _
      {p : E × Ω | p.1 ∈ A p.2} := by
  let A₀ : MeasureTheory.NullMeasurableSpace Ω P → Set E := A
  have hA_null :
      @MeasureTheory.IsEffrosMeasurable (MeasureTheory.NullMeasurableSpace Ω P) E _ _ A₀ :=
    fun U hU ↦ (hA_eff U hU).nullMeasurableSet
  have hG : @MeasurableSet (MeasureTheory.NullMeasurableSpace Ω P × E) _
      (SetValuedMap.graph A₀) :=
    hA_null.measurableSet_graph hA_closed
  change @MeasurableSet (E × MeasureTheory.NullMeasurableSpace Ω P) _
    ((Prod.swap : E × MeasureTheory.NullMeasurableSpace Ω P →
      MeasureTheory.NullMeasurableSpace Ω P × E) ⁻¹' SetValuedMap.graph A₀)
  exact (@measurable_swap E (MeasureTheory.NullMeasurableSpace Ω P) _ _) hG

private lemma exists_isStrongBAttractor_of_measurableSet_graph
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MetricSpace E] [CompleteSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω}
    (hφ : Dynamics.IsContinuousRDS φ ϑ) (hϑ : Dynamics.IsRealMetricDynamicalSystem ϑ P)
    {K : Set (E × Ω)}
    (hK_meas : @MeasurableSet (E × MeasureTheory.NullMeasurableSpace Ω P) _ K)
    (hK_cpt : ∀ᵐ ω ∂P, IsCompact {x : E | (x, ω) ∈ K})
    (hK_attr : Dynamics.StronglyAttractsBounded φ ϑ P (fun ω ↦ {x : E | (x, ω) ∈ K})) :
    ∃ A : Ω → Set E, Dynamics.IsStrongBAttractor φ ϑ P A := by
  have : IsProbabilityMeasure P := hϑ.isProbabilityMeasure
  obtain ⟨hK₁_eff, hK₁_cpt, h_ae_eq⟩ :=
    isEffrosMeasurable_null_closure_of_measurableSet_graph P hK_meas hK_cpt
  have hK₁_attr : Dynamics.StronglyAttractsBounded φ ϑ P
      (fun ω ↦ closure {x : E | (x, ω) ∈ K}) :=
    hK_attr.mono_left_ae (h_ae_eq.mono fun _ hω ↦ hω.symm.subset)
  exact (hφ.exists_isStrongBAttractor_iff_exists_stronglyAttractsBounded hϑ).mpr
    ⟨fun ω ↦ closure {x : E | (x, ω) ∈ K}, fun _ ↦ isClosed_closure,
      hK₁_eff, hK₁_cpt, hK₁_attr⟩

private lemma exists_measurableSet_graph_of_isStrongBAttractor
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MetricSpace E] [CompleteSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω}
    {A : Ω → Set E} (hA : Dynamics.IsStrongBAttractor φ ϑ P A) :
    ∃ K : Set (E × Ω),
      @MeasurableSet (E × MeasureTheory.NullMeasurableSpace Ω P) _ K ∧
      (∀ᵐ ω ∂P, IsCompact {x : E | (x, ω) ∈ K}) ∧
      Dynamics.StronglyAttractsBounded φ ϑ P (fun ω ↦ {x : E | (x, ω) ∈ K}) :=
  ⟨{p | p.1 ∈ A p.2},
    measurableSet_swap_graph_of_isEffrosMeasurable P hA.isClosed hA.isEffrosMeasurable,
    Eventually.of_forall hA.isCompact, hA.stronglyAttractsBounded⟩

/-- Uniform compact containment estimate for an $\mathcal{F}$-measurable strong $B$-attractor
$A$ on a Polish metric space: for any $\varepsilon > 0$, there exists a compact set
$C_\varepsilon \subseteq E$ such that $\{\omega \mid A(\omega) \subseteq C_\varepsilon\} \in
\mathcal{F}$ and $P\{\omega \mid A(\omega) \subseteq C_\varepsilon\} \ge 1 - \varepsilon / 2$. -/
theorem theorem_3_1c_eq1 {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MetricSpace E] [CompleteSpace E] [SeparableSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω}
    (hϑ : Dynamics.IsRealMetricDynamicalSystem ϑ P)
    {A : Ω → Set E} (hA : Dynamics.IsStrongBAttractor φ ϑ P A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Set E, IsCompact C ∧ MeasurableSet {ω | A ω ⊆ C} ∧
      1 - ENNReal.ofReal (ε / 2) ≤ P {ω | A ω ⊆ C} := by
  have : IsProbabilityMeasure P := hϑ.isProbabilityMeasure
  simpa [measure_univ] using
    MeasureTheory.exists_isCompact_measure_subset_ge_of_isEffrosMeasurable P hA.isCompact
      hA.isEffrosMeasurable (half_pos hε)

/-- Deterministic pullback-tail absorption estimate into $A(\omega)^\delta$: for any continuous
RDS $\varphi$ over a metric dynamical system $(\Omega, \mathcal{F}, \vartheta, P)$ on a Polish
metric space, $\mathcal{F}$-measurable strong $B$-attractor $A$, bounded closed $B \subseteq E$,
$\varepsilon > 0$, and $\delta > 0$, there exists $T > 0$ such that
$\{\omega \mid \mathrm{Tail}_B(T, \omega) \subseteq A(\omega)^\delta\} \in
\overline{\mathcal{F}}$ and
$P\{\omega \mid \mathrm{Tail}_B(T, \omega) \subseteq A(\omega)^\delta\} \ge 1 - \varepsilon / 2$.
-/
theorem theorem_3_1c_eq2 {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MetricSpace E] [CompleteSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω}
    (hφ : Dynamics.IsContinuousRDS φ ϑ) (hϑ : Dynamics.IsRealMetricDynamicalSystem ϑ P)
    {A : Ω → Set E} (hA : Dynamics.IsStrongBAttractor φ ϑ P A)
    {B : Set E} (hB_bdd : Bornology.IsBounded B) (hB_closed : IsClosed B)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ T : ℝ, 0 < T ∧
      NullMeasurableSet {ω | Dynamics.pullbackTail φ ϑ B T ω ⊆ Metric.cthickening δ (A ω)} P ∧
      1 - ENNReal.ofReal (ε / 2) ≤
        P {ω | Dynamics.pullbackTail φ ϑ B T ω ⊆ Metric.cthickening δ (A ω)} := by
  have : IsProbabilityMeasure P := hϑ.isProbabilityMeasure
  let S : ℕ → Set Ω := fun n ↦
    {ω | Dynamics.pullbackTail φ ϑ B ((n : ℝ) + 1) ω ⊆ Metric.cthickening δ (A ω)}
  have hS_mono : Monotone S := by
    intro m n hmn ω hω
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact (Dynamics.pullbackTail_antitone_time φ ϑ B hle ω).trans hω
  have h_ae_union : ∀ᵐ ω ∂P, ω ∈ ⋃ n : ℕ, S n := by
    refine (hA.stronglyAttractsBounded B hB_bdd).mono fun ω hω ↦ ?_
    have hev : ∀ᶠ t in atTop,
        Metric.hausdorffESemidist (φ t (ϑ (-t) ω) '' B) (A ω) < ENNReal.ofReal δ :=
      hω.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hδ))
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
    obtain ⟨n, hn⟩ := exists_nat_ge T₀
    refine Set.mem_iUnion.mpr ⟨n, fun x hx_tail ↦ ?_⟩
    obtain ⟨t, ht, b, hb, rfl⟩ := Dynamics.mem_pullbackTail_iff.mp hx_tail
    have ht₀ : T₀ ≤ t := hn.trans ((le_add_of_nonneg_right zero_le_one).trans ht)
    rw [Metric.mem_cthickening_iff]
    exact (Metric.infEDist_le_hausdorffESemidist (s := φ t (ϑ (-t) ω) '' B)
      (t := A ω) ⟨b, hb, rfl⟩).trans (hT₀ t ht₀).le
  have h_union_eq_one : P (⋃ n : ℕ, S n) = 1 := by
    have hcompl : P (⋃ n : ℕ, S n)ᶜ = 0 := ae_iff.mp h_ae_union
    rw [← measure_univ (μ := P), ← measure_of_measure_compl_eq_zero hcompl]
  have h_sup : (⨆ n : ℕ, P (S n)) = 1 := by
    rw [← hS_mono.measure_iUnion, h_union_eq_one]
  have h_lt_sup : 1 - ENNReal.ofReal (ε / 2) < ⨆ n : ℕ, P (S n) := by
    rw [h_sup]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
      (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  obtain ⟨n, hn_ge⟩ := lt_iSup_iff.mp h_lt_sup
  refine ⟨(n : ℝ) + 1, by positivity, ?_, hn_ge.le⟩
  exact Dynamics.nullMeasurableSet_pullbackTail_subset_cthickening P hφ hϑ.measurable_uncurry
    hA.isClosed hA.isEffrosMeasurable hB_closed.measurableSet.analyticSet (by positivity) δ

/-- **Strong $B$-attractor criterion**: for a continuous RDS $\varphi$ over a metric dynamical
system $(\Omega, \mathcal{F}, \vartheta, P)$ on a Polish metric space $(E, d)$, the following three
conditions are equivalent:
1. $\varphi$ has an $\mathcal{F}$-measurable strong $B$-attractor.
2. For every $\varepsilon > 0$ there exists a compact $C_\varepsilon \subseteq E$ such that for
   every $\delta > 0$ and every bounded closed $B \subseteq E$, there exists $T > 0$ with
   $P\{\omega \mid \mathrm{Tail}_B(T, \omega) \subseteq C_\varepsilon^\delta\} \ge 1 - \varepsilon$.
3. There exists a $(\mathcal{B}(E) \otimes \overline{\mathcal{F}})$-measurable random set
   $K \subseteq E \times \Omega$ with $P$-almost surely compact fibers strongly attracting all
   bounded subsets of $E$. -/
theorem theorem_3_1c {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MetricSpace E] [CompleteSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω}
    (hφ : Dynamics.IsContinuousRDS φ ϑ) (hϑ : Dynamics.IsRealMetricDynamicalSystem ϑ P) :
    List.TFAE [
      ∃ A : Ω → Set E, Dynamics.IsStrongBAttractor φ ϑ P A,
      TailCompactAbsorptionBounded φ ϑ P,
      ∃ K : Set (E × Ω),
        @MeasurableSet (E × MeasureTheory.NullMeasurableSpace Ω P) _ K ∧
        (∀ᵐ ω ∂P, IsCompact {x : E | (x, ω) ∈ K}) ∧
        Dynamics.StronglyAttractsBounded φ ϑ P (fun ω ↦ {x : E | (x, ω) ∈ K})
    ] := by
  have : IsProbabilityMeasure P := hϑ.isProbabilityMeasure
  have h12 : (∃ A : Ω → Set E, Dynamics.IsStrongBAttractor φ ϑ P A) →
      TailCompactAbsorptionBounded φ ϑ P := by
    rintro ⟨A, hA⟩ ε hε
    obtain ⟨C, hC_cpt, hC_meas, hC_ge⟩ := theorem_3_1c_eq1 hϑ hA hε
    refine ⟨C, hC_cpt, fun δ hδ B hB_bdd hB_closed ↦ ?_⟩
    obtain ⟨T, hT_pos, hT_null, hT_ge⟩ :=
      theorem_3_1c_eq2 hφ hϑ hA hB_bdd hB_closed hε hδ
    refine ⟨T, hT_pos, ?_⟩
    let A₁ : Set Ω := {ω | A ω ⊆ C}
    let A₂ : Set Ω := {ω | Dynamics.pullbackTail φ ϑ B T ω ⊆ Metric.cthickening δ (A ω)}
    have hA₁_compl : P A₁ᶜ ≤ ENNReal.ofReal (ε / 2) := by
      rw [measure_compl hC_meas (measure_ne_top P _), measure_univ]
      exact tsub_le_iff_right.mpr ((tsub_le_iff_right.mp hC_ge).trans_eq (add_comm _ _))
    have hA₂_compl : P A₂ᶜ ≤ ENNReal.ofReal (ε / 2) := by
      rw [measure_compl₀ hT_null (measure_ne_top P _), measure_univ]
      exact tsub_le_iff_right.mpr ((tsub_le_iff_right.mp hT_ge).trans_eq (add_comm _ _))
    have h_inter_compl : P (A₁ ∩ A₂)ᶜ ≤ ENNReal.ofReal ε := by
      rw [Set.compl_inter]
      calc
        P (A₁ᶜ ∪ A₂ᶜ) ≤ P A₁ᶜ + P A₂ᶜ := measure_union_le A₁ᶜ A₂ᶜ
        _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hA₁_compl hA₂_compl
        _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
    have h_inter_ge : 1 - ENNReal.ofReal ε ≤ P (A₁ ∩ A₂) := by
      have hcompl_eq : P (A₁ ∩ A₂)ᶜ = 1 - P (A₁ ∩ A₂) := by
        rw [measure_compl₀ (hC_meas.nullMeasurableSet.inter hT_null) (measure_ne_top P _),
          measure_univ]
      rw [hcompl_eq] at h_inter_compl
      exact tsub_le_iff_right.mpr ((tsub_le_iff_right.mp h_inter_compl).trans_eq (add_comm _ _))
    refine h_inter_ge.trans (measure_mono fun ω ⟨hAC, htail⟩ x hx ↦ ?_)
    have hxA := htail hx
    rw [Metric.mem_cthickening_iff] at hxA ⊢
    exact (Metric.infEDist_anti hAC).trans hxA
  have h21 : TailCompactAbsorptionBounded φ ϑ P →
      (∃ A : Ω → Set E, Dynamics.IsStrongBAttractor φ ϑ P A) :=
    ((hφ.strongBAttractor_tfae hϑ).out 3 1).mp
  have h13 : (∃ A : Ω → Set E, Dynamics.IsStrongBAttractor φ ϑ P A) →
      (∃ K : Set (E × Ω),
        @MeasurableSet (E × MeasureTheory.NullMeasurableSpace Ω P) _ K ∧
        (∀ᵐ ω ∂P, IsCompact {x : E | (x, ω) ∈ K}) ∧
        Dynamics.StronglyAttractsBounded φ ϑ P (fun ω ↦ {x : E | (x, ω) ∈ K})) := by
    rintro ⟨A, hA⟩
    exact exists_measurableSet_graph_of_isStrongBAttractor hA
  have h31 : (∃ K : Set (E × Ω),
        @MeasurableSet (E × MeasureTheory.NullMeasurableSpace Ω P) _ K ∧
        (∀ᵐ ω ∂P, IsCompact {x : E | (x, ω) ∈ K}) ∧
        Dynamics.StronglyAttractsBounded φ ϑ P (fun ω ↦ {x : E | (x, ω) ∈ K})) →
      (∃ A : Ω → Set E, Dynamics.IsStrongBAttractor φ ϑ P A) := by
    rintro ⟨K, hK_meas, hK_cpt, hK_attr⟩
    exact exists_isStrongBAttractor_of_measurableSet_graph hφ hϑ hK_meas hK_cpt hK_attr
  tfae_have 1 → 2 := h12
  tfae_have 2 → 1 := h21
  tfae_have 1 → 3 := h13
  tfae_have 3 → 1 := h31
  tfae_finish

/-- Five-way Effros/Vietoris equivalence criterion for strong $B$-attractors of a continuous RDS
on a Polish metric space. -/
theorem theorem_3_1c_effros {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MetricSpace E] [CompleteSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω}
    (hφ : Dynamics.IsContinuousRDS φ ϑ) (hϑ : Dynamics.IsRealMetricDynamicalSystem ϑ P) :
    List.TFAE [
      ∃ A : Ω → Set E, Dynamics.IsStrongBAttractor φ ϑ P A,
      ∃ A : Ω → Set E, Dynamics.IsStrongBAttractorOnNull φ ϑ P A,
      TailCompactAbsorptionBounded φ ϑ P,
      ∃ K : Ω → Set E, (∀ ω, IsClosed (K ω)) ∧
        (@MeasureTheory.IsEffrosMeasurable (MeasureTheory.NullMeasurableSpace Ω P) E _ _ K) ∧
        (∀ᵐ ω ∂P, IsCompact (K ω)) ∧
        Dynamics.StronglyAttractsBounded φ ϑ P K,
      ∃ K' : Ω → Compacts E, @Measurable Ω (Compacts E) _ (borel (Compacts E)) K' ∧
        Dynamics.StronglyAttractsBounded φ ϑ P (fun ω ↦ (K' ω : Set E))
    ] :=
  hφ.strongBAttractor_tfae hϑ

end CorrectedTheorem31

/-! ### 4. Remark 1: valid results, Polish RDS counterexample, and repair -/

section Remark1

/-- For any $s$-finite measure space $(\Omega, \mathcal{F}, P)$, jointly measurable flow
$\vartheta$, continuous RDS $\varphi$ on a Polish Borel space $E$, and Suslin subset
$B \subseteq E$, the swapped graph $\{(x, \omega) \mid x \in \Omega_B(\omega)\}$ belongs to
$\mathcal{B}(E) \otimes \overline{\mathcal{F}}$. -/
theorem remark1_omegaLimit_swap_graph_measurable {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω}
    (hφ : Dynamics.IsContinuousRDS φ ϑ) (hϑ_meas : Measurable (Function.uncurry ϑ))
    {B : Set E} (hB : AnalyticSet B) :
    @MeasurableSet (E × MeasureTheory.NullMeasurableSpace Ω P) _
      {p : E × MeasureTheory.NullMeasurableSpace Ω P |
        p.1 ∈ Dynamics.randomOmegaLimit φ ϑ B p.2} :=
  Dynamics.measurableSet_swap_graph_null_randomOmegaLimit P hφ hϑ_meas hB

/-- For any $s$-finite measure space $(\Omega, \mathcal{F}, P)$, jointly measurable flow
$\vartheta$, continuous RDS $\varphi$ on a Polish Borel space $E$, Suslin subset $B \subseteq E$,
and $T \ge 0$, the spatial closure $\overline{\mathrm{Tail}_B(T, \omega)}$ has swapped graph in
$\mathcal{B}(E) \otimes \overline{\mathcal{F}}$. -/
theorem remark1_closure_pullbackTail_swap_graph_measurable {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω}
    (hφ : Dynamics.IsContinuousRDS φ ϑ) (hϑ_meas : Measurable (Function.uncurry ϑ))
    {B : Set E} (hB : AnalyticSet B) {T : ℝ} (hT : 0 ≤ T) :
    @MeasurableSet (E × MeasureTheory.NullMeasurableSpace Ω P) _
      {p : E × MeasureTheory.NullMeasurableSpace Ω P |
        p.1 ∈ closure (Dynamics.pullbackTail φ ϑ B T p.2)} := by
  have hG : @MeasurableSet (MeasureTheory.NullMeasurableSpace Ω P × E) _
      (SetValuedMap.graph (fun ω ↦ closure (Dynamics.pullbackTail φ ϑ B T ω))) :=
    Dynamics.measurableSet_graph_null_closure_pullbackTail P hφ hϑ_meas hB hT
  change @MeasurableSet (E × MeasureTheory.NullMeasurableSpace Ω P) _
    ((Prod.swap : E × MeasureTheory.NullMeasurableSpace Ω P →
      MeasureTheory.NullMeasurableSpace Ω P × E) ⁻¹'
      SetValuedMap.graph (fun ω ↦ closure (Dynamics.pullbackTail φ ϑ B T ω)))
  exact (@measurable_swap E (MeasureTheory.NullMeasurableSpace Ω P) _ _) hG

/-- Set-theoretic complement-projection identities for the pullback tail and its spatial closure
into $C^\delta$ on any pseudo-extended-metric space. -/
theorem remark1_compl_pullbackTail_subset_eq_image {Ω E : Type*} [PseudoEMetricSpace E]
    (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω) (B : Set E) (T δ : ℝ) (C : Set E) :
    ({ω : Ω | Dynamics.pullbackTail φ ϑ B T ω ⊆ Metric.cthickening δ C})ᶜ =
        Prod.snd '' ({p : E × Ω | p.1 ∈ Dynamics.pullbackTail φ ϑ B T p.2} ∩
          ((Metric.cthickening δ C)ᶜ ×ˢ Set.univ)) ∧
      ({ω : Ω | Dynamics.pullbackTail φ ϑ B T ω ⊆ Metric.cthickening δ C})ᶜ =
        Prod.snd '' ({p : E × Ω | p.1 ∈ closure (Dynamics.pullbackTail φ ϑ B T p.2)} ∩
          ((Metric.cthickening δ C)ᶜ ×ˢ Set.univ)) := by
  constructor
  · ext ω
    simp [Set.not_subset, Set.mem_image]
  · ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_image, Set.mem_inter_iff,
      Set.mem_prod, Set.mem_univ, and_true, Prod.exists, exists_eq_right]
    rw [← Metric.isClosed_cthickening.closure_subset_iff, Set.not_subset]

/-- For any $s$-finite measure space $(\Omega, \mathcal{F}, P)$, jointly measurable flow
$\vartheta$, continuous RDS $\varphi$ on a Polish Borel metric space $E$, Suslin subset
$B \subseteq E$, $T \ge 0$, $\delta \in \mathbb{R}$, and $C \subseteq E$,
$\{\omega \mid \mathrm{Tail}_B(T, \omega) \subseteq C^\delta\} \in \overline{\mathcal{F}}$. -/
theorem remark1_pullbackTail_subset_nullMeasurable {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] [MetricSpace E] [CompleteSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω}
    (hφ : Dynamics.IsContinuousRDS φ ϑ) (hϑ_meas : Measurable (Function.uncurry ϑ))
    {B : Set E} (hB : AnalyticSet B) {T : ℝ} (hT : 0 ≤ T) (δ : ℝ) (C : Set E) :
    NullMeasurableSet {ω | Dynamics.pullbackTail φ ϑ B T ω ⊆ Metric.cthickening δ C} P :=
  Dynamics.nullMeasurableSet_pullbackTail_subset_of_isClosed P hφ hϑ_meas hB hT
    Metric.isClosed_cthickening

section CounterexampleRemark1

private noncomputable def radialDecay {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s : ℝ) (v : V) : V :=
  if s < ‖v‖ then ((‖v‖ - s) / ‖v‖) • v else 0

private lemma radialDecay_zero_time {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : V) : radialDecay 0 v = v := by
  dsimp only [radialDecay]
  split_ifs with h
  · rw [sub_zero, div_self h.ne', one_smul]
  · exact (norm_eq_zero.mp (le_antisymm (not_lt.mp h) (norm_nonneg v))).symm

private lemma radialDecay_eq_zero_of_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : ℝ} {v : V} (hv : ‖v‖ ≤ s) : radialDecay s v = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd hv h.not_ge

private lemma radialDecay_eq_of_lt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : ℝ} {v : V} (hv : s < ‖v‖) : radialDecay s v = ((‖v‖ - s) / ‖v‖) • v :=
  ite_eq_left_iff.mpr fun h ↦ absurd hv h

private lemma norm_radialDecay_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : ℝ} (hs : 0 ≤ s) (v : V) : ‖radialDecay s v‖ ≤ ‖v‖ := by
  dsimp only [radialDecay]
  split_ifs with h
  · rw [norm_smul, Real.norm_of_nonneg (div_nonneg (sub_pos.mpr h).le (norm_nonneg v)),
      div_mul_cancel₀ _ (hs.trans_lt h).ne']
    linarith
  · simp

private lemma radialDecay_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (v : V) :
    radialDecay (t + s) v = radialDecay t (radialDecay s v) := by
  by_cases hsv : s < ‖v‖
  · have h_norm_s : ‖radialDecay s v‖ = ‖v‖ - s := by
      rw [radialDecay_eq_of_lt hsv, norm_smul,
        Real.norm_of_nonneg (div_nonneg (sub_pos.mpr hsv).le (norm_nonneg v)),
        div_mul_cancel₀ _ (hs.trans_lt hsv).ne']
    have h_sv_pos : 0 < ‖v‖ - s := sub_pos.mpr hsv
    have h_v_pos : 0 < ‖v‖ := hs.trans_lt hsv
    by_cases htsv : t + s < ‖v‖
    · have hts_lt : t < ‖radialDecay s v‖ := by rw [h_norm_s]; linarith
      rw [radialDecay_eq_of_lt htsv, radialDecay_eq_of_lt hts_lt, h_norm_s,
        radialDecay_eq_of_lt hsv, smul_smul]
      congr 1
      field_simp [h_v_pos.ne', h_sv_pos.ne']
      ring
    · have hts_le : ‖radialDecay s v‖ ≤ t := by rw [h_norm_s]; linarith [not_lt.mp htsv]
      rw [radialDecay_eq_zero_of_le (not_lt.mp htsv), radialDecay_eq_zero_of_le hts_le]
  · have h_zero : radialDecay s v = 0 := radialDecay_eq_zero_of_le (not_lt.mp hsv)
    have htsv_le : ‖v‖ ≤ t + s := by linarith [not_lt.mp hsv]
    rw [radialDecay_eq_zero_of_le htsv_le, h_zero, radialDecay_eq_zero_of_le (by simpa using ht)]

private lemma continuous_radialDecay {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Continuous (fun p : Set.Ici (0 : ℝ) × V ↦ radialDecay p.1.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨⟨s₀, hs₀⟩, v₀⟩
  by_cases hv₀ : v₀ = 0
  · subst hv₀
    have h_val : radialDecay s₀ (0 : V) = 0 := radialDecay_eq_zero_of_le (by simpa using hs₀)
    rw [ContinuousAt, h_val]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ ↦ norm_nonneg _) (fun p ↦ norm_radialDecay_le p.1.2 p.2)
    simpa only [ContinuousAt, norm_zero] using
      ((continuous_snd : Continuous fun p : Set.Ici (0 : ℝ) × V ↦ p.2).continuousAt
        (x := (⟨s₀, hs₀⟩, (0 : V)))).norm
  · have h_open : IsOpen {p : Set.Ici (0 : ℝ) × V | p.2 ≠ 0} :=
      isOpen_ne.preimage (continuous_snd : Continuous fun p : Set.Ici (0 : ℝ) × V ↦ p.2)
    have h_mem : (⟨s₀, hs₀⟩, v₀) ∈ {p : Set.Ici (0 : ℝ) × V | p.2 ≠ 0} := hv₀
    let g : Set.Ici (0 : ℝ) × V → V := fun p ↦ (max (‖p.2‖ - p.1.1) 0 / ‖p.2‖) • p.2
    have hg_cont : ContinuousAt g (⟨s₀, hs₀⟩, v₀) := by
      have h_num : ContinuousAt (fun p : Set.Ici (0 : ℝ) × V ↦ max (‖p.2‖ - p.1.1) 0)
          (⟨s₀, hs₀⟩, v₀) :=
        ((continuous_snd.norm.sub (continuous_subtype_val.comp continuous_fst)).max
          continuous_const).continuousAt
      have h_den : ContinuousAt (fun p : Set.Ici (0 : ℝ) × V ↦ ‖p.2‖) (⟨s₀, hs₀⟩, v₀) :=
        (continuous_snd : Continuous fun p : Set.Ici (0 : ℝ) × V ↦ p.2).continuousAt.norm
      exact (h_num.div h_den (norm_ne_zero_iff.mpr hv₀)).smul continuous_snd.continuousAt
    refine hg_cont.congr_of_eventuallyEq (Eventually.mono (h_open.mem_nhds h_mem) fun p _ ↦ ?_)
    dsimp only [g, radialDecay]
    split_ifs with h
    · rw [max_eq_left (sub_pos.mpr h).le]
    · rw [max_eq_right (sub_nonpos.mpr (not_lt.mp h)), zero_div, zero_smul]

private noncomputable def baireToL2Fun (β : ℕ → ℕ) (m : ℕ) : ℝ :=
  if (Nat.unpair m).2 = β (Nat.unpair m).1 then (1 / 2 : ℝ) ^ ((Nat.unpair m).1 + 2) else 0

private lemma tsum_quarter_shift (N : ℕ) :
    Summable (fun k : ℕ ↦ (1 / 4 : ℝ) ^ (N + k + 2)) ∧
      ∑' k : ℕ, (1 / 4 : ℝ) ^ (N + k + 2) = (1 / 12 : ℝ) * (1 / 4 : ℝ) ^ N := by
  have hgeom : HasSum (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) (4 / 3 : ℝ) := by
    have h := hasSum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)
    norm_num at h ⊢
    exact h
  have hmul := hgeom.mul_left ((1 / 4 : ℝ) ^ N * (1 / 16 : ℝ))
  refine ⟨hmul.summable.congr fun k ↦ by ring, ?_⟩
  calc
    ∑' k : ℕ, (1 / 4 : ℝ) ^ (N + k + 2)
        = ∑' k : ℕ, ((1 / 4 : ℝ) ^ N * (1 / 16 : ℝ)) * (1 / 4 : ℝ) ^ k :=
      tsum_congr fun k ↦ by ring
    _ = ((1 / 4 : ℝ) ^ N * (1 / 16 : ℝ)) * (4 / 3 : ℝ) := hmul.tsum_eq
    _ = (1 / 12 : ℝ) * (1 / 4 : ℝ) ^ N := by ring

private lemma sum_baireToL2Fun_sq_filter_le (β : ℕ → ℕ) (s : Finset ℕ) (N : ℕ)
    (hs : ∀ m ∈ s, N ≤ (Nat.unpair m).1) :
    ∑ m ∈ s, (baireToL2Fun β m) ^ 2 ≤ (1 / 12 : ℝ) * (1 / 4 : ℝ) ^ N := by
  let s' : Finset ℕ := s.filter (fun m ↦ (Nat.unpair m).2 = β (Nat.unpair m).1)
  have hsum_eq : ∑ m ∈ s, (baireToL2Fun β m) ^ 2 =
      ∑ m ∈ s', ((1 / 2 : ℝ) ^ ((Nat.unpair m).1 + 2)) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not s
      (fun m ↦ (Nat.unpair m).2 = β (Nat.unpair m).1)]
    have hzero : ∑ m ∈ s.filter (fun m ↦ ¬ (Nat.unpair m).2 = β (Nat.unpair m).1),
        (baireToL2Fun β m) ^ 2 = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        simp [baireToL2Fun, (Finset.mem_filter.mp hm).2]
    rw [hzero, add_zero]
    exact Finset.sum_congr rfl fun m hm ↦ by
      simp [baireToL2Fun, (Finset.mem_filter.mp hm).2]
  have hinj : Set.InjOn (fun m ↦ (Nat.unpair m).1) s' := by
    intro m₁ hm₁ m₂ hm₂ h12
    dsimp only at h12
    have h₂₁ := (Finset.mem_filter.mp hm₁).2
    have h₂₂ := (Finset.mem_filter.mp hm₂).2
    have hp : Nat.unpair m₁ = Nat.unpair m₂ := Prod.ext h12 (by rw [h₂₁, h₂₂, h12])
    rw [← Nat.pair_unpair m₁, ← Nat.pair_unpair m₂, hp]
  let t : Finset ℕ := s'.image (fun m ↦ (Nat.unpair m).1)
  have himg_eq : ∑ m ∈ s', ((1 / 2 : ℝ) ^ ((Nat.unpair m).1 + 2)) ^ 2 =
      ∑ i ∈ t, (1 / 4 : ℝ) ^ (i + 2) := by
    have hcongr : ∑ m ∈ s', ((1 / 2 : ℝ) ^ ((Nat.unpair m).1 + 2)) ^ 2 =
        ∑ m ∈ s', (1 / 4 : ℝ) ^ ((Nat.unpair m).1 + 2) :=
      Finset.sum_congr rfl fun m _ ↦ by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
    rw [hcongr]
    exact (Finset.sum_image (f := fun i ↦ (1 / 4 : ℝ) ^ (i + 2))
      (fun x hx y hy h ↦ hinj hx hy h)).symm
  have hshift : ∑ i ∈ t, (1 / 4 : ℝ) ^ (i + 2) =
      ∑ k ∈ t.image (fun i ↦ i - N), (1 / 4 : ℝ) ^ (N + k + 2) := by
    have hinj_sub : Set.InjOn (fun i ↦ i - N) t := by
      intro i₁ hi₁ i₂ hi₂ hsub
      obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp hi₁
      obtain ⟨m₂, hm₂, rfl⟩ := Finset.mem_image.mp hi₂
      have hge₁ := hs m₁ (Finset.mem_filter.mp hm₁).1
      have hge₂ := hs m₂ (Finset.mem_filter.mp hm₂).1
      dsimp only at hsub
      omega
    rw [Finset.sum_image (f := fun k ↦ (1 / 4 : ℝ) ^ (N + k + 2))
      (fun i₁ hi₁ i₂ hi₂ h ↦ hinj_sub hi₁ hi₂ h)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hi
    have hge := hs m (Finset.mem_filter.mp hm).1
    have hadd : N + ((Nat.unpair m).1 - N) = (Nat.unpair m).1 := by omega
    rw [hadd]
  obtain ⟨hsumm, htsum⟩ := tsum_quarter_shift N
  rw [hsum_eq, himg_eq, hshift, ← htsum]
  exact hsumm.sum_le_tsum _ (fun _ _ ↦ by positivity)

private lemma memℓp_baireToL2Fun (β : ℕ → ℕ) :
    Memℓp (baireToL2Fun β) 2 := by
  refine memℓp_gen ?_
  refine summable_of_sum_le (c := (1 / 12 : ℝ)) (fun _ ↦ by positivity) fun s ↦ ?_
  calc
    ∑ m ∈ s, ‖baireToL2Fun β m‖ ^ (2 : ℝ≥0∞).toReal
        = ∑ m ∈ s, (baireToL2Fun β m) ^ 2 :=
      Finset.sum_congr rfl fun m _ ↦ by
        simp [ENNReal.toReal_ofNat]
    _ ≤ (1 / 12 : ℝ) * (1 / 4 : ℝ) ^ 0 :=
      sum_baireToL2Fun_sq_filter_le β s 0 fun _ _ ↦ Nat.zero_le _
    _ = 1 / 12 := by norm_num

private noncomputable def baireToL2 (β : ℕ → ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨baireToL2Fun β, memℓp_baireToL2Fun β⟩

private lemma baireToL2_apply (β : ℕ → ℕ) (m : ℕ) :
    baireToL2 β m =
      if (Nat.unpair m).2 = β (Nat.unpair m).1 then (1 / 2 : ℝ) ^ ((Nat.unpair m).1 + 2) else 0 :=
  rfl

private lemma norm_baireToL2_le_half (β : ℕ → ℕ) : ‖baireToL2 β‖ ≤ 1 / 2 := by
  refine lp.norm_le_of_forall_sum_le (by simp) (by positivity) fun s ↦ ?_
  have hs_le : ∑ m ∈ s, ‖baireToL2 β m‖ ^ (2 : ℝ≥0∞).toReal ≤ (1 / 12 : ℝ) := by
    calc
      ∑ m ∈ s, ‖baireToL2 β m‖ ^ (2 : ℝ≥0∞).toReal
          = ∑ m ∈ s, (baireToL2Fun β m) ^ 2 :=
        Finset.sum_congr rfl fun m _ ↦ by
          simp [baireToL2_apply, baireToL2Fun, ENNReal.toReal_ofNat]
      _ ≤ (1 / 12 : ℝ) * (1 / 4 : ℝ) ^ 0 :=
        sum_baireToL2Fun_sq_filter_le β s 0 fun _ _ ↦ Nat.zero_le _
      _ = 1 / 12 := by norm_num
  have hpow : (1 / 12 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 : ℝ≥0∞).toReal := by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    norm_num
  exact hs_le.trans hpow

private lemma norm_baireToL2_sub_le (β₁ β₂ : ℕ → ℕ) (N : ℕ)
    (hagree : ∀ i < N, β₁ i = β₂ i) :
    ‖baireToL2 β₁ - baireToL2 β₂‖ ≤ (1 / 2 : ℝ) ^ N := by
  refine lp.norm_le_of_forall_sum_le (by simp) (by positivity) fun s ↦ ?_
  let s₂ := s.filter (fun m ↦ N ≤ (Nat.unpair m).1)
  have hzero : ∑ m ∈ s.filter (fun m ↦ ¬ N ≤ (Nat.unpair m).1),
      (baireToL2Fun β₁ m - baireToL2Fun β₂ m) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hlt : (Nat.unpair m).1 < N := Nat.lt_of_not_le (Finset.mem_filter.mp hm).2
    simp [baireToL2Fun, hagree _ hlt]
  calc
    ∑ m ∈ s, ‖(baireToL2 β₁ - baireToL2 β₂) m‖ ^ (2 : ℝ≥0∞).toReal
        = ∑ m ∈ s, (baireToL2Fun β₁ m - baireToL2Fun β₂ m) ^ 2 :=
      Finset.sum_congr rfl fun m _ ↦ by
        simp [baireToL2_apply, baireToL2Fun, ENNReal.toReal_ofNat]
    _ = ∑ m ∈ s₂, (baireToL2Fun β₁ m - baireToL2Fun β₂ m) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun m ↦ N ≤ (Nat.unpair m).1), hzero,
        add_zero]
    _ ≤ ∑ m ∈ s₂, (2 * (baireToL2Fun β₁ m) ^ 2 + 2 * (baireToL2Fun β₂ m) ^ 2) := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      nlinarith [sq_nonneg (baireToL2Fun β₁ m + baireToL2Fun β₂ m)]
    _ = 2 * ∑ m ∈ s₂, (baireToL2Fun β₁ m) ^ 2 + 2 * ∑ m ∈ s₂, (baireToL2Fun β₂ m) ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * ((1 / 12 : ℝ) * (1 / 4 : ℝ) ^ N) + 2 * ((1 / 12 : ℝ) * (1 / 4 : ℝ) ^ N) := by
      gcongr
      · exact sum_baireToL2Fun_sq_filter_le β₁ s₂ N fun m hm ↦ (Finset.mem_filter.mp hm).2
      · exact sum_baireToL2Fun_sq_filter_le β₂ s₂ N fun m hm ↦ (Finset.mem_filter.mp hm).2
    _ ≤ ((1 / 2 : ℝ) ^ N) ^ (2 : ℝ≥0∞).toReal := by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← pow_mul]
      have h14 : ((1 / 2 : ℝ) ^ (N * 2)) = (1 / 4 : ℝ) ^ N := by
        rw [mul_comm, pow_mul]
        norm_num
      rw [h14]
      linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4) N]

private lemma eq_of_norm_baireToL2_sub_lt {β₁ β₂ : ℕ → ℕ} {N : ℕ}
    (hlt : ‖baireToL2 β₁ - baireToL2 β₂‖ < (1 / 2 : ℝ) ^ (N + 2)) {i : ℕ} (hi : i ≤ N) :
    β₁ i = β₂ i := by
  by_contra hne
  let m : ℕ := Nat.pair i (β₁ i)
  have h1 : baireToL2 β₁ m = (1 / 2 : ℝ) ^ (i + 2) := by
    rw [baireToL2_apply, Nat.unpair_pair]
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have h2 : baireToL2 β₂ m = 0 := by
    rw [baireToL2_apply, Nat.unpair_pair]
    dsimp only
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
  have hm_norm : (1 / 2 : ℝ) ^ (i + 2) ≤ ‖baireToL2 β₁ - baireToL2 β₂‖ := by
    have hle := lp.norm_apply_le_norm (by simp : (2 : ℝ≥0∞) ≠ 0) (baireToL2 β₁ - baireToL2 β₂) m
    rw [lp.coeFn_sub, Pi.sub_apply, h1, h2, sub_zero, Real.norm_of_nonneg (by positivity)] at hle
    exact hle
  have hpow_le : (1 / 2 : ℝ) ^ (N + 2) ≤ (1 / 2 : ℝ) ^ (i + 2) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  linarith

private lemma isClosedEmbedding_baireToL2 :
    Topology.IsClosedEmbedding baireToL2 := by
  have hcont : Continuous baireToL2 := by
    rw [continuous_iff_continuousAt]
    intro β₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε one_half_lt_one
    have hmem : {β : ℕ → ℕ | ∀ i < N, β i = β₀ i} ∈ 𝓝 β₀ := by
      have hopen : IsOpen {β : ℕ → ℕ | ∀ i < N, β i = β₀ i} := by
        have heq : {β : ℕ → ℕ | ∀ i < N, β i = β₀ i} =
            ⋂ i ∈ Finset.range N, (fun β : ℕ → ℕ ↦ β i) ⁻¹' {β₀ i} := by
          ext β
          simp
        rw [heq]
        exact isOpen_biInter_finset fun i _ ↦ isOpen_discrete _ |>.preimage (continuous_apply i)
      exact hopen.mem_nhds fun _ _ ↦ rfl
    refine Filter.mem_of_superset hmem fun β hβ ↦ ?_
    change dist (baireToL2 β) (baireToL2 β₀) < ε
    rw [dist_eq_norm]
    exact (norm_baireToL2_sub_le β β₀ N hβ).trans_lt hN
  have hinj : Function.Injective baireToL2 := by
    intro β₁ β₂ h12
    funext i
    have hnorm : ‖baireToL2 β₁ - baireToL2 β₂‖ < (1 / 2 : ℝ) ^ (i + 2) := by
      rw [h12, sub_self, norm_zero]
      positivity
    exact eq_of_norm_baireToL2_sub_lt hnorm le_rfl
  have hind : Topology.IsInducing baireToL2 := by
    refine Topology.isInducing_iff_nhds.mpr fun β₀ ↦
      le_antisymm (hcont.continuousAt.tendsto.le_comap) ?_
    change Filter.Tendsto id (Filter.comap baireToL2 (𝓝 (baireToL2 β₀))) (𝓝 β₀)
    rw [tendsto_pi_nhds]
    intro i U hU
    refine Filter.mem_comap.mpr ⟨Metric.ball (baireToL2 β₀) ((1 / 2 : ℝ) ^ (i + 2)),
      Metric.ball_mem_nhds _ (by positivity), fun β hβ ↦ ?_⟩
    change dist (baireToL2 β) (baireToL2 β₀) < (1 / 2 : ℝ) ^ (i + 2) at hβ
    rw [dist_eq_norm] at hβ
    have heq := eq_of_norm_baireToL2_sub_lt hβ le_rfl
    simpa [heq] using mem_of_mem_nhds hU
  have hclosed : IsClosed (Set.range baireToL2) := by
    refine IsSeqClosed.isClosed fun u x hu hlim ↦ ?_
    choose β hβ using hu
    have hcauchy : CauchySeq u := hlim.cauchySeq
    have hev_const : ∀ i : ℕ, ∃ K : ℕ, ∀ k ≥ K, β k i = β K i := by
      intro i
      rw [Metric.cauchySeq_iff] at hcauchy
      obtain ⟨K, hK⟩ := hcauchy ((1 / 2 : ℝ) ^ (i + 2)) (by positivity)
      refine ⟨K, fun k hk ↦ ?_⟩
      have hdist := hK k hk K le_rfl
      rw [← hβ k, ← hβ K, dist_eq_norm] at hdist
      exact eq_of_norm_baireToL2_sub_lt hdist le_rfl
    choose K hK using hev_const
    let βlim : ℕ → ℕ := fun i ↦ β (K i) i
    have hβ_lim : Tendsto β atTop (𝓝 βlim) := by
      rw [tendsto_pi_nhds]
      intro i
      exact tendsto_const_nhds.congr'
        (eventually_atTop.mpr ⟨K i, fun k hk ↦ (hK i k hk).symm⟩)
    have h_eq_lim : x = baireToL2 βlim := by
      have h2 := (hcont.tendsto βlim).comp hβ_lim
      exact tendsto_nhds_unique (hlim.congr fun k ↦ (hβ k).symm) h2
    exact ⟨βlim, h_eq_lim.symm⟩
  exact ⟨⟨hind, hinj⟩, hclosed⟩

end CounterexampleRemark1

/-- **Counterexample to unclosed pullback-tail graph measurability**: on the separable real Hilbert
space $E = \ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$ over the one-point metric dynamical system,
there exist a continuous RDS $\varphi$ and a bounded closed subset $B \subseteq E$ such that for
every $T \ge 0$, the unclosed pullback-tail graph
$\{(x, \omega) \mid x \in \mathrm{Tail}_B(T, \omega)\}$ fails to belong to
$\mathcal{B}(E) \otimes \overline{\mathcal{F}}$. -/
theorem remark1_unclosed_pullbackTail_counterexample :
    ∃ (E : Type) (_ : MetricSpace E) (_ : CompleteSpace E) (_ : SeparableSpace E)
      (_ : MeasurableSpace E) (_ : BorelSpace E)
      (φ : ℝ → Unit → E → E) (B : Set E),
      Dynamics.IsContinuousRDS φ (fun (_ : ℝ) (ω : Unit) ↦ ω) ∧
      Dynamics.IsRealMetricDynamicalSystem (fun (_ : ℝ) (ω : Unit) ↦ ω) (Measure.dirac ()) ∧
      IsClosed B ∧ Bornology.IsBounded B ∧
      ∀ T : ℝ, 0 ≤ T →
        ¬ @MeasurableSet (E × MeasureTheory.NullMeasurableSpace Unit (Measure.dirac ())) _
          {p : E × MeasureTheory.NullMeasurableSpace Unit (Measure.dirac ()) |
            p.1 ∈ Dynamics.pullbackTail φ (fun (_ : ℝ) (ω : Unit) ↦ ω) B T p.2} := by
  let L2 := lp (fun _ : ℕ ↦ ℝ) 2
  have : SeparableSpace L2 := lp.separableSpace (by norm_num)
  let E := L2 × L2
  let mE : MeasurableSpace E := borel E
  have hBE : BorelSpace E := ⟨rfl⟩
  let ϑ : ℝ → Unit → Unit := fun _ ω ↦ ω
  let P : Measure Unit := Measure.dirac ()
  let φ : ℝ → Unit → E → E := fun t _ p ↦ (radialDecay t p.1, p.2)
  have hϑ : Dynamics.IsRealMetricDynamicalSystem ϑ P :=
    Dynamics.IsRealMetricDynamicalSystem.trivial_unit
  have hφ : Dynamics.IsContinuousRDS φ ϑ := by
    refine Dynamics.IsContinuousRDS.const_semigroup
      (fun x ↦ Prod.ext (radialDecay_zero_time x.1) rfl)
      (fun t s ht hs x ↦ Prod.ext (radialDecay_add ht hs x.1) rfl) ?_ ϑ
    exact (continuous_radialDecay.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)
  let A : Set (ℕ → ℕ) := (Descriptive.diagonalProjectivePi 1)ᶜ
  have hA_sig : Descriptive.IsProjectiveSigma 1 A :=
    Descriptive.isProjectiveSigma_compl_diagonalProjectivePi 1
  have hA_not_pi : ¬ Descriptive.IsProjectivePi 1 A :=
    Descriptive.not_isProjectivePi_compl_diagonalProjectivePi 1
  have hA_not_meas : ¬ MeasurableSet A := by
    intro hA_meas
    have hbi : MeasureTheory.IsBiAnalyticSet A :=
      MeasureTheory.measurableSet_iff_isBiAnalyticSet.mp hA_meas
    have hc_sig : Descriptive.IsProjectiveSigma 1 Aᶜ :=
      MeasureTheory.AnalyticSet.isProjectiveSigma_one hbi.2
    exact hA_not_pi hc_sig
  rcases Descriptive.isProjectiveSigma_one_iff.mp hA_sig with ⟨F, hF_closed, hA_eq⟩
  let e2 : (ℕ → ℕ) × (ℕ → ℕ) → E := Prod.map baireToL2 baireToL2
  have he2 : Topology.IsClosedEmbedding e2 :=
    isClosedEmbedding_baireToL2.prodMap isClosedEmbedding_baireToL2
  let B : Set E := e2 '' (Prod.swap ⁻¹' F)
  have hB_closed : IsClosed B :=
    he2.isClosedMap _ (hF_closed.preimage continuous_swap)
  have hB_bdd : Bornology.IsBounded B := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1 / 2, ?_⟩
    rintro _ ⟨⟨β, γ⟩, -, rfl⟩
    change max ‖baireToL2 β‖ ‖baireToL2 γ‖ ≤ 1 / 2
    exact max_le (norm_baireToL2_le_half β) (norm_baireToL2_le_half γ)
  refine ⟨E, inferInstance, inferInstance, inferInstance, mE, hBE,
    φ, B, hφ, hϑ, hB_closed, hB_bdd, fun T _ hmeas ↦ hA_not_meas ?_⟩
  let slice : (ℕ → ℕ) → E × MeasureTheory.NullMeasurableSpace Unit P :=
    fun γ ↦ ((0, baireToL2 γ), ())
  have hslice_meas : Measurable slice :=
    (continuous_const.prodMk isClosedEmbedding_baireToL2.continuous).measurable.prodMk
      measurable_const
  have hpre_eq : slice ⁻¹'
      {p : E × MeasureTheory.NullMeasurableSpace Unit P |
        p.1 ∈ Dynamics.pullbackTail φ ϑ B T p.2} = A := by
    ext γ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Dynamics.mem_pullbackTail_iff, slice]
    constructor
    · rintro ⟨t, _, ⟨v, w⟩, ⟨⟨β, γ'⟩, hmem, heq⟩, hφ_eq⟩
      have hvw : baireToL2 β = v ∧ baireToL2 γ' = w := Prod.mk.inj heq
      have h0w : radialDecay t v = 0 ∧ w = baireToL2 γ := Prod.mk.inj hφ_eq
      have hγ : γ' = γ :=
        isClosedEmbedding_baireToL2.injective (hvw.2.trans h0w.2)
      rw [hA_eq]
      exact ⟨(γ, β), hγ ▸ hmem, rfl⟩
    · intro hγ
      rw [hA_eq] at hγ
      rcases hγ with ⟨⟨γ', β⟩, hmem, rfl⟩
      refine ⟨max T 1, le_max_left T 1, (baireToL2 β, baireToL2 γ'),
        ⟨(β, γ'), hmem, rfl⟩, Prod.ext ?_ rfl⟩
      exact radialDecay_eq_zero_of_le
        ((norm_baireToL2_le_half β).trans (by linarith [le_max_right T 1]))
  exact hpre_eq ▸ hslice_meas hmeas

/-- Refutation of general $(\mathcal{B}(E) \otimes \overline{\mathcal{F}})$-measurability of the
unclosed pullback-tail graph $\{(x, \omega) \mid x \in \mathrm{Tail}_B(T, \omega)\}$ for continuous
RDSs on Polish metric spaces, bounded closed $B \subseteq E$, and $T > 0$ (hence also $T \ge 0$).
-/
theorem not_remark1_unclosed_pullbackTail_measurable :
    ¬ (∀ {Ω E : Type} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
        [MetricSpace E] [CompleteSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
        {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω},
        Dynamics.IsContinuousRDS φ ϑ → Dynamics.IsRealMetricDynamicalSystem ϑ P →
        ∀ B : Set E, Bornology.IsBounded B → IsClosed B → ∀ T : ℝ, 0 < T →
          @MeasurableSet (E × MeasureTheory.NullMeasurableSpace Ω P) _
            {p : E × MeasureTheory.NullMeasurableSpace Ω P |
              p.1 ∈ Dynamics.pullbackTail φ ϑ B T p.2}) := by
  intro h
  obtain ⟨E, _, _, _, _, _, φ, B, hφ, hϑ, hB_cl, hB_bdd, hnot⟩ :=
    remark1_unclosed_pullbackTail_counterexample
  exact hnot 1 zero_le_one (h hφ hϑ B hB_bdd hB_cl 1 zero_lt_one)

/-- **Pullback-tail closure measurability and projection identities**: for any continuous RDS
$\varphi$ over a metric dynamical system $(\Omega, \mathcal{F}, \vartheta, P)$ on a Polish metric
space $(E, d)$, any closed subset $B \subseteq E$, $T \ge 0$, $\delta \in \mathbb{R}$, and
$C \subseteq E$:
1. the closure tail graph $\{(x, \omega) \mid x \in \overline{\mathrm{Tail}_B(T, \omega)}\}$
   belongs to $\mathcal{B}(E) \otimes \overline{\mathcal{F}}$;
2. the random $\Omega$-limit graph $\{(x, \omega) \mid x \in \Omega_B(\omega)\}$ belongs to
   $\mathcal{B}(E) \otimes \overline{\mathcal{F}}$;
3. $\Omega \setminus \{\omega \mid \mathrm{Tail}_B(T, \omega) \subseteq C^\delta\}$ equals the
   $\Omega$-projection of $\{(x, \omega) \mid x \in \overline{\mathrm{Tail}_B(T, \omega)}\}
   \cap ((E \setminus C^\delta) \times \Omega)$;
4. $\{\omega \mid \mathrm{Tail}_B(T, \omega) \subseteq C^\delta\} \in \overline{\mathcal{F}}$. -/
theorem remark1_repaired {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MetricSpace E] [CompleteSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω}
    (hφ : Dynamics.IsContinuousRDS φ ϑ) (hϑ : Dynamics.IsRealMetricDynamicalSystem ϑ P)
    {B : Set E} (hB_closed : IsClosed B) {T : ℝ} (hT : 0 ≤ T) (δ : ℝ) (C : Set E) :
    @MeasurableSet (E × MeasureTheory.NullMeasurableSpace Ω P) _
        {p : E × MeasureTheory.NullMeasurableSpace Ω P |
          p.1 ∈ closure (Dynamics.pullbackTail φ ϑ B T p.2)} ∧
      @MeasurableSet (E × MeasureTheory.NullMeasurableSpace Ω P) _
        {p : E × MeasureTheory.NullMeasurableSpace Ω P |
          p.1 ∈ Dynamics.randomOmegaLimit φ ϑ B p.2} ∧
      ({ω : Ω | Dynamics.pullbackTail φ ϑ B T ω ⊆ Metric.cthickening δ C})ᶜ =
        Prod.snd '' ({p : E × Ω | p.1 ∈ closure (Dynamics.pullbackTail φ ϑ B T p.2)} ∩
          ((Metric.cthickening δ C)ᶜ ×ˢ Set.univ)) ∧
      NullMeasurableSet
        {ω : Ω | Dynamics.pullbackTail φ ϑ B T ω ⊆ Metric.cthickening δ C} P := by
  have : IsProbabilityMeasure P := hϑ.isProbabilityMeasure
  have hB_ana : AnalyticSet B := hB_closed.measurableSet.analyticSet
  exact ⟨remark1_closure_pullbackTail_swap_graph_measurable P hφ hϑ.measurable_uncurry hB_ana hT,
    remark1_omegaLimit_swap_graph_measurable P hφ hϑ.measurable_uncurry hB_ana,
    (remark1_compl_pullbackTail_subset_eq_image φ ϑ B T δ C).2,
    remark1_pullbackTail_subset_nullMeasurable P hφ hϑ.measurable_uncurry hB_ana hT δ C⟩

end Remark1

/-! ### 5. Corrected Theorem 3.2 (`thm:3.2c`) and Hilbert-space non-vacuity witness -/

section CorrectedTheorem32

private lemma exists_isStrongCAttractor_of_measurableSet_graph
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MetricSpace E] [CompleteSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω}
    (hφ : Dynamics.IsContinuousRDS φ ϑ) (hϑ : Dynamics.IsRealMetricDynamicalSystem ϑ P)
    {K : Set (E × Ω)}
    (hK_meas : @MeasurableSet (E × MeasureTheory.NullMeasurableSpace Ω P) _ K)
    (hK_cpt : ∀ᵐ ω ∂P, IsCompact {x : E | (x, ω) ∈ K})
    (hK_attr : Dynamics.StronglyAttractsCompact φ ϑ P (fun ω ↦ {x : E | (x, ω) ∈ K})) :
    ∃ A : Ω → Set E, Dynamics.IsStrongCAttractor φ ϑ P A := by
  have : IsProbabilityMeasure P := hϑ.isProbabilityMeasure
  obtain ⟨hK₁_eff, hK₁_cpt, h_ae_eq⟩ :=
    isEffrosMeasurable_null_closure_of_measurableSet_graph P hK_meas hK_cpt
  have hK₁_attr : Dynamics.StronglyAttractsCompact φ ϑ P
      (fun ω ↦ closure {x : E | (x, ω) ∈ K}) :=
    hK_attr.mono_left_ae (h_ae_eq.mono fun _ hω ↦ hω.symm.subset)
  exact (hφ.exists_isStrongCAttractor_iff_exists_stronglyAttractsCompact hϑ).mpr
    ⟨fun ω ↦ closure {x : E | (x, ω) ∈ K}, fun _ ↦ isClosed_closure,
      hK₁_eff, hK₁_cpt, hK₁_attr⟩

private lemma exists_measurableSet_graph_of_isStrongCAttractor
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MetricSpace E] [CompleteSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω}
    {A : Ω → Set E} (hA : Dynamics.IsStrongCAttractor φ ϑ P A) :
    ∃ K : Set (E × Ω),
      @MeasurableSet (E × MeasureTheory.NullMeasurableSpace Ω P) _ K ∧
      (∀ᵐ ω ∂P, IsCompact {x : E | (x, ω) ∈ K}) ∧
      Dynamics.StronglyAttractsCompact φ ϑ P (fun ω ↦ {x : E | (x, ω) ∈ K}) :=
  ⟨{p | p.1 ∈ A p.2},
    measurableSet_swap_graph_of_isEffrosMeasurable P hA.isClosed hA.isEffrosMeasurable,
    Eventually.of_forall hA.isCompact, hA.stronglyAttractsCompact⟩

/-- **Strong $C$-attractor criterion**: for a continuous RDS $\varphi$ over a metric dynamical
system $(\Omega, \mathcal{F}, \vartheta, P)$ on a Polish metric space $(E, d)$, the following three
conditions are equivalent:
1. $\varphi$ has an $\mathcal{F}$-measurable strong $C$-attractor.
2. For every $\varepsilon > 0$ there exists a compact $C_\varepsilon \subseteq E$ such that for
   every $\delta > 0$ and every compact $B \subseteq E$, there exists $T > 0$ with
   $P\{\omega \mid \mathrm{Tail}_B(T, \omega) \subseteq C_\varepsilon^\delta\} \ge 1 - \varepsilon$.
3. There exists a $(\mathcal{B}(E) \otimes \overline{\mathcal{F}})$-measurable random set
   $K \subseteq E \times \Omega$ with $P$-almost surely compact fibers strongly attracting all
   compact subsets of $E$. -/
theorem theorem_3_2c {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MetricSpace E] [CompleteSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω}
    (hφ : Dynamics.IsContinuousRDS φ ϑ) (hϑ : Dynamics.IsRealMetricDynamicalSystem ϑ P) :
    List.TFAE [
      ∃ A : Ω → Set E, Dynamics.IsStrongCAttractor φ ϑ P A,
      TailCompactAbsorptionCompact φ ϑ P,
      ∃ K : Set (E × Ω),
        @MeasurableSet (E × MeasureTheory.NullMeasurableSpace Ω P) _ K ∧
        (∀ᵐ ω ∂P, IsCompact {x : E | (x, ω) ∈ K}) ∧
        Dynamics.StronglyAttractsCompact φ ϑ P (fun ω ↦ {x : E | (x, ω) ∈ K})
    ] := by
  have h12 : (∃ A : Ω → Set E, Dynamics.IsStrongCAttractor φ ϑ P A) →
      TailCompactAbsorptionCompact φ ϑ P :=
    ((hφ.strongCAttractor_tfae hϑ).out 1 3).mp
  have h21 : TailCompactAbsorptionCompact φ ϑ P →
      (∃ A : Ω → Set E, Dynamics.IsStrongCAttractor φ ϑ P A) :=
    ((hφ.strongCAttractor_tfae hϑ).out 3 1).mp
  have h13 : (∃ A : Ω → Set E, Dynamics.IsStrongCAttractor φ ϑ P A) →
      (∃ K : Set (E × Ω),
        @MeasurableSet (E × MeasureTheory.NullMeasurableSpace Ω P) _ K ∧
        (∀ᵐ ω ∂P, IsCompact {x : E | (x, ω) ∈ K}) ∧
        Dynamics.StronglyAttractsCompact φ ϑ P (fun ω ↦ {x : E | (x, ω) ∈ K})) := by
    rintro ⟨A, hA⟩
    exact exists_measurableSet_graph_of_isStrongCAttractor hA
  have h31 : (∃ K : Set (E × Ω),
        @MeasurableSet (E × MeasureTheory.NullMeasurableSpace Ω P) _ K ∧
        (∀ᵐ ω ∂P, IsCompact {x : E | (x, ω) ∈ K}) ∧
        Dynamics.StronglyAttractsCompact φ ϑ P (fun ω ↦ {x : E | (x, ω) ∈ K})) →
      (∃ A : Ω → Set E, Dynamics.IsStrongCAttractor φ ϑ P A) := by
    rintro ⟨K, hK_meas, hK_cpt, hK_attr⟩
    exact exists_isStrongCAttractor_of_measurableSet_graph hφ hϑ hK_meas hK_cpt hK_attr
  tfae_have 1 → 2 := h12
  tfae_have 2 → 1 := h21
  tfae_have 1 → 3 := h13
  tfae_have 3 → 1 := h31
  tfae_finish

/-- Five-way Effros/Vietoris equivalence criterion for strong $C$-attractors of a continuous RDS
on a Polish metric space. -/
theorem theorem_3_2c_effros {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MetricSpace E] [CompleteSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω}
    (hφ : Dynamics.IsContinuousRDS φ ϑ) (hϑ : Dynamics.IsRealMetricDynamicalSystem ϑ P) :
    List.TFAE [
      ∃ A : Ω → Set E, Dynamics.IsStrongCAttractor φ ϑ P A,
      ∃ A : Ω → Set E, Dynamics.IsStrongCAttractorOnNull φ ϑ P A,
      TailCompactAbsorptionCompact φ ϑ P,
      ∃ K : Ω → Set E, (∀ ω, IsClosed (K ω)) ∧
        (@MeasureTheory.IsEffrosMeasurable (MeasureTheory.NullMeasurableSpace Ω P) E _ _ K) ∧
        (∀ᵐ ω ∂P, IsCompact (K ω)) ∧
        Dynamics.StronglyAttractsCompact φ ϑ P K,
      ∃ K' : Ω → Compacts E, @Measurable Ω (Compacts E) _ (borel (Compacts E)) K' ∧
        Dynamics.StronglyAttractsCompact φ ϑ P (fun ω ↦ (K' ω : Set E))
    ] :=
  hφ.strongCAttractor_tfae hϑ

/-- Joint domain-authentic non-vacuity witness on the infinite-dimensional separable real Hilbert
space $\ell^2(\mathbb{N})$ equipped with its Borel $\sigma$-algebra: for the continuous RDS
$\varphi(t, \omega, x) = e^{-t} x$, all three equivalent conditions of the strong $B$-attractor
and strong $C$-attractor criteria hold simultaneously. -/
theorem witness_expContraction_lp2 :
    let mL2 : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
    let φ : ℝ → Unit → lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 :=
      fun t _ x ↦ Real.exp (-t) • x
    let ϑ : ℝ → Unit → Unit := fun _ ω ↦ ω
    let P : Measure Unit := Measure.dirac ()
    (∃ A : Unit → Set (lp (fun _ : ℕ ↦ ℝ) 2), Dynamics.IsStrongBAttractor φ ϑ P A) ∧
      TailCompactAbsorptionBounded φ ϑ P ∧
      (∃ K : Set (lp (fun _ : ℕ ↦ ℝ) 2 × Unit),
        @MeasurableSet (lp (fun _ : ℕ ↦ ℝ) 2 × MeasureTheory.NullMeasurableSpace Unit P)
          (@Prod.instMeasurableSpace _ _ mL2 _) K ∧
        (∀ᵐ ω ∂P, IsCompact {x | (x, ω) ∈ K}) ∧
        Dynamics.StronglyAttractsBounded φ ϑ P (fun ω ↦ {x | (x, ω) ∈ K})) ∧
      (∃ A : Unit → Set (lp (fun _ : ℕ ↦ ℝ) 2), Dynamics.IsStrongCAttractor φ ϑ P A) ∧
      TailCompactAbsorptionCompact φ ϑ P ∧
      (∃ K : Set (lp (fun _ : ℕ ↦ ℝ) 2 × Unit),
        @MeasurableSet (lp (fun _ : ℕ ↦ ℝ) 2 × MeasureTheory.NullMeasurableSpace Unit P)
          (@Prod.instMeasurableSpace _ _ mL2 _) K ∧
        (∀ᵐ ω ∂P, IsCompact {x | (x, ω) ∈ K}) ∧
        Dynamics.StronglyAttractsCompact φ ϑ P (fun ω ↦ {x | (x, ω) ∈ K})) := by
  intro mL2
  have : BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨rfl⟩
  have : SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := lp.separableSpace (by norm_num)
  let φ : ℝ → Unit → lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 :=
    fun t _ x ↦ Real.exp (-t) • x
  let ϑ : ℝ → Unit → Unit := fun _ ω ↦ ω
  let P : Measure Unit := Measure.dirac ()
  have hφ : Dynamics.IsContinuousRDS φ ϑ := by
    simpa [φ] using Dynamics.isContinuousRDS_expContraction (E := lp (fun _ : ℕ ↦ ℝ) 2) ϑ 1
  have hϑ : Dynamics.IsRealMetricDynamicalSystem ϑ P :=
    Dynamics.IsRealMetricDynamicalSystem.trivial_unit
  have hB : ∃ A : Unit → Set (lp (fun _ : ℕ ↦ ℝ) 2), Dynamics.IsStrongBAttractor φ ϑ P A :=
    ⟨fun _ ↦ {0}, Dynamics.isStrongBAttractor_expContraction⟩
  have hC : ∃ A : Unit → Set (lp (fun _ : ℕ ↦ ℝ) 2), Dynamics.IsStrongCAttractor φ ϑ P A :=
    ⟨fun _ ↦ {0}, Dynamics.isStrongCAttractor_expContraction⟩
  have h31 := theorem_3_1c hφ hϑ
  have h32 := theorem_3_2c hφ hϑ
  exact ⟨hB, (h31.out 1 2).mp hB, (h31.out 1 3).mp hB,
    hC, (h32.out 1 2).mp hC, (h32.out 1 3).mp hC⟩

end CorrectedTheorem32

end Papers.arxiv_2309_00571
