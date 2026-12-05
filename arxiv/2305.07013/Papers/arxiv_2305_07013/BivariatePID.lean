module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaitanya Goswami, Amanda Merkley, Pulkit
   Grover, "Computing Unique Information for Poisson and Multinomial Systems", arXiv:2305.07013
   (v1), https://arxiv.org/abs/2305.07013v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

/-!
# Bivariate PID Framework, Coupling Family $\Delta_P$, and BROJA Unique Information

This module formalizes the bivariate Partial Information Decomposition (PID) marginals, the
Bertschinger–Rauh–Olbrich–Jost–Ay (BROJA) marginal-matching coupling space $\Delta_P$, conditional
slices $Q(M, Z \mid Y = y)$ and $Q(M, Y \mid Z = z)$, conditional mutual information
$I_Q(M; Z \mid Y)$ and $I_Q(M; Y \mid Z)$, BROJA unique information $UI(M; Z \setminus Y)$ and
$UI(M; Y \setminus Z)$, and the bivariate PID structure from Section II-B of Chaitanya Goswami,
Amanda Merkley, and Pulkit Grover, *Computing Unique Information for Poisson and Multinomial
Systems* (`arXiv:2305.07013v1`). The mutual information chain rule and BROJA redundancy consistency
are established in `Papers.arxiv_2305_07013.PartialInformation`.

## Main declarations

* `Papers.arxiv_2305_07013.marginalMY`, `Papers.arxiv_2305_07013.marginalMZ`,
  `Papers.arxiv_2305_07013.marginalYZ`, `Papers.arxiv_2305_07013.marginalM`,
  `Papers.arxiv_2305_07013.marginalY`, `Papers.arxiv_2305_07013.marginalZ`:
  pairwise and single-variable marginal projections of a joint measure on $M \times Y \times Z$.
* `Papers.arxiv_2305_07013.swapYZ`: coordinate swap $(m, y, z) \mapsto (m, z, y)$ exchanging
  the two observation channels.
* `Papers.arxiv_2305_07013.deltaP`: the marginal-matching coupling family
  $\Delta_P = \{Q \mid Q(M, Y) = P(M, Y) \text{ and } Q(M, Z) = P(M, Z)\}$ of probability measures
  on $M \times Y \times Z$.
* `Papers.arxiv_2305_07013.condSliceMZ`, `Papers.arxiv_2305_07013.condSliceMY`,
  `Papers.arxiv_2305_07013.condMutualInfoMZ`, `Papers.arxiv_2305_07013.condMutualInfoMY`,
  `Papers.arxiv_2305_07013.condMutualInfoMZReal`,
  `Papers.arxiv_2305_07013.condMutualInfoMYReal`: conditional slice distributions and conditional
  mutual information $I_Q(M; Z \mid Y)$ and $I_Q(M; Y \mid Z)$ for countable discrete conditioning
  variables.
* `Papers.arxiv_2305_07013.eUniqueInfoMYZ`, `Papers.arxiv_2305_07013.eUniqueInfoMZY`,
  `Papers.arxiv_2305_07013.uniqueInfoMYZ`, `Papers.arxiv_2305_07013.uniqueInfoMZY`:
  BROJA unique information $UI(M; Y \setminus Z) = \inf_{Q \in \Delta_P} I_Q(M; Y \mid Z)$ and
  $UI(M; Z \setminus Y) = \inf_{Q \in \Delta_P} I_Q(M; Z \mid Y)$ in `ℝ≥0∞` and `ℝ`.
* `Papers.arxiv_2305_07013.mutualInfoMYReal`, `Papers.arxiv_2305_07013.mutualInfoMZReal`,
  `Papers.arxiv_2305_07013.mutualInfoMYZReal`, `Papers.arxiv_2305_07013.BivariatePID`,
  `Papers.arxiv_2305_07013.redundantInfo`, `Papers.arxiv_2305_07013.synergisticInfo`:
  the three bivariate PID identities relating $I(M; Y, Z)$, $I(M; Y)$, and $I(M; Z)$ to
  $UI(M; Y \setminus Z)$, $UI(M; Z \setminus Y)$, $RI(M; Y, Z)$, and $SI(M; Y, Z)$.

## Source correspondence

* `\label{sec:PID_background}`, `\label{eq:ui_def}` in
  `Computing_UI_poisson_multinomial.tex` (Section II-B,
  lines 372–401): `Papers.arxiv_2305_07013.deltaP`, `Papers.arxiv_2305_07013.eUniqueInfoMYZ`,
  `Papers.arxiv_2305_07013.eUniqueInfoMZY`, `Papers.arxiv_2305_07013.uniqueInfoMYZ`,
  `Papers.arxiv_2305_07013.uniqueInfoMZY`, `Papers.arxiv_2305_07013.BivariatePID`,
  `Papers.arxiv_2305_07013.redundantInfo`, `Papers.arxiv_2305_07013.synergisticInfo`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2305_07013

/-! ### Joint distributions, marginals, and the marginal-matching coupling family $\Delta_P$ -/

section MarginalsAndDeltaP

variable {M Y Z : Type*} [MeasurableSpace M] [MeasurableSpace Y] [MeasurableSpace Z]

/-- The $(M, Y)$-marginal $Q(M, Y)$ of a joint measure $Q$ on $M \times Y \times Z$. -/
noncomputable def marginalMY (Q : Measure (M × Y × Z)) : Measure (M × Y) :=
  Q.map (fun w ↦ (w.1, w.2.1))

/-- Definitional unfolding of `marginalMY`. -/
theorem marginalMY_def (Q : Measure (M × Y × Z)) :
    marginalMY Q = Q.map (fun w ↦ (w.1, w.2.1)) := by
  rfl

/-- The $(M, Z)$-marginal $Q(M, Z)$ of a joint measure $Q$ on $M \times Y \times Z$. -/
noncomputable def marginalMZ (Q : Measure (M × Y × Z)) : Measure (M × Z) :=
  Q.map (fun w ↦ (w.1, w.2.2))

/-- Definitional unfolding of `marginalMZ`. -/
theorem marginalMZ_def (Q : Measure (M × Y × Z)) :
    marginalMZ Q = Q.map (fun w ↦ (w.1, w.2.2)) := by
  rfl

/-- The $(Y, Z)$-marginal $Q(Y, Z)$ of a joint measure $Q$ on $M \times Y \times Z$. -/
noncomputable def marginalYZ (Q : Measure (M × Y × Z)) : Measure (Y × Z) :=
  Q.map Prod.snd

/-- Definitional unfolding of `marginalYZ`. -/
theorem marginalYZ_def (Q : Measure (M × Y × Z)) :
    marginalYZ Q = Q.map Prod.snd := by
  rfl

/-- The $M$-marginal $Q(M)$ of a joint measure $Q$ on $M \times Y \times Z$. -/
noncomputable def marginalM (Q : Measure (M × Y × Z)) : Measure M :=
  Q.fst

/-- Definitional unfolding of `marginalM`. -/
theorem marginalM_def (Q : Measure (M × Y × Z)) :
    marginalM Q = Q.fst := by
  rfl

/-- The $Y$-marginal $Q(Y)$ of a joint measure $Q$ on $M \times Y \times Z$. -/
noncomputable def marginalY (Q : Measure (M × Y × Z)) : Measure Y :=
  Q.map (fun w ↦ w.2.1)

/-- Definitional unfolding of `marginalY`. -/
theorem marginalY_def (Q : Measure (M × Y × Z)) :
    marginalY Q = Q.map (fun w ↦ w.2.1) := by
  rfl

/-- The $Z$-marginal $Q(Z)$ of a joint measure $Q$ on $M \times Y \times Z$. -/
noncomputable def marginalZ (Q : Measure (M × Y × Z)) : Measure Z :=
  Q.map (fun w ↦ w.2.2)

/-- Definitional unfolding of `marginalZ`. -/
theorem marginalZ_def (Q : Measure (M × Y × Z)) :
    marginalZ Q = Q.map (fun w ↦ w.2.2) := by
  rfl

@[simp]
theorem marginalMY_fst (Q : Measure (M × Y × Z)) :
    (marginalMY Q).fst = marginalM Q := by
  rw [Measure.fst, marginalMY_def, Measure.map_map measurable_fst (by fun_prop)]
  rfl

@[simp]
theorem marginalMY_snd (Q : Measure (M × Y × Z)) :
    (marginalMY Q).snd = marginalY Q := by
  rw [Measure.snd, marginalMY_def, Measure.map_map measurable_snd (by fun_prop)]
  rfl

@[simp]
theorem marginalMZ_fst (Q : Measure (M × Y × Z)) :
    (marginalMZ Q).fst = marginalM Q := by
  rw [Measure.fst, marginalMZ_def, Measure.map_map measurable_fst (by fun_prop)]
  rfl

@[simp]
theorem marginalMZ_snd (Q : Measure (M × Y × Z)) :
    (marginalMZ Q).snd = marginalZ Q := by
  rw [Measure.snd, marginalMZ_def, Measure.map_map measurable_snd (by fun_prop)]
  rfl

@[simp]
theorem marginalYZ_fst (Q : Measure (M × Y × Z)) :
    (marginalYZ Q).fst = marginalY Q := by
  rw [Measure.fst, marginalYZ_def, Measure.map_map measurable_fst measurable_snd]
  rfl

@[simp]
theorem marginalYZ_snd (Q : Measure (M × Y × Z)) :
    (marginalYZ Q).snd = marginalZ Q := by
  rw [Measure.snd, marginalYZ_def, Measure.map_map measurable_snd measurable_snd]
  rfl

/-- Coordinate swap $(m, y, z) \mapsto (m, z, y)$ exchanging the two observation channels. -/
def swapYZ {M Y Z : Type*} (w : M × Y × Z) : M × Z × Y :=
  (w.1, w.2.2, w.2.1)

/-- Definitional unfolding of `swapYZ`. -/
theorem swapYZ_def {M Y Z : Type*} (w : M × Y × Z) : swapYZ w = (w.1, w.2.2, w.2.1) := by
  rfl

@[simp]
theorem swapYZ_swapYZ {M Y Z : Type*} (w : M × Y × Z) : swapYZ (swapYZ w) = w := by
  rfl

theorem measurable_swapYZ : Measurable (swapYZ (M := M) (Y := Y) (Z := Z)) := by
  unfold swapYZ
  fun_prop

@[simp]
theorem marginalMY_map_swapYZ (Q : Measure (M × Y × Z)) :
    marginalMY (Q.map swapYZ) = marginalMZ Q := by
  rw [marginalMY_def, marginalMZ_def, Measure.map_map (by fun_prop) measurable_swapYZ]
  rfl

@[simp]
theorem marginalMZ_map_swapYZ (Q : Measure (M × Y × Z)) :
    marginalMZ (Q.map swapYZ) = marginalMY Q := by
  rw [marginalMZ_def, marginalMY_def, Measure.map_map (by fun_prop) measurable_swapYZ]
  rfl

@[simp]
theorem marginalM_map_swapYZ (Q : Measure (M × Y × Z)) :
    marginalM (Q.map swapYZ) = marginalM Q := by
  rw [← marginalMY_fst, marginalMY_map_swapYZ, marginalMZ_fst]

@[simp]
theorem marginalY_map_swapYZ (Q : Measure (M × Y × Z)) :
    marginalY (Q.map swapYZ) = marginalZ Q := by
  rw [← marginalMY_snd, marginalMY_map_swapYZ, marginalMZ_snd]

@[simp]
theorem marginalZ_map_swapYZ (Q : Measure (M × Y × Z)) :
    marginalZ (Q.map swapYZ) = marginalY Q := by
  rw [← marginalMZ_snd, marginalMZ_map_swapYZ, marginalMY_snd]

/-- The $(M, Y)$-marginal of a finite measure on $M \times Y \times Z$ is finite. -/
instance instIsFiniteMeasureMarginalMY (Q : Measure (M × Y × Z)) [IsFiniteMeasure Q] :
    IsFiniteMeasure (marginalMY Q) := by
  rw [marginalMY_def]
  infer_instance

/-- The $(M, Z)$-marginal of a finite measure on $M \times Y \times Z$ is finite. -/
instance instIsFiniteMeasureMarginalMZ (Q : Measure (M × Y × Z)) [IsFiniteMeasure Q] :
    IsFiniteMeasure (marginalMZ Q) := by
  rw [marginalMZ_def]
  infer_instance

/-- The $(Y, Z)$-marginal of a finite measure on $M \times Y \times Z$ is finite. -/
instance instIsFiniteMeasureMarginalYZ (Q : Measure (M × Y × Z)) [IsFiniteMeasure Q] :
    IsFiniteMeasure (marginalYZ Q) := by
  rw [marginalYZ_def]
  infer_instance

/-- The $M$-marginal of a finite measure on $M \times Y \times Z$ is finite. -/
instance instIsFiniteMeasureMarginalM (Q : Measure (M × Y × Z)) [IsFiniteMeasure Q] :
    IsFiniteMeasure (marginalM Q) := by
  rw [marginalM_def]
  infer_instance

/-- The $Y$-marginal of a finite measure on $M \times Y \times Z$ is finite. -/
instance instIsFiniteMeasureMarginalY (Q : Measure (M × Y × Z)) [IsFiniteMeasure Q] :
    IsFiniteMeasure (marginalY Q) := by
  rw [marginalY_def]
  infer_instance

/-- The $Z$-marginal of a finite measure on $M \times Y \times Z$ is finite. -/
instance instIsFiniteMeasureMarginalZ (Q : Measure (M × Y × Z)) [IsFiniteMeasure Q] :
    IsFiniteMeasure (marginalZ Q) := by
  rw [marginalZ_def]
  infer_instance

/-- The $(M, Y)$-marginal of a probability measure on $M \times Y \times Z$ is a probability
measure. -/
instance instIsProbabilityMeasureMarginalMY (Q : Measure (M × Y × Z)) [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (marginalMY Q) := by
  rw [marginalMY_def]
  infer_instance

/-- The $(M, Z)$-marginal of a probability measure on $M \times Y \times Z$ is a probability
measure. -/
instance instIsProbabilityMeasureMarginalMZ (Q : Measure (M × Y × Z)) [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (marginalMZ Q) := by
  rw [marginalMZ_def]
  infer_instance

/-- The $(Y, Z)$-marginal of a probability measure on $M \times Y \times Z$ is a probability
measure. -/
instance instIsProbabilityMeasureMarginalYZ (Q : Measure (M × Y × Z)) [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (marginalYZ Q) := by
  rw [marginalYZ_def]
  infer_instance

/-- The $M$-marginal of a probability measure on $M \times Y \times Z$ is a probability measure. -/
instance instIsProbabilityMeasureMarginalM (Q : Measure (M × Y × Z)) [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (marginalM Q) := by
  rw [marginalM_def]
  infer_instance

/-- The $Y$-marginal of a probability measure on $M \times Y \times Z$ is a probability measure. -/
instance instIsProbabilityMeasureMarginalY (Q : Measure (M × Y × Z)) [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (marginalY Q) := by
  rw [marginalY_def]
  infer_instance

/-- The $Z$-marginal of a probability measure on $M \times Y \times Z$ is a probability measure. -/
instance instIsProbabilityMeasureMarginalZ (Q : Measure (M × Y × Z)) [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (marginalZ Q) := by
  rw [marginalZ_def]
  infer_instance

/-- The **marginal-matching coupling family** $\Delta_P$ of probability measures $Q$ on
$M \times Y \times Z$ whose $(M, Y)$ and $(M, Z)$ marginals coincide with those of $P$. -/
def deltaP (P : Measure (M × Y × Z)) : Set (Measure (M × Y × Z)) :=
  {Q | IsProbabilityMeasure Q ∧ marginalMY Q = marginalMY P ∧ marginalMZ Q = marginalMZ P}

/-- Definitional unfolding of `deltaP`. -/
theorem deltaP_def (P : Measure (M × Y × Z)) :
    deltaP P =
      {Q | IsProbabilityMeasure Q ∧ marginalMY Q = marginalMY P ∧ marginalMZ Q = marginalMZ P} := by
  rfl

@[simp, grind =]
theorem mem_deltaP_iff {P Q : Measure (M × Y × Z)} :
    Q ∈ deltaP P ↔
      IsProbabilityMeasure Q ∧ marginalMY Q = marginalMY P ∧ marginalMZ Q = marginalMZ P := by
  rfl

/-- Every measure $Q \in \Delta_P$ is a probability measure. -/
theorem isProbabilityMeasure_of_mem_deltaP {P Q : Measure (M × Y × Z)} (hQ : Q ∈ deltaP P) :
    IsProbabilityMeasure Q :=
  hQ.1

/-- Every measure $Q \in \Delta_P$ has the same $(M, Y)$-marginal as $P$. -/
theorem marginalMY_eq_of_mem_deltaP {P Q : Measure (M × Y × Z)} (hQ : Q ∈ deltaP P) :
    marginalMY Q = marginalMY P :=
  hQ.2.1

/-- Every measure $Q \in \Delta_P$ has the same $(M, Z)$-marginal as $P$. -/
theorem marginalMZ_eq_of_mem_deltaP {P Q : Measure (M × Y × Z)} (hQ : Q ∈ deltaP P) :
    marginalMZ Q = marginalMZ P :=
  hQ.2.2

/-- Every measure $Q \in \Delta_P$ has the same $M$-marginal as $P$. -/
theorem marginalM_eq_of_mem_deltaP {P Q : Measure (M × Y × Z)} (hQ : Q ∈ deltaP P) :
    marginalM Q = marginalM P := by
  rw [← marginalMY_fst, hQ.2.1, marginalMY_fst]

/-- Every measure $Q \in \Delta_P$ has the same $Y$-marginal as $P$. -/
theorem marginalY_eq_of_mem_deltaP {P Q : Measure (M × Y × Z)} (hQ : Q ∈ deltaP P) :
    marginalY Q = marginalY P := by
  rw [← marginalMY_snd, hQ.2.1, marginalMY_snd]

/-- Every measure $Q \in \Delta_P$ has the same $Z$-marginal as $P$. -/
theorem marginalZ_eq_of_mem_deltaP {P Q : Measure (M × Y × Z)} (hQ : Q ∈ deltaP P) :
    marginalZ Q = marginalZ P := by
  rw [← marginalMZ_snd, hQ.2.2, marginalMZ_snd]

/-- Pairwise mutual information $I(M; Y)$ is invariant across all couplings $Q \in \Delta_P$. -/
theorem mutualInfo_marginalMY_eq_of_mem_deltaP {P Q : Measure (M × Y × Z)} (hQ : Q ∈ deltaP P) :
    InformationTheory.mutualInfo (marginalMY Q) =
      InformationTheory.mutualInfo (marginalMY P) := by
  rw [hQ.2.1]

/-- Pairwise mutual information $I(M; Z)$ is invariant across all couplings $Q \in \Delta_P$. -/
theorem mutualInfo_marginalMZ_eq_of_mem_deltaP {P Q : Measure (M × Y × Z)} (hQ : Q ∈ deltaP P) :
    InformationTheory.mutualInfo (marginalMZ Q) =
      InformationTheory.mutualInfo (marginalMZ P) := by
  rw [hQ.2.2]

/-- Any probability measure $P$ on $M \times Y \times Z$ belongs to its own coupling family
$\Delta_P$. -/
theorem self_mem_deltaP (P : Measure (M × Y × Z)) [IsProbabilityMeasure P] :
    P ∈ deltaP P :=
  ⟨inferInstance, rfl, rfl⟩

/-- For any probability measure $P$ on $M \times Y \times Z$, the coupling family $\Delta_P$ is
nonempty. -/
theorem deltaP_nonempty (P : Measure (M × Y × Z)) [IsProbabilityMeasure P] :
    (deltaP P).Nonempty :=
  ⟨P, self_mem_deltaP P⟩

private lemma isProbabilityMeasure_of_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Swapping $Y$ and $Z$ preserves membership in $\Delta_P$. -/
theorem map_swapYZ_mem_deltaP_iff {P Q : Measure (M × Y × Z)} :
    Q.map swapYZ ∈ deltaP (P.map swapYZ) ↔ Q ∈ deltaP P := by
  rw [mem_deltaP_iff, mem_deltaP_iff]
  constructor
  · rintro ⟨_, hMY, hMZ⟩
    have hQ : Q = (Q.map swapYZ).map swapYZ := by
      rw [Measure.map_map measurable_swapYZ measurable_swapYZ]
      exact Measure.map_id.symm
    have hprobQ : IsProbabilityMeasure Q := by
      rw [hQ]
      exact isProbabilityMeasure_of_map measurable_swapYZ
    simp only [marginalMY_map_swapYZ, marginalMZ_map_swapYZ] at hMY hMZ
    exact ⟨hprobQ, hMZ, hMY⟩
  · rintro ⟨_, hMY, hMZ⟩
    refine ⟨isProbabilityMeasure_of_map measurable_swapYZ, ?_, ?_⟩
    · simp [hMZ]
    · simp [hMY]

end MarginalsAndDeltaP

/-! ### Conditional slices, conditional mutual information, and BROJA unique information -/

section CondGivenY

variable {M Y Z : Type*} [MeasurableSpace M] [MeasurableSpace Y] [MeasurableSpace Z]

/-- The conditional joint distribution $Q(M, Z \mid Y = y)$ of $(M, Z)$ given the fiber
$\{w \mid w.2.1 = y\}$. -/
noncomputable def condSliceMZ (Q : Measure (M × Y × Z)) (y : Y) : Measure (M × Z) :=
  (ProbabilityTheory.cond Q {w | w.2.1 = y}).map (fun w ↦ (w.1, w.2.2))

/-- Definitional unfolding of `condSliceMZ`. -/
theorem condSliceMZ_def (Q : Measure (M × Y × Z)) (y : Y) :
    condSliceMZ Q y = (ProbabilityTheory.cond Q {w | w.2.1 = y}).map (fun w ↦ (w.1, w.2.2)) := by
  rfl

/-- Extended-nonnegative conditional mutual information
$I_Q(M; Z \mid Y) = \int^- y,\, I(Q(M, Z \mid Y = y))\, dQ_Y(y)$. -/
noncomputable def condMutualInfoMZ (Q : Measure (M × Y × Z)) : ℝ≥0∞ :=
  ∫⁻ y, InformationTheory.mutualInfo (condSliceMZ Q y) ∂(marginalY Q)

/-- Definitional unfolding of `condMutualInfoMZ`. -/
theorem condMutualInfoMZ_def (Q : Measure (M × Y × Z)) :
    condMutualInfoMZ Q = ∫⁻ y, InformationTheory.mutualInfo (condSliceMZ Q y) ∂(marginalY Q) := by
  rfl

/-- Real-valued conditional mutual information
$I_Q(M; Z \mid Y) = (I_Q^{\mathrm{ext}}(M; Z \mid Y)).\mathrm{toReal}$. -/
noncomputable def condMutualInfoMZReal (Q : Measure (M × Y × Z)) : ℝ :=
  (condMutualInfoMZ Q).toReal

/-- Definitional unfolding of `condMutualInfoMZReal`. -/
theorem condMutualInfoMZReal_def (Q : Measure (M × Y × Z)) :
    condMutualInfoMZReal Q = (condMutualInfoMZ Q).toReal := by
  rfl

/-- Conditional mutual information $I_Q(M; Z \mid Y)$ in `ℝ` is nonnegative. -/
theorem condMutualInfoMZReal_nonneg (Q : Measure (M × Y × Z)) :
    0 ≤ condMutualInfoMZReal Q :=
  ENNReal.toReal_nonneg

/-- When $Y$ has the discrete measurable space and $I_Q(M; Z \mid Y) < \infty$,
`condMutualInfoMZReal Q` agrees with the Bochner integral of fiberwise mutual information against
$Q_Y$. -/
theorem condMutualInfoMZReal_eq_integral [DiscreteMeasurableSpace Y]
    {Q : Measure (M × Y × Z)} (hfin : condMutualInfoMZ Q ≠ ∞) :
    condMutualInfoMZReal Q =
      ∫ y, (InformationTheory.mutualInfo (condSliceMZ Q y)).toReal ∂(marginalY Q) := by
  rw [condMutualInfoMZReal_def, condMutualInfoMZ_def]
  exact (integral_toReal Measurable.of_discrete.aemeasurable
    (ae_lt_top Measurable.of_discrete hfin)).symm

/-- Extended-nonnegative **BROJA unique information**
$UI_{\mathrm{ext}}(M; Z \setminus Y) = \inf_{Q \in \Delta_P} I_Q(M; Z \mid Y)$ in `ℝ≥0∞`. -/
noncomputable def eUniqueInfoMZY (P : Measure (M × Y × Z)) : ℝ≥0∞ :=
  ⨅ Q ∈ deltaP P, condMutualInfoMZ Q

/-- Definitional unfolding of `eUniqueInfoMZY`. -/
theorem eUniqueInfoMZY_def (P : Measure (M × Y × Z)) :
    eUniqueInfoMZY P = ⨅ Q ∈ deltaP P, condMutualInfoMZ Q := by
  rfl

/-- The **BROJA unique information**
$UI(M; Z \setminus Y) = (\inf_{Q \in \Delta_P} I_Q(M; Z \mid Y)).\mathrm{toReal}$ that $Z$ carries
about $M$ not present in $Y$. -/
noncomputable def uniqueInfoMZY (P : Measure (M × Y × Z)) : ℝ :=
  (eUniqueInfoMZY P).toReal

/-- Definitional unfolding of `uniqueInfoMZY`. -/
theorem uniqueInfoMZY_def (P : Measure (M × Y × Z)) :
    uniqueInfoMZY P = (eUniqueInfoMZY P).toReal := by
  rfl

/-- BROJA unique information $UI(M; Z \setminus Y)$ is nonnegative. -/
theorem uniqueInfoMZY_nonneg (P : Measure (M × Y × Z)) :
    0 ≤ uniqueInfoMZY P :=
  ENNReal.toReal_nonneg

/-- Every coupling $Q \in \Delta_P$ upper-bounds $UI_{\mathrm{ext}}(M; Z \setminus Y)$ in
`ℝ≥0∞`. -/
theorem eUniqueInfoMZY_le_of_mem_deltaP {P Q : Measure (M × Y × Z)} (hQ : Q ∈ deltaP P) :
    eUniqueInfoMZY P ≤ condMutualInfoMZ Q :=
  biInf_le _ hQ

/-- Every finite-information coupling $Q \in \Delta_P$ upper-bounds $UI(M; Z \setminus Y)$ in
`ℝ`. -/
theorem uniqueInfoMZY_le_of_mem_deltaP {P Q : Measure (M × Y × Z)} (hQ : Q ∈ deltaP P)
    (hfin : condMutualInfoMZ Q ≠ ∞) :
    uniqueInfoMZY P ≤ condMutualInfoMZReal Q :=
  ENNReal.toReal_mono hfin (eUniqueInfoMZY_le_of_mem_deltaP hQ)

end CondGivenY

section CondGivenZ

variable {M Y Z : Type*} [MeasurableSpace M] [MeasurableSpace Y] [MeasurableSpace Z]

/-- The conditional joint distribution $Q(M, Y \mid Z = z)$ of $(M, Y)$ given the fiber
$\{w \mid w.2.2 = z\}$. -/
noncomputable def condSliceMY (Q : Measure (M × Y × Z)) (z : Z) : Measure (M × Y) :=
  (ProbabilityTheory.cond Q {w | w.2.2 = z}).map (fun w ↦ (w.1, w.2.1))

/-- Definitional unfolding of `condSliceMY`. -/
theorem condSliceMY_def (Q : Measure (M × Y × Z)) (z : Z) :
    condSliceMY Q z = (ProbabilityTheory.cond Q {w | w.2.2 = z}).map (fun w ↦ (w.1, w.2.1)) := by
  rfl

/-- Extended-nonnegative conditional mutual information
$I_Q(M; Y \mid Z) = \int^- z,\, I(Q(M, Y \mid Z = z))\, dQ_Z(z)$. -/
noncomputable def condMutualInfoMY (Q : Measure (M × Y × Z)) : ℝ≥0∞ :=
  ∫⁻ z, InformationTheory.mutualInfo (condSliceMY Q z) ∂(marginalZ Q)

/-- Definitional unfolding of `condMutualInfoMY`. -/
theorem condMutualInfoMY_def (Q : Measure (M × Y × Z)) :
    condMutualInfoMY Q = ∫⁻ z, InformationTheory.mutualInfo (condSliceMY Q z) ∂(marginalZ Q) := by
  rfl

/-- Real-valued conditional mutual information
$I_Q(M; Y \mid Z) = (I_Q^{\mathrm{ext}}(M; Y \mid Z)).\mathrm{toReal}$. -/
noncomputable def condMutualInfoMYReal (Q : Measure (M × Y × Z)) : ℝ :=
  (condMutualInfoMY Q).toReal

/-- Definitional unfolding of `condMutualInfoMYReal`. -/
theorem condMutualInfoMYReal_def (Q : Measure (M × Y × Z)) :
    condMutualInfoMYReal Q = (condMutualInfoMY Q).toReal := by
  rfl

/-- Conditional mutual information $I_Q(M; Y \mid Z)$ in `ℝ` is nonnegative. -/
theorem condMutualInfoMYReal_nonneg (Q : Measure (M × Y × Z)) :
    0 ≤ condMutualInfoMYReal Q :=
  ENNReal.toReal_nonneg

/-- Extended-nonnegative **BROJA unique information**
$UI_{\mathrm{ext}}(M; Y \setminus Z) = \inf_{Q \in \Delta_P} I_Q(M; Y \mid Z)$ in `ℝ≥0∞`. -/
noncomputable def eUniqueInfoMYZ (P : Measure (M × Y × Z)) : ℝ≥0∞ :=
  ⨅ Q ∈ deltaP P, condMutualInfoMY Q

/-- Definitional unfolding of `eUniqueInfoMYZ`. -/
theorem eUniqueInfoMYZ_def (P : Measure (M × Y × Z)) :
    eUniqueInfoMYZ P = ⨅ Q ∈ deltaP P, condMutualInfoMY Q := by
  rfl

/-- The **BROJA unique information**
$UI(M; Y \setminus Z) = (\inf_{Q \in \Delta_P} I_Q(M; Y \mid Z)).\mathrm{toReal}$ that $Y$ carries
about $M$ not present in $Z$. -/
noncomputable def uniqueInfoMYZ (P : Measure (M × Y × Z)) : ℝ :=
  (eUniqueInfoMYZ P).toReal

/-- Definitional unfolding of `uniqueInfoMYZ`. -/
theorem uniqueInfoMYZ_def (P : Measure (M × Y × Z)) :
    uniqueInfoMYZ P = (eUniqueInfoMYZ P).toReal := by
  rfl

/-- BROJA unique information $UI(M; Y \setminus Z)$ is nonnegative. -/
theorem uniqueInfoMYZ_nonneg (P : Measure (M × Y × Z)) :
    0 ≤ uniqueInfoMYZ P :=
  ENNReal.toReal_nonneg

/-- Every coupling $Q \in \Delta_P$ upper-bounds $UI_{\mathrm{ext}}(M; Y \setminus Z)$ in
`ℝ≥0∞`. -/
theorem eUniqueInfoMYZ_le_of_mem_deltaP {P Q : Measure (M × Y × Z)} (hQ : Q ∈ deltaP P) :
    eUniqueInfoMYZ P ≤ condMutualInfoMY Q :=
  biInf_le _ hQ

/-- Every finite-information coupling $Q \in \Delta_P$ upper-bounds $UI(M; Y \setminus Z)$ in
`ℝ`. -/
theorem uniqueInfoMYZ_le_of_mem_deltaP {P Q : Measure (M × Y × Z)} (hQ : Q ∈ deltaP P)
    (hfin : condMutualInfoMY Q ≠ ∞) :
    uniqueInfoMYZ P ≤ condMutualInfoMYReal Q :=
  ENNReal.toReal_mono hfin (eUniqueInfoMYZ_le_of_mem_deltaP hQ)

@[simp]
theorem condSliceMZ_map_swapYZ [MeasurableSingletonClass Z]
    (Q : Measure (M × Y × Z)) (z : Z) :
    condSliceMZ (Q.map swapYZ) z = condSliceMY Q z := by
  have hS : MeasurableSet {w : M × Z × Y | w.2.1 = z} :=
    (measurable_fst.comp measurable_snd) (measurableSet_singleton z)
  have hpre : swapYZ ⁻¹' {w : M × Z × Y | w.2.1 = z} = {w : M × Y × Z | w.2.2 = z} := rfl
  rw [condSliceMZ_def, condSliceMY_def, ProbabilityTheory.cond, ProbabilityTheory.cond,
    Measure.map_apply measurable_swapYZ hS, Measure.restrict_map measurable_swapYZ hS, hpre,
    Measure.map_smul, Measure.map_smul, Measure.map_map (by fun_prop) measurable_swapYZ]
  · rfl
  · fun_prop
  · fun_prop

@[simp]
theorem condMutualInfoMZ_map_swapYZ [MeasurableSingletonClass Z]
    (Q : Measure (M × Y × Z)) :
    condMutualInfoMZ (Q.map swapYZ) = condMutualInfoMY Q := by
  simp [condMutualInfoMZ_def, condMutualInfoMY_def]

@[simp]
theorem condMutualInfoMZReal_map_swapYZ [MeasurableSingletonClass Z]
    (Q : Measure (M × Y × Z)) :
    condMutualInfoMZReal (Q.map swapYZ) = condMutualInfoMYReal Q := by
  simp [condMutualInfoMZReal_def, condMutualInfoMYReal_def]

@[simp]
theorem eUniqueInfoMZY_map_swapYZ [MeasurableSingletonClass Z]
    (P : Measure (M × Y × Z)) :
    eUniqueInfoMZY (P.map swapYZ) = eUniqueInfoMYZ P := by
  rw [eUniqueInfoMZY_def, eUniqueInfoMYZ_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun Q hQ ↦ ?_
    rw [← condMutualInfoMZ_map_swapYZ Q]
    exact biInf_le _ (map_swapYZ_mem_deltaP_iff.mpr hQ)
  · refine le_iInf₂ fun Q' hQ' ↦ ?_
    have hQ : Q'.map swapYZ ∈ deltaP P := by
      have hP : (P.map swapYZ).map swapYZ = P := by
        rw [Measure.map_map measurable_swapYZ measurable_swapYZ]
        exact Measure.map_id
      have := map_swapYZ_mem_deltaP_iff.mpr hQ'
      rwa [hP] at this
    have hQ'_eq : (Q'.map swapYZ).map swapYZ = Q' := by
      rw [Measure.map_map measurable_swapYZ measurable_swapYZ]
      exact Measure.map_id
    calc
      (⨅ Q ∈ deltaP P, condMutualInfoMY Q) ≤ condMutualInfoMY (Q'.map swapYZ) := biInf_le _ hQ
      _ = condMutualInfoMZ ((Q'.map swapYZ).map swapYZ) :=
        (condMutualInfoMZ_map_swapYZ (Q'.map swapYZ)).symm
      _ = condMutualInfoMZ Q' := by rw [hQ'_eq]

@[simp]
theorem uniqueInfoMZY_map_swapYZ [MeasurableSingletonClass Z]
    (P : Measure (M × Y × Z)) :
    uniqueInfoMZY (P.map swapYZ) = uniqueInfoMYZ P := by
  simp [uniqueInfoMZY_def, uniqueInfoMYZ_def]

end CondGivenZ

/-! ### Bivariate Partial Information Decomposition (PID) identities -/

section BivariatePID

variable {M Y Z : Type*} [MeasurableSpace M] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Real-valued mutual information $I(M; Y)$ under the $(M, Y)$-marginal of $P$. -/
noncomputable def mutualInfoMYReal (P : Measure (M × Y × Z)) : ℝ :=
  (InformationTheory.mutualInfo (marginalMY P)).toReal

/-- Definitional unfolding of `mutualInfoMYReal`. -/
theorem mutualInfoMYReal_def (P : Measure (M × Y × Z)) :
    mutualInfoMYReal P = (InformationTheory.mutualInfo (marginalMY P)).toReal := by
  rfl

/-- Real-valued mutual information $I(M; Z)$ under the $(M, Z)$-marginal of $P$. -/
noncomputable def mutualInfoMZReal (P : Measure (M × Y × Z)) : ℝ :=
  (InformationTheory.mutualInfo (marginalMZ P)).toReal

/-- Definitional unfolding of `mutualInfoMZReal`. -/
theorem mutualInfoMZReal_def (P : Measure (M × Y × Z)) :
    mutualInfoMZReal P = (InformationTheory.mutualInfo (marginalMZ P)).toReal := by
  rfl

/-- Real-valued joint mutual information $I(M; Y, Z)$ between $M$ and $(Y, Z)$ under $P$. -/
noncomputable def mutualInfoMYZReal (P : Measure (M × Y × Z)) : ℝ :=
  (InformationTheory.mutualInfo P).toReal

/-- Definitional unfolding of `mutualInfoMYZReal`. -/
theorem mutualInfoMYZReal_def (P : Measure (M × Y × Z)) :
    mutualInfoMYZReal P = (InformationTheory.mutualInfo P).toReal := by
  rfl

/-- A **bivariate Partial Information Decomposition** of a joint distribution $P$ on
$M \times Y \times Z$, consisting of the four information atoms $UI(M; Y \setminus Z)$,
$UI(M; Z \setminus Y)$, $RI(M; Y, Z)$, and $SI(M; Y, Z)$ satisfying the three fundamental
identities for $I(M; Y, Z)$, $I(M; Y)$, and $I(M; Z)$. -/
@[ext]
structure BivariatePID (P : Measure (M × Y × Z)) where
  /-- Unique information $UI(M; Y \setminus Z)$ that $Y$ has about $M$ not in $Z$. -/
  uiYZ : ℝ
  /-- Unique information $UI(M; Z \setminus Y)$ that $Z$ has about $M$ not in $Y$. -/
  uiZY : ℝ
  /-- Redundant information $RI(M; Y, Z)$ shared between $Y$ and $Z$ about $M$. -/
  ri : ℝ
  /-- Synergistic information $SI(M; Y, Z)$ about $M$ attained through $Y$ and $Z$ jointly. -/
  si : ℝ
  /-- Total mutual information decomposition
  $I(M; Y, Z) = UI(M; Y \setminus Z) + UI(M; Z \setminus Y) + RI(M; Y, Z) + SI(M; Y, Z)$. -/
  joint_eq : mutualInfoMYZReal P = uiYZ + uiZY + ri + si
  /-- Marginal mutual information decomposition $I(M; Y) = UI(M; Y \setminus Z) + RI(M; Y, Z)$. -/
  marginalY_eq : mutualInfoMYReal P = uiYZ + ri
  /-- Marginal mutual information decomposition $I(M; Z) = UI(M; Z \setminus Y) + RI(M; Y, Z)$. -/
  marginalZ_eq : mutualInfoMZReal P = uiZY + ri

/-- When $UI(M; Z \setminus Y) = 0$, the redundant information in any bivariate PID equals
$I(M; Z)$. -/
theorem BivariatePID.ri_eq_of_uiZY_eq_zero {P : Measure (M × Y × Z)} (D : BivariatePID P)
    (h : D.uiZY = 0) : D.ri = mutualInfoMZReal P := by
  linarith [D.marginalZ_eq]

/-- When $UI(M; Z \setminus Y) = 0$, the complementary unique information in any bivariate PID
equals $I(M; Y) - I(M; Z)$. -/
theorem BivariatePID.uiYZ_eq_of_uiZY_eq_zero {P : Measure (M × Y × Z)} (D : BivariatePID P)
    (h : D.uiZY = 0) : D.uiYZ = mutualInfoMYReal P - mutualInfoMZReal P := by
  linarith [D.marginalY_eq, D.marginalZ_eq]

/-- When $UI(M; Z \setminus Y) = 0$, the synergistic information in any bivariate PID equals
$I(M; Y, Z) - I(M; Y)$. -/
theorem BivariatePID.si_eq_of_uiZY_eq_zero {P : Measure (M × Y × Z)} (D : BivariatePID P)
    (h : D.uiZY = 0) : D.si = mutualInfoMYZReal P - mutualInfoMYReal P := by
  linarith [D.joint_eq, D.marginalY_eq]

/-- When $UI(M; Y \setminus Z) = 0$, the redundant information in any bivariate PID equals
$I(M; Y)$. -/
theorem BivariatePID.ri_eq_of_uiYZ_eq_zero {P : Measure (M × Y × Z)} (D : BivariatePID P)
    (h : D.uiYZ = 0) : D.ri = mutualInfoMYReal P := by
  linarith [D.marginalY_eq]

/-- When $UI(M; Y \setminus Z) = 0$, the complementary unique information in any bivariate PID
equals $I(M; Z) - I(M; Y)$. -/
theorem BivariatePID.uiZY_eq_of_uiYZ_eq_zero {P : Measure (M × Y × Z)} (D : BivariatePID P)
    (h : D.uiYZ = 0) : D.uiZY = mutualInfoMZReal P - mutualInfoMYReal P := by
  linarith [D.marginalY_eq, D.marginalZ_eq]

/-- When $UI(M; Y \setminus Z) = 0$, the synergistic information in any bivariate PID equals
$I(M; Y, Z) - I(M; Z)$. -/
theorem BivariatePID.si_eq_of_uiYZ_eq_zero {P : Measure (M × Y × Z)} (D : BivariatePID P)
    (h : D.uiYZ = 0) : D.si = mutualInfoMYZReal P - mutualInfoMZReal P := by
  linarith [D.joint_eq, D.marginalZ_eq]

/-- The **BROJA redundant information** $RI(M; Y, Z) = I(M; Z) - UI(M; Z \setminus Y)$ determined
by the bivariate PID identity $I(M; Z) = UI(M; Z \setminus Y) + RI(M; Y, Z)$. -/
noncomputable def redundantInfo (P : Measure (M × Y × Z)) : ℝ :=
  mutualInfoMZReal P - uniqueInfoMZY P

/-- Definitional unfolding of `redundantInfo`. -/
theorem redundantInfo_def (P : Measure (M × Y × Z)) :
    redundantInfo P = mutualInfoMZReal P - uniqueInfoMZY P := by
  rfl

/-- The **BROJA synergistic information**
$SI(M; Y, Z) = I(M; Y, Z) - UI(M; Y \setminus Z) - I(M; Z)$ determined by the bivariate PID
identities. -/
noncomputable def synergisticInfo (P : Measure (M × Y × Z)) : ℝ :=
  mutualInfoMYZReal P - uniqueInfoMYZ P - mutualInfoMZReal P

/-- Definitional unfolding of `synergisticInfo`. -/
theorem synergisticInfo_def (P : Measure (M × Y × Z)) :
    synergisticInfo P = mutualInfoMYZReal P - uniqueInfoMYZ P - mutualInfoMZReal P := by
  rfl

/-- When $UI(M; Z \setminus Y) = 0$, the BROJA redundant information equals $I(M; Z)$. -/
theorem redundantInfo_of_uniqueInfoMZY_eq_zero {P : Measure (M × Y × Z)}
    (h : uniqueInfoMZY P = 0) : redundantInfo P = mutualInfoMZReal P := by
  simp [redundantInfo_def, h]

end BivariatePID

end Papers.arxiv_2305_07013
