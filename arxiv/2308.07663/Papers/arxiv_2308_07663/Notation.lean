module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Robert M. Polzin, Ilja Klebanov, Nikolas Nüsken, Péter Koltai,
"Coherent set identification via direct low rank maximum likelihood estimation",
arXiv:2308.07663 (v1), https://arxiv.org/abs/2308.07663.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2308_07663.WeightedInner
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Problem Setup, Coherent Sets, Empirical Estimators, and Ulam Discretization

This module formalizes the Section 3.1 problem setup, shared Section 4 low-rank parameterization,
and Appendix A continuous-to-discrete Ulam discretization for `arXiv:2308.07663v1` (*Coherent set
identification via direct low rank maximum likelihood estimation* by Robert M. Polzin, Ilja
Klebanov, Nikolas Nüsken, and Péter Koltai) under standard Lean axioms:

1. **Continuous-to-discrete Ulam transition discretization (Appendix A)** and **discrete random
   variable coupling $(X, Y)$ (Section 3.1)**: Ulam transition matrix
   $P_{ij} = \mu(B_j \cap T^{-1}(C_i)) / \mu(B_j)$, initial and final distributions, left
   stochasticity, distribution transport $q = P p$, and specialization to discrete random variables
   $X : \Omega \to n$ and $Y : \Omega \to m$ with joint law $\mathbb{P}[Y = i, X = j] = P_{ij} p_j$.
2. **Coherent pairs, nontrivial partitions, and affiliation matrices (Section 3.1)**:
   conditional transition probability $\mathbb{P}[Y \in F \mid X \in E]$, coherent-partition
   objective $\sum_k \mathbb{P}[Y \in F_k \mid X \in E_k]$, hard affiliation matrices
   $\Gamma \in \{0, 1\}^{r \times n}$, their bijection with assignments $\gamma : n \to r$, active
   latent states $\mathrm{Ran}\,\gamma$, and cluster fibers $E_k = \gamma^{-1}(\{k\})$.
3. **Sample count matrices, empirical frequency estimators, and DBMR parameterization
   (Sections 3.1 and 4)**:
   sample count matrix $N_{ij} = \#\{u \mid X(u) = j, Y(u) = i\}$, sample size $S$, row and column
   counts, empirical estimators $\hat{p}, \hat{q}, \widehat{P}$, the relations
   $S \widehat{P}_{ij} \hat{p}_j = N_{ij}$ and $\widehat{P} \hat{p} = \hat{q}$, closed-form DBMR
   factor `dbmrLambda`, and the DBMR low-rank constraint set $\mathcal{D}_\Lambda^r$.

## Main declarations

- `Papers.arxiv_2308_07663.ulamTransitionMatrix`,
  `Papers.arxiv_2308_07663.ulamInitialDist`, `Papers.arxiv_2308_07663.ulamFinalDist`,
  `Papers.arxiv_2308_07663.rvInputDist`, `Papers.arxiv_2308_07663.rvOutputDist`,
  `Papers.arxiv_2308_07663.rvTransitionMatrix`
- `Papers.arxiv_2308_07663.IsNontrivialPartition`,
  `Papers.arxiv_2308_07663.coherentPairCondProb`,
  `Papers.arxiv_2308_07663.coherentPartitionObjective`,
  `Papers.arxiv_2308_07663.IsHardAffiliation`,
  `Papers.arxiv_2308_07663.affiliationOfAssignment`,
  `Papers.arxiv_2308_07663.IsHardAffiliation.assignment`,
  `Papers.arxiv_2308_07663.assignmentEquivHardAffiliation`,
  `Papers.arxiv_2308_07663.activeLatentStates`, `Papers.arxiv_2308_07663.clusterFiber`
- `Papers.arxiv_2308_07663.countMatrixOfSamples`, `Papers.arxiv_2308_07663.sampleSize`,
  `Papers.arxiv_2308_07663.colCount`, `Papers.arxiv_2308_07663.rowCount`,
  `Papers.arxiv_2308_07663.IsPosCountMatrix`, `Papers.arxiv_2308_07663.empInputDist`,
  `Papers.arxiv_2308_07663.empOutputDist`, `Papers.arxiv_2308_07663.empTransitionMatrix`
- `Papers.arxiv_2308_07663.dbmrLambda`, `Papers.arxiv_2308_07663.dbmrConstraintSet`

## Source correspondence

- `\label{section:Coherent_sets}` (`bibliography.tex`, lines 307–339), `\label{eq:coherence_set}`:
  `rvInputDist`, `rvOutputDist`, `rvTransitionMatrix`, `rvTransitionMatrix_mul_rvInputDist`,
  `isLeftStochastic_and_mulVec_rvTransitionMatrix`, `subsetProb`, `IsNontrivialPartition`,
  `coherentPairCondProb`, `coherentPartitionObjective`.
- `\label{equ:correspondence_partition_affiliation_matrix}`, `\label{def:hard_affiliation_matrix}`
  (`bibliography.tex`, lines 341–365): `IsHardAffiliation`, `affiliationOfAssignment`,
  `IsHardAffiliation.assignment`, `assignmentEquivHardAffiliation`, `activeLatentStates`,
  `clusterFiber`.
- `\label{eq:N_and_pP_estimators}` (`bibliography.tex`, lines 366–380): `countMatrixOfSamples`,
  `sampleSize`, `colCount`, `rowCount`, `IsPosCountMatrix`, `empInputDist`, `empOutputDist`,
  `empTransitionMatrix`.
- `\label{eq:lamda_hat}`, `\label{equ:DBMR_constraint_set}` (`bibliography.tex`, lines 635–705):
  `dbmrLambda`, `dbmrConstraintSet`.
- `\label{app:cont_discr}`, `\label{eq:qPp}` (`bibliography.tex`,
  lines 1849–1880): `ulamTransitionMatrix`, `ulamInitialDist`, `ulamFinalDist`,
  `isLeftStochastic_ulamTransitionMatrix`, `isPosProbDist_ulamInitialDist`,
  `ulamTransitionMatrix_mulVec_ulamInitialDist`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_07663

open Function Matrix MeasureTheory ProbabilityTheory Real BigOperators

/-! ### 1. Appendix A and Section 3.1: Ulam discretization and discrete `(X, Y)` coupling -/

section UlamAndRandomVariables

variable {Ω Ω₁ Ω₂ m n : Type*}

/-- Ulam's discretized transition matrix
$P_{ij} = \frac{\mu(B_j \cap T^{-1}(C_i))}{\mu(B_j)}$ for a map $T : \Omega_1 \to \Omega_2$,
initial sets $(B_j)_{j \in n}$, and final sets $(C_i)_{i \in m}$. -/
noncomputable def ulamTransitionMatrix [MeasurableSpace Ω₁] (μ : Measure Ω₁) (T : Ω₁ → Ω₂)
    (B : n → Set Ω₁) (C : m → Set Ω₂) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ μ.real (B j ∩ T ⁻¹' C i) / μ.real (B j)

theorem ulamTransitionMatrix_def [MeasurableSpace Ω₁] (μ : Measure Ω₁) (T : Ω₁ → Ω₂)
    (B : n → Set Ω₁) (C : m → Set Ω₂) :
    ulamTransitionMatrix μ T B C =
      Matrix.of fun i j ↦ μ.real (B j ∩ T ⁻¹' C i) / μ.real (B j) := by
  unfold ulamTransitionMatrix; rfl

@[simp, grind =]
theorem ulamTransitionMatrix_apply [MeasurableSpace Ω₁] (μ : Measure Ω₁) (T : Ω₁ → Ω₂)
    (B : n → Set Ω₁) (C : m → Set Ω₂) (i : m) (j : n) :
    ulamTransitionMatrix μ T B C i j = μ.real (B j ∩ T ⁻¹' C i) / μ.real (B j) := by
  unfold ulamTransitionMatrix; rfl

/-- Ulam's discretized initial distribution $p_j = \mu(B_j)$. -/
noncomputable def ulamInitialDist [MeasurableSpace Ω₁] (μ : Measure Ω₁) (B : n → Set Ω₁) :
    n → ℝ :=
  fun j ↦ μ.real (B j)

theorem ulamInitialDist_def [MeasurableSpace Ω₁] (μ : Measure Ω₁) (B : n → Set Ω₁) :
    ulamInitialDist μ B = fun j ↦ μ.real (B j) := by
  unfold ulamInitialDist; rfl

@[simp, grind =]
theorem ulamInitialDist_apply [MeasurableSpace Ω₁] (μ : Measure Ω₁) (B : n → Set Ω₁) (j : n) :
    ulamInitialDist μ B j = μ.real (B j) := by
  unfold ulamInitialDist; rfl

/-- Ulam's discretized final distribution $q_i = (T_\# \mu)(C_i)$ under the pushforward measure
$\nu = T_\# \mu$. -/
noncomputable def ulamFinalDist [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (μ : Measure Ω₁)
    (T : Ω₁ → Ω₂) (C : m → Set Ω₂) : m → ℝ :=
  fun i ↦ (μ.map T).real (C i)

theorem ulamFinalDist_def [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (μ : Measure Ω₁)
    (T : Ω₁ → Ω₂) (C : m → Set Ω₂) :
    ulamFinalDist μ T C = fun i ↦ (μ.map T).real (C i) := by
  unfold ulamFinalDist; rfl

@[simp, grind =]
theorem ulamFinalDist_apply [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (μ : Measure Ω₁)
    (T : Ω₁ → Ω₂) (C : m → Set Ω₂) (i : m) :
    ulamFinalDist μ T C i = (μ.map T).real (C i) := by
  unfold ulamFinalDist; rfl

private theorem measure_ne_top_of_measureReal_pos {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (h : 0 < μ.real s) : μ s ≠ ⊤ := by
  intro htop
  rw [Measure.real_def, htop, ENNReal.toReal_top] at h
  exact lt_irrefl 0 h

/-- When $(C_i)_{i \in m}$ is a pairwise disjoint measurable partition of $\Omega_2$, $T$ is
measurable, and $\mu(B_j) > 0$ for each $j$, the Ulam transition matrix is left stochastic. -/
theorem isLeftStochastic_ulamTransitionMatrix [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [Fintype m] (μ : Measure Ω₁) {T : Ω₁ → Ω₂} (hT : Measurable T) {B : n → Set Ω₁}
    {C : m → Set Ω₂} (hC_meas : ∀ i, MeasurableSet (C i))
    (hC_disj : Pairwise (Disjoint on C)) (hC_cov : ⋃ i, C i = Set.univ)
    (hB_pos : ∀ j, 0 < μ.real (B j)) :
    IsLeftStochastic (ulamTransitionMatrix μ T B C) := by
  rw [isLeftStochastic_iff]
  refine ⟨fun i j ↦ div_nonneg measureReal_nonneg (le_of_lt (hB_pos j)), fun j ↦ ?_⟩
  simp only [ulamTransitionMatrix_apply, ← Finset.sum_div]
  have hBj_top : μ (B j) ≠ ⊤ := measure_ne_top_of_measureReal_pos (hB_pos j)
  have h_eq : ∀ i, μ.real (B j ∩ T ⁻¹' C i) = (μ.restrict (B j)).real (T ⁻¹' C i) := fun i ↦ by
    rw [Measure.real_def, Measure.real_def, Measure.restrict_apply (hT (hC_meas i)),
      Set.inter_comm]
  simp_rw [h_eq]
  have h_union : (⋃ i ∈ (Finset.univ : Finset m), T ⁻¹' C i) = Set.univ := by
    simp [← Set.preimage_iUnion, hC_cov]
  have hsum : ∑ i : m, (μ.restrict (B j)).real (T ⁻¹' C i) = μ.real (B j) := by
    rw [← measureReal_biUnion_finset
      (fun i₁ _ i₂ _ hne ↦ (hC_disj hne).preimage T)
      (fun i _ ↦ hT (hC_meas i))
      (fun i _ ↦ by
        rw [Measure.restrict_apply (hT (hC_meas i))]
        exact ne_top_of_le_ne_top hBj_top (measure_mono Set.inter_subset_right))]
    rw [h_union, Measure.real_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      ← Measure.real_def]
  rw [hsum, div_self (ne_of_gt (hB_pos j))]

/-- When $\mu$ is a probability measure and $(B_j)_{j \in n}$ is a pairwise disjoint measurable
partition of $\Omega_1$, Ulam's discretized initial distribution satisfies `IsProbDist`. -/
theorem isProbDist_ulamInitialDist [MeasurableSpace Ω₁] [Fintype n] (μ : Measure Ω₁)
    [IsProbabilityMeasure μ] {B : n → Set Ω₁} (hB_meas : ∀ j, MeasurableSet (B j))
    (hB_disj : Pairwise (Disjoint on B)) (hB_cov : ⋃ j, B j = Set.univ) :
    IsProbDist (ulamInitialDist μ B) := by
  rw [isProbDist_iff]
  refine ⟨fun j ↦ measureReal_nonneg, ?_⟩
  simp only [ulamInitialDist_apply]
  have h_union : (⋃ j ∈ (Finset.univ : Finset n), B j) = Set.univ := by simpa using hB_cov
  rw [← measureReal_biUnion_finset (fun j₁ _ j₂ _ hne ↦ hB_disj hne) (fun j _ ↦ hB_meas j),
    h_union, probReal_univ]

/-- When $\mu$ is a probability measure and $(B_j)_{j \in n}$ is a pairwise disjoint measurable
partition of $\Omega_1$ with $\mu(B_j) > 0$ for each $j$, Ulam's discretized initial distribution
is a strictly positive probability distribution. -/
theorem isPosProbDist_ulamInitialDist [MeasurableSpace Ω₁] [Fintype n] (μ : Measure Ω₁)
    [IsProbabilityMeasure μ] {B : n → Set Ω₁} (hB_meas : ∀ j, MeasurableSet (B j))
    (hB_disj : Pairwise (Disjoint on B)) (hB_cov : ⋃ j, B j = Set.univ)
    (hB_pos : ∀ j, 0 < μ.real (B j)) :
    IsPosProbDist (ulamInitialDist μ B) :=
  isPosProbDist_iff.mpr ⟨isProbDist_ulamInitialDist μ hB_meas hB_disj hB_cov, hB_pos⟩

/-- Ulam's transition matrix transports the discretized initial distribution $p$ to the
discretized final distribution $q$: $P p = q$. -/
theorem ulamTransitionMatrix_mulVec_ulamInitialDist [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [Fintype n] (μ : Measure Ω₁) {T : Ω₁ → Ω₂} (hT : Measurable T) {B : n → Set Ω₁}
    {C : m → Set Ω₂} (hB_meas : ∀ j, MeasurableSet (B j))
    (hB_disj : Pairwise (Disjoint on B)) (hB_cov : ⋃ j, B j = Set.univ)
    (hC_meas : ∀ i, MeasurableSet (C i)) (hB_pos : ∀ j, 0 < μ.real (B j)) :
    (ulamTransitionMatrix μ T B C).mulVec (ulamInitialDist μ B) = ulamFinalDist μ T C := by
  ext i
  simp only [Matrix.mulVec, dotProduct, ulamTransitionMatrix_apply, ulamInitialDist_apply,
    ulamFinalDist_apply]
  have hcancel : ∀ j, μ.real (B j ∩ T ⁻¹' C i) / μ.real (B j) * μ.real (B j) =
      μ.real (B j ∩ T ⁻¹' C i) := fun j ↦ div_mul_cancel₀ _ (ne_of_gt (hB_pos j))
  simp_rw [hcancel]
  have h_union : (⋃ j ∈ (Finset.univ : Finset n), B j ∩ T ⁻¹' C i) = T ⁻¹' C i := by
    simp [← Set.iUnion_inter, hB_cov]
  rw [← measureReal_biUnion_finset
    (fun j₁ _ j₂ _ hne ↦ Disjoint.mono inf_le_left inf_le_left (hB_disj hne))
    (fun j _ ↦ (hB_meas j).inter (hT (hC_meas i)))
    (fun j _ ↦ ne_top_of_le_ne_top (measure_ne_top_of_measureReal_pos (hB_pos j))
      (measure_mono Set.inter_subset_left))]
  rw [h_union, map_measureReal_apply hT (hC_meas i)]

/-- Input marginal distribution $p_j = \mathbb{P}[X = j]$ of a discrete random variable
$X : \Omega \to n$. -/
noncomputable def rvInputDist [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → n) : n → ℝ :=
  ulamInitialDist μ (fun j ↦ X ⁻¹' {j})

theorem rvInputDist_def [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → n) :
    rvInputDist μ X = fun j ↦ μ.real (X ⁻¹' {j}) := by
  unfold rvInputDist ulamInitialDist; rfl

@[simp, grind =]
theorem rvInputDist_apply [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → n) (j : n) :
    rvInputDist μ X j = μ.real (X ⁻¹' {j}) := by
  unfold rvInputDist ulamInitialDist; rfl

/-- Output marginal distribution $q_i = \mathbb{P}[Y = i]$ of a discrete random variable
$Y : \Omega \to m$. -/
noncomputable def rvOutputDist [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → m) : m → ℝ :=
  ulamInitialDist μ (fun i ↦ Y ⁻¹' {i})

theorem rvOutputDist_def [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → m) :
    rvOutputDist μ Y = fun i ↦ μ.real (Y ⁻¹' {i}) := by
  unfold rvOutputDist ulamInitialDist; rfl

@[simp, grind =]
theorem rvOutputDist_apply [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → m) (i : m) :
    rvOutputDist μ Y i = μ.real (Y ⁻¹' {i}) := by
  unfold rvOutputDist ulamInitialDist; rfl

/-- Conditional transition matrix $P_{ij} = \mathbb{P}[Y = i \mid X = j]$ coupling discrete
random variables $X : \Omega \to n$ and $Y : \Omega \to m$. -/
noncomputable def rvTransitionMatrix [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → n)
    (Y : Ω → m) : Matrix m n ℝ :=
  ulamTransitionMatrix μ Y (fun j ↦ X ⁻¹' {j}) (fun i ↦ {i})

theorem rvTransitionMatrix_def [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → n) (Y : Ω → m) :
    rvTransitionMatrix μ X Y =
      Matrix.of fun i j ↦ μ.real (X ⁻¹' {j} ∩ Y ⁻¹' {i}) / μ.real (X ⁻¹' {j}) := by
  unfold rvTransitionMatrix ulamTransitionMatrix; rfl

@[simp, grind =]
theorem rvTransitionMatrix_apply [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → n) (Y : Ω → m)
    (i : m) (j : n) :
    rvTransitionMatrix μ X Y i j = μ.real (X ⁻¹' {j} ∩ Y ⁻¹' {i}) / μ.real (X ⁻¹' {j}) := by
  unfold rvTransitionMatrix ulamTransitionMatrix; rfl

/-- Joint probability factorization $\mathbb{P}[Y = i, X = j] = P_{ij} p_j$ when $p_j \ne 0$. -/
theorem rvTransitionMatrix_mul_rvInputDist [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → n)
    (Y : Ω → m) (i : m) {j : n} (hj : rvInputDist μ X j ≠ 0) :
    rvTransitionMatrix μ X Y i j * rvInputDist μ X j = μ.real (X ⁻¹' {j} ∩ Y ⁻¹' {i}) := by
  rw [rvInputDist_apply] at hj
  rw [rvTransitionMatrix_apply, rvInputDist_apply, div_mul_cancel₀ _ hj]

/-- For a measurable random variable $X : \Omega \to n$ on a probability space, `rvInputDist μ X`
is a probability distribution. -/
theorem isProbDist_rvInputDist [MeasurableSpace Ω] [MeasurableSpace n] [MeasurableSingletonClass n]
    [Fintype n] (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → n} (hX : Measurable X) :
    IsProbDist (rvInputDist μ X) :=
  isProbDist_ulamInitialDist μ (fun j ↦ hX (measurableSet_singleton j))
    (fun _ _ hne ↦ ( Set.disjoint_singleton.mpr hne ).preimage X)
    (by ext ω; simp)

/-- When $\mathbb{P}[X = j] > 0$ for all $j$, the conditional transition matrix
`rvTransitionMatrix μ X Y` is left stochastic and satisfies $P p = q$. -/
theorem isLeftStochastic_and_mulVec_rvTransitionMatrix [MeasurableSpace Ω] [MeasurableSpace n]
    [MeasurableSingletonClass n] [MeasurableSpace m] [MeasurableSingletonClass m]
    [Fintype m] [Fintype n] (μ : Measure Ω) {X : Ω → n} {Y : Ω → m}
    (hX : Measurable X) (hY : Measurable Y) (hp : ∀ j, 0 < rvInputDist μ X j) :
    IsLeftStochastic (rvTransitionMatrix μ X Y) ∧
      (rvTransitionMatrix μ X Y).mulVec (rvInputDist μ X) = rvOutputDist μ Y := by
  refine ⟨isLeftStochastic_ulamTransitionMatrix μ hY (fun i ↦ measurableSet_singleton i)
    (fun _ _ hne ↦ Set.disjoint_singleton.mpr hne) (by ext y; simp) hp, ?_⟩
  rw [rvTransitionMatrix, rvInputDist, ulamTransitionMatrix_mulVec_ulamInitialDist μ hY
    (fun j ↦ hX (measurableSet_singleton j))
    (fun _ _ hne ↦ (Set.disjoint_singleton.mpr hne).preimage X) (by ext ω; simp)
    (fun i ↦ measurableSet_singleton i) hp]
  ext i
  rw [ulamFinalDist_apply, rvOutputDist_apply, map_measureReal_apply hY (measurableSet_singleton i)]

end UlamAndRandomVariables

/-! ### 2. Coherent pairs, nontrivial partitions, and hard affiliation matrices -/

section HardAffiliation

variable {ι m n r : Type*}

/-- Probability mass $\sum_{i \in E} p_i$ assigned to a finite subset $E$ by a vector $p$. -/
def subsetProb (p : ι → ℝ) (E : Finset ι) : ℝ := ∑ i ∈ E, p i

theorem subsetProb_def (p : ι → ℝ) (E : Finset ι) : subsetProb p E = ∑ i ∈ E, p i := by
  unfold subsetProb; rfl

/-- An $r$-indexed family $(E_k)_{k \in r}$ is a nontrivial partition of a finite state space
$\iota$ if every part $E_k$ is nonempty, distinct parts are disjoint, and their union is all of
$\iota$. -/
def IsNontrivialPartition [Fintype ι] [Fintype r] [DecidableEq ι] (E : r → Finset ι) : Prop :=
  (∀ k, (E k).Nonempty) ∧ Pairwise (Disjoint on E) ∧ Finset.univ.biUnion E = Finset.univ

@[simp, grind =]
theorem isNontrivialPartition_iff [Fintype ι] [Fintype r] [DecidableEq ι] {E : r → Finset ι} :
    IsNontrivialPartition E ↔
      (∀ k, (E k).Nonempty) ∧ Pairwise (Disjoint on E) ∧ Finset.univ.biUnion E = Finset.univ :=
  Iff.rfl

/-- Discrete conditional transition probability
$\mathbb{P}[Y \in F \mid X \in E] = \frac{\sum_{i \in F, j \in E} P_{ij} p_j}{\sum_{j \in E} p_j}$
from an input subset $E \subseteq n$ to an output subset $F \subseteq m$. -/
noncomputable def coherentPairCondProb (p : n → ℝ) (P : Matrix m n ℝ) (E : Finset n)
    (F : Finset m) : ℝ :=
  (∑ i ∈ F, ∑ j ∈ E, P i j * p j) / ∑ j ∈ E, p j

theorem coherentPairCondProb_def (p : n → ℝ) (P : Matrix m n ℝ) (E : Finset n)
    (F : Finset m) :
    coherentPairCondProb p P E F = (∑ i ∈ F, ∑ j ∈ E, P i j * p j) / ∑ j ∈ E, p j := by
  unfold coherentPairCondProb; rfl

/-- Summed conditional-probability objective $\sum_{k \in r} \mathbb{P}[Y \in F_k \mid X \in E_k]$
over $r$ candidate coherent pairs $(E_k, F_k)$. -/
noncomputable def coherentPartitionObjective [Fintype r] (p : n → ℝ) (P : Matrix m n ℝ)
    (E : r → Finset n) (F : r → Finset m) : ℝ :=
  ∑ k, coherentPairCondProb p P (E k) (F k)

theorem coherentPartitionObjective_def [Fintype r] (p : n → ℝ) (P : Matrix m n ℝ)
    (E : r → Finset n) (F : r → Finset m) :
    coherentPartitionObjective p P E F = ∑ k, coherentPairCondProb p P (E k) (F k) := by
  unfold coherentPartitionObjective; rfl

/-- A matrix $\Gamma \in \mathbb{R}^{r \times n}$ is a (hard) affiliation matrix if it is left
stochastic and has binary entries $\Gamma_{kj} \in \{0, 1\}$. -/
def IsHardAffiliation [Fintype r] (Γ : Matrix r n ℝ) : Prop :=
  IsLeftStochastic Γ ∧ ∀ k j, Γ k j = 0 ∨ Γ k j = 1

@[simp, grind =]
theorem isHardAffiliation_iff [Fintype r] {Γ : Matrix r n ℝ} :
    IsHardAffiliation Γ ↔ IsLeftStochastic Γ ∧ ∀ k j, Γ k j = 0 ∨ Γ k j = 1 := Iff.rfl

theorem IsHardAffiliation.isLeftStochastic [Fintype r] {Γ : Matrix r n ℝ}
    (hΓ : IsHardAffiliation Γ) : IsLeftStochastic Γ := hΓ.1

theorem IsHardAffiliation.binary [Fintype r] {Γ : Matrix r n ℝ}
    (hΓ : IsHardAffiliation Γ) (k : r) (j : n) : Γ k j = 0 ∨ Γ k j = 1 := hΓ.2 k j

/-- The hard affiliation matrix $\Gamma_{kj} = \delta_{k, \gamma(j)}$ associated to an assignment
$\gamma : n \to r$. -/
def affiliationOfAssignment [DecidableEq r] (γ : n → r) : Matrix r n ℝ :=
  Matrix.of fun k j ↦ if k = γ j then 1 else 0

theorem affiliationOfAssignment_def [DecidableEq r] (γ : n → r) :
    affiliationOfAssignment γ = Matrix.of fun k j ↦ if k = γ j then 1 else 0 := by
  unfold affiliationOfAssignment; rfl

@[simp, grind =]
theorem affiliationOfAssignment_apply [DecidableEq r] (γ : n → r) (k : r) (j : n) :
    affiliationOfAssignment γ k j = if k = γ j then 1 else 0 := by
  unfold affiliationOfAssignment; rfl

/-- The affiliation matrix associated to any assignment $\gamma : n \to r$ is a hard affiliation
matrix. -/
theorem isHardAffiliation_affiliationOfAssignment [Fintype r] [DecidableEq r] (γ : n → r) :
    IsHardAffiliation (affiliationOfAssignment γ) := by
  rw [isHardAffiliation_iff, isLeftStochastic_iff]
  refine ⟨⟨fun k j ↦ ?_, fun j ↦ by simp [affiliationOfAssignment_apply]⟩, fun k j ↦ ?_⟩
  · by_cases h : k = γ j <;> simp [h]
  · by_cases h : k = γ j <;> simp [h]

/-- In a hard affiliation matrix $\Gamma$, every column $j$ contains a unique row index $k$ with
$\Gamma_{kj} = 1$. -/
theorem IsHardAffiliation.existsUnique_row_eq_one [Fintype r] {Γ : Matrix r n ℝ}
    (hΓ : IsHardAffiliation Γ) (j : n) : ∃! k, Γ k j = 1 := by
  classical
  have hex : ∃ k, Γ k j = 1 := by
    by_contra! hne
    have hzero : ∀ k, Γ k j = 0 := fun k ↦ (hΓ.2 k j).resolve_right (hne k)
    have hsum : ∑ k, Γ k j = 0 := Finset.sum_eq_zero fun k _ ↦ hzero k
    linarith [hΓ.1.col_sum j]
  rcases hex with ⟨k₀, hk₀⟩
  refine ⟨k₀, hk₀, fun k₁ hk₁ ↦ ?_⟩
  by_contra hne
  have h1 := Finset.add_sum_erase Finset.univ (fun k ↦ Γ k j) (Finset.mem_univ k₀)
  have h2 := Finset.add_sum_erase (Finset.univ.erase k₀) (fun k ↦ Γ k j)
    (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k₁⟩)
  have h3 : 0 ≤ ∑ k ∈ (Finset.univ.erase k₀).erase k₁, Γ k j :=
    Finset.sum_nonneg fun k _ ↦ hΓ.1.nonneg k j
  linarith [hΓ.1.col_sum j]

/-- The unique cluster assignment $\gamma : n \to r$ corresponding to a hard affiliation matrix
$\Gamma$, characterized by $\Gamma_{\gamma(j), j} = 1$. -/
noncomputable def IsHardAffiliation.assignment [Fintype r] {Γ : Matrix r n ℝ}
    (hΓ : IsHardAffiliation Γ) : n → r :=
  fun j ↦ (hΓ.existsUnique_row_eq_one j).choose

/-- At the assigned latent state $\gamma(j)$, $\Gamma_{\gamma(j), j} = 1$. -/
theorem IsHardAffiliation.assignment_spec [Fintype r] {Γ : Matrix r n ℝ}
    (hΓ : IsHardAffiliation Γ) (j : n) :
    Γ (hΓ.assignment j) j = 1 :=
  (hΓ.existsUnique_row_eq_one j).choose_spec.1

/-- Any row index $k$ with $\Gamma_{kj} = 1$ equals $\gamma(j)$. -/
theorem IsHardAffiliation.eq_assignment_of_eq_one [Fintype r] {Γ : Matrix r n ℝ}
    (hΓ : IsHardAffiliation Γ) {k : r} {j : n} (h : Γ k j = 1) :
    k = hΓ.assignment j :=
  (hΓ.existsUnique_row_eq_one j).choose_spec.2 k h

/-- Kronecker-delta entrywise formula $\Gamma_{kj} = \delta_{k, \gamma(j)}$ for a hard affiliation
matrix. -/
theorem IsHardAffiliation.apply_eq_ite_assignment [Fintype r] [DecidableEq r] {Γ : Matrix r n ℝ}
    (hΓ : IsHardAffiliation Γ) (k : r) (j : n) :
    Γ k j = if k = hΓ.assignment j then 1 else 0 := by
  split_ifs with hk
  · subst hk; exact hΓ.assignment_spec j
  · exact (hΓ.2 k j).resolve_right fun h1 ↦ hk (hΓ.eq_assignment_of_eq_one h1)

/-- Every hard affiliation matrix is recovered from its assignment via `affiliationOfAssignment`. -/
theorem IsHardAffiliation.eq_affiliationOfAssignment [Fintype r] [DecidableEq r]
    {Γ : Matrix r n ℝ} (hΓ : IsHardAffiliation Γ) :
    Γ = affiliationOfAssignment hΓ.assignment := by
  ext k j
  exact hΓ.apply_eq_ite_assignment k j

/-- Every hard affiliation matrix $\Gamma$ arises from a unique assignment $\gamma : n \to r$. -/
theorem IsHardAffiliation.existsUnique_assignment [Fintype r] [DecidableEq r]
    {Γ : Matrix r n ℝ} (hΓ : IsHardAffiliation Γ) :
    ∃! γ : n → r, Γ = affiliationOfAssignment γ := by
  refine ⟨hΓ.assignment, hΓ.eq_affiliationOfAssignment, fun γ hγ ↦ ?_⟩
  ext j
  apply hΓ.eq_assignment_of_eq_one
  rw [hγ]
  simp

/-- The assignment extracted from `affiliationOfAssignment γ` is $\gamma$ itself. -/
@[simp]
theorem assignment_affiliationOfAssignment [Fintype r] [DecidableEq r] (γ : n → r) :
    (isHardAffiliation_affiliationOfAssignment γ).assignment = γ := by
  symm
  exact ((isHardAffiliation_affiliationOfAssignment γ).existsUnique_assignment).unique rfl
    (isHardAffiliation_affiliationOfAssignment γ).eq_affiliationOfAssignment

/-- Canonical bijection between assignments $\gamma : n \to r$ and hard affiliation matrices
$\Gamma \in \{0, 1\}^{r \times n}$. -/
noncomputable def assignmentEquivHardAffiliation [Fintype r] [DecidableEq r] :
    (n → r) ≃ {Γ : Matrix r n ℝ // IsHardAffiliation Γ} where
  toFun γ := ⟨affiliationOfAssignment γ, isHardAffiliation_affiliationOfAssignment γ⟩
  invFun Γ := Γ.2.assignment
  left_inv γ := assignment_affiliationOfAssignment γ
  right_inv Γ := Subtype.ext Γ.2.eq_affiliationOfAssignment.symm

/-- The finite set of active latent states $\mathrm{Ran}\,\gamma = \gamma([n]) \subseteq [r]$. -/
def activeLatentStates [Fintype n] [DecidableEq r] (γ : n → r) : Finset r :=
  Finset.univ.image γ

theorem activeLatentStates_def [Fintype n] [DecidableEq r] (γ : n → r) :
    activeLatentStates γ = Finset.univ.image γ := by
  unfold activeLatentStates; rfl

@[simp, grind =]
theorem mem_activeLatentStates_iff [Fintype n] [DecidableEq r] {γ : n → r} {k : r} :
    k ∈ activeLatentStates γ ↔ k ∈ Set.range γ := by
  simp [activeLatentStates_def]

/-- The number of active latent states is at most $|r|$. -/
theorem card_activeLatentStates_le [Fintype r] [Fintype n] [DecidableEq r] (γ : n → r) :
    (activeLatentStates γ).card ≤ Fintype.card r :=
  Finset.card_le_univ _

/-- The cluster fiber $E_k = \gamma^{-1}(\{k\}) = \{j \in [n] \mid \gamma(j) = k\}$ of input states
assigned to latent state $k$. -/
def clusterFiber [Fintype n] [DecidableEq r] (γ : n → r) (k : r) : Finset n :=
  Finset.univ.filter fun j ↦ γ j = k

theorem clusterFiber_def [Fintype n] [DecidableEq r] (γ : n → r) (k : r) :
    clusterFiber γ k = Finset.univ.filter fun j ↦ γ j = k := by
  unfold clusterFiber; rfl

@[simp, grind =]
theorem mem_clusterFiber_iff [Fintype n] [DecidableEq r] {γ : n → r} {k : r} {j : n} :
    j ∈ clusterFiber γ k ↔ γ j = k := by
  simp [clusterFiber_def]

/-- Cluster fibers corresponding to distinct latent states are disjoint. -/
theorem disjoint_clusterFiber [Fintype n] [DecidableEq r] (γ : n → r) {k₁ k₂ : r}
    (h : k₁ ≠ k₂) : Disjoint (clusterFiber γ k₁) (clusterFiber γ k₂) := by
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  rw [mem_clusterFiber_iff] at hj1 hj2
  exact h (hj1.symm.trans hj2)

/-- The cluster fibers over all active latent states partition the input state space. -/
theorem biUnion_clusterFiber_eq_univ [Fintype n] [DecidableEq n] [DecidableEq r] (γ : n → r) :
    (activeLatentStates γ).biUnion (clusterFiber γ) = Finset.univ := by
  ext j
  simp [activeLatentStates_def, clusterFiber_def]

/-- A cluster fiber $\gamma^{-1}(\{k\})$ is nonempty if and only if $k$ is an active latent
state. -/
theorem clusterFiber_nonempty_iff_mem_activeLatentStates [Fintype n] [DecidableEq r]
    (γ : n → r) (k : r) :
    (clusterFiber γ k).Nonempty ↔ k ∈ activeLatentStates γ := by
  simp [Finset.Nonempty, mem_clusterFiber_iff, mem_activeLatentStates_iff, Set.mem_range]

/-- The $r$-tuple of fibers `clusterFiber γ` forms a nontrivial $r$-partition if and only if
$\gamma : n \to r$ is surjective. -/
theorem isNontrivialPartition_clusterFiber_iff_surjective [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r] (γ : n → r) :
    IsNontrivialPartition (clusterFiber γ) ↔ Surjective γ := by
  rw [isNontrivialPartition_iff]
  refine ⟨fun ⟨hne, _, _⟩ k ↦ ?_, fun hsurj ↦ ⟨fun k ↦ ?_, fun _ _ h ↦ disjoint_clusterFiber γ h,
      ?_⟩⟩
  · obtain ⟨j, hj⟩ := hne k
    exact ⟨j, mem_clusterFiber_iff.mp hj⟩
  · obtain ⟨j, rfl⟩ := hsurj k
    exact ⟨j, mem_clusterFiber_iff.mpr rfl⟩
  · ext j
    simp

end HardAffiliation

/-! ### 3. Sample count matrices and empirical frequency estimators -/

section CountEstimators

variable {u m n : Type*}

/-- Empirical count matrix $N_{ij} = \#\{s \in u \mid X(s) = j \wedge Y(s) = i\}$ constructed from
finitely many observed input-output samples $(X(s), Y(s))_{s \in u}$. -/
def countMatrixOfSamples [Fintype u] [DecidableEq n] [DecidableEq m] (X : u → n) (Y : u → m) :
    Matrix m n ℝ :=
  Matrix.of fun i j ↦ ((Finset.univ.filter fun s ↦ X s = j ∧ Y s = i).card : ℝ)

theorem countMatrixOfSamples_def [Fintype u] [DecidableEq n] [DecidableEq m] (X : u → n)
    (Y : u → m) :
    countMatrixOfSamples X Y =
      Matrix.of fun i j ↦ ((Finset.univ.filter fun s ↦ X s = j ∧ Y s = i).card : ℝ) := by
  unfold countMatrixOfSamples; rfl

@[simp, grind =]
theorem countMatrixOfSamples_apply [Fintype u] [DecidableEq n] [DecidableEq m] (X : u → n)
    (Y : u → m) (i : m) (j : n) :
    countMatrixOfSamples X Y i j =
      ((Finset.univ.filter fun s ↦ X s = j ∧ Y s = i).card : ℝ) := by
  unfold countMatrixOfSamples; rfl

/-- Total sample size $S = \sum_{i, j} N_{ij}$ of a count matrix $N \in \mathbb{R}^{m \times n}$. -/
def sampleSize [Fintype m] [Fintype n] (N : Matrix m n ℝ) : ℝ := ∑ i, ∑ j, N i j

theorem sampleSize_def [Fintype m] [Fintype n] (N : Matrix m n ℝ) :
    sampleSize N = ∑ i, ∑ j, N i j := by
  unfold sampleSize; rfl

/-- Column sum $\sum_i N_{ij}$ of a count matrix $N$ at input state $j$. -/
def colCount [Fintype m] (N : Matrix m n ℝ) (j : n) : ℝ := ∑ i, N i j

theorem colCount_def [Fintype m] (N : Matrix m n ℝ) (j : n) : colCount N j = ∑ i, N i j := by
  unfold colCount; rfl

/-- Row sum $\sum_j N_{ij}$ of a count matrix $N$ at output state $i$. -/
def rowCount [Fintype n] (N : Matrix m n ℝ) (i : m) : ℝ := ∑ j, N i j

theorem rowCount_def [Fintype n] (N : Matrix m n ℝ) (i : m) : rowCount N i = ∑ j, N i j := by
  unfold rowCount; rfl

/-- Empirical transition matrix $\widehat{P}_{ij} = N_{ij} / \sum_{i'} N_{i'j}$. -/
noncomputable def empTransitionMatrix [Fintype m] (N : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ N i j / colCount N j

theorem empTransitionMatrix_def [Fintype m] (N : Matrix m n ℝ) :
    empTransitionMatrix N = Matrix.of fun i j ↦ N i j / colCount N j := by
  unfold empTransitionMatrix; rfl

@[simp, grind =]
theorem empTransitionMatrix_apply [Fintype m] (N : Matrix m n ℝ) (i : m) (j : n) :
    empTransitionMatrix N i j = N i j / colCount N j := by
  unfold empTransitionMatrix; rfl

/-- Column $j$ of `countMatrixOfSamples X Y` sums to $\#\{s \mid X(s) = j\}$. -/
theorem colCount_countMatrixOfSamples [Fintype u] [Fintype m] [DecidableEq n] [DecidableEq m]
    (X : u → n) (Y : u → m) (j : n) :
    colCount (countMatrixOfSamples X Y) j =
      ((Finset.univ.filter fun s ↦ X s = j).card : ℝ) := by
  classical
  rw [colCount_def]
  simp only [countMatrixOfSamples_apply]
  norm_cast
  have hbi : Finset.univ.biUnion (fun i : m ↦ Finset.univ.filter fun s : u ↦ X s = j ∧ Y s = i) =
      Finset.univ.filter (fun s ↦ X s = j) := by
    ext s; simp
  rw [← hbi, Finset.card_biUnion]
  intro i₁ _ i₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro s hs1 hs2
  exact hne ((Finset.mem_filter.mp hs1).2.2.symm.trans (Finset.mem_filter.mp hs2).2.2)

section CountMatrix

variable [Fintype m] [Fintype n]

/-- The sum of all row counts equals the total sample size $S$. -/
theorem sum_rowCount_eq_sampleSize (N : Matrix m n ℝ) : ∑ i, rowCount N i = sampleSize N := by
  unfold rowCount sampleSize; rfl

/-- The sum of all column counts equals the total sample size $S$. -/
theorem sum_colCount_eq_sampleSize (N : Matrix m n ℝ) : ∑ j, colCount N j = sampleSize N := by
  rw [sampleSize_def]
  simpa [colCount_def] using Finset.sum_comm

/-- The total sample size of `countMatrixOfSamples X Y` equals the number of samples $|u|$. -/
theorem sampleSize_countMatrixOfSamples [Fintype u] [DecidableEq n] [DecidableEq m]
    (X : u → n) (Y : u → m) :
    sampleSize (countMatrixOfSamples X Y) = (Fintype.card u : ℝ) := by
  classical
  rw [← sum_colCount_eq_sampleSize]
  simp_rw [colCount_countMatrixOfSamples]
  norm_cast
  have hbi : Finset.univ.biUnion (fun j : n ↦ Finset.univ.filter fun s : u ↦ X s = j) =
      Finset.univ := by
    ext s; simp
  have hcard : (Finset.univ.biUnion fun j : n ↦ Finset.univ.filter fun s : u ↦ X s = j).card =
      ∑ j : n, (Finset.univ.filter fun s : u ↦ X s = j).card := by
    apply Finset.card_biUnion
    intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    exact hne ((Finset.mem_filter.mp hs1).2.symm.trans (Finset.mem_filter.mp hs2).2)
  rw [hbi, Finset.card_univ] at hcard
  exact hcard.symm

/-- A count matrix $N \in \mathbb{R}^{m \times n}$ has positive marginals if all entries are
nonnegative and every row sum and column sum is strictly positive. -/
def IsPosCountMatrix (N : Matrix m n ℝ) : Prop :=
  (∀ i j, 0 ≤ N i j) ∧ (∀ i, 0 < rowCount N i) ∧ (∀ j, 0 < colCount N j)

@[simp, grind =]
theorem isPosCountMatrix_iff {N : Matrix m n ℝ} :
    IsPosCountMatrix N ↔
      (∀ i j, 0 ≤ N i j) ∧ (∀ i, 0 < rowCount N i) ∧ (∀ j, 0 < colCount N j) := Iff.rfl

theorem IsPosCountMatrix.nonneg {N : Matrix m n ℝ} (hN : IsPosCountMatrix N) (i : m) (j : n) :
    0 ≤ N i j := hN.1 i j

theorem IsPosCountMatrix.rowCount_pos {N : Matrix m n ℝ} (hN : IsPosCountMatrix N) (i : m) :
    0 < rowCount N i := hN.2.1 i

theorem IsPosCountMatrix.colCount_pos {N : Matrix m n ℝ} (hN : IsPosCountMatrix N) (j : n) :
    0 < colCount N j := hN.2.2 j

/-- Empirical input distribution $\hat{p}_j = \frac{1}{S} \sum_i N_{ij}$. -/
noncomputable def empInputDist (N : Matrix m n ℝ) : n → ℝ :=
  fun j ↦ colCount N j / sampleSize N

theorem empInputDist_def (N : Matrix m n ℝ) :
    empInputDist N = fun j ↦ colCount N j / sampleSize N := by
  unfold empInputDist; rfl

@[simp, grind =]
theorem empInputDist_apply (N : Matrix m n ℝ) (j : n) :
    empInputDist N j = colCount N j / sampleSize N := by
  unfold empInputDist; rfl

/-- Empirical output distribution $\hat{q}_i = \frac{1}{S} \sum_j N_{ij}$. -/
noncomputable def empOutputDist (N : Matrix m n ℝ) : m → ℝ :=
  fun i ↦ rowCount N i / sampleSize N

theorem empOutputDist_def (N : Matrix m n ℝ) :
    empOutputDist N = fun i ↦ rowCount N i / sampleSize N := by
  unfold empOutputDist; rfl

@[simp, grind =]
theorem empOutputDist_apply (N : Matrix m n ℝ) (i : m) :
    empOutputDist N i = rowCount N i / sampleSize N := by
  unfold empOutputDist; rfl

/-- For a positive-marginal count matrix on a nonempty input state space, $S > 0$. -/
theorem IsPosCountMatrix.sampleSize_pos [Nonempty n] {N : Matrix m n ℝ}
    (hN : IsPosCountMatrix N) : 0 < sampleSize N := by
  rw [← sum_colCount_eq_sampleSize]
  exact Finset.sum_pos (fun j _ ↦ hN.2.2 j) Finset.univ_nonempty

/-- The empirical input distribution $\hat{p}$ of a positive-marginal count matrix is a strictly
positive probability distribution. -/
theorem IsPosCountMatrix.isPosProbDist_empInputDist [Nonempty n] {N : Matrix m n ℝ}
    (hN : IsPosCountMatrix N) : IsPosProbDist (empInputDist N) := by
  have hS : 0 < sampleSize N := hN.sampleSize_pos
  rw [isPosProbDist_iff]
  refine ⟨isProbDist_iff.mpr ⟨fun j ↦ le_of_lt (div_pos (hN.2.2 j) hS), ?_⟩,
    fun j ↦ div_pos (hN.2.2 j) hS⟩
  simp only [empInputDist_apply, ← Finset.sum_div, sum_colCount_eq_sampleSize]
  exact div_self (ne_of_gt hS)

/-- The empirical output distribution $\hat{q}$ of a positive-marginal count matrix is a strictly
positive probability distribution. -/
theorem IsPosCountMatrix.isPosProbDist_empOutputDist [Nonempty m] {N : Matrix m n ℝ}
    (hN : IsPosCountMatrix N) : IsPosProbDist (empOutputDist N) := by
  have hS : 0 < sampleSize N := by
    rw [← sum_rowCount_eq_sampleSize]
    exact Finset.sum_pos (fun i _ ↦ hN.2.1 i) Finset.univ_nonempty
  rw [isPosProbDist_iff]
  refine ⟨isProbDist_iff.mpr ⟨fun i ↦ le_of_lt (div_pos (hN.2.1 i) hS), ?_⟩,
    fun i ↦ div_pos (hN.2.1 i) hS⟩
  simp only [empOutputDist_apply, ← Finset.sum_div, sum_rowCount_eq_sampleSize]
  exact div_self (ne_of_gt hS)

/-- The empirical transition matrix $\widehat{P}$ of a positive-marginal count matrix is left
stochastic. -/
theorem IsPosCountMatrix.isLeftStochastic_empTransitionMatrix {N : Matrix m n ℝ}
    (hN : IsPosCountMatrix N) : IsLeftStochastic (empTransitionMatrix N) := by
  rw [isLeftStochastic_iff]
  refine ⟨fun i j ↦ div_nonneg (hN.1 i j) (le_of_lt (hN.2.2 j)), fun j ↦ ?_⟩
  simp only [empTransitionMatrix_apply, ← Finset.sum_div, ← colCount_def]
  exact div_self (ne_of_gt (hN.2.2 j))

/-- Factorization $S \widehat{P}_{ij} \hat{p}_j = N_{ij}$ for a positive-marginal count matrix. -/
theorem IsPosCountMatrix.sampleSize_mul_empTransitionMatrix_mul_empInputDist [Nonempty n]
    {N : Matrix m n ℝ} (hN : IsPosCountMatrix N) (i : m) (j : n) :
    sampleSize N * empTransitionMatrix N i j * empInputDist N j = N i j := by
  have hS : sampleSize N ≠ 0 := ne_of_gt hN.sampleSize_pos
  have hcol : colCount N j ≠ 0 := ne_of_gt (hN.2.2 j)
  simp only [empTransitionMatrix_apply, empInputDist_apply]
  field_simp

/-- The empirical transition matrix transports $\hat{p}$ to $\hat{q}$:
$\widehat{P} \hat{p} = \hat{q}$. -/
theorem IsPosCountMatrix.empTransitionMatrix_mulVec_empInputDist {N : Matrix m n ℝ}
    (hN : IsPosCountMatrix N) :
    (empTransitionMatrix N).mulVec (empInputDist N) = empOutputDist N := by
  ext i
  simp only [Matrix.mulVec, dotProduct, empTransitionMatrix_apply, empInputDist_apply,
    empOutputDist_apply]
  have hterm : ∀ j, N i j / colCount N j * (colCount N j / sampleSize N) =
      N i j / sampleSize N := fun j ↦ div_mul_div_cancel₀ (ne_of_gt (hN.2.2 j))
  simp only [hterm, ← Finset.sum_div, rowCount_def]

end CountMatrix

end CountEstimators

/-! ### 4. Shared DBMR low-rank parameterization -/

section DBMRParameterization

variable {m n r : Type*}

/-- Closed-form DBMR update for the reduced transition matrix $\lambda$:
$\lambda_{ik} = (\sum_j \Gamma_{kj} N_{ij}) / (\sum_{i', j'} \Gamma_{kj'} N_{i'j'})$. -/
noncomputable def dbmrLambda [Fintype m] [Fintype n] (N : Matrix m n ℝ) (Γ : Matrix r n ℝ) :
    Matrix m r ℝ :=
  Matrix.of fun i k ↦ (∑ j, Γ k j * N i j) / (∑ i', ∑ j', Γ k j' * N i' j')

theorem dbmrLambda_def [Fintype m] [Fintype n] (N : Matrix m n ℝ) (Γ : Matrix r n ℝ) :
    dbmrLambda N Γ =
      Matrix.of fun i k ↦ (∑ j, Γ k j * N i j) / (∑ i', ∑ j', Γ k j' * N i' j') := by
  unfold dbmrLambda; rfl

@[simp, grind =]
theorem dbmrLambda_apply [Fintype m] [Fintype n] (N : Matrix m n ℝ) (Γ : Matrix r n ℝ)
    (i : m) (k : r) :
    dbmrLambda N Γ i k = (∑ j, Γ k j * N i j) / (∑ i', ∑ j', Γ k j' * N i' j') := by
  unfold dbmrLambda; rfl

/-- The DBMR constraint set $\mathcal{D}_\Lambda^r$ of low-rank transition matrices
$\Lambda = \lambda \Gamma$ factored into a left stochastic matrix $\lambda$ and a hard affiliation
matrix $\Gamma$. -/
def dbmrConstraintSet (m n r : Type*) [Fintype m] [Fintype r] : Set (Matrix m n ℝ) :=
  {Λ | ∃ (lam : Matrix m r ℝ) (Γ : Matrix r n ℝ),
    IsLeftStochastic lam ∧ IsHardAffiliation Γ ∧ Λ = lam * Γ}

theorem dbmrConstraintSet_def (m n r : Type*) [Fintype m] [Fintype r] :
    dbmrConstraintSet m n r =
      {Λ | ∃ (lam : Matrix m r ℝ) (Γ : Matrix r n ℝ),
        IsLeftStochastic lam ∧ IsHardAffiliation Γ ∧ Λ = lam * Γ} := by
  unfold dbmrConstraintSet; rfl

@[simp, grind =]
theorem mem_dbmrConstraintSet_iff [Fintype m] [Fintype r] {Λ : Matrix m n ℝ} :
    Λ ∈ dbmrConstraintSet m n r ↔
      ∃ (lam : Matrix m r ℝ) (Γ : Matrix r n ℝ),
        IsLeftStochastic lam ∧ IsHardAffiliation Γ ∧ Λ = lam * Γ := Iff.rfl

end DBMRParameterization

end Papers.arxiv_2308_07663
