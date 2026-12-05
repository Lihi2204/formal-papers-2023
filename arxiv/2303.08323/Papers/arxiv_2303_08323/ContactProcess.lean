module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyyed A. Fatemi, June Zhang, "Estimating
   Parameters of Large CTMP from Single Trajectory with Application to Stochastic Network
   Epidemics Models", arXiv:2303.08323 (v1), https://arxiv.org/abs/2303.08323v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08323.MarkovHoldingClasses
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Contact Process Generator and Holding-Class Upper Bounds

Formalizes Section 4 of Fatemi and Zhang (`arXiv:2303.08323v1`) under
standard Lean axioms: binary network configurations `Config V := V → Bool`, susceptible sets
`susceptibleSet`, single-node healing (`healFlip`) and infection (`infectFlip`) flips, infected
neighbor counts, the `2^N × 2^N` contact process Markov generator
(`contactProcessGenerator`, , ), linear
holding-class parameterization, Lemma 4.1,
Theorem 4.1, Corollary 4.1, and Lemma 4.2 for the
complete contact network.

## Main declarations

* `Config`, `susceptibleSet`, `healFlip`, `infectFlip`: binary network configurations and
  single-site state-flip operators (`T^-_j`, `T^+_k`).
* `infectedNeighborCount`, `totalSusceptibleInfectedNeighbors`: infected neighbor count `m_k`
  and total susceptible-infected boundary contacts
  `∑_{k ∈ S(x)} m_k`.
* `contactProcessGenerator`, `contactProcessGenerator_isMarkovGenerator`,
  `contactProcessGenerator_departureRate`, `contactFeatureMatrix`,
  `contactFeatureMatrix_mulVec_eq_holdingClassRate`: generator matrix `Q` of the continuous-time
  contact process, generator verification, departure-rate identity, and linear holding-rate
  representation.
* `contactProcess_sameHoldingClass_of_invariants`,
  `contactProcess_sameHoldingClass_iff_of_nondegenerate`,
  `contactProcess_sameHoldingClass_not_iff_unconditional`: sufficiency and nondegenerate
  characterization of contact-process holding classes (Lemma 4.1, ), together
  with a path-graph counterexample showing necessity fails for degenerate parameters.
* `contactProcess_numHoldingClasses_le`, `six_mul_contactProcess_numHoldingClasses_le`: cubic
  upper bound `K ≤ (N + 1)(N^2 - N + 6) / 6` on the number of holding classes (Theorem 4.1,
  ).
* `contactProcess_numHoldingClasses_le_of_degree_le`, `degreeBounded_holdingClass_bound_le`:
  degree-bounded refinement `K ≤ ∑_{s=0}^N (s min(N - s, d_max) + 1)` (Corollary 4.1,
  ).
* `totalSusceptibleInfectedNeighbors_top`, `contactProcess_numHoldingClasses_top_le`,
  `contactProcess_numHoldingClasses_top_eq_iff`: exact boundary count `s(N - s)` and `K ≤ N + 1`
  (with equality iff the `N + 1` level departure rates are distinct) on complete graphs
  (Lemma 4.2).

## Source correspondence

`Network_Process_Estimation_format.tex` (`arXiv:2303.08323v1`):
* : `Config`, `susceptibleSet`, `healFlip`, `infectFlip`.
* : `infectedNeighborCount`,
  `infectedNeighborCount_eq_sum_adjMatrix`.
* , : `contactProcessGenerator`,
  `contactProcessGenerator_apply_healFlip`, `contactProcessGenerator_apply_infectFlip`,
  `contactProcessGenerator_departureRate`.
* : `contactFeatureMatrix`,
  `contactFeatureMatrix_mulVec_eq_holdingClassRate`.
* , , :
  `contactProcess_sameHoldingClass_of_invariants`,
  `contactProcess_sameHoldingClass_iff_of_nondegenerate`,
  `contactProcess_sameHoldingClass_not_iff_unconditional`.
* , : `six_mul_contactProcess_numHoldingClasses_le`,
  `contactProcess_numHoldingClasses_le`.
* : `contactProcess_numHoldingClasses_le_of_degree_le`,
  `degreeBounded_holdingClass_bound_le`.
* Section 4.1 complete-graph lemma (lines 910–923): `totalSusceptibleInfectedNeighbors_top`,
  `contactProcess_numHoldingClasses_top_le`, `contactProcess_numHoldingClasses_top_eq_iff`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2303_08323

/-! ### 1. Configurations, State Flips, and Infected Neighbor Counts -/

section Configurations

/-- Binary network configuration `x ∈ {false, true}^V` on vertex set `V`, where `false` encodes
a susceptible (healthy) node and `true` encodes an infected node. -/
abbrev Config (V : Type*) := V → Bool

/-- The set `S(x) ⊆ V` of susceptible (`false`) vertices in configuration `x`. -/
def susceptibleSet {V : Type*} [Fintype V] (x : Config V) : Finset V :=
  Finset.univ.filter fun v ↦ x v = false

@[simp]
theorem mem_susceptibleSet_iff {V : Type*} [Fintype V] (x : Config V) (v : V) :
    v ∈ susceptibleSet x ↔ x v = false := by
  simp [susceptibleSet]

/-- The number of susceptible vertices is at most `|V|`. -/
theorem card_susceptibleSet_le {V : Type*} [Fintype V] (x : Config V) :
    (susceptibleSet x).card ≤ Fintype.card V :=
  Finset.card_le_univ _

/-- The number of infected (`true`) vertices equals `|V| - |S(x)|`. -/
theorem card_infected_eq_sub {V : Type*} [Fintype V] (x : Config V) :
    (Finset.univ.filter fun v ↦ x v = true).card = Fintype.card V - (susceptibleSet x).card := by
  have hsum : (Finset.univ.filter fun v ↦ x v = true).card + (susceptibleSet x).card =
      Fintype.card V := by
    unfold susceptibleSet
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ v : V, (if x v = true then 1 else 0) + (if x v = false then 1 else 0) = 1 := by
      intro v
      cases x v <;> simp
    simp [h1]
  omega

/-- Single-node healing operator `T^-_j x`, setting vertex `j` to susceptible (`false`). -/
def healFlip {V : Type*} [DecidableEq V] (x : Config V) (j : V) : Config V :=
  Function.update x j false

@[simp]
theorem healFlip_apply_self {V : Type*} [DecidableEq V] (x : Config V) (j : V) :
    healFlip x j j = false := by
  simp [healFlip]

@[simp]
theorem healFlip_apply_of_ne {V : Type*} [DecidableEq V] (x : Config V) {j v : V} (hv : v ≠ j) :
    healFlip x j v = x v := by
  simp [healFlip, hv]

/-- Healing an infected vertex `j` (`x j = true`) produces a distinct configuration. -/
theorem healFlip_ne_self {V : Type*} [DecidableEq V] {x : Config V} {j : V} (hx : x j = true) :
    healFlip x j ≠ x := by
  intro h
  have hj := congr_fun h j
  rw [healFlip_apply_self, hx] at hj
  cases hj

/-- Distinct infected vertices yield distinct healed configurations. -/
theorem healFlip_inj {V : Type*} [DecidableEq V] {x : Config V} {j₁ j₂ : V}
    (hx₁ : x j₁ = true) (h : healFlip x j₁ = healFlip x j₂) :
    j₁ = j₂ := by
  by_contra hne
  have hj := congr_fun h j₁
  rw [healFlip_apply_self, healFlip_apply_of_ne x hne, hx₁] at hj
  cases hj

/-- Single-node infection operator `T^+_k x`, setting vertex `k` to infected (`true`). -/
def infectFlip {V : Type*} [DecidableEq V] (x : Config V) (k : V) : Config V :=
  Function.update x k true

@[simp]
theorem infectFlip_apply_self {V : Type*} [DecidableEq V] (x : Config V) (k : V) :
    infectFlip x k k = true := by
  simp [infectFlip]

@[simp]
theorem infectFlip_apply_of_ne {V : Type*} [DecidableEq V] (x : Config V) {k v : V} (hv : v ≠ k) :
    infectFlip x k v = x v := by
  simp [infectFlip, hv]

/-- Infecting a susceptible vertex `k` (`x k = false`) produces a distinct configuration. -/
theorem infectFlip_ne_self {V : Type*} [DecidableEq V] {x : Config V} {k : V} (hx : x k = false) :
    infectFlip x k ≠ x := by
  intro h
  have hk := congr_fun h k
  rw [infectFlip_apply_self, hx] at hk
  cases hk

/-- Distinct susceptible vertices yield distinct infected configurations. -/
theorem infectFlip_inj {V : Type*} [DecidableEq V] {x : Config V} {k₁ k₂ : V}
    (hx₁ : x k₁ = false) (h : infectFlip x k₁ = infectFlip x k₂) :
    k₁ = k₂ := by
  by_contra hne
  have hk := congr_fun h k₁
  rw [infectFlip_apply_self, infectFlip_apply_of_ne x hne, hx₁] at hk
  cases hk

/-- Healing an infected vertex `j` and infecting a susceptible vertex `k` produce distinct
configurations. -/
theorem healFlip_ne_infectFlip {V : Type*} [DecidableEq V] {x : Config V} {j k : V}
    (hj : x j = true) (hk : x k = false) :
    healFlip x j ≠ infectFlip x k := by
  intro h
  have hjk : j ≠ k := by
    intro heq
    subst heq
    rw [hj] at hk
    cases hk
  have hval := congr_fun h j
  rw [healFlip_apply_self, infectFlip_apply_of_ne x hjk, hj] at hval
  cases hval

/-- Number `m_k` of infected neighbors of vertex `k` in configuration `x` on contact network `G`. -/
def infectedNeighborCount {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Config V) (k : V) : ℕ :=
  ((G.neighborFinset k).filter fun i ↦ x i = true).card

/-- Definitional unfolding of `infectedNeighborCount`. -/
theorem infectedNeighborCount_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : Config V) (k : V) :
    infectedNeighborCount G x k = ((G.neighborFinset k).filter fun i ↦ x i = true).card := by
  rfl

/-- Matrix-sum form `m_k = ∑_{i ∈ V} x_i A_{ik}` of the infected neighbor count. -/
theorem infectedNeighborCount_eq_sum_adjMatrix {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : Config V) (k : V) :
    infectedNeighborCount G x k =
      ∑ i : V, (if x i = true then 1 else 0) * G.adjMatrix ℕ i k := by
  unfold infectedNeighborCount
  have hfilt : ((G.neighborFinset k).filter fun i ↦ x i = true) =
      Finset.univ.filter fun i ↦ G.Adj k i ∧ x i = true := by
    ext i
    simp [SimpleGraph.mem_neighborFinset]
  rw [hfilt, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [SimpleGraph.adjMatrix_apply]
  have hadj' : G.Adj k i ↔ G.Adj i k := G.adj_comm k i
  cases x i <;> by_cases hadj : G.Adj i k <;> simp [hadj, hadj']

/-- Every vertex has at most `G.degree k` infected neighbors. -/
theorem infectedNeighborCount_le_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : Config V) (k : V) :
    infectedNeighborCount G x k ≤ G.degree k := by
  unfold infectedNeighborCount
  exact (Finset.card_filter_le _ _).trans_eq (G.card_neighborFinset_eq_degree k)

/-- Every vertex has at most `|V| - |S(x)|` infected neighbors. -/
theorem infectedNeighborCount_le_infected_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : Config V) (k : V) :
    infectedNeighborCount G x k ≤ Fintype.card V - (susceptibleSet x).card := by
  rw [← card_infected_eq_sub]
  unfold infectedNeighborCount
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨Finset.mem_univ i, hi.2⟩

/-- Total number `∑_{k ∈ S(x)} m_k` of infected neighbors summed over all susceptible vertices. -/
def totalSusceptibleInfectedNeighbors {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : Config V) : ℕ :=
  ∑ k ∈ susceptibleSet x, infectedNeighborCount G x k

/-- On any graph, `∑_{k ∈ S(x)} m_k ≤ |S(x)| (|V| - |S(x)|)`. -/
theorem totalSusceptibleInfectedNeighbors_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : Config V) :
    totalSusceptibleInfectedNeighbors G x ≤
      (susceptibleSet x).card * (Fintype.card V - (susceptibleSet x).card) := by
  unfold totalSusceptibleInfectedNeighbors
  have h := Finset.sum_le_card_nsmul (susceptibleSet x) (infectedNeighborCount G x)
    (Fintype.card V - (susceptibleSet x).card) fun k _ ↦
      infectedNeighborCount_le_infected_card G x k
  simpa [smul_eq_mul] using h

/-- If every vertex has degree at most `dmax`, then
`∑_{k ∈ S(x)} m_k ≤ |S(x)| min(|V| - |S(x)|, dmax)`. -/
theorem totalSusceptibleInfectedNeighbors_le_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {dmax : ℕ} (hdeg : ∀ v : V, G.degree v ≤ dmax)
    (x : Config V) :
    totalSusceptibleInfectedNeighbors G x ≤
      (susceptibleSet x).card * min (Fintype.card V - (susceptibleSet x).card) dmax := by
  unfold totalSusceptibleInfectedNeighbors
  have h := Finset.sum_le_card_nsmul (susceptibleSet x) (infectedNeighborCount G x)
    (min (Fintype.card V - (susceptibleSet x).card) dmax) fun k _ ↦
      le_min (infectedNeighborCount_le_infected_card G x k)
        ((infectedNeighborCount_le_degree G x k).trans (hdeg k))
  simpa [smul_eq_mul] using h

end Configurations

/-! ### 2. Contact Process Generator and Departure Rates -/

section Generator

private noncomputable def contactOffDiag {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ β δ : ℝ) (x y : Config V) : ℝ := by
  classical
  exact if ∃ j, x j = true ∧ y = healFlip x j then μ
    else if h : ∃ k, x k = false ∧ y = infectFlip x k then
      β + δ * (infectedNeighborCount G x h.choose : ℝ)
    else 0

/-- Transition rate matrix `Q` of the continuous-time contact process on contact network `G`
with healing rate `μ`, exogenous infection rate `β`, and endogenous infection rate `δ`. -/
noncomputable def contactProcessGenerator {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ β δ : ℝ) :
    Matrix (Config V) (Config V) ℝ :=
  Matrix.of fun x y ↦
    if x = y then -(∑ z ∈ Finset.univ.erase x, contactOffDiag G μ β δ x z)
    else contactOffDiag G μ β δ x y

/-- Diagonal entries of `contactProcessGenerator` equal the negated sum of off-diagonal entries. -/
theorem contactProcessGenerator_apply_diag {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ β δ : ℝ) (x : Config V) :
    contactProcessGenerator G μ β δ x x =
      -(∑ y ∈ Finset.univ.erase x, contactProcessGenerator G μ β δ x y) := by
  have hsum : (∑ y ∈ Finset.univ.erase x, contactProcessGenerator G μ β δ x y) =
      ∑ y ∈ Finset.univ.erase x, contactOffDiag G μ β δ x y := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
    simp [contactProcessGenerator, hxy]
  rw [hsum]
  simp [contactProcessGenerator]

/-- Single-node healing transition rate `q(x, T^-_j x) = μ` for `x j = true`. -/
theorem contactProcessGenerator_apply_healFlip {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ β δ : ℝ) {x : Config V} {j : V}
    (hj : x j = true) :
    contactProcessGenerator G μ β δ x (healFlip x j) = μ := by
  have hxy : x ≠ healFlip x j := (healFlip_ne_self hj).symm
  simp only [contactProcessGenerator, Matrix.of_apply, ite_eq_right hxy]
  unfold contactOffDiag
  classical
  have hex : ∃ j', x j' = true ∧ healFlip x j = healFlip x j' := ⟨j, hj, rfl⟩
  simp [hex]

/-- Single-node infection transition rate `q(x, T^+_k x) = β + δ m_k` for `x k = false`. -/
theorem contactProcessGenerator_apply_infectFlip {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ β δ : ℝ) {x : Config V} {k : V}
    (hk : x k = false) :
    contactProcessGenerator G μ β δ x (infectFlip x k) =
      β + δ * (infectedNeighborCount G x k : ℝ) := by
  have hxy : x ≠ infectFlip x k := (infectFlip_ne_self hk).symm
  simp only [contactProcessGenerator, Matrix.of_apply, ite_eq_right hxy]
  unfold contactOffDiag
  classical
  have hnoheal : ¬ ∃ j, x j = true ∧ infectFlip x k = healFlip x j := by
    rintro ⟨j, hj, heq⟩
    exact healFlip_ne_infectFlip hj hk heq.symm
  have hex : ∃ k', x k' = false ∧ infectFlip x k = infectFlip x k' := ⟨k, hk, rfl⟩
  rw [ite_eq_right hnoheal, dite_eq_left hex]
  have hchoose : hex.choose = k :=
    infectFlip_inj hex.choose_spec.1 hex.choose_spec.2.symm
  rw [hchoose]

/-- Off-diagonal entries not arising from a single-site healing or infection flip vanish. -/
theorem contactProcessGenerator_apply_of_ne_flips {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ β δ : ℝ) {x y : Config V} (hxy : x ≠ y)
    (hheal : ∀ j, x j = true → y ≠ healFlip x j)
    (hinfect : ∀ k, x k = false → y ≠ infectFlip x k) :
    contactProcessGenerator G μ β δ x y = 0 := by
  simp only [contactProcessGenerator, Matrix.of_apply, ite_eq_right hxy]
  unfold contactOffDiag
  classical
  have h1 : ¬ ∃ j, x j = true ∧ y = healFlip x j := by
    rintro ⟨j, hj, hy⟩
    exact hheal j hj hy
  have h2 : ¬ ∃ k, x k = false ∧ y = infectFlip x k := by
    rintro ⟨k, hk, hy⟩
    exact hinfect k hk hy
  rw [ite_eq_right h1, dite_eq_right h2]

/-- For nonnegative rates `μ, β, δ ≥ 0`, `contactProcessGenerator G μ β δ` is a continuous-time
Markov generator (`Matrix.IsMarkovGenerator`). -/
theorem contactProcessGenerator_isMarkovGenerator {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ β δ : ℝ}
    (hμ : 0 ≤ μ) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) :
    (contactProcessGenerator G μ β δ).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff_hasNonnegOffDiag]
  refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · simp only [contactProcessGenerator, Matrix.of_apply, ite_eq_right hxy]
    unfold contactOffDiag
    classical
    split_ifs with h1 h2
    · exact hμ
    · exact add_nonneg hβ (mul_nonneg hδ (Nat.cast_nonneg _))
    · exact le_rfl
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      contactProcessGenerator_apply_diag, neg_add_cancel]

/-- Exact departure (holding-time) rate formula for the contact process:
`departureRate Q x = (N - |S(x)|) μ + |S(x)| β + (∑_{k ∈ S(x)} m_k) δ`. -/
theorem contactProcessGenerator_departureRate {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ β δ : ℝ) (x : Config V) :
    Matrix.departureRate (contactProcessGenerator G μ β δ) x =
      ((Fintype.card V - (susceptibleSet x).card : ℕ) : ℝ) * μ +
        ((susceptibleSet x).card : ℝ) * β +
        ((totalSusceptibleInfectedNeighbors G x : ℕ) : ℝ) * δ := by
  rw [Matrix.departureRate_def]
  let Q := contactProcessGenerator G μ β δ
  let infNodes : Finset V := Finset.univ.filter fun j ↦ x j = true
  let healSet : Finset (Config V) := infNodes.image (healFlip x)
  let infectSet : Finset (Config V) := (susceptibleSet x).image (infectFlip x)
  have hsub : healSet ∪ infectSet ⊆ Finset.univ.erase x := by
    intro y hy
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ y⟩
    rcases Finset.mem_union.mp hy with hyH | hyI
    · rcases Finset.mem_image.mp hyH with ⟨j, hj, rfl⟩
      have hj' : x j = true := (Finset.mem_filter.mp hj).2
      exact healFlip_ne_self hj'
    · rcases Finset.mem_image.mp hyI with ⟨k, hk, rfl⟩
      have hk' : x k = false := (mem_susceptibleSet_iff x k).mp hk
      exact infectFlip_ne_self hk'
  have hzero : ∀ y ∈ Finset.univ.erase x, y ∉ healSet ∪ infectSet → Q x y = 0 := by
    intro y hy hnot
    rw [Finset.mem_union, not_or] at hnot
    refine contactProcessGenerator_apply_of_ne_flips G μ β δ (Finset.ne_of_mem_erase hy).symm
      (fun j hj heq ↦ hnot.1 ?_) (fun k hk heq ↦ hnot.2 ?_)
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, heq.symm⟩
    · exact Finset.mem_image.mpr ⟨k, (mem_susceptibleSet_iff x k).mpr hk, heq.symm⟩
  have hdisj : Disjoint healSet infectSet := by
    rw [Finset.disjoint_left]
    intro y hyH hyI
    rcases Finset.mem_image.mp hyH with ⟨j, hj, rfl⟩
    rcases Finset.mem_image.mp hyI with ⟨k, hk, heq⟩
    have hj' : x j = true := (Finset.mem_filter.mp hj).2
    have hk' : x k = false := (mem_susceptibleSet_iff x k).mp hk
    exact healFlip_ne_infectFlip hj' hk' heq.symm
  have hsum_union : ∑ y ∈ Finset.univ.erase x, Q x y =
      (∑ y ∈ healSet, Q x y) + (∑ y ∈ infectSet, Q x y) := by
    rw [← Finset.sum_subset hsub hzero, Finset.sum_union hdisj]
  have hsum_heal : ∑ y ∈ healSet, Q x y =
      ((Fintype.card V - (susceptibleSet x).card : ℕ) : ℝ) * μ := by
    have hinj : Set.InjOn (healFlip x) (infNodes : Set V) := by
      intro j₁ hj₁ j₂ _ heq
      exact healFlip_inj (Finset.mem_filter.mp hj₁).2 heq
    rw [Finset.sum_image hinj]
    have hterm : ∑ j ∈ infNodes, Q x (healFlip x j) = ∑ _j ∈ infNodes, μ := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact contactProcessGenerator_apply_healFlip G μ β δ (Finset.mem_filter.mp hj).2
    rw [hterm, Finset.sum_const, nsmul_eq_mul, card_infected_eq_sub]
  have hsum_infect : ∑ y ∈ infectSet, Q x y =
      ((susceptibleSet x).card : ℝ) * β +
        ((totalSusceptibleInfectedNeighbors G x : ℕ) : ℝ) * δ := by
    have hinj : Set.InjOn (infectFlip x) (susceptibleSet x : Set V) := by
      intro k₁ hk₁ k₂ _ heq
      exact infectFlip_inj ((mem_susceptibleSet_iff x k₁).mp hk₁) heq
    rw [Finset.sum_image hinj]
    have hterm : ∑ k ∈ susceptibleSet x, Q x (infectFlip x k) =
        ∑ k ∈ susceptibleSet x, (β + δ * (infectedNeighborCount G x k : ℝ)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      exact contactProcessGenerator_apply_infectFlip G μ β δ ((mem_susceptibleSet_iff x k).mp hk)
    rw [hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    unfold totalSusceptibleInfectedNeighbors
    rw [Nat.cast_sum]
    ring
  change ∑ y ∈ Finset.univ.erase x, Q x y = _
  rw [hsum_union, hsum_heal, hsum_infect]
  ring

/-- Feature matrix `F` of dimension `|holdingClasses Q| × 3` (indexed by
`Finset (Config V) × Fin 3`) for the contact process with parameter vector `θ = ![μ, β, δ]`. -/
noncomputable def contactFeatureMatrix {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix (Finset (Config V)) (Fin 3) ℝ :=
  Matrix.of fun H idx ↦
    if hH : H.Nonempty then
      ![((Fintype.card V - (susceptibleSet hH.choose).card : ℕ) : ℝ),
        ((susceptibleSet hH.choose).card : ℝ),
        ((totalSusceptibleInfectedNeighbors G hH.choose : ℕ) : ℝ)] idx
    else 0

/-- Linear holding-class departure-rate identity
`(contactFeatureMatrix G *ᵥ ![μ, β, δ]) H = holdingClassRate (contactProcessGenerator G μ β δ) H`
for every holding class `H`. -/
theorem contactFeatureMatrix_mulVec_eq_holdingClassRate {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ β δ : ℝ}
    (hμ : 0 ≤ μ) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    {H : Finset (Config V)} (hH : H ∈ holdingClasses (contactProcessGenerator G μ β δ)) :
    (contactFeatureMatrix G *ᵥ ![μ, β, δ]) H =
      holdingClassRate (contactProcessGenerator G μ β δ) H := by
  let Q := contactProcessGenerator G μ β δ
  have hQ : Q.IsMarkovGenerator := contactProcessGenerator_isMarkovGenerator G hμ hβ hδ
  rcases (mem_holdingClasses_iff Q H).mp hH with ⟨x₀, rfl⟩
  have hne : (holdingClass Q x₀).Nonempty := holdingClass_nonempty Q x₀
  have hrate : holdingClassRate Q (holdingClass Q x₀) =
      Matrix.departureRate Q hne.choose := by
    refine holdingClassRate_eq_departureRate hQ (fun i hi j hj ↦ ?_) hne.choose_spec
    exact ((mem_holdingClass_iff Q x₀ i).mp hi).symm.trans ((mem_holdingClass_iff Q x₀ j).mp hj)
  rw [hrate, contactProcessGenerator_departureRate]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, contactFeatureMatrix, dite_eq_left hne]

/-- The contact process generator satisfies `HasLinearHoldingRates` with respect to
`contactFeatureMatrix G` and `θ = ![μ, β, δ]`. -/
theorem contactProcess_hasLinearHoldingRates {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ β δ : ℝ}
    (hμ : 0 ≤ μ) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) :
    HasLinearHoldingRates (contactProcessGenerator G μ β δ)
      (contactFeatureMatrix G) ![μ, β, δ] :=
  hasLinearHoldingRates_iff _ _ _ |>.mpr fun _ hH ↦
    contactFeatureMatrix_mulVec_eq_holdingClassRate G hμ hβ hδ hH

end Generator

/-! ### 3. Holding-Class Characterization and Upper Bounds -/

section Bounds

/-- Sufficiency of the contact-process invariants: configurations sharing the
same susceptible-node count and the same total infected-neighbor count
across susceptible nodes belong to the same holding class. -/
theorem contactProcess_sameHoldingClass_of_invariants {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ β δ : ℝ) {x x' : Config V}
    (hs : (susceptibleSet x).card = (susceptibleSet x').card)
    (hm : totalSusceptibleInfectedNeighbors G x = totalSusceptibleInfectedNeighbors G x') :
    (holdingSetoid (contactProcessGenerator G μ β δ)).r x x' := by
  rw [holdingSetoid_iff, contactProcessGenerator_apply_diag, contactProcessGenerator_apply_diag,
    ← Matrix.departureRate_def, ← Matrix.departureRate_def,
    contactProcessGenerator_departureRate, contactProcessGenerator_departureRate, hs, hm]

/-- Full equivalence of the contact-process holding-class characterization
under parameter nondegeneracy: when `(ds : ℝ) * (β - μ) + (dm : ℝ) * δ = 0` has only the trivial
integer solution `ds = dm = 0`, two configurations lie in the same holding class if and only if they
have the same susceptible count and total susceptible-infected neighbor count. -/
theorem contactProcess_sameHoldingClass_iff_of_nondegenerate {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ β δ : ℝ}
    (hnd : ∀ (ds dm : ℤ), (ds : ℝ) * (β - μ) + (dm : ℝ) * δ = 0 → ds = 0 ∧ dm = 0)
    (x x' : Config V) :
    (holdingSetoid (contactProcessGenerator G μ β δ)).r x x' ↔
      (susceptibleSet x).card = (susceptibleSet x').card ∧
        totalSusceptibleInfectedNeighbors G x = totalSusceptibleInfectedNeighbors G x' := by
  refine ⟨fun hr ↦ ?_, fun h ↦ contactProcess_sameHoldingClass_of_invariants G μ β δ h.1 h.2⟩
  rw [holdingSetoid_iff, contactProcessGenerator_apply_diag, contactProcessGenerator_apply_diag,
    ← Matrix.departureRate_def, ← Matrix.departureRate_def, neg_inj,
    contactProcessGenerator_departureRate, contactProcessGenerator_departureRate] at hr
  have hs_le : (susceptibleSet x).card ≤ Fintype.card V := card_susceptibleSet_le x
  have hs'_le : (susceptibleSet x').card ≤ Fintype.card V := card_susceptibleSet_le x'
  rw [Nat.cast_sub hs_le, Nat.cast_sub hs'_le] at hr
  have hlin : (((susceptibleSet x).card : ℤ) - ((susceptibleSet x').card : ℤ) : ℤ) * (β - μ) +
      (((totalSusceptibleInfectedNeighbors G x : ℤ) -
        (totalSusceptibleInfectedNeighbors G x' : ℤ) : ℤ) : ℝ) * δ = 0 := by
    push_cast
    linear_combination hr
  have ⟨hds, hdm⟩ := hnd
    (((susceptibleSet x).card : ℤ) - ((susceptibleSet x').card : ℤ))
    (((totalSusceptibleInfectedNeighbors G x : ℤ) -
      (totalSusceptibleInfectedNeighbors G x' : ℤ))) hlin
  exact ⟨by omega, by omega⟩

/-- Counterexample showing that the forward implication of the holding-class characterization
can fail without parameter nondegeneracy: on the 3-vertex path `0 — 1 — 2` with
`(μ, β, δ) = (2, 3, 1)`, configurations `![true, false, true]` and `![false, false, false]` have
equal departure rate `9` (hence lie in the same holding class) despite having `1 ≠ 3` susceptible
nodes. -/
theorem contactProcess_sameHoldingClass_not_iff_unconditional :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj) (μ β δ : ℝ) (x x' : Config (Fin 3)),
      0 ≤ μ ∧ 0 ≤ β ∧ 0 ≤ δ ∧
      (holdingSetoid (contactProcessGenerator G μ β δ)).r x x' ∧
      (susceptibleSet x).card ≠ (susceptibleSet x').card := by
  let G : SimpleGraph (Fin 3) :=
    SimpleGraph.fromEdgeSet {s((0 : Fin 3), (1 : Fin 3)), s((1 : Fin 3), (2 : Fin 3))}
  classical
  refine ⟨G, inferInstance, 2, 3, 1, ![true, false, true], ![false, false, false],
    by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [holdingSetoid_iff, contactProcessGenerator_apply_diag, contactProcessGenerator_apply_diag,
      ← Matrix.departureRate_def, ← Matrix.departureRate_def,
      contactProcessGenerator_departureRate, contactProcessGenerator_departureRate]
    have hs1 : (susceptibleSet (![true, false, true] : Config (Fin 3))).card = 1 := by decide
    have hs2 : (susceptibleSet (![false, false, false] : Config (Fin 3))).card = 3 := by decide
    have hm1 : totalSusceptibleInfectedNeighbors G ![true, false, true] = 2 := by decide
    have hm2 : totalSusceptibleInfectedNeighbors G ![false, false, false] = 0 := by decide
    rw [hs1, hs2, hm1, hm2]
    norm_num
  · decide

private lemma six_mul_sum_range_mul_sub_add_one (N : ℕ) :
    6 * ∑ s ∈ Finset.range (N + 1), (s * (N - s) + 1) = (N + 1) * (N ^ 2 - N + 6) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, mul_zero, zero_add]
    have hsplit : ∑ s ∈ Finset.range (N + 1), (s * (N + 1 - s) + 1) =
        (∑ s ∈ Finset.range (N + 1), (s * (N - s) + 1)) + ∑ s ∈ Finset.range (N + 1), s := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsN : s ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hsub : N + 1 - s = (N - s) + 1 := by omega
      rw [hsub]
      ring
    rw [hsplit]
    have hid : (∑ s ∈ Finset.range (N + 1), s) * 2 = (N + 1) * N := by
      simpa using Finset.sum_range_id_mul_two (N + 1)
    have hN : N ≤ N ^ 2 := Nat.le_self_pow (by decide) N
    have hN1 : N + 1 ≤ (N + 1) ^ 2 := Nat.le_self_pow (by decide) (N + 1)
    zify [hN, hN1] at ih hid ⊢
    linear_combination ih + 3 * hid

private lemma card_image_pair_le_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (bound : ℕ → ℕ)
    (hbound : ∀ x : Config V,
      totalSusceptibleInfectedNeighbors G x ≤ bound (susceptibleSet x).card) :
    (Finset.univ.image fun x : Config V ↦
      ((susceptibleSet x).card, totalSusceptibleInfectedNeighbors G x)).card ≤
      ∑ s ∈ Finset.range (Fintype.card V + 1), (bound s + 1) := by
  let box : Finset (ℕ × ℕ) :=
    (Finset.range (Fintype.card V + 1)).biUnion fun s ↦
      (Finset.range (bound s + 1)).image fun m ↦ (s, m)
  have hsub : (Finset.univ.image fun x : Config V ↦
      ((susceptibleSet x).card, totalSusceptibleInfectedNeighbors G x)) ⊆ box := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨(susceptibleSet x).card, ?_, ?_⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (card_susceptibleSet_le x))
    · exact Finset.mem_image.mpr ⟨totalSusceptibleInfectedNeighbors G x,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound x)), rfl⟩
  have hbox_card : box.card = ∑ s ∈ Finset.range (Fintype.card V + 1), (bound s + 1) := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Finset.card_range]
    · intro s₁ _ s₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨m₁, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨m₂, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  exact (Finset.card_le_card hsub).trans_eq hbox_card

/-- Cleared-denominator cubic upper bound `6 K ≤ (N + 1)(N^2 - N + 6)` on the number of holding
classes of the contact process. -/
theorem six_mul_contactProcess_numHoldingClasses_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ β δ : ℝ}
    (hμ : 0 ≤ μ) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) :
    6 * numHoldingClasses (contactProcessGenerator G μ β δ) ≤
      (Fintype.card V + 1) * (Fintype.card V ^ 2 - Fintype.card V + 6) := by
  have hQ := contactProcessGenerator_isMarkovGenerator G hμ hβ hδ
  let f : Config V → ℕ × ℕ := fun x ↦
    ((susceptibleSet x).card, totalSusceptibleInfectedNeighbors G x)
  have hfac := numHoldingClasses_le_card_image_of_factor hQ f fun x x' hEq ↦ by
    have hpair := Prod.mk.inj hEq
    rw [contactProcessGenerator_departureRate, contactProcessGenerator_departureRate,
      hpair.1, hpair.2]
  have hcard := card_image_pair_le_sum G (fun s ↦ s * (Fintype.card V - s))
    (totalSusceptibleInfectedNeighbors_le G)
  have hle : numHoldingClasses (contactProcessGenerator G μ β δ) ≤
      ∑ s ∈ Finset.range (Fintype.card V + 1), (s * (Fintype.card V - s) + 1) :=
    hfac.trans hcard
  calc
    6 * numHoldingClasses (contactProcessGenerator G μ β δ)
      ≤ 6 * ∑ s ∈ Finset.range (Fintype.card V + 1), (s * (Fintype.card V - s) + 1) :=
        Nat.mul_le_mul_left 6 hle
    _ = (Fintype.card V + 1) * (Fintype.card V ^ 2 - Fintype.card V + 6) :=
        six_mul_sum_range_mul_sub_add_one (Fintype.card V)

/-- Cubic upper bound: on any contact network with `N = |V|` vertices, the
number of holding classes of the contact process satisfies `K ≤ (N + 1)(N^2 - N + 6) / 6`. -/
theorem contactProcess_numHoldingClasses_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ β δ : ℝ}
    (hμ : 0 ≤ μ) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) :
    numHoldingClasses (contactProcessGenerator G μ β δ) ≤
      (Fintype.card V + 1) * (Fintype.card V ^ 2 - Fintype.card V + 6) / 6 := by
  have h6 := six_mul_contactProcess_numHoldingClasses_le G hμ hβ hδ
  omega

/-- Degree-bounded refinement, first inequality: if every vertex of `G`
has degree at most `dmax`, then `K ≤ ∑_{s=0}^N (s min(N - s, dmax) + 1)`. -/
theorem contactProcess_numHoldingClasses_le_of_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {dmax : ℕ} (hdeg : ∀ v : V, G.degree v ≤ dmax)
    {μ β δ : ℝ} (hμ : 0 ≤ μ) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) :
    numHoldingClasses (contactProcessGenerator G μ β δ) ≤
      ∑ s ∈ Finset.range (Fintype.card V + 1), (s * min (Fintype.card V - s) dmax + 1) := by
  have hQ := contactProcessGenerator_isMarkovGenerator G hμ hβ hδ
  let f : Config V → ℕ × ℕ := fun x ↦
    ((susceptibleSet x).card, totalSusceptibleInfectedNeighbors G x)
  have hfac := numHoldingClasses_le_card_image_of_factor hQ f fun x x' hEq ↦ by
    have hpair := Prod.mk.inj hEq
    rw [contactProcessGenerator_departureRate, contactProcessGenerator_departureRate,
      hpair.1, hpair.2]
  have hcard := card_image_pair_le_sum G (fun s ↦ s * min (Fintype.card V - s) dmax)
    (totalSusceptibleInfectedNeighbors_le_degree G hdeg)
  exact hfac.trans hcard

/-- Degree-bounded refinement, second inequality: the degree-bounded
upper bound is at most the general cubic upper bound `(N + 1)(N^2 - N + 6) / 6`. -/
theorem degreeBounded_holdingClass_bound_le (N dmax : ℕ) :
    ∑ s ∈ Finset.range (N + 1), (s * min (N - s) dmax + 1) ≤
      (N + 1) * (N ^ 2 - N + 6) / 6 := by
  have hsum : ∑ s ∈ Finset.range (N + 1), (s * min (N - s) dmax + 1) ≤
      ∑ s ∈ Finset.range (N + 1), (s * (N - s) + 1) := by
    refine Finset.sum_le_sum fun s _ ↦ ?_
    exact Nat.add_le_add_right (Nat.mul_le_mul_left s (Nat.min_le_left _ _)) 1
  have h6 := six_mul_sum_range_mul_sub_add_one N
  omega

end Bounds

/-! ### 4. Complete Contact Network -/

section CompleteGraph

/-- On the complete graph `⊤ : SimpleGraph V`, every susceptible vertex is adjacent to all
`N - |S(x)|` infected vertices, so `∑_{k ∈ S(x)} m_k = |S(x)| (N - |S(x)|)`. -/
theorem totalSusceptibleInfectedNeighbors_top {V : Type*} [Fintype V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] (x : Config V) :
    totalSusceptibleInfectedNeighbors (⊤ : SimpleGraph V) x =
      (susceptibleSet x).card * (Fintype.card V - (susceptibleSet x).card) := by
  unfold totalSusceptibleInfectedNeighbors
  have hterm : ∀ k ∈ susceptibleSet x,
      infectedNeighborCount (⊤ : SimpleGraph V) x k =
        Fintype.card V - (susceptibleSet x).card := by
    intro k hk
    have hk_false : x k = false := (mem_susceptibleSet_iff x k).mp hk
    rw [← card_infected_eq_sub]
    unfold infectedNeighborCount
    congr 1
    ext i
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj, ne_eq,
      Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hi hki
    subst hki
    rw [hk_false] at hi
    cases hi
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

/-- Unconditional upper bound on complete graphs: on `⊤ : SimpleGraph V`, the contact process has
at most `N + 1` holding classes. -/
theorem contactProcess_numHoldingClasses_top_le {V : Type*} [Fintype V] [DecidableEq V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] {μ β δ : ℝ}
    (hμ : 0 ≤ μ) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) :
    numHoldingClasses (contactProcessGenerator (⊤ : SimpleGraph V) μ β δ) ≤
      Fintype.card V + 1 := by
  have hQ := contactProcessGenerator_isMarkovGenerator (⊤ : SimpleGraph V) hμ hβ hδ
  have hfac := numHoldingClasses_le_card_image_of_factor hQ
    (fun x : Config V ↦ (susceptibleSet x).card) fun x x' hEq ↦ by
      rw [contactProcessGenerator_departureRate, contactProcessGenerator_departureRate,
        totalSusceptibleInfectedNeighbors_top, totalSusceptibleInfectedNeighbors_top, hEq]
  have hsub : (Finset.univ.image fun x : Config V ↦ (susceptibleSet x).card) ⊆
      Finset.range (Fintype.card V + 1) := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨x, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (card_susceptibleSet_le x))
  exact hfac.trans ((Finset.card_le_card hsub).trans_eq (Finset.card_range _))

/-- Exact complete-graph characterization: on `⊤ : SimpleGraph V`, the number of holding classes
equals `N + 1` if and only if the `N + 1` level departure rates
`s ↦ (N - s) μ + s β + s (N - s) δ` (`0 ≤ s ≤ N`) are pairwise distinct. -/
theorem contactProcess_numHoldingClasses_top_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] {μ β δ : ℝ}
    (hμ : 0 ≤ μ) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) :
    numHoldingClasses (contactProcessGenerator (⊤ : SimpleGraph V) μ β δ) =
        Fintype.card V + 1 ↔
      Set.InjOn (fun s : ℕ ↦
        ((Fintype.card V - s : ℕ) : ℝ) * μ + (s : ℝ) * β +
          ((s * (Fintype.card V - s) : ℕ) : ℝ) * δ)
        (Finset.range (Fintype.card V + 1)) := by
  have hQ := contactProcessGenerator_isMarkovGenerator (⊤ : SimpleGraph V) hμ hβ hδ
  rw [numHoldingClasses_eq_card_image_departureRate hQ]
  classical
  let φ : ℕ → ℝ := fun s ↦
    ((Fintype.card V - s : ℕ) : ℝ) * μ + (s : ℝ) * β +
      ((s * (Fintype.card V - s) : ℕ) : ℝ) * δ
  have h_susc_img : (Finset.univ.image fun x : Config V ↦ (susceptibleSet x).card) =
      Finset.range (Fintype.card V + 1) := by
    ext s
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ Nat.lt_succ_of_le (card_susceptibleSet_le x), fun hs ↦ ?_⟩
    have hs_le : s ≤ (Finset.univ : Finset V).card := by
      rw [Finset.card_univ]
      exact Nat.lt_succ_iff.mp hs
    rcases Finset.exists_subset_card_eq hs_le with ⟨S, _, hScard⟩
    refine ⟨fun v ↦ if v ∈ S then false else true, ?_⟩
    have hset : susceptibleSet (fun v ↦ if v ∈ S then false else true) = S := by
      ext v
      simp only [mem_susceptibleSet_iff]
      split_ifs with hv <;> simp [hv]
    rw [hset, hScard]
  have h_dep_img :
      (Finset.univ.image
        (Matrix.departureRate (contactProcessGenerator (⊤ : SimpleGraph V) μ β δ))) =
        (Finset.range (Fintype.card V + 1)).image φ := by
    rw [← h_susc_img, Finset.image_image]
    refine Finset.image_congr fun x _ ↦ ?_
    change Matrix.departureRate (contactProcessGenerator (⊤ : SimpleGraph V) μ β δ) x =
      φ (susceptibleSet x).card
    rw [contactProcessGenerator_departureRate, totalSusceptibleInfectedNeighbors_top]
  rw [h_dep_img]
  have hcard : ((Finset.range (Fintype.card V + 1)).image φ).card =
      (Finset.range (Fintype.card V + 1)).card ↔
        Set.InjOn φ (Finset.range (Fintype.card V + 1)) :=
    Finset.card_image_iff
  rw [Finset.card_range] at hcard
  exact hcard

end CompleteGraph

end Papers.arxiv_2303_08323
