module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mykola Semenyakin, Yevheniia Cheipesh, and
   Yaroslav Herasymenko, "Classifying fermionic states via many-body correlation measures",
   arXiv:2309.07956v3, https://arxiv.org/abs/2309.07956v3, DOI:
   https://doi.org/10.22331/q-2025-04-15-1705, Quantum 9, 1705 (2025). Original paper copyright
   (c) 2025 Mykola Semenyakin, Yevheniia Cheipesh, and Yaroslav Herasymenko, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of CC BY 4.0 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2309_07956.GeneratingFunctionSeries
public import Papers.arxiv_2309_07956.WickRecursion
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Fin

/-!
# Pair Partitions, Cumulant-Like Amplitude Expansion, and Generalized Wick's Rule

This module formalizes pair partitions $\mathrm{Part}(P, Q)$ and $k$-bounded pair partitions
$\mathrm{Part}_k(P, Q)$, partition multiplicity vectors $\mathbf{m}(\mathcal{R})$, the general
cumulant-like amplitude expansion for arbitrary $n$-particle states $\ket{v} \in \mathcal{H}_n$,
and the $\mathcal{G}_k$-truncated generalized Wick's rule from *Classifying fermionic states via
many-body correlation measures* (`arXiv:2309.07956v3`). All results are proved under standard Lean
axioms.

## Main declarations

* `IsPairPartition`, `pairPartitions`, `boundedPairPartitions`, `mem_pairPartitions`,
  `mem_boundedPairPartitions`, `pairPartitions_empty`, `pairPartitions_card_one`,
  `pairPartitions_eq_empty_of_card_ne`: pair partitions $\mathrm{Part}(P, Q)$ and bounded pair
  partitions $\mathrm{Part}_k(P, Q)$.
* `partitionMultiplicity`, `multiplicityNorm_partitionMultiplicity`,
  `multiplicityWeight_partitionMultiplicity`, `partitionMultiplicity_union`,
  `wickCoeffNu_cast_invariance`, `card_powerset_filter_partitionMultiplicity`: multiplicity
  vectors $\mathbf{m}(\mathcal{R})$, zero-extension invariance of $\nu$, and fiberwise subset
  counting $\prod_{k'=1}^K \binom{m_{k'}}{m'_{k'}}$.
* `general_wick_cumulant_expansion_unrestricted`, `general_wick_cumulant_expansion_of_le`,
  `general_wick_cumulant_expansion`: general cumulant-like amplitude decomposition over
  $\mathrm{Part}(P, Q)$ both for arbitrary states $\ket{v} \in \mathcal{H}$ (with $|P'| = |Q'|$
  connected amplitudes) and for $n$-particle states $\ket{v} \in \mathcal{H}_n$.
* `wick_cumulant_decomposition`, `wick_cumulant_decomposition_initialModes`: generalized Wick's
  rule over $\mathrm{Part}_k(P, Q)$ for $\ket{v} \in \mathcal{G}_k$.
* `slater_wick_cumulant_decomposition`, `boundedPairPartitions_one_eq_det`,
  `slater_wick_det_of_cumulant`, `slaterWitnessOrdered_cumulant_nonvacuous`: specialization at
  $k = 1$ recovering Slater factorization into single-particle excitations, determinant
  equivalence, and normalized non-basis non-vacuity witness.

## Source correspondence

* Appendix H (`\label{app:cumulant_exp}`, lines 832–837): `IsPairPartition`, `pairPartitions`,
  `boundedPairPartitions`, `partitionMultiplicity`, `multiplicityNorm_partitionMultiplicity`,
  `multiplicityWeight_partitionMultiplicity`.
* Appendix H Theorem 2 (`\label{thm:thm_corr_decomposition}`, lines 841–892):
  `general_wick_cumulant_expansion_unrestricted`, `general_wick_cumulant_expansion`,
  `wick_cumulant_decomposition`, `wick_cumulant_decomposition_initialModes`,
  `slater_wick_cumulant_decomposition`, `boundedPairPartitions_one_eq_det`,
  `slater_wick_det_of_cumulant`.
-/

public section

namespace Papers.arxiv_2309_07956

open scoped BigOperators

/-! ### 1. Pair partitions $\mathrm{Part}(P, Q)$ and $k$-bounded pair partitions -/

section PairPartitions

/-- Predicate that a finite set `R` of subset pairs `(P', Q')` forms a pair partition of `(P, Q)`:
every block is nonempty, has matched cardinalities `|P'| = |Q'|`, has pairwise disjoint first and
second projections, and covers `P` and `Q` respectively. -/
def IsPairPartition {ι : Type*} [DecidableEq ι] (P Q : Finset ι)
    (R : Finset (Finset ι × Finset ι)) : Prop :=
  (∀ p ∈ R, 0 < p.1.card) ∧
  (∀ p ∈ R, p.1.card = p.2.card) ∧
  (R : Set (Finset ι × Finset ι)).PairwiseDisjoint Prod.fst ∧
  (R : Set (Finset ι × Finset ι)).PairwiseDisjoint Prod.snd ∧
  R.biUnion Prod.fst = P ∧
  R.biUnion Prod.snd = Q

theorem isPairPartition_def {ι : Type*} [DecidableEq ι] (P Q : Finset ι)
    (R : Finset (Finset ι × Finset ι)) :
    IsPairPartition P Q R ↔
      (∀ p ∈ R, 0 < p.1.card) ∧ (∀ p ∈ R, p.1.card = p.2.card) ∧
      (R : Set (Finset ι × Finset ι)).PairwiseDisjoint Prod.fst ∧
      (R : Set (Finset ι × Finset ι)).PairwiseDisjoint Prod.snd ∧
      R.biUnion Prod.fst = P ∧ R.biUnion Prod.snd = Q := Iff.rfl

/-- Finite set $\mathrm{Part}(P, Q)$ of all pair partitions of $(P, Q)$. -/
noncomputable def pairPartitions {ι : Type*} [DecidableEq ι] (P Q : Finset ι) :
    Finset (Finset (Finset ι × Finset ι)) := by
  classical
  exact (P.powerset ×ˢ Q.powerset).powerset.filter (IsPairPartition P Q)

theorem pairPartitions_def {ι : Type*} [DecidableEq ι] (P Q : Finset ι) :
    pairPartitions P Q =
      have := Classical.decPred (IsPairPartition P Q)
      (P.powerset ×ˢ Q.powerset).powerset.filter (IsPairPartition P Q) := by
  rw [pairPartitions]

/-- Finite set $\mathrm{Part}_k(P, Q)$ of pair partitions of $(P, Q)$ whose blocks all have
cardinality at most $k$. -/
noncomputable def boundedPairPartitions {ι : Type*} [DecidableEq ι] (k : ℕ) (P Q : Finset ι) :
    Finset (Finset (Finset ι × Finset ι)) :=
  (pairPartitions P Q).filter (fun R ↦ ∀ p ∈ R, p.1.card ≤ k)

theorem boundedPairPartitions_def {ι : Type*} [DecidableEq ι] (k : ℕ) (P Q : Finset ι) :
    boundedPairPartitions k P Q =
      (pairPartitions P Q).filter (fun R ↦ ∀ p ∈ R, p.1.card ≤ k) := by
  rw [boundedPairPartitions]

@[simp, grind =] theorem mem_pairPartitions {ι : Type*} [DecidableEq ι] {P Q : Finset ι}
    {R : Finset (Finset ι × Finset ι)} :
    R ∈ pairPartitions P Q ↔ IsPairPartition P Q R := by
  classical
  rw [pairPartitions_def]
  simp only [Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  intro ⟨_, _, _, _, hP, hQ⟩ p hp
  exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (hP ▸ Finset.subset_biUnion_of_mem _ hp),
    Finset.mem_powerset.mpr (hQ ▸ Finset.subset_biUnion_of_mem _ hp)⟩

@[simp, grind =] theorem mem_boundedPairPartitions {ι : Type*} [DecidableEq ι] {k : ℕ}
    {P Q : Finset ι} {R : Finset (Finset ι × Finset ι)} :
    R ∈ boundedPairPartitions k P Q ↔ IsPairPartition P Q R ∧ ∀ p ∈ R, p.1.card ≤ k := by
  rw [boundedPairPartitions_def, Finset.mem_filter, mem_pairPartitions]

theorem boundedPairPartitions_subset_pairPartitions {ι : Type*} [DecidableEq ι] (k : ℕ)
    (P Q : Finset ι) : boundedPairPartitions k P Q ⊆ pairPartitions P Q :=
  Finset.filter_subset _ _

theorem boundedPairPartitions_mono {ι : Type*} [DecidableEq ι] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (P Q : Finset ι) : boundedPairPartitions k₁ P Q ⊆ boundedPairPartitions k₂ P Q :=
  fun _ hR ↦ let ⟨hp, hb⟩ := mem_boundedPairPartitions.mp hR
    mem_boundedPairPartitions.mpr ⟨hp, fun p hpR ↦ (hb p hpR).trans hk⟩

theorem IsPairPartition.subset_fst {ι : Type*} [DecidableEq ι] {P Q : Finset ι}
    {R : Finset (Finset ι × Finset ι)} (hR : IsPairPartition P Q R) {p : Finset ι × Finset ι}
    (hp : p ∈ R) : p.1 ⊆ P := hR.2.2.2.2.1 ▸ Finset.subset_biUnion_of_mem Prod.fst hp

theorem IsPairPartition.subset_snd {ι : Type*} [DecidableEq ι] {P Q : Finset ι}
    {R : Finset (Finset ι × Finset ι)} (hR : IsPairPartition P Q R) {p : Finset ι × Finset ι}
    (hp : p ∈ R) : p.2 ⊆ Q := hR.2.2.2.2.2 ▸ Finset.subset_biUnion_of_mem Prod.snd hp

theorem IsPairPartition.card_fst_le {ι : Type*} [DecidableEq ι] {P Q : Finset ι}
    {R : Finset (Finset ι × Finset ι)} (hR : IsPairPartition P Q R) {p : Finset ι × Finset ι}
    (hp : p ∈ R) : p.1.card ≤ P.card := Finset.card_le_card (hR.subset_fst hp)

theorem pairPartitions_eq_boundedPairPartitions {ι : Type*} [DecidableEq ι] {K : ℕ}
    {P Q : Finset ι} (hK : P.card ≤ K) : boundedPairPartitions K P Q = pairPartitions P Q := by
  ext R; simp only [mem_boundedPairPartitions, mem_pairPartitions, and_iff_left_iff_imp]
  exact fun hR p hp ↦ (hR.card_fst_le hp).trans hK

theorem IsPairPartition.card_eq {ι : Type*} [DecidableEq ι] {P Q : Finset ι}
    {R : Finset (Finset ι × Finset ι)} (hR : IsPairPartition P Q R) : P.card = Q.card := by
  rcases hR with ⟨_, hcard, hd₁, hd₂, hP, hQ⟩
  rw [← hP, ← hQ, Finset.card_biUnion hd₁, Finset.card_biUnion hd₂]
  exact Finset.sum_congr rfl fun p hp ↦ hcard p hp

/-- When `|P| ≠ |Q|`, there are no pair partitions of `(P, Q)`. -/
theorem pairPartitions_eq_empty_of_card_ne {ι : Type*} [DecidableEq ι] {P Q : Finset ι}
    (hne : P.card ≠ Q.card) : pairPartitions P Q = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hR ↦ hne (mem_pairPartitions.mp hR).card_eq

/-- For empty sets, $\mathrm{Part}(\varnothing, \varnothing) = \{\varnothing\}$. -/
@[simp] theorem pairPartitions_empty {ι : Type*} [DecidableEq ι] :
    pairPartitions (∅ : Finset ι) ∅ = {∅} := by
  ext R; simp only [mem_pairPartitions, Finset.mem_singleton]
  refine ⟨fun hR ↦ Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_, fun h ↦ ?_⟩
  · have hpos := hR.1 p hp; simp [Finset.subset_empty.mp (hR.subset_fst hp)] at hpos
  · subst h; simp [IsPairPartition]

@[simp] theorem boundedPairPartitions_empty {ι : Type*} [DecidableEq ι] (k : ℕ) :
    boundedPairPartitions k (∅ : Finset ι) ∅ = {∅} := by
  rw [pairPartitions_eq_boundedPairPartitions (Nat.zero_le k), pairPartitions_empty]

/-- For singletons $P = \{p\}$ and $Q = \{q\}$,
$\mathrm{Part}(\{p\}, \{q\}) = \{\{(\{p\}, \{q\})\}\}$. -/
theorem pairPartitions_singleton {ι : Type*} [DecidableEq ι] (p q : ι) :
    pairPartitions ({p} : Finset ι) {q} = {{({p}, {q})}} := by
  ext R; simp only [mem_pairPartitions, Finset.mem_singleton]
  refine ⟨fun hR ↦ ?_, fun h ↦ by subst h; simp [IsPairPartition]⟩
  have hne : R.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hU := hR.2.2.2.2.1; rw [hempty, Finset.biUnion_empty] at hU
    exact Finset.singleton_ne_empty p hU.symm
  have hmem_eq : ∀ y ∈ R, y = ({p}, {q}) := fun y hy ↦ by
    have hy1_pos := hR.1 y hy; have hy2_pos := hR.2.1 y hy ▸ hy1_pos
    have hy1 : y.1 = {p} := (Finset.subset_singleton_iff.mp (hR.subset_fst hy)).resolve_left
      fun h0 ↦ by simp [h0] at hy1_pos
    have hy2 : y.2 = {q} := (Finset.subset_singleton_iff.mp (hR.subset_snd hy)).resolve_left
      fun h0 ↦ by simp [h0] at hy2_pos
    exact Prod.ext hy1 hy2
  rcases hne with ⟨x, hx⟩
  ext y; simp only [Finset.mem_singleton]
  exact ⟨hmem_eq y, fun hy ↦ hy ▸ hmem_eq x hx ▸ hx⟩

/-- For any sets `P, Q` of cardinality `1`, `pairPartitions P Q = {{(P, Q)}}`. -/
theorem pairPartitions_card_one {ι : Type*} [DecidableEq ι] {P Q : Finset ι}
    (hP : P.card = 1) (hQ : Q.card = 1) : pairPartitions P Q = {{(P, Q)}} := by
  rcases Finset.card_eq_one.mp hP with ⟨p, rfl⟩
  rcases Finset.card_eq_one.mp hQ with ⟨q, rfl⟩
  exact pairPartitions_singleton p q

theorem singleton_mem_pairPartitions {ι : Type*} [DecidableEq ι] {P Q : Finset ι}
    (hpos : 0 < P.card) (hcard : P.card = Q.card) :
    ({(P, Q)} : Finset (Finset ι × Finset ι)) ∈ pairPartitions P Q :=
  mem_pairPartitions.mpr
    ⟨by simp [Finset.card_pos.mp hpos], by simp [hcard], by simp, by simp, by simp, by simp⟩

theorem IsPairPartition.subset_isPairPartition {ι : Type*} [DecidableEq ι] {P Q : Finset ι}
    {R R' : Finset (Finset ι × Finset ι)} (hR : IsPairPartition P Q R) (hsub : R' ⊆ R) :
    IsPairPartition (R'.biUnion Prod.fst) (R'.biUnion Prod.snd) R' :=
  ⟨fun p hp ↦ hR.1 p (hsub hp), fun p hp ↦ hR.2.1 p (hsub hp),
   hR.2.2.1.subset (Finset.coe_subset.mpr hsub), hR.2.2.2.1.subset (Finset.coe_subset.mpr hsub),
   rfl, rfl⟩

theorem IsPairPartition.union {ι : Type*} [DecidableEq ι] {P₁ Q₁ P₂ Q₂ : Finset ι}
    {R₁ R₂ : Finset (Finset ι × Finset ι)}
    (h₁ : IsPairPartition P₁ Q₁ R₁) (h₂ : IsPairPartition P₂ Q₂ R₂)
    (hdP : Disjoint P₁ P₂) (hdQ : Disjoint Q₁ Q₂) :
    IsPairPartition (P₁ ∪ P₂) (Q₁ ∪ Q₂) (R₁ ∪ R₂) ∧ Disjoint R₁ R₂ := by
  have hdR : Disjoint R₁ R₂ := Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
    let ⟨x, hx⟩ := Finset.card_pos.mp (h₁.1 p hp₁)
    Finset.disjoint_left.mp hdP (h₁.subset_fst hp₁ hx) (h₂.subset_fst hp₂ hx)
  refine ⟨⟨fun p hp ↦ (Finset.mem_union.mp hp).elim (h₁.1 p) (h₂.1 p),
    fun p hp ↦ (Finset.mem_union.mp hp).elim (h₁.2.1 p) (h₂.2.1 p), ?_, ?_,
    by rw [Finset.union_biUnion, h₁.2.2.2.2.1, h₂.2.2.2.2.1],
    by rw [Finset.union_biUnion, h₁.2.2.2.2.2, h₂.2.2.2.2.2]⟩, hdR⟩
  · intro p hp q hq hpq
    rcases Finset.mem_union.mp hp with hp₁ | hp₂ <;> rcases Finset.mem_union.mp hq with hq₁ | hq₂
    · exact h₁.2.2.1 hp₁ hq₁ hpq
    · exact Disjoint.mono (h₁.subset_fst hp₁) (h₂.subset_fst hq₂) hdP
    · exact Disjoint.mono (h₂.subset_fst hp₂) (h₁.subset_fst hq₁) hdP.symm
    · exact h₂.2.2.1 hp₂ hq₂ hpq
  · intro p hp q hq hpq
    rcases Finset.mem_union.mp hp with hp₁ | hp₂ <;> rcases Finset.mem_union.mp hq with hq₁ | hq₂
    · exact h₁.2.2.2.1 hp₁ hq₁ hpq
    · exact Disjoint.mono (h₁.subset_snd hp₁) (h₂.subset_snd hq₂) hdQ
    · exact Disjoint.mono (h₂.subset_snd hp₂) (h₁.subset_snd hq₁) hdQ.symm
    · exact h₂.2.2.2.1 hp₂ hq₂ hpq

end PairPartitions

/-! ### 2. Multiplicity vectors $\mathbf{m}(\mathcal{R})$, zero-extension, and subset counting -/

section PartitionMultiplicity

/-- Multiplicity vector $\mathbf{m}(\mathcal{R}) = (m_1, \dots, m_k)$ of a family `R` of subset
pairs, where `m_{k'}` counts pairs `p ∈ R` with `|p.1| = k'` (`k' = (i : ℕ) + 1`). -/
def partitionMultiplicity {ι : Type*} (k : ℕ) (R : Finset (Finset ι × Finset ι)) : Fin k → ℕ :=
  fun i ↦ (R.filter (fun p ↦ p.1.card = (i : ℕ) + 1)).card

theorem partitionMultiplicity_def {ι : Type*} (k : ℕ) (R : Finset (Finset ι × Finset ι)) :
    partitionMultiplicity k R =
      fun i : Fin k ↦ (R.filter (fun p ↦ p.1.card = (i : ℕ) + 1)).card := by
  ext i; rw [partitionMultiplicity]

@[simp] theorem partitionMultiplicity_apply {ι : Type*} (k : ℕ)
    (R : Finset (Finset ι × Finset ι)) (i : Fin k) :
    partitionMultiplicity k R i = (R.filter (fun p ↦ p.1.card = (i : ℕ) + 1)).card := by
  rw [partitionMultiplicity]

@[simp] theorem partitionMultiplicity_empty {ι : Type*} (k : ℕ) :
    partitionMultiplicity k (∅ : Finset (Finset ι × Finset ι)) = 0 := by ext i; simp

@[simp] theorem partitionMultiplicity_singleton {ι : Type*} (k : ℕ) (p : Finset ι × Finset ι)
    (hpos : 0 < p.1.card) (hle : p.1.card ≤ k) :
    partitionMultiplicity k ({p} : Finset (Finset ι × Finset ι)) =
      Pi.single ⟨p.1.card - 1, by omega⟩ 1 := by
  ext i; rw [partitionMultiplicity_apply]
  by_cases hi : i = ⟨p.1.card - 1, by omega⟩
  · subst hi; simp [Nat.sub_add_cancel hpos, Finset.filter_singleton]
  · rw [Pi.single_eq_of_ne hi]
    have hne : p.1.card ≠ (i : ℕ) + 1 := fun h ↦ hi (Fin.ext (by dsimp; omega))
    simp [Finset.filter_singleton, hne]

/-- Disjoint union additivity of `partitionMultiplicity`:
$\mathbf{m}(\mathcal{R}_1 \cup \mathcal{R}_2) = \mathbf{m}(\mathcal{R}_1) +
\mathbf{m}(\mathcal{R}_2)$ for disjoint $\mathcal{R}_1, \mathcal{R}_2$. -/
theorem partitionMultiplicity_union {ι : Type*} [DecidableEq ι] (k : ℕ)
    {R₁ R₂ : Finset (Finset ι × Finset ι)} (hd : Disjoint R₁ R₂) :
    partitionMultiplicity k (R₁ ∪ R₂) =
      partitionMultiplicity k R₁ + partitionMultiplicity k R₂ := by
  ext i
  rw [partitionMultiplicity_apply, Pi.add_apply, partitionMultiplicity_apply,
    partitionMultiplicity_apply, Finset.filter_union]
  exact Finset.card_union_of_disjoint
    (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd)

theorem partitionMultiplicity_sdiff {ι : Type*} [DecidableEq ι] (k : ℕ)
    {R R' : Finset (Finset ι × Finset ι)} (hsub : R' ⊆ R) :
    partitionMultiplicity k (R \ R') =
      partitionMultiplicity k R - partitionMultiplicity k R' := by
  have hd : Disjoint (R \ R') R' := Finset.sdiff_disjoint
  have hadd := partitionMultiplicity_union k hd
  rw [Finset.sdiff_union_of_subset hsub] at hadd
  ext i; have hi := congrFun hadd i; simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; omega

private lemma biUnion_fibers_eq_of_bounded {ι : Type*} [DecidableEq ι] {k : ℕ}
    {R : Finset (Finset ι × Finset ι)} (hpos : ∀ p ∈ R, 0 < p.1.card)
    (hb : ∀ p ∈ R, p.1.card ≤ k) :
    (Finset.univ : Finset (Fin k)).biUnion
        (fun i : Fin k ↦ R.filter (fun p ↦ p.1.card = (i : ℕ) + 1)) = R := by
  ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
  refine ⟨fun ⟨_, hp, _⟩ ↦ hp, fun hp ↦ ?_⟩
  have hp0 := hpos p hp; have hpk := hb p hp
  exact ⟨⟨p.1.card - 1, by omega⟩, hp, by dsimp; omega⟩

private lemma pairwiseDisjoint_fibers {ι : Type*} (k : ℕ) (R : Finset (Finset ι × Finset ι)) :
    ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fun i : Fin k ↦ R.filter (fun p ↦ p.1.card = (i : ℕ) + 1)) := by
  classical
  intro i _ j _ hij
  change Disjoint (R.filter (fun p ↦ p.1.card = (i : ℕ) + 1))
    (R.filter (fun p ↦ p.1.card = (j : ℕ) + 1))
  refine Finset.disjoint_left.mpr fun p hpi hpj ↦ hij (Fin.ext ?_)
  have hi := (Finset.mem_filter.mp hpi).2; have hj := (Finset.mem_filter.mp hpj).2; omega

/-- For $\mathcal{R} \in \mathrm{Part}_k(P, Q)$, $|\mathbf{m}(\mathcal{R})| = |\mathcal{R}|$. -/
theorem multiplicityNorm_partitionMultiplicity {ι : Type*} [DecidableEq ι] {k : ℕ}
    {P Q : Finset ι} {R : Finset (Finset ι × Finset ι)}
    (hR : R ∈ boundedPairPartitions k P Q) :
    multiplicityNorm (partitionMultiplicity k R) = R.card := by
  rcases mem_boundedPairPartitions.mp hR with ⟨hp, hb⟩
  rw [multiplicityNorm_def]; simp_rw [partitionMultiplicity_apply]
  rw [← Finset.card_biUnion (pairwiseDisjoint_fibers k R), biUnion_fibers_eq_of_bounded hp.1 hb]

/-- For any $\mathcal{R} \in \mathrm{Part}_k(P, Q)$,
$\mathbf{k} \cdot \mathbf{m}(\mathcal{R}) = |P|$. -/
theorem multiplicityWeight_partitionMultiplicity {ι : Type*} [DecidableEq ι] {k : ℕ}
    {P Q : Finset ι} {R : Finset (Finset ι × Finset ι)}
    (hR : R ∈ boundedPairPartitions k P Q) :
    multiplicityWeight (partitionMultiplicity k R) = P.card := by
  rcases mem_boundedPairPartitions.mp hR with ⟨hp, hb⟩
  rw [multiplicityWeight_def, ← hp.2.2.2.2.1, Finset.card_biUnion hp.2.2.1]
  conv_rhs =>
    rw [← biUnion_fibers_eq_of_bounded hp.1 hb, Finset.sum_biUnion (pairwiseDisjoint_fibers k R)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partitionMultiplicity_apply, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun p hp_mem ↦ (Finset.mem_filter.mp hp_mem).2.symm

/-- Zero-extension map on multiplicity vectors from `Fin k₁ → ℕ` to `Fin k₂ → ℕ`. -/
def zeroExtendMultiplicity (k₂ : ℕ) {k₁ : ℕ} (m : Fin k₁ → ℕ) : Fin k₂ → ℕ :=
  fun j ↦ if hj : (j : ℕ) < k₁ then m ⟨j, hj⟩ else 0

theorem zeroExtendMultiplicity_def (k₂ : ℕ) {k₁ : ℕ} (m : Fin k₁ → ℕ) :
    zeroExtendMultiplicity k₂ m =
      fun j : Fin k₂ ↦ if hj : (j : ℕ) < k₁ then m ⟨j, hj⟩ else 0 := by
  ext j; rw [zeroExtendMultiplicity]

@[simp] theorem zeroExtendMultiplicity_apply (k₂ : ℕ) {k₁ : ℕ} (m : Fin k₁ → ℕ) (j : Fin k₂) :
    zeroExtendMultiplicity k₂ m j = if hj : (j : ℕ) < k₁ then m ⟨j, hj⟩ else 0 := by
  rw [zeroExtendMultiplicity]

theorem partitionMultiplicity_eq_zeroExtend {ι : Type*} {k₁ k₂ : ℕ} (_hk : k₁ ≤ k₂)
    {R : Finset (Finset ι × Finset ι)} (hb : ∀ p ∈ R, p.1.card ≤ k₁) :
    partitionMultiplicity k₂ R = zeroExtendMultiplicity k₂ (partitionMultiplicity k₁ R) := by
  ext j; rw [partitionMultiplicity_apply, zeroExtendMultiplicity_apply]
  split_ifs with hj
  · rw [partitionMultiplicity_apply]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun p hp hc ↦ by have := hb p hp; omega

private lemma multiplicityNorm_zeroExtend {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (m : Fin k₁ → ℕ) :
    multiplicityNorm (zeroExtendMultiplicity k₂ m) = multiplicityNorm m := by
  rw [multiplicityNorm_def, multiplicityNorm_def]; symm
  refine Finset.sum_bij_ne_zero (fun (i : Fin k₁) _ _ ↦ Fin.castLE hk i)
    (fun _ _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ _ _ h ↦ (Fin.castLE_injective hk) h)
    (fun j _ hj0 ↦ ?_) (fun i _ _ ↦ by simp [zeroExtendMultiplicity_apply, i.isLt])
  have hj : (j : ℕ) < k₁ := by
    by_contra hnot; exact hj0 (by simp [zeroExtendMultiplicity_apply, hnot])
  exact ⟨⟨j, hj⟩, Finset.mem_univ _, by simpa [zeroExtendMultiplicity_apply, hj] using hj0, rfl⟩

private lemma multiplicityWeight_zeroExtend {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (m : Fin k₁ → ℕ) :
    multiplicityWeight (zeroExtendMultiplicity k₂ m) = multiplicityWeight m := by
  rw [multiplicityWeight_def, multiplicityWeight_def]; symm
  refine Finset.sum_bij_ne_zero (fun (i : Fin k₁) _ _ ↦ Fin.castLE hk i)
    (fun _ _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ _ _ h ↦ (Fin.castLE_injective hk) h)
    (fun j _ hj0 ↦ ?_) (fun i _ _ ↦ by simp [zeroExtendMultiplicity_apply, i.isLt])
  have hj : (j : ℕ) < k₁ := by
    by_contra hnot; exact hj0 (by simp [zeroExtendMultiplicity_apply, hnot])
  exact ⟨⟨j, hj⟩, Finset.mem_univ _, by simpa [zeroExtendMultiplicity_apply, hj] using hj0, rfl⟩

private lemma zeroExtendMultiplicity_sub (k₂ : ℕ) {k₁ : ℕ} (m m' : Fin k₁ → ℕ) :
    zeroExtendMultiplicity k₂ (m - m') =
      zeroExtendMultiplicity k₂ m - zeroExtendMultiplicity k₂ m' := by
  ext j; simp only [zeroExtendMultiplicity_apply, Pi.sub_apply]; split_ifs <;> simp

private lemma multiplicityBinom_zeroExtend {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (m m' : Fin k₁ → ℕ) :
    multiplicityBinom (zeroExtendMultiplicity k₂ m) (zeroExtendMultiplicity k₂ m') =
      multiplicityBinom m m' := by
  rw [multiplicityBinom_def, multiplicityBinom_def]; symm
  refine Finset.prod_bij_ne_one (fun (i : Fin k₁) _ _ ↦ Fin.castLE hk i)
    (fun _ _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ _ _ h ↦ (Fin.castLE_injective hk) h)
    (fun j _ hj1 ↦ ?_) (fun i _ _ ↦ by simp [zeroExtendMultiplicity_apply, i.isLt])
  have hj : (j : ℕ) < k₁ := by
    by_contra hnot; exact hj1 (by simp [zeroExtendMultiplicity_apply, hnot])
  exact ⟨⟨j, hj⟩, Finset.mem_univ _, by simpa [zeroExtendMultiplicity_apply, hj] using hj1, rfl⟩

private lemma zeroExtendMultiplicity_injective {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    Function.Injective (zeroExtendMultiplicity k₂ (k₁ := k₁)) :=
  fun _ _ heq ↦ funext fun i ↦ by
    simpa [zeroExtendMultiplicity_apply, i.isLt] using congrFun heq (Fin.castLE hk i)

/-- Invariance of `wickCoeffNu` under zero-extending a multiplicity vector from `Fin k₁` to
`Fin k₂` (`k₁ ≤ k₂`). -/
theorem wickCoeffNu_zeroExtend {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (m : Fin k₁ → ℕ) :
    wickCoeffNu (zeroExtendMultiplicity k₂ m) = wickCoeffNu m := by
  suffices h : ∀ n : ℕ, ∀ m : Fin k₁ → ℕ, multiplicityNorm m = n →
      wickCoeffNu (zeroExtendMultiplicity k₂ m) = wickCoeffNu m from
    h (multiplicityNorm m) m rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m hm; by_cases hn1 : n ≤ 1
    · rw [wickCoeffNu_of_norm_le_one (by rw [multiplicityNorm_zeroExtend hk, hm]; exact hn1),
        wickCoeffNu_of_norm_le_one (hm ▸ hn1)]
    · push Not at hn1
      rw [wickCoeffNu_of_one_lt_norm (by rw [multiplicityNorm_zeroExtend hk, hm]; exact hn1),
        wickCoeffNu_of_one_lt_norm (hm ▸ hn1)]
      symm
      refine Finset.sum_bij (fun m' _ ↦ zeroExtendMultiplicity k₂ m') ?_
        (fun _ _ _ _ heq ↦ zeroExtendMultiplicity_injective hk heq) ?_ ?_
      · intro m' hm'
        rcases mem_subMultiplicities.mp hm' with ⟨hle, hne0, hnem⟩
        refine mem_subMultiplicities.mpr ⟨fun j ↦ ?_, fun h0 ↦ hne0 ?_,
          fun heq ↦ hnem (zeroExtendMultiplicity_injective hk heq)⟩
        · simp only [zeroExtendMultiplicity_apply]; split_ifs with hj
          · exact hle ⟨j, hj⟩
          · exact Nat.zero_le _
        · apply zeroExtendMultiplicity_injective hk
          ext j; simpa [zeroExtendMultiplicity_apply] using congrFun h0 j
      · intro m₂' hm₂'
        rcases mem_subMultiplicities.mp hm₂' with ⟨hle, hne0, hnem⟩
        let m₁' : Fin k₁ → ℕ := fun i ↦ m₂' (Fin.castLE hk i)
        have hm₂'_eq : zeroExtendMultiplicity k₂ m₁' = m₂' := by
          ext j; rw [zeroExtendMultiplicity_apply]; split_ifs with hj
          · rfl
          · have h0 : m₂' j ≤ 0 := by simpa [zeroExtendMultiplicity_apply, hj] using hle j
            omega
        refine ⟨m₁', mem_subMultiplicities.mpr ⟨fun i ↦ ?_,
          fun h0 ↦ hne0 (by rw [← hm₂'_eq, h0]; ext j; simp [zeroExtendMultiplicity_apply]),
          fun heq ↦ hnem (by rw [← hm₂'_eq, heq])⟩, hm₂'_eq⟩
        simpa [m₁', zeroExtendMultiplicity_apply, i.isLt] using hle (Fin.castLE hk i)
      · intro m' hm'
        rw [← zeroExtendMultiplicity_sub k₂ m m', multiplicityWeight_zeroExtend hk,
          multiplicityWeight_zeroExtend hk, multiplicityWeight_zeroExtend hk,
          multiplicityBinom_zeroExtend hk,
          ih _ (hm ▸ multiplicityNorm_lt_of_mem_subMultiplicities hm') m' rfl,
          ih _ (hm ▸ multiplicityNorm_sub_lt_of_mem_subMultiplicities hm') (m - m') rfl]

/-- Zero-extension invariance of `wickCoeffNu` on bounded pair partitions: if $k_1 \le k_2$ and
$\mathcal{R} \in \mathrm{Part}_{k_1}(P, Q)$, then
$\nu(\mathbf{m}_{k_2}(\mathcal{R})) = \nu(\mathbf{m}_{k_1}(\mathcal{R}))$. -/
theorem wickCoeffNu_cast_invariance {ι : Type*} [DecidableEq ι] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {P Q : Finset ι} {R : Finset (Finset ι × Finset ι)}
    (hR : R ∈ boundedPairPartitions k₁ P Q) :
    wickCoeffNu (partitionMultiplicity k₂ R) = wickCoeffNu (partitionMultiplicity k₁ R) := by
  rw [partitionMultiplicity_eq_zeroExtend hk (mem_boundedPairPartitions.mp hR).2,
    wickCoeffNu_zeroExtend hk]

/-- Fiberwise subset-counting identity: for any $\mathcal{R} \in \mathrm{Part}_K(P, Q)$ and any
$\mathbf{m}' : \mathrm{Fin}\,K \to \mathbb{N}$, the number of subsets
$\mathcal{R}' \subseteq \mathcal{R}$ with $\mathbf{m}(\mathcal{R}') = \mathbf{m}'$ equals
$\prod_{k'=1}^K \binom{m_{k'}(\mathcal{R})}{m'_{k'}}$. -/
theorem card_powerset_filter_partitionMultiplicity {ι : Type*} [DecidableEq ι] {K : ℕ}
    {P Q : Finset ι} {R : Finset (Finset ι × Finset ι)}
    (hR : R ∈ boundedPairPartitions K P Q) (m' : Fin K → ℕ) :
    (R.powerset.filter (fun R' ↦ partitionMultiplicity K R' = m')).card =
      multiplicityBinom (partitionMultiplicity K R) m' := by
  rcases mem_boundedPairPartitions.mp hR with ⟨hp, hb⟩
  let F : Fin K → Finset (Finset ι × Finset ι) :=
    fun i ↦ R.filter (fun p ↦ p.1.card = (i : ℕ) + 1)
  have hF_disj := pairwiseDisjoint_fibers K R
  have hF_union := biUnion_fibers_eq_of_bounded hp.1 hb
  let S := Fintype.piFinset (fun i : Fin K ↦ (F i).powersetCard (m' i))
  have hcardS : S.card = multiplicityBinom (partitionMultiplicity K R) m' := by
    rw [Fintype.card_piFinset, multiplicityBinom_def]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Finset.card_powersetCard, partitionMultiplicity_apply]
  rw [← hcardS]; symm
  refine Finset.card_bij (fun (g : ∀ i : Fin K, Finset (Finset ι × Finset ι)) _ ↦
      Finset.univ.biUnion g) ?_ ?_ ?_
  · intro g hg
    have hg_mem : ∀ i : Fin K, g i ⊆ F i ∧ (g i).card = m' i := fun i ↦
      Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hg) i)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (hF_union ▸ Finset.biUnion_mono fun i _ ↦ (hg_mem i).1), ?_⟩
    ext i; rw [partitionMultiplicity_apply, ← (hg_mem i).2]
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun ⟨⟨j, hpj⟩, hcard⟩ ↦ ?_,
      fun hpi ↦ ⟨⟨i, hpi⟩, (Finset.mem_filter.mp ((hg_mem i).1 hpi)).2⟩⟩
    have hcj : p.1.card = (j : ℕ) + 1 := (Finset.mem_filter.mp ((hg_mem j).1 hpj)).2
    exact (Fin.ext (by omega) : j = i) ▸ hpj
  · intro g₁ hg₁ g₂ hg₂ heq
    have hsub₁ : ∀ j : Fin K, g₁ j ⊆ F j := fun j ↦
      (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hg₁) j)).1
    have hsub₂ : ∀ j : Fin K, g₂ j ⊆ F j := fun j ↦
      (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hg₂) j)).1
    ext i p
    have hiff := Finset.ext_iff.mp heq p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hiff
    refine ⟨fun hp₁ ↦ ?_, fun hp₂ ↦ ?_⟩
    · rcases hiff.mp ⟨i, hp₁⟩ with ⟨j, hp₂⟩
      have hji : j = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (hF_disj (Finset.mem_univ j) (Finset.mem_univ i) hne)
          (hsub₂ j hp₂) (hsub₁ i hp₁)
      exact hji ▸ hp₂
    · rcases hiff.mpr ⟨i, hp₂⟩ with ⟨j, hp₁⟩
      have hji : j = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (hF_disj (Finset.mem_univ j) (Finset.mem_univ i) hne)
          (hsub₁ j hp₁) (hsub₂ i hp₂)
      exact hji ▸ hp₁
  · intro R' hR'
    obtain ⟨hR'sub, hm'eq⟩ := Finset.mem_filter.mp hR'
    rw [Finset.mem_powerset] at hR'sub
    refine ⟨fun i ↦ R'.filter (fun p ↦ p.1.card = (i : ℕ) + 1),
      Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.filter_subset_filter _ hR'sub, by rw [← hm'eq, partitionMultiplicity_apply]⟩,
      biUnion_fibers_eq_of_bounded (fun p hp' ↦ hp.1 p (hR'sub hp'))
        (fun p hp' ↦ hb p (hR'sub hp'))⟩

end PartitionMultiplicity

/-! ### 3. General cumulant-like amplitude expansion on $\mathcal{H}$ -/

section GeneralCumulantExpansion

private lemma biUnion_subset_of_subset {ι α : Type*} [DecidableEq α] {R₁ R₂ : Finset ι}
    (h : R₁ ⊆ R₂) (f : ι → Finset α) : R₁.biUnion f ⊆ R₂.biUnion f :=
  fun _ hx ↦ let ⟨p, hp, hxp⟩ := Finset.mem_biUnion.mp hx; Finset.mem_biUnion.mpr ⟨p, h hp, hxp⟩

private lemma biUnion_fst_ssubset_of_ssubset {ι : Type*} [DecidableEq ι] {P Q : Finset ι}
    {R R₁ : Finset (Finset ι × Finset ι)} (hR : IsPairPartition P Q R) (hss : R₁ ⊂ R) :
    R₁.biUnion Prod.fst ⊂ P := by
  rcases Finset.exists_of_ssubset hss with ⟨p, hpR, hpR₁⟩
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hR.2.2.2.2.1 ▸ biUnion_subset_of_subset hss.1 _, ?_⟩
  intro heq; rcases Finset.card_pos.mp (hR.1 p hpR) with ⟨x, hxp⟩
  have hxP : x ∈ P := hR.subset_fst hpR hxp
  rw [← heq, Finset.mem_biUnion] at hxP; rcases hxP with ⟨q, hqR₁, hxq⟩
  exact Finset.disjoint_left.mp (hR.2.2.1 hpR (hss.1 hqR₁) fun h ↦ hpR₁ (h ▸ hqR₁)) hxp hxq

private lemma biUnion_snd_ssubset_of_ssubset {ι : Type*} [DecidableEq ι] {P Q : Finset ι}
    {R R₁ : Finset (Finset ι × Finset ι)} (hR : IsPairPartition P Q R) (hss : R₁ ⊂ R) :
    R₁.biUnion Prod.snd ⊂ Q := by
  rcases Finset.exists_of_ssubset hss with ⟨p, hpR, hpR₁⟩
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hR.2.2.2.2.2 ▸ biUnion_subset_of_subset hss.1 _, ?_⟩
  intro heq; rcases Finset.card_pos.mp (hR.2.1 p hpR ▸ hR.1 p hpR) with ⟨y, hyp⟩
  have hyQ : y ∈ Q := hR.subset_snd hpR hyp
  rw [← heq, Finset.mem_biUnion] at hyQ; rcases hyQ with ⟨q, hqR₁, hyq⟩
  exact Finset.disjoint_left.mp (hR.2.2.2.1 hpR (hss.1 hqR₁) fun h ↦ hpR₁ (h ▸ hqR₁)) hyp hyq

private lemma sdiff_biUnion_fst_eq {ι : Type*} [DecidableEq ι] {P Q : Finset ι}
    {R R₁ : Finset (Finset ι × Finset ι)} (hR : IsPairPartition P Q R) (hsub : R₁ ⊆ R) :
    (R \ R₁).biUnion Prod.fst = P \ R₁.biUnion Prod.fst := by
  ext x; simp only [Finset.mem_biUnion, Finset.mem_sdiff]
  refine ⟨fun ⟨p, ⟨hpR, hpR₁⟩, hxp⟩ ↦ ⟨hR.subset_fst hpR hxp, fun ⟨q, hqR₁, hxq⟩ ↦
    Finset.disjoint_left.mp (hR.2.2.1 hpR (hsub hqR₁) fun h ↦ hpR₁ (h ▸ hqR₁)) hxp hxq⟩,
    fun ⟨hxP, hxnot⟩ ↦ ?_⟩
  rw [← hR.2.2.2.2.1, Finset.mem_biUnion] at hxP; rcases hxP with ⟨p, hpR, hxp⟩
  exact ⟨p, ⟨hpR, fun hpR₁ ↦ hxnot ⟨p, hpR₁, hxp⟩⟩, hxp⟩

private lemma sdiff_biUnion_snd_eq {ι : Type*} [DecidableEq ι] {P Q : Finset ι}
    {R R₁ : Finset (Finset ι × Finset ι)} (hR : IsPairPartition P Q R) (hsub : R₁ ⊆ R) :
    (R \ R₁).biUnion Prod.snd = Q \ R₁.biUnion Prod.snd := by
  ext y; simp only [Finset.mem_biUnion, Finset.mem_sdiff]
  refine ⟨fun ⟨p, ⟨hpR, hpR₁⟩, hyp⟩ ↦ ⟨hR.subset_snd hpR hyp, fun ⟨q, hqR₁, hyq⟩ ↦
    Finset.disjoint_left.mp (hR.2.2.2.1 hpR (hsub hqR₁) fun h ↦ hpR₁ (h ▸ hqR₁)) hyp hyq⟩,
    fun ⟨hyQ, hynot⟩ ↦ ?_⟩
  rw [← hR.2.2.2.2.2, Finset.mem_biUnion] at hyQ; rcases hyQ with ⟨p, hpR, hyp⟩
  exact ⟨p, ⟨hpR, fun hpR₁ ↦ hynot ⟨p, hpR₁, hyp⟩⟩, hyp⟩

/-- Splitting bijection for nontrivial pair partitions: proper nonempty subset pairs
$(P', Q') \subsetneq (P, Q)$ with $|P'| = |Q'|$ paired with partitions
$\mathcal{R}_1 \in \mathrm{Part}(P', Q')$ and
$\mathcal{R}_2 \in \mathrm{Part}(P \setminus P', Q \setminus Q')$ correspond bijectively via
$(\mathcal{R}_1, \mathcal{R}_2) \mapsto \mathcal{R}_1 \cup \mathcal{R}_2$ to nontrivial
partitions $\mathcal{R} \in \mathrm{Part}(P, Q) \setminus \{\{(P, Q)\}\}$ together with a proper
nonempty subset $\mathcal{R}_1 \subsetneq \mathcal{R}$. -/
private lemma sum_splitting_pairPartitions {ι : Type*} [DecidableEq ι] {P Q : Finset ι}
    (Φ : Finset (Finset ι × Finset ι) → Finset (Finset ι × Finset ι) → ℂ)
    (hΦ0 : ∀ R₂, Φ ∅ R₂ = 0) :
    (∑ P' ∈ P.ssubsets, ∑ Q' ∈ Q.ssubsets.filter (fun Q' ↦ P'.card = Q'.card),
      ∑ R₁ ∈ pairPartitions P' Q', ∑ R₂ ∈ pairPartitions (P \ P') (Q \ Q'), Φ R₁ R₂) =
    ∑ R ∈ (pairPartitions P Q).erase {(P, Q)},
      ∑ R₁ ∈ R.ssubsets.filter (fun R₁ ↦ R₁.Nonempty), Φ R₁ (R \ R₁) := by
  have hdrop0 :
      (∑ P' ∈ P.ssubsets, ∑ Q' ∈ Q.ssubsets.filter (fun Q' ↦ P'.card = Q'.card),
        ∑ R₁ ∈ pairPartitions P' Q', ∑ R₂ ∈ pairPartitions (P \ P') (Q \ Q'), Φ R₁ R₂) =
      ∑ P' ∈ P.ssubsets.erase ∅, ∑ Q' ∈ Q.ssubsets.filter (fun Q' ↦ P'.card = Q'.card),
        ∑ R₁ ∈ pairPartitions P' Q', ∑ R₂ ∈ pairPartitions (P \ P') (Q \ Q'), Φ R₁ R₂ := by
    symm; refine Finset.sum_subset (Finset.erase_subset _ _) fun P' hP' hnot ↦ ?_
    have hP'0 : P' = ∅ := by by_contra hne; exact hnot (Finset.mem_erase.mpr ⟨hne, hP'⟩)
    subst hP'0; refine Finset.sum_eq_zero fun Q' hQ' ↦ ?_
    have hQ'0 : Q' = ∅ := Finset.card_eq_zero.mp (Finset.mem_filter.mp hQ').2.symm
    subst hQ'0; rw [pairPartitions_empty, Finset.sum_singleton]
    exact Finset.sum_eq_zero fun R₂ _ ↦ hΦ0 R₂
  rw [hdrop0]
  let PQsub := (P.ssubsets.erase ∅).sigma
    (fun P' ↦ Q.ssubsets.filter (fun Q' ↦ P'.card = Q'.card))
  let Dom := PQsub.sigma
    (fun pq ↦ pairPartitions pq.1 pq.2 ×ˢ pairPartitions (P \ pq.1) (Q \ pq.2))
  let Cod := ((pairPartitions P Q).erase {(P, Q)}).sigma
    (fun R ↦ R.ssubsets.filter (fun R₁ ↦ R₁.Nonempty))
  rw [show (∑ P' ∈ P.ssubsets.erase ∅, ∑ Q' ∈ Q.ssubsets.filter (fun Q' ↦ P'.card = Q'.card),
        ∑ R₁ ∈ pairPartitions P' Q', ∑ R₂ ∈ pairPartitions (P \ P') (Q \ Q'), Φ R₁ R₂) =
      ∑ x ∈ Dom, Φ x.2.1 x.2.2 by simp only [Dom, PQsub, Finset.sum_sigma, Finset.sum_product],
    show (∑ R ∈ (pairPartitions P Q).erase {(P, Q)},
        ∑ R₁ ∈ R.ssubsets.filter (fun R₁ ↦ R₁.Nonempty), Φ R₁ (R \ R₁)) =
      ∑ y ∈ Cod, Φ y.2 (y.1 \ y.2) by simp only [Cod, Finset.sum_sigma]]
  refine Finset.sum_bij (fun x _ ↦ ⟨x.2.1 ∪ x.2.2, x.2.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨⟨P', Q'⟩, ⟨R₁, R₂⟩⟩ hx
    rcases Finset.mem_sigma.mp hx with ⟨hpq, hR₁₂⟩
    rcases Finset.mem_sigma.mp hpq with ⟨hP'e, hQ'f⟩
    rcases Finset.mem_erase.mp hP'e with ⟨hP'ne0, hP'ss⟩
    rcases Finset.mem_filter.mp hQ'f with ⟨hQ'ss, _⟩
    rcases Finset.mem_product.mp hR₁₂ with ⟨hR₁, hR₂⟩
    rw [mem_pairPartitions] at hR₁ hR₂
    obtain ⟨hRunion, hdR⟩ := hR₁.union hR₂ Finset.disjoint_sdiff Finset.disjoint_sdiff
    rw [Finset.union_sdiff_of_subset (Finset.mem_ssubsets.mp hP'ss).1,
      Finset.union_sdiff_of_subset (Finset.mem_ssubsets.mp hQ'ss).1] at hRunion
    have hR₁ne : R₁.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      exact hP'ne0 (by simpa [hempty] using hR₁.2.2.2.2.1.symm)
    have hR₂ne : R₂.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      exact (Finset.mem_ssubsets.mp hP'ss).2
        (Finset.sdiff_eq_empty_iff_subset.mp (by simpa [hempty] using hR₂.2.2.2.2.1.symm))
    have hR₁ss : R₁ ⊂ R₁ ∪ R₂ :=
      let ⟨p₂, hp₂⟩ := hR₂ne
      (Finset.ssubset_iff_of_subset Finset.subset_union_left).mpr
        ⟨p₂, Finset.mem_union_right _ hp₂, Finset.disjoint_right.mp hdR hp₂⟩
    have hnot_sing : R₁ ∪ R₂ ≠ {(P, Q)} := fun hsing ↦ by
      rcases hR₁ne with ⟨p₁, hp₁⟩; rcases hR₂ne with ⟨p₂, hp₂⟩
      have hp₁s : p₁ = (P, Q) := Finset.mem_singleton.mp (hsing ▸ Finset.mem_union_left _ hp₁)
      have hp₂s : p₂ = (P, Q) := Finset.mem_singleton.mp (hsing ▸ Finset.mem_union_right _ hp₂)
      exact Finset.disjoint_left.mp hdR hp₁ (hp₁s.trans hp₂s.symm ▸ hp₂)
    exact Finset.mem_sigma.mpr ⟨Finset.mem_erase.mpr ⟨hnot_sing, mem_pairPartitions.mpr hRunion⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_ssubsets.mpr hR₁ss, hR₁ne⟩⟩
  · rintro ⟨⟨P₁', Q₁'⟩, ⟨R₁, R₂⟩⟩ hx₁ ⟨⟨P₂', Q₂'⟩, ⟨S₁, S₂⟩⟩ hx₂ heq
    have hRS₁ : R₁ = S₁ := by simpa using congrArg Sigma.snd heq
    subst hRS₁
    have hRSunion : R₁ ∪ R₂ = R₁ ∪ S₂ := by simpa using congrArg Sigma.fst heq
    rcases Finset.mem_product.mp (Finset.mem_sigma.mp hx₁).2 with ⟨hR₁m, hR₂m⟩
    rcases Finset.mem_product.mp (Finset.mem_sigma.mp hx₂).2 with ⟨hS₁m, hS₂m⟩
    rw [mem_pairPartitions] at hR₁m hR₂m hS₁m hS₂m
    have hPeq : P₁' = P₂' := hR₁m.2.2.2.2.1.symm.trans hS₁m.2.2.2.2.1
    have hQeq : Q₁' = Q₂' := hR₁m.2.2.2.2.2.symm.trans hS₁m.2.2.2.2.2
    subst hPeq hQeq
    have hdR := (hR₁m.union hR₂m Finset.disjoint_sdiff Finset.disjoint_sdiff).2
    have hdS := (hS₁m.union hS₂m Finset.disjoint_sdiff Finset.disjoint_sdiff).2
    have hR₂eq : R₂ = S₂ := by
      have hs := congrArg (· \ R₁) hRSunion
      rwa [Finset.union_sdiff_cancel_left hdR, Finset.union_sdiff_cancel_left hdS] at hs
    subst hR₂eq; rfl
  · rintro ⟨R, R₁⟩ hy
    rcases Finset.mem_sigma.mp hy with ⟨hRe, hR₁f⟩
    have hR : IsPairPartition P Q R := mem_pairPartitions.mp (Finset.mem_erase.mp hRe).2
    rcases Finset.mem_filter.mp hR₁f with ⟨hR₁ss_m, hR₁ne⟩
    have hR₁ss : R₁ ⊂ R := Finset.mem_ssubsets.mp hR₁ss_m
    let P' := R₁.biUnion Prod.fst; let Q' := R₁.biUnion Prod.snd
    have hR₁p : IsPairPartition P' Q' R₁ := hR.subset_isPairPartition hR₁ss.1
    have hP'ne0 : P' ≠ ∅ := fun he ↦ by
      rcases hR₁ne with ⟨p, hp⟩; rcases Finset.card_pos.mp (hR.1 p (hR₁ss.1 hp)) with ⟨x, hxp⟩
      exact Finset.notMem_empty x (he ▸ Finset.mem_biUnion.mpr ⟨p, hp, hxp⟩)
    have hR₂p : IsPairPartition (P \ P') (Q \ Q') (R \ R₁) := by
      have hp2 := hR.subset_isPairPartition (Finset.sdiff_subset (s := R) (t := R₁))
      rwa [sdiff_biUnion_fst_eq hR hR₁ss.1, sdiff_biUnion_snd_eq hR hR₁ss.1] at hp2
    refine ⟨⟨⟨P', Q'⟩, ⟨R₁, R \ R₁⟩⟩, Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr
      ⟨Finset.mem_erase.mpr ⟨hP'ne0, Finset.mem_ssubsets.mpr
        (biUnion_fst_ssubset_of_ssubset hR hR₁ss)⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_ssubsets.mpr (biUnion_snd_ssubset_of_ssubset hR hR₁ss),
        hR₁p.card_eq⟩⟩,
      Finset.mem_product.mpr ⟨mem_pairPartitions.mpr hR₁p, mem_pairPartitions.mpr hR₂p⟩⟩,
      by simp [Finset.union_sdiff_of_subset hR₁ss.1]⟩
  · rintro ⟨⟨P', Q'⟩, ⟨R₁, R₂⟩⟩ hx
    rcases Finset.mem_product.mp (Finset.mem_sigma.mp hx).2 with ⟨hR₁m, hR₂m⟩
    have hdR := ((mem_pairPartitions.mp hR₁m).union (mem_pairPartitions.mp hR₂m)
      Finset.disjoint_sdiff Finset.disjoint_sdiff).2
    dsimp only; rw [Finset.union_sdiff_cancel_left hdR]

/-- Coefficient reduction for a nontrivial pair partition $\mathcal{R} \neq \{(P, Q)\}$: summing
over all proper nonempty subsets $\mathcal{R}' \subsetneq \mathcal{R}$ reproduces
$\nu(\mathbf{m}(\mathcal{R}))$. -/
private lemma sum_ssubsets_partition_eq_wickCoeffNu {ι : Type*} [DecidableEq ι] {K : ℕ}
    {P Q : Finset ι} {R : Finset (Finset ι × Finset ι)}
    (hR : R ∈ boundedPairPartitions K P Q) (hpos : 0 < P.card) (hne_sing : R ≠ {(P, Q)}) :
    (∑ R₁ ∈ R.ssubsets.filter (fun R₁ ↦ R₁.Nonempty),
      ((-1 : ℤ) ^ ((P \ R₁.biUnion Prod.fst).card + 1) : ℂ) *
        (((R₁.biUnion Prod.fst).card : ℂ) / (P.card : ℂ)) *
        (wickCoeffNu (partitionMultiplicity K R₁) : ℂ) *
        (wickCoeffNu (partitionMultiplicity K (R \ R₁)) : ℂ)) =
    (wickCoeffNu (partitionMultiplicity K R) : ℂ) := by
  rcases mem_boundedPairPartitions.mp hR with ⟨hp, hb⟩
  let m := partitionMultiplicity K R
  have hm_norm : multiplicityNorm m = R.card := multiplicityNorm_partitionMultiplicity hR
  have hm_weight : multiplicityWeight m = P.card := multiplicityWeight_partitionMultiplicity hR
  have hnorm_gt_one : 1 < multiplicityNorm m := by
    rw [hm_norm]; by_contra hle1; push Not at hle1
    have hRne : R.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hU := hp.2.2.2.2.1; rw [hempty, Finset.biUnion_empty] at hU; subst hU; simp at hpos
    rcases hRne with ⟨x, hx⟩
    have hle_sub := Finset.card_le_one.mp hle1
    have hR_eq : R = {x} := by
      ext y; simp only [Finset.mem_singleton]
      exact ⟨fun hy ↦ hle_sub y hy x hx, fun hy ↦ hy ▸ hx⟩
    have hx1 : x.1 = P := by simpa [hR_eq] using hp.2.2.2.2.1
    have hx2 : x.2 = Q := by simpa [hR_eq] using hp.2.2.2.2.2
    exact hne_sing (hR_eq.trans (by rw [← Prod.eta x, hx1, hx2]))
  have hfilt_eq :
      R.ssubsets.filter (fun R₁ ↦ R₁.Nonempty) =
        (subMultiplicities m).biUnion
          (fun m' ↦ R.powerset.filter (fun R₁ ↦ partitionMultiplicity K R₁ = m')) := by
    ext R₁
    simp only [Finset.mem_filter, Finset.mem_ssubsets, Finset.mem_biUnion, mem_subMultiplicities,
      Finset.mem_powerset]
    refine ⟨fun ⟨hss, hne⟩ ↦ ?_, fun ⟨m', ⟨_, hne0, hnem⟩, hsub, hm'eq⟩ ↦ ?_⟩
    · have hR₁b : R₁ ∈ boundedPairPartitions K (R₁.biUnion Prod.fst) (R₁.biUnion Prod.snd) :=
        mem_boundedPairPartitions.mpr ⟨hp.subset_isPairPartition hss.1, fun p h ↦ hb p (hss.1 h)⟩
      have hm'norm : multiplicityNorm (partitionMultiplicity K R₁) = R₁.card :=
        multiplicityNorm_partitionMultiplicity hR₁b
      refine ⟨partitionMultiplicity K R₁, ⟨fun i ↦ Finset.card_le_card
        (Finset.filter_subset_filter _ hss.1),
        multiplicityNorm_pos_iff.mp (hm'norm ▸ Finset.Nonempty.card_pos hne), fun heq ↦ ?_⟩,
        hss.1, rfl⟩
      have hlt := Finset.card_lt_card hss
      have heqc := congrArg multiplicityNorm heq; rw [hm'norm, hm_norm] at heqc; omega
    · subst hm'eq
      have hR₁b : R₁ ∈ boundedPairPartitions K (R₁.biUnion Prod.fst) (R₁.biUnion Prod.snd) :=
        mem_boundedPairPartitions.mpr ⟨hp.subset_isPairPartition hsub, fun p h ↦ hb p (hsub h)⟩
      have hm'norm := multiplicityNorm_partitionMultiplicity hR₁b
      exact ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hnem (h ▸ rfl)⟩,
        Finset.card_pos.mp (hm'norm ▸ multiplicityNorm_pos_iff.mpr hne0)⟩
  have hdisj_m :
      ((subMultiplicities m : Finset _) : Set (Fin K → ℕ)).PairwiseDisjoint
        (fun m' ↦ R.powerset.filter (fun R₁ ↦ partitionMultiplicity K R₁ = m')) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  rw [hfilt_eq, Finset.sum_biUnion hdisj_m, wickCoeffNu_of_one_lt_norm hnorm_gt_one,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m' hm' ↦ ?_
  have hle : m' ≤ m := le_of_mem_subMultiplicities hm'
  have hconst :
      ∀ R₁ ∈ R.powerset.filter (fun R₁ ↦ partitionMultiplicity K R₁ = m'),
        ((-1 : ℤ) ^ ((P \ R₁.biUnion Prod.fst).card + 1) : ℂ) *
          (((R₁.biUnion Prod.fst).card : ℂ) / (P.card : ℂ)) *
          (wickCoeffNu (partitionMultiplicity K R₁) : ℂ) *
          (wickCoeffNu (partitionMultiplicity K (R \ R₁)) : ℂ) =
        (-1 : ℂ) ^ (multiplicityWeight (m - m') + 1) *
          ((multiplicityWeight m' : ℂ) / (multiplicityWeight m : ℂ)) *
          (wickCoeffNu m' : ℂ) * (wickCoeffNu (m - m') : ℂ) := by
    intro R₁ hR₁f
    obtain ⟨hsub, hm'eq⟩ := Finset.mem_filter.mp hR₁f; rw [Finset.mem_powerset] at hsub
    have hR₁b : R₁ ∈ boundedPairPartitions K (R₁.biUnion Prod.fst) (R₁.biUnion Prod.snd) :=
      mem_boundedPairPartitions.mpr ⟨hp.subset_isPairPartition hsub, fun p h ↦ hb p (hsub h)⟩
    have hw₁ : (R₁.biUnion Prod.fst).card = multiplicityWeight m' := by
      rw [← hm'eq, multiplicityWeight_partitionMultiplicity hR₁b]
    have hc := Finset.card_sdiff_add_card_eq_card
      (hp.2.2.2.2.1 ▸ biUnion_subset_of_subset hsub Prod.fst)
    have hw_sdiff : (P \ R₁.biUnion Prod.fst).card = multiplicityWeight (m - m') := by
      rw [hw₁, ← hm_weight] at hc; rw [multiplicityWeight_sub hle]; omega
    rw [hw₁, hw_sdiff, ← hm_weight, partitionMultiplicity_sdiff K hsub, hm'eq]
    push_cast; rfl
  rw [Finset.sum_congr rfl hconst, Finset.sum_const,
    card_powerset_filter_partitionMultiplicity hR m', nsmul_eq_mul]
  push_cast; ring

/-- Cardinality-balanced connected excitation amplitude summing over proper subsets with
$|P'| = |Q'|$; agrees with `connectedAmplitude` on every $n$-particle state when $|G| = n$,
$P \subseteq G$, and $G \cap Q = \varnothing$. -/
noncomputable def balancedConnectedAmplitude {l : ℕ} (v : FockSpace l)
    (G P Q : Finset (Fin l)) : ℂ :=
  v ((G ∪ Q) \ P) / v G -
    ∑ P' ∈ P.ssubsets, ∑ Q' ∈ Q.ssubsets.filter (fun Q' ↦ P'.card = Q'.card),
      ((-1 : ℤ) ^ ((P \ P').card + 1) : ℂ) * ((P'.card : ℂ) / (P.card : ℂ)) *
        (shuffleSign (P \ P') P' : ℂ) * (shuffleSign Q' (Q \ Q') : ℂ) *
        (v ((G ∪ Q') \ P') / v G) * (v ((G ∪ (Q \ Q')) \ (P \ P')) / v G)

theorem balancedConnectedAmplitude_def {l : ℕ} (v : FockSpace l) (G P Q : Finset (Fin l)) :
    balancedConnectedAmplitude v G P Q =
      v ((G ∪ Q) \ P) / v G -
        ∑ P' ∈ P.ssubsets, ∑ Q' ∈ Q.ssubsets.filter (fun Q' ↦ P'.card = Q'.card),
          ((-1 : ℤ) ^ ((P \ P').card + 1) : ℂ) * ((P'.card : ℂ) / (P.card : ℂ)) *
            (shuffleSign (P \ P') P' : ℂ) * (shuffleSign Q' (Q \ Q') : ℂ) *
            (v ((G ∪ Q') \ P') / v G) * (v ((G ∪ (Q \ Q')) \ (P \ P')) / v G) := by
  rw [balancedConnectedAmplitude]

theorem balancedConnectedAmplitude_eq_connectedAmplitude {l n : ℕ} {v : FockSpace l}
    {G P Q : Finset (Fin l)} (hv : IsNParticleState n v) (hG : G.card = n)
    (hPG : P ⊆ G) (hGQ : Disjoint G Q) :
    balancedConnectedAmplitude v G P Q = connectedAmplitude v G P Q :=
  (connectedAmplitude_eq_sub_sum_card_eq hv hG hPG hGQ).symm

/-- Unrestricted cumulant-like amplitude expansion on the full Fock space $\mathcal{H}$: holds for
**every** state $\ket{v} \in \mathcal{H}$ with $v(G) \neq 0$, **every** pair $(P, Q)$ with
$|P| = |Q|$ (without requiring $\ket{v} \in \mathcal{H}_n$, $P \subseteq G$, $G \cap Q =
\varnothing$, or $G < Q$), and any bound $K \ge |P|$. -/
theorem general_wick_cumulant_expansion_unrestricted {l K : ℕ} (v : FockSpace l)
    {G P Q : Finset (Fin l)} (hPQ : P.card = Q.card) (hK : P.card ≤ K) (hvG : v G ≠ 0) :
    v ((G ∪ Q) \ P) / v G =
      ∑ R ∈ pairPartitions P Q,
        (wickCoeffNu (partitionMultiplicity K R) : ℂ) * (partitionSign R : ℂ) *
          ∏ pq ∈ R, balancedConnectedAmplitude v G pq.1 pq.2 := by
  suffices h : ∀ m : ℕ, ∀ P Q : Finset (Fin l), P.card = m → P.card = Q.card → P.card ≤ K →
      v ((G ∪ Q) \ P) / v G =
        ∑ R ∈ pairPartitions P Q,
          (wickCoeffNu (partitionMultiplicity K R) : ℂ) * (partitionSign R : ℂ) *
            ∏ pq ∈ R, balancedConnectedAmplitude v G pq.1 pq.2 from
    h P.card P Q rfl hPQ hK
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro P Q hm hPQ hPK
    by_cases hm0 : m = 0
    · have hPe := Finset.card_eq_zero.mp (hm.trans hm0)
      have hQe := Finset.card_eq_zero.mp (hPQ.symm.trans (hm.trans hm0))
      subst hPe hQe; simp [hvG]
    · have hPpos : 0 < P.card := hm ▸ Nat.pos_of_ne_zero hm0
      have hdiv : v ((G ∪ Q) \ P) / v G = balancedConnectedAmplitude v G P Q +
          ∑ P' ∈ P.ssubsets, ∑ Q' ∈ Q.ssubsets.filter (fun Q' ↦ P'.card = Q'.card),
            ((-1 : ℤ) ^ ((P \ P').card + 1) : ℂ) * ((P'.card : ℂ) / (P.card : ℂ)) *
              (shuffleSign (P \ P') P' : ℂ) * (shuffleSign Q' (Q \ Q') : ℂ) *
              (v ((G ∪ Q') \ P') / v G) * (v ((G ∪ (Q \ Q')) \ (P \ P')) / v G) := by
        rw [balancedConnectedAmplitude_def, sub_add_cancel]
      rw [hdiv]
      have hsing_mem : ({(P, Q)} : Finset _) ∈ pairPartitions P Q :=
        singleton_mem_pairPartitions hPpos hPQ
      rw [← Finset.add_sum_erase _ _ hsing_mem]
      have hsing_bound : ({(P, Q)} : Finset _) ∈ boundedPairPartitions K P Q :=
        (pairPartitions_eq_boundedPairPartitions hPK).symm ▸ hsing_mem
      have hnorm1 : multiplicityNorm (partitionMultiplicity K ({(P, Q)} : Finset _)) ≤ 1 := by
        rw [multiplicityNorm_partitionMultiplicity hsing_bound]; simp
      rw [wickCoeffNu_of_norm_le_one hnorm1]
      simp only [Complex.ofReal_one, one_mul, partitionSign_singleton, Int.cast_one,
        Finset.prod_singleton]
      congr 1
      let Φ : Finset (Finset (Fin l) × Finset (Fin l)) →
          Finset (Finset (Fin l) × Finset (Fin l)) → ℂ :=
        fun R₁ R₂ ↦
          ((-1 : ℤ) ^ ((P \ R₁.biUnion Prod.fst).card + 1) : ℂ) *
            (((R₁.biUnion Prod.fst).card : ℂ) / (P.card : ℂ)) *
            (wickCoeffNu (partitionMultiplicity K R₁) : ℂ) *
            (wickCoeffNu (partitionMultiplicity K R₂) : ℂ) *
            (partitionSign (R₁ ∪ R₂) : ℂ) *
            ∏ pq ∈ R₁ ∪ R₂, balancedConnectedAmplitude v G pq.1 pq.2
      have hstep :
          (∑ P' ∈ P.ssubsets, ∑ Q' ∈ Q.ssubsets.filter (fun Q' ↦ P'.card = Q'.card),
            ((-1 : ℤ) ^ ((P \ P').card + 1) : ℂ) * ((P'.card : ℂ) / (P.card : ℂ)) *
              (shuffleSign (P \ P') P' : ℂ) * (shuffleSign Q' (Q \ Q') : ℂ) *
              (v ((G ∪ Q') \ P') / v G) * (v ((G ∪ (Q \ Q')) \ (P \ P')) / v G)) =
          ∑ P' ∈ P.ssubsets, ∑ Q' ∈ Q.ssubsets.filter (fun Q' ↦ P'.card = Q'.card),
            ∑ R₁ ∈ pairPartitions P' Q', ∑ R₂ ∈ pairPartitions (P \ P') (Q \ Q'), Φ R₁ R₂ := by
        refine Finset.sum_congr rfl fun P' hP' ↦ Finset.sum_congr rfl fun Q' hQ'f ↦ ?_
        have hP'ss : P' ⊂ P := Finset.mem_ssubsets.mp hP'
        obtain ⟨hQ'ss_m, hP'Q'⟩ := Finset.mem_filter.mp hQ'f
        have hQ'ss : Q' ⊂ Q := Finset.mem_ssubsets.mp hQ'ss_m
        by_cases hP'0 : P' = ∅
        · have hQ'0 : Q' = ∅ := Finset.card_eq_zero.mp (hP'0 ▸ hP'Q').symm
          subst hP'0 hQ'0; rw [pairPartitions_empty, Finset.sum_singleton]; simp [Φ]
        · have hP'pos := Finset.Nonempty.card_pos (Finset.nonempty_iff_ne_empty.mpr hP'0)
          have hcP := Finset.card_sdiff_add_card_eq_card hP'ss.1
          have hcQ := Finset.card_sdiff_add_card_eq_card hQ'ss.1
          have hIH1 := ih P'.card (hm ▸ Finset.card_lt_card hP'ss) P' Q' rfl hP'Q'
            ((Finset.card_le_card hP'ss.1).trans hPK)
          have hIH2 := ih (P \ P').card (by omega) (P \ P') (Q \ Q') rfl (by omega)
            ((Finset.card_le_card Finset.sdiff_subset).trans hPK)
          rw [hIH1, hIH2]
          let C₀ : ℂ := ((-1 : ℤ) ^ ((P \ P').card + 1) : ℂ) * ((P'.card : ℂ) / (P.card : ℂ)) *
            (shuffleSign (P \ P') P' : ℂ) * (shuffleSign Q' (Q \ Q') : ℂ)
          change C₀ * (∑ R₁ ∈ pairPartitions P' Q', _) *
              (∑ R₂ ∈ pairPartitions (P \ P') (Q \ Q'), _) = _
          rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun R₁ hR₁m ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun R₂ hR₂m ↦ ?_
          have hR₁ := mem_pairPartitions.mp hR₁m; have hR₂ := mem_pairPartitions.mp hR₂m
          obtain ⟨hRunion, hdR⟩ := hR₁.union hR₂ Finset.disjoint_sdiff Finset.disjoint_sdiff
          have hpsign := partitionSign_union hdR hRunion.2.1 hRunion.2.2.1 hRunion.2.2.2.1
          rw [hR₁.2.2.2.2.1, hR₂.2.2.2.2.1, hR₁.2.2.2.2.2, hR₂.2.2.2.2.2] at hpsign
          dsimp only [C₀, Φ]
          rw [hR₁.2.2.2.2.1, hpsign, Finset.prod_union hdR]; push_cast; ring
      rw [hstep, sum_splitting_pairPartitions Φ (fun _ ↦ by simp [Φ])]
      refine Finset.sum_congr rfl fun R hRe ↦ ?_
      obtain ⟨hne_sing, hRm⟩ := Finset.mem_erase.mp hRe
      have hR_bound : R ∈ boundedPairPartitions K P Q :=
        (pairPartitions_eq_boundedPairPartitions hPK).symm ▸ hRm
      have hfactor :
          (∑ R₁ ∈ R.ssubsets.filter (fun R₁ ↦ R₁.Nonempty), Φ R₁ (R \ R₁)) =
          (∑ R₁ ∈ R.ssubsets.filter (fun R₁ ↦ R₁.Nonempty),
            ((-1 : ℤ) ^ ((P \ R₁.biUnion Prod.fst).card + 1) : ℂ) *
              (((R₁.biUnion Prod.fst).card : ℂ) / (P.card : ℂ)) *
              (wickCoeffNu (partitionMultiplicity K R₁) : ℂ) *
              (wickCoeffNu (partitionMultiplicity K (R \ R₁)) : ℂ)) *
          (partitionSign R : ℂ) * ∏ pq ∈ R, balancedConnectedAmplitude v G pq.1 pq.2 := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun R₁ hR₁f ↦ ?_
        have hsub : R₁ ⊆ R := (Finset.mem_ssubsets.mp (Finset.mem_filter.mp hR₁f).1).1
        simp only [Φ, Finset.union_sdiff_of_subset hsub]
      rw [hfactor, sum_ssubsets_partition_eq_wickCoeffNu hR_bound hPpos hne_sing]

/-- General cumulant-like amplitude expansion on $\mathcal{H}_n$: for **every** $n$-particle state
$\ket{v} \in \mathcal{H}_n$, reference occupation set $G$ with $|G| = n$ and $v(G) \neq 0$, hole
set $P \subseteq G$, particle set $Q$ disjoint from $G$ with $|P| = |Q|$, and bound $K \ge |P|$,
$$\frac{v((G \cup Q) \setminus P)}{v(G)} = \sum_{\mathcal{R} \in \mathrm{Part}(P, Q)}
  \nu(\mathbf{m}_K(\mathcal{R}))\,\sigma(\mathcal{R})
  \prod_{(P', Q') \in \mathcal{R}} v^{(c)}_{P', Q'}.$$
Neither $\ket{v} \in \mathcal{G}_k$ nor $G < Q$ is required for this identity. -/
theorem general_wick_cumulant_expansion_of_le {l n K : ℕ} {v : FockSpace l}
    {G P Q : Finset (Fin l)} (hv : IsNParticleState n v) (hG : G.card = n)
    (hPG : P ⊆ G) (hGQ : Disjoint G Q) (hPQ : P.card = Q.card) (hK : P.card ≤ K)
    (hvG : v G ≠ 0) :
    v ((G ∪ Q) \ P) / v G =
      ∑ R ∈ pairPartitions P Q,
        (wickCoeffNu (partitionMultiplicity K R) : ℂ) * (partitionSign R : ℂ) *
          ∏ pq ∈ R, connectedAmplitude v G pq.1 pq.2 := by
  rw [general_wick_cumulant_expansion_unrestricted v hPQ hK hvG]
  refine Finset.sum_congr rfl fun R hRm ↦ ?_
  have hR := mem_pairPartitions.mp hRm
  congr 1
  exact Finset.prod_congr rfl fun pq hpq ↦
    balancedConnectedAmplitude_eq_connectedAmplitude hv hG ((hR.subset_fst hpq).trans hPG)
      (Disjoint.mono_right (hR.subset_snd hpq) hGQ)

/-- General cumulant-like amplitude expansion on $\mathcal{H}_n$ with multiplicity vector indexed
by the mode count $l$. -/
theorem general_wick_cumulant_expansion {l n : ℕ} {v : FockSpace l} {G P Q : Finset (Fin l)}
    (hv : IsNParticleState n v) (hG : G.card = n) (hPG : P ⊆ G) (hGQ : Disjoint G Q)
    (hPQ : P.card = Q.card) (hvG : v G ≠ 0) :
    v ((G ∪ Q) \ P) / v G =
      ∑ R ∈ pairPartitions P Q,
        (wickCoeffNu (partitionMultiplicity l R) : ℂ) * (partitionSign R : ℂ) *
          ∏ pq ∈ R, connectedAmplitude v G pq.1 pq.2 :=
  general_wick_cumulant_expansion_of_le hv hG hPG hGQ hPQ
    ((Finset.card_le_univ P).trans (by simp)) hvG

end GeneralCumulantExpansion

/-! ### 4. Generalized Wick's rule on $\mathcal{G}_k$ and $k = 1$ Slater recovery -/

section GeneralizedWicksRule

/-- Generalized Wick's rule on $\mathcal{G}_k$: for any state $\ket{v} \in \mathcal{G}_k$,
reference occupation set $G$ with $|G| = n$ and $v(G) \neq 0$, hole set $P \subseteq G$, and
particle set $Q$ strictly above $G$ with $|P| = |Q|$,
$$\frac{v((G \cup Q) \setminus P)}{v(G)} = \sum_{\mathcal{R} \in \mathrm{Part}_k(P, Q)}
  \nu(\mathbf{m}_k(\mathcal{R}))\,\sigma(\mathcal{R})
  \prod_{(P', Q') \in \mathcal{R}} v^{(c)}_{P', Q'}.$$ -/
theorem wick_cumulant_decomposition {l k n : ℕ} {v : FockSpace l} {G P Q : Finset (Fin l)}
    (hv : InCorrelatedClass k n v) (hG : G.card = n) (hPG : P ⊆ G)
    (hlt : ∀ g ∈ G, ∀ q ∈ Q, g < q) (hPQ : P.card = Q.card) (hvG : v G ≠ 0) :
    v ((G ∪ Q) \ P) / v G =
      ∑ R ∈ boundedPairPartitions k P Q,
        (wickCoeffNu (partitionMultiplicity k R) : ℂ) * (partitionSign R : ℂ) *
          ∏ pq ∈ R, connectedAmplitude v G pq.1 pq.2 := by
  have hGQ : Disjoint G Q :=
    Finset.disjoint_left.mpr fun x hxG hxQ ↦ lt_irrefl x (hlt x hxG x hxQ)
  have hPL : P.card ≤ max k l :=
    ((Finset.card_le_univ P).trans (by simp)).trans (Nat.le_max_right k l)
  rw [general_wick_cumulant_expansion_of_le (K := max k l)
    ((inCorrelatedClass_iff k n v).mp hv).1 hG hPG hGQ hPQ hPL hvG]
  rw [← Finset.sum_subset (boundedPairPartitions_subset_pairPartitions k P Q)]
  · exact Finset.sum_congr rfl fun R hR ↦ by
      rw [wickCoeffNu_cast_invariance (Nat.le_max_left k l) hR]
  · intro R hRm hnot
    have hR := mem_pairPartitions.mp hRm
    have hex : ∃ pq ∈ R, k < pq.1.card := by
      by_contra hle; push Not at hle; exact hnot (mem_boundedPairPartitions.mpr ⟨hR, hle⟩)
    rcases hex with ⟨pq, hpq, hkpq⟩
    have hvc0 := connectedAmplitude_eq_zero_of_inCorrelatedClass hv hG
      ((hR.subset_fst hpq).trans hPG) (fun g hg q hq ↦ hlt g hg q (hR.subset_snd hpq hq))
      (hR.2.1 pq hpq) hkpq hvG
    rw [Finset.prod_eq_zero hpq hvc0, mul_zero]

/-- Generalized Wick's rule specialized to the canonical initial reference occupation set
$G = \mathrm{initialModes}\,l\,n = \{0, \dots, n - 1\}$. -/
theorem wick_cumulant_decomposition_initialModes {l k n : ℕ} {v : FockSpace l}
    {P Q : Finset (Fin l)} (hv : InCorrelatedClass k n v) (hn : n ≤ l)
    (hPG : P ⊆ initialModes l n) (hQG : Q ⊆ (Finset.univ : Finset (Fin l)) \ initialModes l n)
    (hPQ : P.card = Q.card) (hvG : v (initialModes l n) ≠ 0) :
    v ((initialModes l n ∪ Q) \ P) / v (initialModes l n) =
      ∑ R ∈ boundedPairPartitions k P Q,
        (wickCoeffNu (partitionMultiplicity k R) : ℂ) * (partitionSign R : ℂ) *
          ∏ pq ∈ R, connectedAmplitude v (initialModes l n) pq.1 pq.2 :=
  wick_cumulant_decomposition hv (card_initialModes hn) hPG
    (initialModes_lt_of_subset_compl hQG) hPQ hvG

/-- Specialization to $k = 1$ (Slater states $\ket{v} \in \mathcal{G}_1$): every coefficient
$\nu(\mathbf{m}_1(\mathcal{R})) = 1$ and every block $(P', Q') \in \mathcal{R}$ has
$|P'| = |Q'| = 1$, so $v^{(c)}_{P', Q'} = v((G \cup Q') \setminus P') / v(G)$. -/
theorem slater_wick_cumulant_decomposition {l n : ℕ} {v : FockSpace l} {G P Q : Finset (Fin l)}
    (hv : InCorrelatedClass 1 n v) (hG : G.card = n) (hPG : P ⊆ G)
    (hlt : ∀ g ∈ G, ∀ q ∈ Q, g < q) (hPQ : P.card = Q.card) (hvG : v G ≠ 0) :
    v ((G ∪ Q) \ P) / v G =
      ∑ R ∈ boundedPairPartitions 1 P Q,
        (partitionSign R : ℂ) * ∏ pq ∈ R, (v ((G ∪ pq.2) \ pq.1) / v G) := by
  rw [wick_cumulant_decomposition hv hG hPG hlt hPQ hvG]
  refine Finset.sum_congr rfl fun R hR ↦ ?_
  rcases mem_boundedPairPartitions.mp hR with ⟨hp, hb⟩
  rw [wickCoeffNu_fin_one, Complex.ofReal_one, one_mul]; congr 1
  exact Finset.prod_congr rfl fun pq hpq ↦
    connectedAmplitude_card_one v G pq.2 (le_antisymm (hb pq hpq) (hp.1 pq hpq))

private lemma listShuffleSign_orderEmbOfFin_singleton {ι : Type*} [LinearOrder ι] {m : ℕ}
    (Q : Finset ι) (hQ : Q.card = m) (σ : Equiv.Perm (Fin m)) :
    listShuffleSign (List.ofFn (fun j : Fin m ↦ ({Q.orderEmbOfFin hQ (σ j)} : Finset ι))) =
      (Equiv.Perm.sign σ : ℤ) := by
  let eQ := Q.orderEmbOfFin hQ
  have hofFn : ∀ {r : ℕ} (f : Fin r → ι), Function.Injective f →
      listShuffleSign (List.ofFn (fun j : Fin r ↦ ({f j} : Finset ι))) =
        ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (if f i < f j then (1 : ℤ) else -1) := by
    intro r; induction r with
    | zero => intro _ _; simp
    | succ r ih =>
      intro f hf
      rw [List.ofFn_succ, listShuffleSign_cons,
        ih (fun j : Fin r ↦ f j.succ) (hf.comp (Fin.succ_injective r)),
        Fin.prod_univ_succ, Fin.prod_Ioi_zero]
      congr 1
      · rw [List.map_ofFn, List.prod_ofFn]; refine Finset.prod_congr rfl fun j _ ↦ ?_
        change shuffleSign ({f 0} : Finset ι) {f j.succ} = if f 0 < f j.succ then 1 else -1
        by_cases hlt : f 0 < f j.succ
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
          exact shuffleSign_eq_one_of_lt fun x hx y hy ↦ by
            rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]; exact hlt
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
          have hne : f 0 ≠ f j.succ := fun h ↦ Fin.succ_ne_zero j (hf h).symm
          have hgt : f j.succ < f 0 := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
          rw [shuffleSign_singleton_comm hne, shuffleSign_eq_one_of_lt fun x hx y hy ↦ by
            rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]; exact hgt]
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Fin.prod_Ioi_succ]
  rw [hofFn (fun j ↦ eQ (σ j)) (eQ.injective.comp σ.injective)]
  have hsign := congrArg (Units.coeHom ℤ) (Equiv.Perm.sign_eq_prod_prod_Ioi σ)
  simp only [Units.coeHom_apply, map_prod] at hsign; rw [hsign]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases h : σ i < σ j
  · simp [h, eQ.strictMono h]
  · have he : ¬ eQ (σ i) < eQ (σ j) := fun hlt ↦ h (eQ.lt_iff_lt.mp hlt)
    simp [h, he]

private lemma listShuffleSign_reverse_orderEmbOfFin_singleton {ι : Type*} [LinearOrder ι] {m : ℕ}
    (P : Finset ι) (hP : P.card = m) :
    listShuffleSign (List.ofFn (fun i : Fin m ↦ ({P.orderEmbOfFin hP i} : Finset ι))).reverse =
      (-1 : ℤ) ^ (m * (m - 1) / 2) := by
  have hrev : ∀ {r : ℕ} (f : Fin r → ι), StrictMono f →
      listShuffleSign (List.ofFn (fun i : Fin r ↦ ({f i} : Finset ι))).reverse =
        (-1 : ℤ) ^ (r * (r - 1) / 2) := by
    intro r; induction r with
    | zero => intro _ _; simp
    | succ r ih =>
      intro f hf
      have hdisj : (List.ofFn (fun i : Fin r ↦ ({f i.succ} : Finset ι))).Pairwise Disjoint :=
        List.pairwise_ofFn.mpr fun i j hij ↦ Finset.disjoint_singleton.mpr
          fun h ↦ ne_of_lt (hf (Fin.succ_lt_succ_iff.mpr hij)) h
      rw [List.ofFn_succ, listShuffleSign_reverse_cons hdisj,
        ih (fun i : Fin r ↦ f i.succ) (hf.comp Fin.strictMono_succ)]
      have hshuf : shuffleSign
          ((List.ofFn (fun i : Fin r ↦ ({f i.succ} : Finset ι))).foldr (· ∪ ·) ∅) {f 0} =
          (-1 : ℤ) ^ r := by
        rw [shuffleSign_foldr_union_left hdisj, List.map_ofFn, List.prod_ofFn]
        have hterm : ∀ i : Fin r, shuffleSign ({f i.succ} : Finset ι) {f 0} = -1 := fun i ↦ by
          have hlt : f 0 < f i.succ := hf (Fin.succ_pos i)
          rw [shuffleSign_singleton_comm (ne_of_gt hlt),
            shuffleSign_eq_one_of_lt fun x hx y hy ↦ by
              rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]; exact hlt]
        simp [hterm]
      have htri : (r + 1) * r / 2 = r * (r - 1) / 2 + r := by
        rcases r with _ | d
        · simp
        · simp only [Nat.add_sub_cancel]
          rw [show (d + 1 + 1) * (d + 1) = 2 * (d + 1) + (d + 1) * d by ring,
            Nat.mul_add_div (by decide), add_comm]
      rw [hshuf, Nat.add_sub_cancel, htri, pow_add]
  exact hrev (P.orderEmbOfFin hP) (P.orderEmbOfFin hP).strictMono

private lemma toPart_mem_boundedPairPartitions_one {l m : ℕ} (P Q : Finset (Fin l))
    (hP : P.card = m) (hQ : Q.card = m) (τ : Equiv.Perm (Fin m)) :
    Finset.univ.image
        (fun i : Fin m ↦ (({P.orderEmbOfFin hP i} : Finset (Fin l)),
          ({Q.orderEmbOfFin hQ (τ i)} : Finset (Fin l)))) ∈
      boundedPairPartitions 1 P Q := by
  let eP := P.orderEmbOfFin hP; let eQ := Q.orderEmbOfFin hQ
  refine mem_boundedPairPartitions.mpr ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro pq hpq; rcases Finset.mem_image.mp hpq with ⟨i, _, rfl⟩; simp
  · intro pq hpq; rcases Finset.mem_image.mp hpq with ⟨i, _, rfl⟩; simp
  · intro p₁ hp₁ p₂ hp₂ hne
    rcases Finset.mem_image.mp hp₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨j, _, rfl⟩
    exact Finset.disjoint_singleton.mpr (eP.injective.ne fun h ↦ hne (by subst h; rfl))
  · intro p₁ hp₁ p₂ hp₂ hne
    rcases Finset.mem_image.mp hp₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨j, _, rfl⟩
    exact Finset.disjoint_singleton.mpr
      (eQ.injective.ne (τ.injective.ne fun h ↦ hne (by subst h; rfl)))
  · ext x; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, ⟨i, rfl⟩, hxi⟩ ↦
      Finset.mem_singleton.mp hxi ▸ Finset.orderEmbOfFin_mem P hP i, fun hxP ↦ ?_⟩
    have hmem : x ∈ Set.range eP := by rw [Finset.range_orderEmbOfFin P hP]; exact hxP
    rcases hmem with ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, Finset.mem_singleton_self _⟩
  · ext y; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, ⟨i, rfl⟩, hyi⟩ ↦
      Finset.mem_singleton.mp hyi ▸ Finset.orderEmbOfFin_mem Q hQ (τ i), fun hyQ ↦ ?_⟩
    have hmem : y ∈ Set.range eQ := by rw [Finset.range_orderEmbOfFin Q hQ]; exact hyQ
    rcases hmem with ⟨j, rfl⟩; exact ⟨_, ⟨τ.symm j, rfl⟩, by simp [eQ]⟩
  · intro pq hpq; rcases Finset.mem_image.mp hpq with ⟨i, _, rfl⟩; simp

/-- Bijection between 1-bounded pair partitions $\mathrm{Part}_1(P, Q)$ (`|P| = |Q| = m`) and
permutations $\sigma \in S_m$, evaluating the single-particle partition sum as
$(-1)^{m(m-1)/2} \det [v((G \cup \{q\}) \setminus \{p\}) / v(G)]$. -/
theorem boundedPairPartitions_one_eq_det {l m : ℕ} (v : FockSpace l) (G P Q : Finset (Fin l))
    (hP : P.card = m) (hQ : Q.card = m) :
    (∑ R ∈ boundedPairPartitions 1 P Q,
      (partitionSign R : ℂ) * ∏ pq ∈ R, (v ((G ∪ pq.2) \ pq.1) / v G)) =
    ((-1 : ℤ) ^ (m * (m - 1) / 2) : ℂ) * (singleExcitationMatrix v G P Q hP hQ).det := by
  let eP := P.orderEmbOfFin hP; let eQ := Q.orderEmbOfFin hQ
  let toPart : Equiv.Perm (Fin m) → Finset (Finset (Fin l) × Finset (Fin l)) :=
    fun τ ↦ Finset.univ.image
      (fun i : Fin m ↦ (({eP i} : Finset (Fin l)), ({eQ (τ i)} : Finset (Fin l))))
  rw [Matrix.det_apply', Finset.mul_sum]; symm
  refine Finset.sum_bij (fun (σ : Equiv.Perm (Fin m)) _ ↦ toPart σ⁻¹)
    (fun σ _ ↦ toPart_mem_boundedPairPartitions_one P Q hP hQ σ⁻¹) ?_ ?_ ?_
  · intro σ₁ _ σ₂ _ heq
    refine inv_injective (Equiv.ext fun i ↦ ?_)
    have hmem : (({eP i} : Finset (Fin l)), ({eQ (σ₁⁻¹ i)} : Finset (Fin l))) ∈ toPart σ₂⁻¹ :=
      heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj hj
    have hij : j = i := eP.injective (Finset.singleton_injective h1)
    subst hij; exact (eQ.injective (Finset.singleton_injective h2)).symm
  · intro R hR
    rcases mem_boundedPairPartitions.mp hR with ⟨hp, hb⟩
    have hex : ∀ i : Fin m, ∃ j : Fin m, ({eP i}, {eQ j}) ∈ R := fun i ↦ by
      have hiP : eP i ∈ R.biUnion Prod.fst :=
        hp.2.2.2.2.1.symm ▸ Finset.orderEmbOfFin_mem P hP i
      rcases Finset.mem_biUnion.mp hiP with ⟨pq, hpqR, hi_pq1⟩
      have hc1 : pq.1.card = 1 := le_antisymm (hb pq hpqR) (hp.1 pq hpqR)
      rcases Finset.card_eq_one.mp hc1 with ⟨p', hp'⟩
      rcases Finset.card_eq_one.mp (hp.2.1 pq hpqR ▸ hc1) with ⟨q', hq'⟩
      have hp'_eq : p' = eP i := (Finset.mem_singleton.mp (hp' ▸ hi_pq1)).symm
      have hq'Q : q' ∈ Set.range eQ := by
        rw [Finset.range_orderEmbOfFin Q hQ]
        exact hp.subset_snd hpqR (hq' ▸ Finset.mem_singleton_self q')
      rcases hq'Q with ⟨j, rfl⟩; exact ⟨j, by rwa [← Prod.eta pq, hp', hp'_eq, hq'] at hpqR⟩
    let f : Fin m → Fin m := fun i ↦ (hex i).choose
    have hf_mem : ∀ i : Fin m, ({eP i}, {eQ (f i)}) ∈ R := fun i ↦ (hex i).choose_spec
    have hf_inj : Function.Injective f := fun i₁ i₂ hfeq ↦ by
      by_contra hne
      have hpne : (({eP i₁} : Finset (Fin l)), ({eQ (f i₁)} : Finset (Fin l))) ≠
          ({eP i₂}, {eQ (f i₂)}) := fun h ↦
        hne (eP.injective (Finset.singleton_injective (Prod.mk.inj h).1))
      have hdisj : Disjoint ({eQ (f i₁)} : Finset (Fin l)) {eQ (f i₂)} :=
        hp.2.2.2.1 (hf_mem i₁) (hf_mem i₂) hpne
      rw [hfeq, Finset.disjoint_self_iff_empty] at hdisj
      exact Finset.singleton_ne_empty _ hdisj
    let τ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    refine ⟨τ⁻¹, Finset.mem_univ _, ?_⟩
    rw [inv_inv]; ext pq; simp only [toPart, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ hf_mem i, fun hpqR ↦ ?_⟩
    have hc1 : pq.1.card = 1 := le_antisymm (hb pq hpqR) (hp.1 pq hpqR)
    rcases Finset.card_eq_one.mp hc1 with ⟨p', hp'⟩
    have hp'P : p' ∈ Set.range eP := by
      rw [Finset.range_orderEmbOfFin P hP]
      exact hp.subset_fst hpqR (hp' ▸ Finset.mem_singleton_self p')
    rcases hp'P with ⟨i, rfl⟩; refine ⟨i, ?_⟩; by_contra hne_pq
    have hdisj : Disjoint ({eP i} : Finset (Fin l)) pq.1 := hp.2.2.1 (hf_mem i) hpqR
      (fun h ↦ hne_pq (by simpa [τ, Equiv.ofBijective_apply] using h))
    rw [hp', Finset.disjoint_self_iff_empty] at hdisj
    exact Finset.singleton_ne_empty _ hdisj
  · intro σ _
    let τ := σ⁻¹
    let g : Fin m → Finset (Fin l) × Finset (Fin l) :=
      fun i ↦ (({eP i} : Finset (Fin l)), ({eQ (τ i)} : Finset (Fin l)))
    have hg_inj : Function.Injective g :=
      fun _ _ h ↦ eP.injective (Finset.singleton_injective (Prod.mk.inj h).1)
    have hRP : IsPairPartition P Q (toPart τ) :=
      (mem_boundedPairPartitions.mp (toPart_mem_boundedPairPartitions_one P Q hP hQ τ)).1
    have hset : (List.ofFn g).toFinset = toPart τ := by ext pq; simp [toPart, g]
    have hpsign : partitionSign (toPart τ) =
        (-1 : ℤ) ^ (m * (m - 1) / 2) * (Equiv.Perm.sign σ : ℤ) := by
      rw [partitionSign_eq (List.nodup_ofFn.mpr hg_inj) hset hRP.2.1 hRP.2.2.1 hRP.2.2.2.1]
      simp only [g, List.map_ofFn, Function.comp_def]
      rw [listShuffleSign_reverse_orderEmbOfFin_singleton P hP,
        listShuffleSign_orderEmbOfFin_singleton Q hQ τ, Equiv.Perm.sign_inv]
    have hprod : (∏ pq ∈ toPart τ, (v ((G ∪ pq.2) \ pq.1) / v G)) =
        ∏ j : Fin m, singleExcitationMatrix v G P Q hP hQ (σ j) j := by
      change (∏ pq ∈ Finset.univ.image g, (v ((G ∪ pq.2) \ pq.1) / v G)) = _
      rw [Finset.prod_image fun _ _ _ _ h ↦ hg_inj h]
      exact Fintype.prod_equiv τ (fun i ↦ v ((G ∪ (g i).2) \ (g i).1) / v G)
        (fun j ↦ singleExcitationMatrix v G P Q hP hQ (σ j) j)
        (fun i ↦ by simp [g, τ, singleExcitationMatrix_apply, eP, eQ])
    change _ = (partitionSign (toPart τ) : ℂ) * ∏ pq ∈ toPart τ, (v ((G ∪ pq.2) \ pq.1) / v G)
    rw [hpsign, hprod]; push_cast; ring

/-- Corollary recovering the Slater determinant Wick rule (`slater_wick_det`) directly from the
$k = 1$ generalized Wick cumulant expansion. -/
theorem slater_wick_det_of_cumulant {l n m : ℕ} {v : FockSpace l} {G P Q : Finset (Fin l)}
    (hv : InCorrelatedClass 1 n v) (hG : G.card = n) (hPG : P ⊆ G)
    (hlt : ∀ g ∈ G, ∀ q ∈ Q, g < q) (hP : P.card = m) (hQ : Q.card = m) (hvG : v G ≠ 0) :
    v ((G ∪ Q) \ P) / v G =
      ((-1 : ℤ) ^ (m * (m - 1) / 2) : ℂ) * (singleExcitationMatrix v G P Q hP hQ).det := by
  rw [slater_wick_cumulant_decomposition hv hG hPG hlt (hP.trans hQ.symm) hvG,
    boundedPairPartitions_one_eq_det v G P Q hP hQ]

end GeneralizedWicksRule

/-! ### 5. Non-vacuity witness for the generalized Wick cumulant expansion -/

section NonVacuity

/-- Non-vacuity of `wick_cumulant_decomposition_initialModes` at $k = 1$ on the unit-normalized
non-basis Slater witness `slaterWitnessOrdered` ($(l, n) = (4, 2)$, $P = \{0, 1\}$,
$Q = \{2, 3\}$), where both sides evaluate to $1 \neq 0$. -/
theorem slaterWitnessOrdered_cumulant_nonvacuous :
    let v := slaterWitnessOrdered
    let G := initialModes 4 2
    let P : Finset (Fin 4) := {0, 1}
    let Q : Finset (Fin 4) := {2, 3}
    fockNormSq v = 1 ∧
      InCorrelatedClass 1 2 v ∧
      v G ≠ 0 ∧
      v ((G ∪ Q) \ P) / v G = 1 ∧
      (∑ R ∈ boundedPairPartitions 1 P Q,
        (wickCoeffNu (partitionMultiplicity 1 R) : ℂ) * (partitionSign R : ℂ) *
          ∏ pq ∈ R, connectedAmplitude v G pq.1 pq.2) = 1 := by
  dsimp only
  obtain ⟨hnorm, hG1, hvG, hvexc, _⟩ := slaterWitnessOrdered_nonvacuous
  have hvG_ne : slaterWitnessOrdered (initialModes 4 2) ≠ 0 := by rw [hvG]; norm_num
  have hinit : initialModes 4 2 = ({0, 1} : Finset (Fin 4)) := by
    rw [initialModes_def]; decide
  have hratio : slaterWitnessOrdered ((initialModes 4 2 ∪ {2, 3}) \ {0, 1}) /
      slaterWitnessOrdered (initialModes 4 2) = 1 := by rw [hvexc, hvG]; norm_num
  refine ⟨hnorm, hG1, hvG_ne, hratio, ?_⟩
  rw [← wick_cumulant_decomposition_initialModes hG1 (by decide) (by rw [hinit])
    (by rw [hinit]; decide) (by decide) hvG_ne, hratio]

end NonVacuity

end Papers.arxiv_2309_07956
