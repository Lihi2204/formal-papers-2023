module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben DalFavero, Rahul Sarkar, Jeremiah
   Rowland, Daan Camps, Nicolas Sawaya, Ryan LaRose, "Measurement reduction for expectation
   values via fine-grained commutativity", arXiv:2312.11840, https://arxiv.org/abs/2312.11840.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11840.KCommutativity
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Measurement Reduction Metrics, Sorted Insertion, and Threshold $k^*(H)$

This module formalizes the measurement-reduction framework of Section 3
(`sec:results-measurement-reduction`, `main.tex:306-340`) of DalFavero et al., *Measurement
reduction for expectation values via fine-grained commutativity* (`arXiv:2312.11840`):

* `PauliHamiltonian`: finite Pauli-string Hamiltonians $H = \sum_i c_i P_i$ on $n$ qubits.
* `ValidKGrouping`: partitions of the Hamiltonian terms into nonempty, disjoint, pairwise
  $k$-commuting groups.
* `rHat`: the measurement-reduction metric $\hat{R}$ (`eqn:rhat`, `main.tex:328-333`), together
  with the sharp single-group upper bound (`rHat_le_singleGroup`,
  `rHat_lt_singleGroup_of_two_le_card`).
* `maxRHat`, `minGroups`, `globalMaxRHat`, `kStar`, and `kStarMinGroups`: optimal measurement
  reduction and saturation thresholds $k^*(H)$.
* `sortedInsertion`: the greedy sorted-insertion grouping algorithm (`main.tex:323`), proved to
  produce a valid $k$-commuting grouping (`sortedInsertion_valid`) and to collapse to a single
  group whenever all terms pairwise $k$-commute (`sortedInsertion_eq_singleGroup`).
* `crawford_rhat_vs_ngroups_example`: the concrete 2-qubit Hamiltonian from `main.tex:326`
  (borrowed from Crawford et al.) showing that minimizing group count can yield strictly smaller
  $\hat{R}$.
-/

public section

namespace Papers.arxiv_2312_11840

open InformationTheory.Coding

section MeasurementReduction

/-- A Pauli Hamiltonian on `n` qubits: a finite indexed collection of real coefficients and
`n`-qubit Pauli strings representing `H = ∑ i, c_i P_i`. -/
@[ext]
structure PauliHamiltonian (n : ℕ) where
  /-- Number of Pauli terms in the Hamiltonian. -/
  numTerms : ℕ
  /-- Real coefficient of each term. -/
  coeff : Fin numTerms → ℝ
  /-- Pauli string of each term. -/
  pauli : Fin numTerms → PauliOp (Fin n)

/-- A partition `G` of the term indices `Fin H.numTerms` into nonempty, pairwise disjoint,
pairwise `k`-commuting groups. -/
def ValidKGrouping {n : ℕ} (k : ℕ) (H : PauliHamiltonian n)
    (G : Finset (Finset (Fin H.numTerms))) : Prop :=
  (∀ g ∈ G, g.Nonempty) ∧
  G.biUnion id = Finset.univ ∧
  (G : Set (Finset (Fin H.numTerms))).PairwiseDisjoint id ∧
  ∀ g ∈ G, ∀ i ∈ g, ∀ j ∈ g, KCommute k (H.pauli i) (H.pauli j)

theorem validKGrouping_iff {n : ℕ} {k : ℕ} {H : PauliHamiltonian n}
    {G : Finset (Finset (Fin H.numTerms))} :
    ValidKGrouping k H G ↔
      (∀ g ∈ G, g.Nonempty) ∧
      G.biUnion id = Finset.univ ∧
      (G : Set (Finset (Fin H.numTerms))).PairwiseDisjoint id ∧
      ∀ g ∈ G, ∀ i ∈ g, ∀ j ∈ g, KCommute k (H.pauli i) (H.pauli j) := by
  rfl

/-- The trivial singleton partition placing each term into its own group. -/
def singletonGrouping {n : ℕ} (H : PauliHamiltonian n) : Finset (Finset (Fin H.numTerms)) :=
  Finset.univ.image fun i ↦ {i}

theorem singletonGrouping_valid {n : ℕ} (k : ℕ) (H : PauliHamiltonian n) :
    ValidKGrouping k H (singletonGrouping H) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hg
    exact Finset.singleton_nonempty i
  · ext i
    simp only [singletonGrouping, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and, id_eq, iff_true]
    exact ⟨{i}, ⟨i, rfl⟩, Finset.mem_singleton_self i⟩
  · intro g₁ hg₁ g₂ hg₂ hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg₁)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg₂)
    have hij : i ≠ j := fun h ↦ hne (by rw [h])
    exact Finset.disjoint_singleton.mpr hij
  · intro g hg a ha b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hg
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
    exact kCommute_refl k (H.pauli i)

/-- The single-group partition `{Finset.univ}` (valid iff `H.numTerms > 0` and all terms pairwise
`k`-commute). -/
def singleGroup {n : ℕ} (H : PauliHamiltonian n) : Finset (Finset (Fin H.numTerms)) :=
  {Finset.univ}

theorem singleGroup_valid_iff {n : ℕ} {k : ℕ} {H : PauliHamiltonian n} :
    ValidKGrouping k H (singleGroup H) ↔
      0 < H.numTerms ∧ ∀ i j : Fin H.numTerms, KCommute k (H.pauli i) (H.pauli j) := by
  constructor
  · rintro ⟨hne, _, _, hcomm⟩
    have hmem : Finset.univ ∈ singleGroup H := Finset.mem_singleton_self _
    obtain ⟨i, _⟩ := hne Finset.univ hmem
    exact ⟨Fin.pos i, fun a b ↦ hcomm Finset.univ hmem a (Finset.mem_univ a) b (Finset.mem_univ b)⟩
  · rintro ⟨hpos, hcomm⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro g hg
      rw [Finset.mem_singleton.mp hg]
      exact ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
    · simp [singleGroup]
    · intro g₁ hg₁ g₂ hg₂ hne
      rw [Finset.mem_coe, singleGroup, Finset.mem_singleton] at hg₁ hg₂
      exact (hne (hg₁.trans hg₂.symm)).elim
    · intro g hg a _ b _
      exact hcomm a b

theorem eq_singleGroup_of_card_eq_one {n : ℕ} {k : ℕ} {H : PauliHamiltonian n}
    {G : Finset (Finset (Fin H.numTerms))} (hG : ValidKGrouping k H G) (hcard : G.card = 1) :
    G = singleGroup H := by
  obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp hcard
  have hcov : g = Finset.univ := by simpa using hG.2.1
  rw [hcov]; rfl

theorem two_le_card_of_not_forall_kCommute {n : ℕ} {k : ℕ} {H : PauliHamiltonian n}
    {G : Finset (Finset (Fin H.numTerms))} (hG : ValidKGrouping k H G)
    (hnot : ¬ ∀ i j : Fin H.numTerms, KCommute k (H.pauli i) (H.pauli j)) :
    2 ≤ G.card := by
  by_contra hlt
  push Not at hlt
  have hne : G.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hnot
    intro i
    have hi : i ∈ G.biUnion id := by rw [hG.2.1]; exact Finset.mem_univ i
    simp [hempty] at hi
  have hcard1 : G.card = 1 := by
    have hpos : 0 < G.card := Finset.card_pos.mpr hne
    omega
  have hEq := eq_singleGroup_of_card_eq_one hG hcard1
  rw [hEq] at hG
  exact hnot (singleGroup_valid_iff.mp hG).2

/-- The measurement-reduction metric `R̂` (`eqn:rhat`, `main.tex:328-333`):
`R̂(H, G) = ( (∑ g ∈ G, ∑ j ∈ g, |c_j|) / (∑ g ∈ G, √(∑ j ∈ g, |c_j|^2)) ) ^ 2`. -/
noncomputable def rHat {n : ℕ} (H : PauliHamiltonian n)
    (G : Finset (Finset (Fin H.numTerms))) : ℝ :=
  ((∑ g ∈ G, ∑ j ∈ g, |H.coeff j|) /
    (∑ g ∈ G, Real.sqrt (∑ j ∈ g, |H.coeff j| ^ 2))) ^ 2

theorem rHat_def {n : ℕ} (H : PauliHamiltonian n) (G : Finset (Finset (Fin H.numTerms))) :
    rHat H G =
      ((∑ g ∈ G, ∑ j ∈ g, |H.coeff j|) /
        (∑ g ∈ G, Real.sqrt (∑ j ∈ g, |H.coeff j| ^ 2))) ^ 2 := by
  rfl

/-- For any valid grouping, `R̂(H, G)` is bounded above by the single-group value
`R̂(H, {Finset.univ})`. -/
theorem rHat_le_singleGroup {n : ℕ} {k : ℕ} {H : PauliHamiltonian n}
    {G : Finset (Finset (Fin H.numTerms))} (hG : ValidKGrouping k H G) :
    rHat H G ≤ rHat H (singleGroup H) := by
  obtain ⟨_, hcov, hdisj, _⟩ := hG
  have hnum : (∑ g ∈ G, ∑ j ∈ g, |H.coeff j|) = ∑ j : Fin H.numTerms, |H.coeff j| := by
    rw [← hcov, Finset.sum_biUnion hdisj]; rfl
  have hsqsum : (∑ g ∈ G, ∑ j ∈ g, |H.coeff j| ^ 2) = ∑ j : Fin H.numTerms, |H.coeff j| ^ 2 := by
    rw [← hcov, Finset.sum_biUnion hdisj]; rfl
  let S : Finset (Fin H.numTerms) → ℝ := fun g ↦ ∑ j ∈ g, |H.coeff j| ^ 2
  have hS_nonneg : ∀ g ∈ G, 0 ≤ S g := fun g _ ↦
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hden_le : Real.sqrt (∑ j : Fin H.numTerms, |H.coeff j| ^ 2) ≤
      ∑ g ∈ G, Real.sqrt (S g) := by
    rw [← hsqsum, Real.sqrt_le_iff]
    refine ⟨Finset.sum_nonneg fun g _ ↦ Real.sqrt_nonneg _, ?_⟩
    rw [sq, Finset.sum_mul_sum]
    have hsplit : (∑ g ∈ G, ∑ g' ∈ G, Real.sqrt (S g) * Real.sqrt (S g')) =
        (∑ g ∈ G, S g) + ∑ g ∈ G, ∑ g' ∈ G.erase g, Real.sqrt (S g) * Real.sqrt (S g') := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      rw [← Finset.add_sum_erase G (fun g' ↦ Real.sqrt (S g) * Real.sqrt (S g')) hg,
        Real.mul_self_sqrt (hS_nonneg g hg)]
    rw [hsplit]
    have hcross : 0 ≤ ∑ g ∈ G, ∑ g' ∈ G.erase g, Real.sqrt (S g) * Real.sqrt (S g') :=
      Finset.sum_nonneg fun g _ ↦ Finset.sum_nonneg fun g' _ ↦
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith
  have hnum_nonneg : 0 ≤ ∑ j : Fin H.numTerms, |H.coeff j| :=
    Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  rw [rHat_def, rHat_def, hnum]
  simp only [singleGroup, Finset.sum_singleton]
  by_cases hD0 : Real.sqrt (∑ j : Fin H.numTerms, |H.coeff j| ^ 2) = 0
  · have hsum_sq0 : ∑ j : Fin H.numTerms, |H.coeff j| ^ 2 = 0 := by
      have h0 : 0 ≤ ∑ j : Fin H.numTerms, |H.coeff j| ^ 2 :=
        Finset.sum_nonneg fun j _ ↦ sq_nonneg _
      exact (Real.sqrt_eq_zero h0).mp hD0
    have hall0 : ∀ j : Fin H.numTerms, |H.coeff j| = 0 := by
      intro j
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg |H.coeff i|)).mp
        hsum_sq0 j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hj
    have hN0 : ∑ j : Fin H.numTerms, |H.coeff j| = 0 :=
      Finset.sum_eq_zero fun j _ ↦ hall0 j
    simp [hN0]
  · have hD0_pos : 0 < Real.sqrt (∑ j : Fin H.numTerms, |H.coeff j| ^ 2) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hD0)
    have hD_pos : 0 < ∑ g ∈ G, Real.sqrt (S g) := lt_of_lt_of_le hD0_pos hden_le
    have hdiv_le : (∑ j : Fin H.numTerms, |H.coeff j|) / (∑ g ∈ G, Real.sqrt (S g)) ≤
        (∑ j : Fin H.numTerms, |H.coeff j|) /
          Real.sqrt (∑ j : Fin H.numTerms, |H.coeff j| ^ 2) :=
      div_le_div_of_nonneg_left hnum_nonneg hD0_pos hden_le
    exact pow_le_pow_left₀ (div_nonneg hnum_nonneg hD_pos.le) hdiv_le 2

/-- Whenever all coefficients of `H` are nonzero and a valid grouping `G` uses at least `2`
groups, `R̂(H, G)` is strictly less than the single-group value `R̂(H, {Finset.univ})`. -/
theorem rHat_lt_singleGroup_of_two_le_card {n : ℕ} {k : ℕ} {H : PauliHamiltonian n}
    {G : Finset (Finset (Fin H.numTerms))} (hG : ValidKGrouping k H G)
    (hcoeff : ∀ j : Fin H.numTerms, H.coeff j ≠ 0) (hcard : 2 ≤ G.card) :
    rHat H G < rHat H (singleGroup H) := by
  obtain ⟨hne, hcov, hdisj, _⟩ := hG
  have hnum : (∑ g ∈ G, ∑ j ∈ g, |H.coeff j|) = ∑ j : Fin H.numTerms, |H.coeff j| := by
    rw [← hcov, Finset.sum_biUnion hdisj]; rfl
  have hsqsum : (∑ g ∈ G, ∑ j ∈ g, |H.coeff j| ^ 2) = ∑ j : Fin H.numTerms, |H.coeff j| ^ 2 := by
    rw [← hcov, Finset.sum_biUnion hdisj]; rfl
  let S : Finset (Fin H.numTerms) → ℝ := fun g ↦ ∑ j ∈ g, |H.coeff j| ^ 2
  have hS_pos : ∀ g ∈ G, 0 < S g := fun g hg ↦ by
    obtain ⟨j, hj⟩ := hne g hg
    have hterm : 0 < |H.coeff j| ^ 2 := sq_pos_of_pos (abs_pos.mpr (hcoeff j))
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨j, hj, hterm⟩
  obtain ⟨g₁, hg₁, g₂, hg₂, hgne⟩ := Finset.one_lt_card.mp (by omega : 1 < G.card)
  have hden_lt : Real.sqrt (∑ j : Fin H.numTerms, |H.coeff j| ^ 2) <
      ∑ g ∈ G, Real.sqrt (S g) := by
    have hD_nonneg : 0 ≤ ∑ g ∈ G, Real.sqrt (S g) :=
      Finset.sum_nonneg fun g _ ↦ Real.sqrt_nonneg _
    have hD0_nonneg : 0 ≤ ∑ j : Fin H.numTerms, |H.coeff j| ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    rw [← Real.sqrt_sq hD_nonneg]
    apply Real.sqrt_lt_sqrt hD0_nonneg
    rw [← hsqsum, sq, Finset.sum_mul_sum]
    have hsplit : (∑ g ∈ G, ∑ g' ∈ G, Real.sqrt (S g) * Real.sqrt (S g')) =
        (∑ g ∈ G, S g) + ∑ g ∈ G, ∑ g' ∈ G.erase g, Real.sqrt (S g) * Real.sqrt (S g') := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      rw [← Finset.add_sum_erase G (fun g' ↦ Real.sqrt (S g) * Real.sqrt (S g')) hg,
        Real.mul_self_sqrt (hS_pos g hg).le]
    rw [hsplit]
    have hcross_pos : 0 < ∑ g ∈ G, ∑ g' ∈ G.erase g, Real.sqrt (S g) * Real.sqrt (S g') := by
      refine Finset.sum_pos'
        (fun g _ ↦ Finset.sum_nonneg fun g' _ ↦
          mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        ⟨g₁, hg₁, ?_⟩
      refine Finset.sum_pos'
        (fun g' _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        ⟨g₂, Finset.mem_erase.mpr ⟨hgne.symm, hg₂⟩,
          mul_pos (Real.sqrt_pos.mpr (hS_pos g₁ hg₁)) (Real.sqrt_pos.mpr (hS_pos g₂ hg₂))⟩
    linarith
  obtain ⟨j₀, _⟩ := hne g₁ hg₁
  have hnum_pos : 0 < ∑ j : Fin H.numTerms, |H.coeff j| :=
    Finset.sum_pos' (fun j _ ↦ abs_nonneg _) ⟨j₀, Finset.mem_univ j₀, abs_pos.mpr (hcoeff j₀)⟩
  have hD0_pos : 0 < Real.sqrt (∑ j : Fin H.numTerms, |H.coeff j| ^ 2) :=
    Real.sqrt_pos.mpr (Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
      ⟨j₀, Finset.mem_univ j₀, sq_pos_of_pos (abs_pos.mpr (hcoeff j₀))⟩)
  have hD_pos : 0 < ∑ g ∈ G, Real.sqrt (S g) := lt_trans hD0_pos hden_lt
  rw [rHat_def, rHat_def, hnum]
  simp only [singleGroup, Finset.sum_singleton]
  have hdiv_lt : (∑ j : Fin H.numTerms, |H.coeff j|) / (∑ g ∈ G, Real.sqrt (S g)) <
      (∑ j : Fin H.numTerms, |H.coeff j|) /
        Real.sqrt (∑ j : Fin H.numTerms, |H.coeff j| ^ 2) :=
    div_lt_div_of_pos_left hnum_pos hD0_pos hden_lt
  exact pow_lt_pow_left₀ hdiv_lt (div_nonneg hnum_pos.le hD_pos.le) (by norm_num)

/-- The finite set of all valid `k`-commuting groupings of `H`. -/
noncomputable def validKGroupings {n : ℕ} (k : ℕ) (H : PauliHamiltonian n) :
    Finset (Finset (Finset (Fin H.numTerms))) := by
  classical
  exact Finset.univ.filter (ValidKGrouping k H)

theorem mem_validKGroupings_iff {n : ℕ} {k : ℕ} {H : PauliHamiltonian n}
    {G : Finset (Finset (Fin H.numTerms))} :
    G ∈ validKGroupings k H ↔ ValidKGrouping k H G := by
  classical
  simp [validKGroupings]

theorem validKGroupings_nonempty {n : ℕ} (k : ℕ) (H : PauliHamiltonian n) :
    (validKGroupings k H).Nonempty :=
  ⟨singletonGrouping H, mem_validKGroupings_iff.mpr (singletonGrouping_valid k H)⟩

/-- Optimal measurement-reduction value `maxRHat H k`: maximum of `R̂(H, G)` over all valid
`k`-commuting groupings `G` of `H`. -/
noncomputable def maxRHat {n : ℕ} (H : PauliHamiltonian n) (k : ℕ) : ℝ :=
  ((validKGroupings k H).image (rHat H)).max' ((validKGroupings_nonempty k H).image _)

theorem rHat_le_maxRHat {n : ℕ} {k : ℕ} {H : PauliHamiltonian n}
    {G : Finset (Finset (Fin H.numTerms))} (hG : ValidKGrouping k H G) :
    rHat H G ≤ maxRHat H k :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem (rHat H) (mem_validKGroupings_iff.mpr hG))

theorem exists_validKGrouping_rHat_eq_maxRHat {n : ℕ} (H : PauliHamiltonian n) (k : ℕ) :
    ∃ G, ValidKGrouping k H G ∧ rHat H G = maxRHat H k := by
  have hmem := Finset.max'_mem ((validKGroupings k H).image (rHat H))
    ((validKGroupings_nonempty k H).image _)
  obtain ⟨G, hG, hEq⟩ := Finset.mem_image.mp hmem
  exact ⟨G, mem_validKGroupings_iff.mp hG, hEq⟩

theorem maxRHat_le_singleGroup {n : ℕ} (H : PauliHamiltonian n) (k : ℕ) :
    maxRHat H k ≤ rHat H (singleGroup H) := by
  obtain ⟨G, hG, hEq⟩ := exists_validKGrouping_rHat_eq_maxRHat H k
  rw [← hEq]
  exact rHat_le_singleGroup hG

/-- Minimum number of `k`-commuting groups needed to partition `H`. -/
noncomputable def minGroups {n : ℕ} (H : PauliHamiltonian n) (k : ℕ) : ℕ :=
  ((validKGroupings k H).image Finset.card).min' ((validKGroupings_nonempty k H).image _)

theorem minGroups_le_card {n : ℕ} {k : ℕ} {H : PauliHamiltonian n}
    {G : Finset (Finset (Fin H.numTerms))} (hG : ValidKGrouping k H G) :
    minGroups H k ≤ G.card :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem Finset.card (mem_validKGroupings_iff.mpr hG))

theorem exists_validKGrouping_card_eq_minGroups {n : ℕ} (H : PauliHamiltonian n) (k : ℕ) :
    ∃ G, ValidKGrouping k H G ∧ G.card = minGroups H k := by
  have hmem := Finset.min'_mem ((validKGroupings k H).image Finset.card)
    ((validKGroupings_nonempty k H).image _)
  obtain ⟨G, hG, hEq⟩ := Finset.mem_image.mp hmem
  exact ⟨G, mem_validKGroupings_iff.mp hG, hEq⟩

/-- Global maximum of `maxRHat H k` over `1 ≤ k ≤ n`. -/
noncomputable def globalMaxRHat {n : ℕ} (H : PauliHamiltonian n) : ℝ :=
  if hn : 1 ≤ n then
    ((Finset.Icc 1 n).image (maxRHat H)).max' ((Finset.nonempty_Icc.mpr hn).image _)
  else
    maxRHat H 1

theorem maxRHat_le_globalMaxRHat {n : ℕ} (H : PauliHamiltonian n) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) : maxRHat H k ≤ globalMaxRHat H := by
  have hn : 1 ≤ n := le_trans hk1 hkn
  simp only [globalMaxRHat, hn, ↓reduceDIte]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem (maxRHat H) (Finset.mem_Icc.mpr ⟨hk1, hkn⟩))

theorem globalMaxRHat_le_singleGroup {n : ℕ} (H : PauliHamiltonian n) :
    globalMaxRHat H ≤ rHat H (singleGroup H) := by
  by_cases hn : 1 ≤ n
  · simp only [globalMaxRHat, hn, ↓reduceDIte]
    refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    exact maxRHat_le_singleGroup H k
  · simp only [globalMaxRHat, hn, ↓reduceDIte]
    exact maxRHat_le_singleGroup H 1

theorem maxRHat_eq_of_validKGroupings_eq {n : ℕ} {H : PauliHamiltonian n} {k₁ k₂ : ℕ}
    (h : validKGroupings k₁ H = validKGroupings k₂ H) :
    maxRHat H k₁ = maxRHat H k₂ := by
  simp only [maxRHat, h]

/-- The saturation threshold `k*(H)` (`main.tex:338-339, 413-417`): the smallest block size
`k ∈ [1, n]` at which `maxRHat H k` achieves its maximum over `1 ≤ k ≤ n` (and `0` if `n = 0`). -/
noncomputable def kStar {n : ℕ} (H : PauliHamiltonian n) : ℕ := by
  classical
  exact if h : ((Finset.Icc 1 n).filter fun k ↦ maxRHat H k = globalMaxRHat H).Nonempty then
    ((Finset.Icc 1 n).filter fun k ↦ maxRHat H k = globalMaxRHat H).min' h
  else 0

theorem kStar_zero (H : PauliHamiltonian 0) : kStar H = 0 := by
  classical
  simp [kStar]

theorem kStar_eq_of_lt_and_eq {n : ℕ} {H : PauliHamiltonian n} {k₀ : ℕ}
    (hk₀1 : 1 ≤ k₀) (hk₀n : k₀ ≤ n)
    (heq : maxRHat H k₀ = globalMaxRHat H)
    (hlt : ∀ k, 1 ≤ k → k < k₀ → maxRHat H k < globalMaxRHat H) :
    kStar H = k₀ := by
  classical
  let S := (Finset.Icc 1 n).filter fun k ↦ maxRHat H k = globalMaxRHat H
  have hk₀_mem : k₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk₀1, hk₀n⟩, heq⟩
  have hne : S.Nonempty := ⟨k₀, hk₀_mem⟩
  have hkStar_eq : kStar H = S.min' hne := by
    change (if h : S.Nonempty then S.min' h else 0) = S.min' hne
    simp only [hne, ↓reduceDIte]
  rw [hkStar_eq]
  apply le_antisymm
  · exact Finset.min'_le S k₀ hk₀_mem
  · have hmin_mem := Finset.min'_mem S hne
    rw [Finset.mem_filter, Finset.mem_Icc] at hmin_mem
    by_contra hlt'
    push Not at hlt'
    exact (hlt _ hmin_mem.1.1 hlt').ne hmin_mem.2

theorem kStar_one (H : PauliHamiltonian 1) : kStar H = 1 :=
  kStar_eq_of_lt_and_eq le_rfl le_rfl (by simp [globalMaxRHat]) (fun _ hk1 hlt ↦ by omega)

theorem kStar_eq_one_of_const {n : ℕ} (hn : 1 ≤ n) {H : PauliHamiltonian n}
    (hconst : ∀ k, 1 ≤ k → k ≤ n → maxRHat H k = maxRHat H 1) : kStar H = 1 := by
  have hglob : globalMaxRHat H = maxRHat H 1 := by
    simp only [globalMaxRHat, hn, ↓reduceDIte]
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
      rw [hconst k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2]
    · exact Finset.le_max' _ _
        (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩))
  exact kStar_eq_of_lt_and_eq le_rfl hn hglob.symm (fun _ hk1 hlt ↦ by omega)

/-- If `H` has nonzero coefficients and at least one term, all terms pairwise `k₀`-commute
(`1 ≤ k₀ ≤ n`), and for every `1 ≤ k < k₀` some pair fails to `k`-commute, then `kStar H = k₀`. -/
theorem kStar_eq_of_singleGroup_threshold {n : ℕ} {H : PauliHamiltonian n} {k₀ : ℕ}
    (hk₀1 : 1 ≤ k₀) (hk₀n : k₀ ≤ n) (hpos : 0 < H.numTerms)
    (hcoeff : ∀ j : Fin H.numTerms, H.coeff j ≠ 0)
    (hall : ∀ i j : Fin H.numTerms, KCommute k₀ (H.pauli i) (H.pauli j))
    (hnot_lt : ∀ k, 1 ≤ k → k < k₀ →
      ¬ ∀ i j : Fin H.numTerms, KCommute k (H.pauli i) (H.pauli j)) :
    kStar H = k₀ := by
  have hsingle : ValidKGrouping k₀ H (singleGroup H) :=
    singleGroup_valid_iff.mpr ⟨hpos, hall⟩
  have hmax : maxRHat H k₀ = rHat H (singleGroup H) :=
    le_antisymm (maxRHat_le_singleGroup H k₀) (rHat_le_maxRHat hsingle)
  have hglob : globalMaxRHat H = rHat H (singleGroup H) := by
    apply le_antisymm
    · have hn1 : 1 ≤ n := le_trans hk₀1 hk₀n
      simp only [globalMaxRHat, hn1, ↓reduceDIte]
      refine Finset.max'_le _ _ _ fun y hy ↦ ?_
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
      exact maxRHat_le_singleGroup H k
    · rw [← hmax]
      exact maxRHat_le_globalMaxRHat H hk₀1 hk₀n
  refine kStar_eq_of_lt_and_eq hk₀1 hk₀n (hmax.trans hglob.symm) ?_
  intro k hk1 hklt
  obtain ⟨G, hG, hEq⟩ := exists_validKGrouping_rHat_eq_maxRHat H k
  rw [← hEq, hglob]
  exact rHat_lt_singleGroup_of_two_le_card hG hcoeff
    (two_le_card_of_not_forall_kCommute hG (hnot_lt k hk1 hklt))

/-- Minimum-groups saturation threshold `kStarMinGroups H`: the smallest `k ∈ [1, n]` at which
`minGroups H k` achieves its minimum over `1 ≤ k ≤ n` (and `0` if `n = 0`). -/
noncomputable def kStarMinGroups {n : ℕ} (H : PauliHamiltonian n) : ℕ := by
  classical
  exact if hn : 1 ≤ n then
    let m := ((Finset.Icc 1 n).image (minGroups H)).min' ((Finset.nonempty_Icc.mpr hn).image _)
    if h : ((Finset.Icc 1 n).filter fun k ↦ minGroups H k = m).Nonempty then
      ((Finset.Icc 1 n).filter fun k ↦ minGroups H k = m).min' h
    else 0
  else 0

theorem kStarMinGroups_eq_one_of_const {n : ℕ} (hn : 1 ≤ n) {H : PauliHamiltonian n} {c : ℕ}
    (hconst : ∀ k, 1 ≤ k → k ≤ n → minGroups H k = c) : kStarMinGroups H = 1 := by
  classical
  let m := ((Finset.Icc 1 n).image (minGroups H)).min' ((Finset.nonempty_Icc.mpr hn).image _)
  have hmc : m = c := by
    apply le_antisymm
    · refine Finset.min'_le _ c (Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, ?_⟩)
      exact hconst 1 le_rfl hn
    · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
      rw [hconst k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2]
  let S := (Finset.Icc 1 n).filter fun k ↦ minGroups H k = m
  have h1 : 1 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_Icc, hmc]
    exact ⟨⟨le_rfl, hn⟩, hconst 1 le_rfl hn⟩
  have hne : S.Nonempty := ⟨1, h1⟩
  have hEq : kStarMinGroups H = S.min' hne := by
    simp only [kStarMinGroups, hn, ↓reduceDIte]
    change (if h : S.Nonempty then S.min' h else 0) = S.min' hne
    simp only [hne, ↓reduceDIte]
  rw [hEq]
  apply le_antisymm
  · exact Finset.min'_le S 1 h1
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem S hne)).1).1

/-- Greedy insertion step for sorted insertion (`main.tex:323`): insert term `i` into the first
group in `gs` whose elements all `k`-commute with `H.pauli i`, or append `{i}` as a new group. -/
noncomputable def greedyInsertStep {n : ℕ} (k : ℕ) (H : PauliHamiltonian n) (i : Fin H.numTerms) :
    List (Finset (Fin H.numTerms)) → List (Finset (Fin H.numTerms))
  | [] => [{i}]
  | g :: gs =>
      @ite _ (∀ j ∈ g, KCommute k (H.pauli i) (H.pauli j)) (Classical.propDecidable _)
        (insert i g :: gs) (g :: greedyInsertStep k H i gs)

/-- Greedy grouping of a list of term indices using `greedyInsertStep`. -/
noncomputable def greedyInsertList {n : ℕ} (k : ℕ) (H : PauliHamiltonian n) :
    List (Fin H.numTerms) → List (Finset (Fin H.numTerms))
  | [] => []
  | i :: is => greedyInsertStep k H i (greedyInsertList k H is)

/-- The sorted insertion algorithm (`main.tex:323`): sort terms by descending `|H.coeff i|`
and greedily insert into `k`-commuting groups. -/
noncomputable def sortedInsertionList {n : ℕ} (k : ℕ) (H : PauliHamiltonian n) :
    List (Finset (Fin H.numTerms)) :=
  let sorted := (List.finRange H.numTerms).mergeSort fun i j ↦
    @decide (|H.coeff j| ≤ |H.coeff i|) (Classical.propDecidable _)
  greedyInsertList k H sorted.reverse

/-- `Finset` of groups produced by sorted insertion. -/
noncomputable def sortedInsertion {n : ℕ} (k : ℕ) (H : PauliHamiltonian n) :
    Finset (Finset (Fin H.numTerms)) :=
  (sortedInsertionList k H).toFinset

private lemma mem_foldr_union_iff {α : Type*} [DecidableEq α] (x : α)
    (gs : List (Finset α)) : x ∈ gs.foldr (· ∪ ·) ∅ ↔ ∃ g ∈ gs, x ∈ g := by
  induction gs with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨g, hg, hxg⟩)
      · exact ⟨hd, Or.inl rfl, h⟩
      · exact ⟨g, Or.inr hg, hxg⟩
    · rintro ⟨g, rfl | hg, hxg⟩
      · exact Or.inl hxg
      · exact Or.inr ⟨g, hg, hxg⟩

private lemma greedyInsertStep_props {n : ℕ} (k : ℕ) (H : PauliHamiltonian n)
    (i : Fin H.numTerms) (gs : List (Finset (Fin H.numTerms)))
    (hne : ∀ g ∈ gs, g.Nonempty)
    (hcomm : ∀ g ∈ gs, ∀ a ∈ g, ∀ b ∈ g, KCommute k (H.pauli a) (H.pauli b))
    (hfresh : ∀ g ∈ gs, i ∉ g)
    (hdisj : gs.Pairwise Disjoint) :
    let gs' := greedyInsertStep k H i gs
    (∀ g ∈ gs', g.Nonempty) ∧
    (∀ g ∈ gs', ∀ a ∈ g, ∀ b ∈ g, KCommute k (H.pauli a) (H.pauli b)) ∧
    (gs'.foldr (· ∪ ·) ∅ = insert i (gs.foldr (· ∪ ·) ∅)) ∧
    gs'.Pairwise Disjoint := by
  induction gs with
  | nil =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro g hg; rw [List.mem_singleton.mp hg]; exact Finset.singleton_nonempty i
    · intro g hg a ha b hb
      rw [List.mem_singleton.mp hg] at ha hb
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
      exact kCommute_refl k (H.pauli i)
    · simp [greedyInsertStep]
    · simp [greedyInsertStep]
  | cons g gs ih =>
    simp only [greedyInsertStep]
    have hg_ne : g.Nonempty := hne g List.mem_cons_self
    have hgs_ne : ∀ g' ∈ gs, g'.Nonempty := fun g' hg' ↦ hne g' (List.mem_cons_of_mem g hg')
    have hg_comm : ∀ a ∈ g, ∀ b ∈ g, KCommute k (H.pauli a) (H.pauli b) :=
      hcomm g List.mem_cons_self
    have hgs_comm : ∀ g' ∈ gs, ∀ a ∈ g', ∀ b ∈ g', KCommute k (H.pauli a) (H.pauli b) :=
      fun g' hg' ↦ hcomm g' (List.mem_cons_of_mem g hg')
    have hg_fresh : i ∉ g := hfresh g List.mem_cons_self
    have hgs_fresh : ∀ g' ∈ gs, i ∉ g' := fun g' hg' ↦ hfresh g' (List.mem_cons_of_mem g hg')
    obtain ⟨hg_disj, hgs_disj⟩ := List.pairwise_cons.mp hdisj
    split_ifs with hfit
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro g' hg'
        rcases List.mem_cons.mp hg' with rfl | hg'
        · exact Finset.insert_nonempty i g
        · exact hgs_ne g' hg'
      · intro g' hg' a ha b hb
        rcases List.mem_cons.mp hg' with rfl | hg'
        · rcases Finset.mem_insert.mp ha with haeq | ha <;>
            rcases Finset.mem_insert.mp hb with hbeq | hb
          · rw [haeq, hbeq]; exact kCommute_refl k (H.pauli i)
          · rw [haeq]; exact hfit b hb
          · rw [hbeq]; exact kCommute_symm (hfit a ha)
          · exact hg_comm a ha b hb
        · exact hgs_comm g' hg' a ha b hb
      · simp [Finset.insert_union]
      · refine List.pairwise_cons.mpr ⟨?_, hgs_disj⟩
        intro g' hg'
        rw [Finset.disjoint_insert_left]
        exact ⟨hgs_fresh g' hg', hg_disj g' hg'⟩
    · obtain ⟨h1, h2, h3, h4⟩ := ih hgs_ne hgs_comm hgs_fresh hgs_disj
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro g' hg'
        rcases List.mem_cons.mp hg' with rfl | hg'
        · exact hg_ne
        · exact h1 g' hg'
      · intro g' hg' a ha b hb
        rcases List.mem_cons.mp hg' with rfl | hg'
        · exact hg_comm a ha b hb
        · exact h2 g' hg' a ha b hb
      · simp only [List.foldr_cons, h3, Finset.union_insert]
      · refine List.pairwise_cons.mpr ⟨?_, h4⟩
        intro g' hg'
        rw [Finset.disjoint_left]
        intro x hxg hxg'
        have hx_in : x ∈ (greedyInsertStep k H i gs).foldr (· ∪ ·) ∅ :=
          (mem_foldr_union_iff x _).mpr ⟨g', hg', hxg'⟩
        rw [h3] at hx_in
        rcases Finset.mem_insert.mp hx_in with rfl | hx_gs
        · exact hg_fresh hxg
        · obtain ⟨g'', hg'', hx''⟩ := (mem_foldr_union_iff x gs).mp hx_gs
          exact Finset.disjoint_left.mp (hg_disj g'' hg'') hxg hx''

private lemma greedyInsertList_props {n : ℕ} (k : ℕ) (H : PauliHamiltonian n)
    (l : List (Fin H.numTerms)) (hnodup : l.Nodup) :
    let gs := greedyInsertList k H l
    (∀ g ∈ gs, g.Nonempty) ∧
    (∀ g ∈ gs, ∀ a ∈ g, ∀ b ∈ g, KCommute k (H.pauli a) (H.pauli b)) ∧
    (gs.foldr (· ∪ ·) ∅ = l.toFinset) ∧
    gs.Pairwise Disjoint := by
  induction l with
  | nil => simp [greedyInsertList]
  | cons i is ih =>
    obtain ⟨hi_not, his_nodup⟩ := List.nodup_cons.mp hnodup
    obtain ⟨h1, h2, h3, h4⟩ := ih his_nodup
    have hfresh : ∀ g ∈ greedyInsertList k H is, i ∉ g := by
      intro g hg hig
      have hi_fold : i ∈ (greedyInsertList k H is).foldr (· ∪ ·) ∅ :=
        (mem_foldr_union_iff i _).mpr ⟨g, hg, hig⟩
      rw [h3, List.mem_toFinset] at hi_fold
      exact hi_not hi_fold
    obtain ⟨h1', h2', h3', h4'⟩ := greedyInsertStep_props k H i _ h1 h2 hfresh h4
    refine ⟨h1', h2', ?_, h4'⟩
    simp only [greedyInsertList, h3', h3, List.toFinset_cons]

/-- Sorted insertion always produces a valid `k`-commuting grouping of `H`. -/
theorem sortedInsertion_valid {n : ℕ} (k : ℕ) (H : PauliHamiltonian n) :
    ValidKGrouping k H (sortedInsertion k H) := by
  let sorted := (List.finRange H.numTerms).mergeSort fun i j ↦
    @decide (|H.coeff j| ≤ |H.coeff i|) (Classical.propDecidable _)
  have hperm : sorted.reverse.Perm (List.finRange H.numTerms) :=
    (List.reverse_perm sorted).trans (List.mergeSort_perm _ _)
  have hnodup : sorted.reverse.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange H.numTerms)
  obtain ⟨h1, h2, h3, h4⟩ := greedyInsertList_props k H sorted.reverse hnodup
  have hfold_univ : (greedyInsertList k H sorted.reverse).foldr (· ∪ ·) ∅ = Finset.univ := by
    rw [h3]
    ext i
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact hperm.mem_iff.mpr (List.mem_finRange i)
  have hbiUnion : ∀ (gs : List (Finset (Fin H.numTerms))),
      gs.toFinset.biUnion id = gs.foldr (· ∪ ·) ∅ := by
    intro gs
    induction gs with
    | nil => simp
    | cons hd tl iht =>
      simp only [List.toFinset_cons, Finset.biUnion_insert, id_eq, List.foldr_cons, iht]
  have hlist_eq : sortedInsertionList k H = greedyInsertList k H sorted.reverse := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hg; exact h1 g (List.mem_toFinset.mp (hlist_eq ▸ hg))
  · rw [sortedInsertion, hlist_eq, hbiUnion, hfold_univ]
  · intro g₁ hg₁ g₂ hg₂ hne
    have hm₁ : g₁ ∈ greedyInsertList k H sorted.reverse :=
      List.mem_toFinset.mp (hlist_eq ▸ Finset.mem_coe.mp hg₁)
    have hm₂ : g₂ ∈ greedyInsertList k H sorted.reverse :=
      List.mem_toFinset.mp (hlist_eq ▸ Finset.mem_coe.mp hg₂)
    exact h4.forall hm₁ hm₂ hne
  · intro g hg; exact h2 g (List.mem_toFinset.mp (hlist_eq ▸ hg))

/-- When `H` has at least one term and all terms pairwise `k`-commute, sorted insertion places
all terms into a single group `{Finset.univ}`. -/
theorem sortedInsertion_eq_singleGroup {n : ℕ} {k : ℕ} {H : PauliHamiltonian n}
    (hpos : 0 < H.numTerms)
    (hcomm : ∀ i j : Fin H.numTerms, KCommute k (H.pauli i) (H.pauli j)) :
    sortedInsertion k H = singleGroup H := by
  have hvalid := sortedInsertion_valid k H
  have hlen_le : ∀ l : List (Fin H.numTerms), (greedyInsertList k H l).length ≤ 1 := by
    intro l
    induction l with
    | nil => simp [greedyInsertList]
    | cons i is ih =>
      cases hgs : greedyInsertList k H is with
      | nil =>
        simp only [greedyInsertList, hgs, greedyInsertStep]
        simp
      | cons g gs =>
        rw [hgs, List.length_cons] at ih
        have hgs_nil : gs = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hgs_nil
        simp only [greedyInsertList, hgs, greedyInsertStep]
        have hfit : ∀ j ∈ g, KCommute k (H.pauli i) (H.pauli j) := fun j _ ↦ hcomm i j
        rw [ite_eq_left hfit]
        simp
  have hcard_le : (sortedInsertion k H).card ≤ 1 :=
    (List.toFinset_card_le _).trans (hlen_le _)
  have hcard_pos : 0 < (sortedInsertion k H).card := by
    by_contra h0
    have hempty : sortedInsertion k H = ∅ := Finset.card_eq_zero.mp (by omega)
    have hi : (⟨0, hpos⟩ : Fin H.numTerms) ∈ (sortedInsertion k H).biUnion id := by
      rw [hvalid.2.1]; exact Finset.mem_univ _
    simp [hempty] at hi
  exact eq_singleGroup_of_card_eq_one hvalid (by omega)

/-- Concrete example from `main.tex:326` (borrowed from Crawford et al.): for
`H = 4 X₁ + 4 X₂ + Z₂ + Z₁ X₂`, the `2`-group partition `{{4 X₁, Z₂}, {4 X₂, Z₁ X₂}}` minimizes
the number of groups (`2 < 3`), while the `3`-group partition `{{4 X₁, 4 X₂}, {Z₂}, {Z₁ X₂}}`
achieves strictly higher `R̂` (`25/17 < 100 / (4√2 + 2)^2`). -/
theorem crawford_rhat_vs_ngroups_example :
    let X1 : PauliOp (Fin 2) := PauliOp.pauliX ![1, 0]
    let X2 : PauliOp (Fin 2) := PauliOp.pauliX ![0, 1]
    let Z2 : PauliOp (Fin 2) := PauliOp.pauliZ ![0, 1]
    let Z1X2 : PauliOp (Fin 2) := ⟨0, ![0, 1], ![1, 0]⟩
    let H : PauliHamiltonian 2 := ⟨4, ![4, 4, 1, 1], ![X1, X2, Z2, Z1X2]⟩
    let Gmin : Finset (Finset (Fin 4)) := {{0, 2}, {1, 3}}
    let Gopt : Finset (Finset (Fin 4)) := {{0, 1}, {2}, {3}}
    ValidKGrouping 1 H Gmin ∧ ValidKGrouping 1 H Gopt ∧
      Gmin.card < Gopt.card ∧ rHat H Gmin < rHat H Gopt := by
  intro X1 X2 Z2 Z1X2 H Gmin Gopt
  have hValid1 : ValidKGrouping 1 H Gmin := by
    refine ⟨by decide, by decide, ?_, ?_⟩
    · intro g₁ hg₁ g₂ hg₂ hne
      rw [Finset.mem_coe] at hg₁ hg₂
      fin_cases hg₁ <;> fin_cases hg₂ <;> first | exact (hne rfl).elim | decide
    · intro g hg i hi j hj
      rw [kCommute_one_iff]
      intro q
      fin_cases hg <;> fin_cases hi <;> fin_cases hj <;> fin_cases q <;>
        simp [H, X1, X2, Z2, Z1X2, PauliOp.xVec_pauliX, PauliOp.zVec_pauliX,
          PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ]
  have hValid2 : ValidKGrouping 1 H Gopt := by
    refine ⟨by decide, by decide, ?_, ?_⟩
    · intro g₁ hg₁ g₂ hg₂ hne
      rw [Finset.mem_coe] at hg₁ hg₂
      fin_cases hg₁ <;> fin_cases hg₂ <;> first | exact (hne rfl).elim | decide
    · intro g hg i hi j hj
      rw [kCommute_one_iff]
      intro q
      fin_cases hg <;> fin_cases hi <;> fin_cases hj <;> fin_cases q <;>
        simp [H, X1, X2, Z2, Z1X2, PauliOp.xVec_pauliX, PauliOp.zVec_pauliX,
          PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ]
  refine ⟨hValid1, hValid2, by decide, ?_⟩
  have hGmin : rHat H Gmin = (10 / (2 * Real.sqrt 17)) ^ 2 := by
    rw [rHat_def]
    have hne : ({0, 2} : Finset (Fin 4)) ≠ {1, 3} := by decide
    have h02 : (0 : Fin 4) ≠ 2 := by decide
    have h13 : (1 : Fin 4) ≠ 3 := by decide
    simp only [Gmin, Finset.sum_pair hne, Finset.sum_pair h02, Finset.sum_pair h13, H]
    norm_num; ring
  have hGopt : rHat H Gopt = (10 / (Real.sqrt 32 + 2)) ^ 2 := by
    rw [rHat_def]
    have hne1 : ({0, 1} : Finset (Fin 4)) ∉ ({({2}), ({3})} : Finset (Finset (Fin 4))) := by decide
    have hne2 : ({2} : Finset (Fin 4)) ≠ {3} := by decide
    have h01 : (0 : Fin 4) ≠ 1 := by decide
    simp only [Gopt, Finset.sum_insert hne1, Finset.sum_pair hne2, Finset.sum_pair h01,
      Finset.sum_singleton, H]
    norm_num
  rw [hGmin, hGopt]
  have hden_lt : Real.sqrt 32 + 2 < 2 * Real.sqrt 17 := by
    have hsq : (Real.sqrt 32 + 2) ^ 2 < (2 * Real.sqrt 17) ^ 2 := by
      have h32 : Real.sqrt 32 ^ 2 = 32 := Real.sq_sqrt (by norm_num)
      have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
      have hrt : Real.sqrt 32 < 6 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      nlinarith
    nlinarith [Real.sqrt_nonneg 32, Real.sqrt_nonneg 17]
  have hpos1 : 0 < Real.sqrt 32 + 2 := by positivity
  have hdiv : 10 / (2 * Real.sqrt 17) < 10 / (Real.sqrt 32 + 2) :=
    div_lt_div_of_pos_left (by norm_num) hpos1 hden_lt
  exact pow_lt_pow_left₀ hdiv (by positivity) (by norm_num)

end MeasurementReduction

end Papers.arxiv_2312_11840

end
