module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selman Ipek, Cihan Okay, "The degenerate
   vertices of the $2$-qubit $\Lambda$-polytope and their update rules", arXiv:2312.10734 (v1),
   https://arxiv.org/abs/2312.10734v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import Papers.arxiv_2312_10734.PauliOperators

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Maximal Isotropic Subspaces and Two-Qubit Stabilizer Projectors

This module formalizes outcome assignments on subsets of $E = \mathbb{Z}_2^2 \times \mathbb{Z}_2^2$,
the $15$ maximal isotropic subspaces of $E$ ($9$ local and $6$ non-local), the $60$ two-qubit
stabilizer parameters ($36$ local and $24$ non-local), and their associated rank-one quantum
density operator projectors $\Pi_s = \frac{1}{4}\sum_{a \in I} (-1)^{\gamma(a)} T_a$, under
standard Lean axioms.

## Main declarations

- `IsOutcomeAssignment`: non-contextual outcome assignment condition
  $\gamma(a) + \gamma(b) = \beta(a, b) + \gamma(a + b)$ on commuting elements.
- `IsMaxIsotropic`, `IsLocalMaxIsotropic`, `IsNonLocalMaxIsotropic`, `localIsoSubspace`,
  `nonLocalIsoSubspace`, `localMaxIsotropicFinset`, `nonLocalMaxIsotropicFinset`,
  `maxIsotropicFinset`: classification and enumeration of the $9 + 6 = 15$ maximal isotropic
  subspaces of $E$.
- `StabilizerParam`, `stabilizerParamEquiv`, `card_stabilizerParam`, `card_localStabilizerParam`,
  `card_nonLocalStabilizerParam`: the $60$ stabilizer subgroup parameters ($36$ local, $24$
  non-local).
- `stabilizerProjector`, `stabilizerProjector_isHermitian`, `stabilizerProjector_mul_self`,
  `trace_stabilizerProjector`, `stabilizerProjector_isDensityOperator`,
  `trace_stabilizerProjector_mul_pauli2Op`: quantum state projector properties of $\Pi_s$.

## Source correspondence

- `ClassInt-v32.tex` (`arXiv:2312.10734v1`):
  - Section 2.1 (lines 355–387), Equations (4)–(5): $9$ local and $6$ non-local maximal abelian
    stabilizer subgroups, $60$ stabilizer states, and projectors
    $\Pi_S = \frac{1}{4}\sum_{A \in S} A$.
  - Section 3 (line 602) & Section 3.1 (lines 621–625): isotropic subspaces and outcome
    assignments $\gamma : \Omega \to \mathbb{Z}_2$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_10734

open scoped ComplexOrder Matrix

/-- An outcome assignment on $S \subseteq E$ is a map $\gamma : E \to \mathbb{Z}_2$ satisfying
$\gamma(a) + \gamma(b) = \beta(a, b) + \gamma(a + b)$ for all commuting $a, b \in S$. -/
def IsOutcomeAssignment (S : Set PauliIdx) (γ : PauliIdx → ZMod 2) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, symplecticOmega a b = 0 → γ a + γ b = pauliBeta a b + γ (a + b)

/-- Defining equivalence for `IsOutcomeAssignment`. -/
lemma isOutcomeAssignment_iff (S : Set PauliIdx) (γ : PauliIdx → ZMod 2) :
    IsOutcomeAssignment S γ ↔
      ∀ a ∈ S, ∀ b ∈ S, symplecticOmega a b = 0 → γ a + γ b = pauliBeta a b + γ (a + b) :=
  Iff.rfl

/-- Every outcome assignment on a set containing $0$ vanishes at $0$. -/
lemma IsOutcomeAssignment.map_zero {S : Set PauliIdx} {γ : PauliIdx → ZMod 2}
    (hγ : IsOutcomeAssignment S γ) (h0 : (0 : PauliIdx) ∈ S) : γ 0 = 0 := by
  have h := hγ 0 h0 0 h0 (symplecticOmega_zero_left 0)
  rw [pauliBeta_zero_left, zero_add, add_zero] at h
  have h' : γ 0 + γ 0 = 0 + γ 0 := by rw [zero_add]; exact h
  exact add_right_cancel h'

/-- A finite subset $I \subseteq E$ is a maximal isotropic subspace if $0 \in I$, $I$ is closed
under addition, $\omega|_I \equiv 0$, and $|I| = 4$. -/
def IsMaxIsotropic (I : Finset PauliIdx) : Prop :=
  (0 : PauliIdx) ∈ I ∧
    (∀ a ∈ I, ∀ b ∈ I, a + b ∈ I) ∧
    (∀ a ∈ I, ∀ b ∈ I, symplecticOmega a b = 0) ∧
    I.card = 4

/-- Defining equivalence for `IsMaxIsotropic`. -/
lemma isMaxIsotropic_iff (I : Finset PauliIdx) :
    IsMaxIsotropic I ↔
      (0 : PauliIdx) ∈ I ∧
        (∀ a ∈ I, ∀ b ∈ I, a + b ∈ I) ∧
        (∀ a ∈ I, ∀ b ∈ I, symplecticOmega a b = 0) ∧
        I.card = 4 := Iff.rfl

/-- A maximal isotropic subspace $I \subseteq E$ is non-local if all its nonzero elements lie in
$E^{\mathrm{nl}}$. -/
def IsNonLocalMaxIsotropic (I : Finset PauliIdx) : Prop :=
  IsMaxIsotropic I ∧ ∀ a ∈ I, a ≠ 0 → IsNonLocalPauli a

/-- Defining equivalence for `IsNonLocalMaxIsotropic`. -/
lemma isNonLocalMaxIsotropic_iff (I : Finset PauliIdx) :
    IsNonLocalMaxIsotropic I ↔ IsMaxIsotropic I ∧ ∀ a ∈ I, a ≠ 0 → IsNonLocalPauli a :=
  Iff.rfl

/-- A maximal isotropic subspace $I \subseteq E$ is local if it is not non-local, i.e., contains a
local Pauli operator. -/
def IsLocalMaxIsotropic (I : Finset PauliIdx) : Prop :=
  IsMaxIsotropic I ∧ ¬ (∀ a ∈ I, a ≠ 0 → IsNonLocalPauli a)

/-- Defining equivalence for `IsLocalMaxIsotropic`. -/
lemma isLocalMaxIsotropic_iff (I : Finset PauliIdx) :
    IsLocalMaxIsotropic I ↔ IsMaxIsotropic I ∧ ¬ (∀ a ∈ I, a ≠ 0 → IsNonLocalPauli a) :=
  Iff.rfl

/-- The $(i, j)$-th local maximal isotropic subspace
$\{0, A_i \otimes I, I \otimes B_j, A_i \otimes B_j\}$. -/
def localIsoSubspace (i j : Fin 3) : Finset PauliIdx :=
  {0, (aliceLocalPauli i).1, (bobLocalPauli j).1,
    (aliceLocalPauli i).1 + (bobLocalPauli j).1}

/-- Definitional expansion of `localIsoSubspace`. -/
lemma localIsoSubspace_def (i j : Fin 3) :
    localIsoSubspace i j =
      {0, (aliceLocalPauli i).1, (bobLocalPauli j).1,
        (aliceLocalPauli i).1 + (bobLocalPauli j).1} := rfl

/-- Generators of the $6$ non-local maximal isotropic subspaces. -/
def nonLocalIsoGen (k : Fin 6) : PauliIdx × PauliIdx :=
  match k with
  | 0 => (idxXY, idxYX)
  | 1 => (idxYZ, idxZY)
  | 2 => (idxZX, idxXZ)
  | 3 => (idxXY, idxZX)
  | 4 => (idxYX, idxXZ)
  | 5 => (idxZZ, idxYY)

/-- The $k$-th non-local maximal isotropic subspace ($k \in \mathrm{Fin}\,6$). -/
def nonLocalIsoSubspace (k : Fin 6) : Finset PauliIdx :=
  {0, (nonLocalIsoGen k).1, (nonLocalIsoGen k).2,
    (nonLocalIsoGen k).1 + (nonLocalIsoGen k).2}

/-- Definitional expansion of `nonLocalIsoSubspace`. -/
lemma nonLocalIsoSubspace_def (k : Fin 6) :
    nonLocalIsoSubspace k =
      {0, (nonLocalIsoGen k).1, (nonLocalIsoGen k).2,
        (nonLocalIsoGen k).1 + (nonLocalIsoGen k).2} := rfl

/-- The $9$ local maximal isotropic subspaces. -/
def localMaxIsotropicFinset : Finset (Finset PauliIdx) :=
  Finset.univ.image (fun p : Fin 3 × Fin 3 => localIsoSubspace p.1 p.2)

/-- The $6$ non-local maximal isotropic subspaces. -/
def nonLocalMaxIsotropicFinset : Finset (Finset PauliIdx) :=
  Finset.univ.image nonLocalIsoSubspace

/-- All $15$ maximal isotropic subspaces of $E$. -/
def maxIsotropicFinset : Finset (Finset PauliIdx) :=
  localMaxIsotropicFinset ∪ nonLocalMaxIsotropicFinset

/-- Injectivity of `(i, j) ↦ localIsoSubspace i j`. -/
lemma localIsoSubspace_injective :
    Function.Injective (fun p : Fin 3 × Fin 3 => localIsoSubspace p.1 p.2) := by
  rintro ⟨i1, j1⟩ ⟨i2, j2⟩ h
  dsimp only at h
  have hmem : (aliceLocalPauli i1).1 ∈ localIsoSubspace i2 j2 := by
    rw [← h]; simp [localIsoSubspace]
  have hmemB : (bobLocalPauli j1).1 ∈ localIsoSubspace i2 j2 := by
    rw [← h]; simp [localIsoSubspace]
  fin_cases i1 <;> fin_cases j1 <;> fin_cases i2 <;> fin_cases j2
  all_goals
    first | rfl | (exfalso; revert hmem hmemB; decide)

/-- Injectivity of `nonLocalIsoSubspace`. -/
lemma nonLocalIsoSubspace_injective : Function.Injective nonLocalIsoSubspace := by
  intro k1 k2 h
  have hmem1 : (nonLocalIsoGen k1).1 ∈ nonLocalIsoSubspace k2 := by
    rw [← h]; simp [nonLocalIsoSubspace]
  have hmem2 : (nonLocalIsoGen k1).2 ∈ nonLocalIsoSubspace k2 := by
    rw [← h]; simp [nonLocalIsoSubspace]
  fin_cases k1 <;> fin_cases k2
  all_goals
    first | rfl | (exfalso; revert hmem1 hmem2; decide)

/-- There are $9$ local maximal isotropic subspaces. -/
lemma localMaxIsotropicFinset_card : localMaxIsotropicFinset.card = 9 := by
  rw [localMaxIsotropicFinset, Finset.card_image_of_injective _ localIsoSubspace_injective]
  simp

/-- There are $6$ non-local maximal isotropic subspaces. -/
lemma nonLocalMaxIsotropicFinset_card : nonLocalMaxIsotropicFinset.card = 6 := by
  rw [nonLocalMaxIsotropicFinset, Finset.card_image_of_injective _ nonLocalIsoSubspace_injective]
  simp

/-- Each `localIsoSubspace i j` is maximal isotropic. -/
lemma isMaxIsotropic_localIsoSubspace (i j : Fin 3) :
    IsMaxIsotropic (localIsoSubspace i j) := by
  fin_cases i <;> fin_cases j
  all_goals
    refine ⟨by decide, ?_, ?_, by decide⟩ <;>
      (simp only [localIsoSubspace, Finset.mem_insert, Finset.mem_singleton,
        forall_eq_or_imp, forall_eq]
       refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
         decide)

/-- Each `nonLocalIsoSubspace k` is maximal isotropic. -/
lemma isMaxIsotropic_nonLocalIsoSubspace (k : Fin 6) :
    IsMaxIsotropic (nonLocalIsoSubspace k) := by
  fin_cases k
  all_goals
    refine ⟨by decide, ?_, ?_, by decide⟩ <;>
      (simp only [nonLocalIsoSubspace, Finset.mem_insert, Finset.mem_singleton,
        forall_eq_or_imp, forall_eq]
       refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
         decide)

/-- Each `nonLocalIsoSubspace k` is a non-local maximal isotropic subspace. -/
lemma isNonLocalMaxIsotropic_nonLocalIsoSubspace (k : Fin 6) :
    IsNonLocalMaxIsotropic (nonLocalIsoSubspace k) := by
  refine ⟨isMaxIsotropic_nonLocalIsoSubspace k, ?_⟩
  simp only [nonLocalIsoSubspace, isNonLocalPauli_iff, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq]
  fin_cases k
  all_goals
    refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- Each `localIsoSubspace i j` is a local maximal isotropic subspace. -/
lemma isLocalMaxIsotropic_localIsoSubspace (i j : Fin 3) :
    IsLocalMaxIsotropic (localIsoSubspace i j) := by
  refine ⟨isMaxIsotropic_localIsoSubspace i j, ?_⟩
  simp only [localIsoSubspace, isNonLocalPauli_iff, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq]
  fin_cases i <;> fin_cases j <;> decide

private lemma pair_mem_maxIsotropicFinset {a b : PauliIdx}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hω : symplecticOmega a b = 0) :
    ({0, a, b, a + b} : Finset PauliIdx) ∈ maxIsotropicFinset := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  rcases singlePauliIdx_cases a1 with rfl | rfl | rfl | rfl <;>
    rcases singlePauliIdx_cases a2 with rfl | rfl | rfl | rfl <;>
    rcases singlePauliIdx_cases b1 with rfl | rfl | rfl | rfl <;>
    rcases singlePauliIdx_cases b2 with rfl | rfl | rfl | rfl
  all_goals
    first
    | exact absurd rfl ha
    | exact absurd rfl hb
    | exact absurd rfl hab
    | (exfalso; revert hω; decide)
    | decide

/-- Characterization of maximal isotropic subspaces of $E$: `IsMaxIsotropic I` if and only if
$I \in \mathrm{maxIsotropicFinset}$. -/
theorem isMaxIsotropic_iff_mem_maxIsotropicFinset (I : Finset PauliIdx) :
    IsMaxIsotropic I ↔ I ∈ maxIsotropicFinset := by
  constructor
  · rintro ⟨h0, hadd, hω, hcard⟩
    have hcard1 : (I.erase 0).card = 3 := by
      rw [Finset.card_erase_of_mem h0, hcard]
    obtain ⟨a, ha_er⟩ := Finset.card_pos.mp (by omega : 0 < (I.erase 0).card)
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha_er).1
    have haI : a ∈ I := (Finset.mem_erase.mp ha_er).2
    have hcard2 : ((I.erase 0).erase a).card = 2 := by
      rw [Finset.card_erase_of_mem ha_er, hcard1]
    obtain ⟨b, hb_er⟩ := Finset.card_pos.mp (by omega : 0 < ((I.erase 0).erase a).card)
    have hba : b ≠ a := (Finset.mem_erase.mp hb_er).1
    have hb0 : b ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb_er).2).1
    have hbI : b ∈ I := (Finset.mem_erase.mp (Finset.mem_erase.mp hb_er).2).2
    have habI : a + b ∈ I := hadd a haI b hbI
    have hab0 : a + b ≠ 0 := by
      intro h
      have heq : a = b := by
        calc a = a + 0 := (add_zero a).symm
          _ = a + (b + b) := by rw [CharTwo.add_self_eq_zero]
          _ = (a + b) + b := (add_assoc a b b).symm
          _ = 0 + b := by rw [h]
          _ = b := zero_add b
      exact hba.symm heq
    have hab_a : a + b ≠ a := by
      intro h; have h' : a + b = a + 0 := by rw [add_zero]; exact h
      exact hb0 (add_left_cancel h')
    have hab_b : a + b ≠ b := by
      intro h; have h' : a + b = 0 + b := by rw [zero_add]; exact h
      exact ha0 (add_right_cancel h')
    have hsub : ({0, a, b, a + b} : Finset PauliIdx) ⊆ I := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have h4 : ({0, a, b, a + b} : Finset PauliIdx).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hab_b.symm]
      · simp [hba.symm, hab_a.symm]
      · simp [ha0.symm, hb0.symm, hab0.symm]
    have hIeq : I = {0, a, b, a + b} :=
      (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    rw [hIeq]
    exact pair_mem_maxIsotropicFinset ha0 hb0 hba.symm (hω a haI b hbI)
  · intro hI
    rcases Finset.mem_union.mp hI with hloc | hnl
    · obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hloc
      exact isMaxIsotropic_localIsoSubspace i j
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hnl
      exact isMaxIsotropic_nonLocalIsoSubspace k

/-- Characterization of non-local maximal isotropic subspaces: `IsNonLocalMaxIsotropic I` if and
only if $I \in \mathrm{nonLocalMaxIsotropicFinset}$. -/
theorem isNonLocalMaxIsotropic_iff_mem (I : Finset PauliIdx) :
    IsNonLocalMaxIsotropic I ↔ I ∈ nonLocalMaxIsotropicFinset := by
  constructor
  · rintro ⟨hI, hnl⟩
    rcases Finset.mem_union.mp ((isMaxIsotropic_iff_mem_maxIsotropicFinset I).mp hI) with
      hloc | hnlMem
    · exfalso
      obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hloc
      have hmem : (aliceLocalPauli i).1 ∈ localIsoSubspace i j := by simp [localIsoSubspace]
      have h1 := hnl (aliceLocalPauli i).1 hmem (aliceLocalPauli i).2
      fin_cases i <;> revert h1 <;> decide
    · exact hnlMem
  · intro hI
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hI
    exact isNonLocalMaxIsotropic_nonLocalIsoSubspace k

/-- Characterization of local maximal isotropic subspaces: `IsLocalMaxIsotropic I` if and only if
$I \in \mathrm{localMaxIsotropicFinset}$. -/
theorem isLocalMaxIsotropic_iff_mem (I : Finset PauliIdx) :
    IsLocalMaxIsotropic I ↔ I ∈ localMaxIsotropicFinset := by
  constructor
  · rintro ⟨hI, hnotnl⟩
    rcases Finset.mem_union.mp ((isMaxIsotropic_iff_mem_maxIsotropicFinset I).mp hI) with
      hloc | hnlMem
    · exact hloc
    · exfalso
      exact hnotnl ((isNonLocalMaxIsotropic_iff_mem I).mpr hnlMem).2
  · intro hI
    obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hI
    exact isLocalMaxIsotropic_localIsoSubspace i j

/-- Membership in `localMaxIsotropicFinset` unpacks to some `localIsoSubspace i j`. -/
lemma mem_localMaxIsotropicFinset_iff (I : Finset PauliIdx) :
    I ∈ localMaxIsotropicFinset ↔ ∃ i j : Fin 3, localIsoSubspace i j = I := by
  simp [localMaxIsotropicFinset, Prod.exists]

/-- Membership in `nonLocalMaxIsotropicFinset` unpacks to some `nonLocalIsoSubspace k`. -/
lemma mem_nonLocalMaxIsotropicFinset_iff (I : Finset PauliIdx) :
    I ∈ nonLocalMaxIsotropicFinset ↔ ∃ k : Fin 6, nonLocalIsoSubspace k = I := by
  simp [nonLocalMaxIsotropicFinset]

/-- There are $15$ maximal isotropic subspaces in total. -/
lemma maxIsotropicFinset_card : maxIsotropicFinset.card = 15 := by
  rw [maxIsotropicFinset, Finset.card_union_of_disjoint]
  · rw [localMaxIsotropicFinset_card, nonLocalMaxIsotropicFinset_card]
  · rw [Finset.disjoint_left]
    intro I hloc hnl
    exact ((isLocalMaxIsotropic_iff_mem I).mpr hloc).2
      ((isNonLocalMaxIsotropic_iff_mem I).mpr hnl).2

/-- Outcome-assignment criterion on a $4$-element isotropic subgroup $\{0, a, b, a + b\}$. -/
lemma outcomeAssignment_of_four_elements {a b : PauliIdx} {γ : PauliIdx → ZMod 2}
    (hω : symplecticOmega a b = 0) (h0 : γ 0 = 0)
    (hab : γ (a + b) = γ a + γ b + pauliBeta a b) :
    IsOutcomeAssignment ({0, a, b, a + b} : Set PauliIdx) γ := by
  have h20 : (2 : ZMod 2) = 0 := rfl
  have haa : a + a = 0 := CharTwo.add_self_eq_zero a
  have hbb : b + b = 0 := CharTwo.add_self_eq_zero b
  have hab_a : a + (a + b) = b := by rw [← add_assoc, haa, zero_add]
  have hab_b : b + (a + b) = a := by rw [add_comm a b, ← add_assoc, hbb, zero_add]
  have hba : b + a = a + b := add_comm b a
  have hab_ab : (a + b) + (a + b) = 0 := CharTwo.add_self_eq_zero (a + b)
  have hβ_ab : pauliBeta a (a + b) = pauliBeta a b := by
    have hc := pauliBeta_cocycle (symplecticOmega_self a) hω hω
    rw [pauliBeta_self, haa, pauliBeta_zero_left, zero_add] at hc
    exact CharTwo.add_eq_zero.mp hc.symm
  have hβ_ba : pauliBeta b (a + b) = pauliBeta a b := by
    have hc := pauliBeta_cocycle (symplecticOmega_self b) (symplecticOmega_symm a b ▸ hω)
      (symplecticOmega_symm a b ▸ hω)
    rw [pauliBeta_self, hbb, pauliBeta_zero_left, zero_add, pauliBeta_comm b a, hba] at hc
    exact CharTwo.add_eq_zero.mp hc.symm
  intro x hx y hy _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
    rw [hx, hy]
  · simp [h0]
  · simp [h0]
  · simp [h0]
  · simp [h0]
  · simp [h0]
  · rw [haa, h0, pauliBeta_self]; ring_nf; simp [h20]
  · rw [hab]; ring_nf; simp [h20]
  · rw [hab_a, hab, hβ_ab]; ring_nf; simp [h20]
  · simp [h0]
  · rw [hba, pauliBeta_comm b a, hab]; ring_nf; simp [h20]
  · rw [hbb, h0, pauliBeta_self]; ring_nf; simp [h20]
  · rw [hab_b, hab, hβ_ba]; ring_nf; simp [h20]
  · simp [h0]
  · rw [add_comm (a + b) a, hab_a, pauliBeta_comm (a + b) a, hβ_ab, hab]; ring_nf; simp [h20]
  · rw [add_comm (a + b) b, hab_b, pauliBeta_comm (a + b) b, hβ_ba, hab]; ring_nf; simp [h20]
  · rw [hab_ab, h0, pauliBeta_self]; ring_nf; simp [h20]

/-- Canonical generating pair `(g₁, g₂)` for each maximal isotropic subspace `I`. -/
noncomputable def isoSubspaceGens (I : Finset PauliIdx) : PauliIdx × PauliIdx :=
  @dite _ (∃ p : Fin 3 × Fin 3, I = localIsoSubspace p.1 p.2) (Classical.propDecidable _)
    (fun h =>
      ((aliceLocalPauli (Classical.choose h).1).1, (bobLocalPauli (Classical.choose h).2).1))
    (fun _ =>
      @dite _ (∃ k : Fin 6, I = nonLocalIsoSubspace k) (Classical.propDecidable _)
        (fun h' => nonLocalIsoGen (Classical.choose h'))
        (fun _ => (0, 0)))

/-- Specification of `isoSubspaceGens` on any maximal isotropic subspace `I`. -/
lemma isoSubspaceGens_spec {I : Finset PauliIdx} (hI : IsMaxIsotropic I) :
    let g := isoSubspaceGens I
    I = {0, g.1, g.2, g.1 + g.2} ∧
      g.1 ≠ 0 ∧ g.2 ≠ 0 ∧ g.1 ≠ g.2 ∧ g.1 + g.2 ≠ 0 ∧ g.1 + g.2 ≠ g.1 ∧ g.1 + g.2 ≠ g.2 ∧
      symplecticOmega g.1 g.2 = 0 := by
  by_cases h : ∃ p : Fin 3 × Fin 3, I = localIsoSubspace p.1 p.2
  · obtain ⟨⟨i, j⟩, hp, heq⟩ :
        ∃ p : Fin 3 × Fin 3, Classical.choose h = p ∧ I = localIsoSubspace p.1 p.2 :=
      ⟨Classical.choose h, rfl, Classical.choose_spec h⟩
    have hg : isoSubspaceGens I = ((aliceLocalPauli i).1, (bobLocalPauli j).1) := by
      simp only [isoSubspaceGens, h, ↓reduceDIte, hp]
    dsimp only
    rw [hg, heq]
    fin_cases i <;> fin_cases j <;> decide
  · by_cases h' : ∃ k : Fin 6, I = nonLocalIsoSubspace k
    · obtain ⟨k, hk, heq⟩ :
          ∃ k : Fin 6, Classical.choose h' = k ∧ I = nonLocalIsoSubspace k :=
        ⟨Classical.choose h', rfl, Classical.choose_spec h'⟩
      have hg : isoSubspaceGens I = nonLocalIsoGen k := by
        simp only [isoSubspaceGens, h, h', ↓reduceDIte, hk]
      dsimp only
      rw [hg, heq]
      fin_cases k <;> decide
    · exfalso
      rcases Finset.mem_union.mp ((isMaxIsotropic_iff_mem_maxIsotropicFinset I).mp hI) with
        hloc | hnl
      · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hloc
        exact h ⟨p, hp.symm⟩
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hnl
        exact h' ⟨k, hk.symm⟩

/-- Value of `isoSubspaceGens` on `localIsoSubspace i j`. -/
lemma isoSubspaceGens_local (i j : Fin 3) :
    isoSubspaceGens (localIsoSubspace i j) =
      ((aliceLocalPauli i).1, (bobLocalPauli j).1) := by
  have hex : ∃ p : Fin 3 × Fin 3, localIsoSubspace i j = localIsoSubspace p.1 p.2 :=
    ⟨(i, j), rfl⟩
  simp only [isoSubspaceGens, hex, ↓reduceDIte]
  have hch : Classical.choose hex = (i, j) :=
    @localIsoSubspace_injective (Classical.choose hex) (i, j) (Classical.choose_spec hex).symm
  exact Prod.ext (congrArg (fun q => (aliceLocalPauli q.1).1) hch)
    (congrArg (fun q => (bobLocalPauli q.2).1) hch)

/-- Value of `isoSubspaceGens` on `nonLocalIsoSubspace k`. -/
lemma isoSubspaceGens_nonLocal (k : Fin 6) :
    isoSubspaceGens (nonLocalIsoSubspace k) = nonLocalIsoGen k := by
  have hnot : ¬ ∃ p : Fin 3 × Fin 3, nonLocalIsoSubspace k = localIsoSubspace p.1 p.2 := by
    rintro ⟨⟨i, j⟩, hij⟩
    have h1 := ((isNonLocalMaxIsotropic_nonLocalIsoSubspace k).2 (aliceLocalPauli i).1
      (by rw [hij]; simp [localIsoSubspace]) (aliceLocalPauli i).2)
    fin_cases i <;> revert h1 <;> decide
  have hex : ∃ k' : Fin 6, nonLocalIsoSubspace k = nonLocalIsoSubspace k' := ⟨k, rfl⟩
  simp only [isoSubspaceGens, hnot, hex, ↓reduceDIte]
  exact congrArg nonLocalIsoGen (nonLocalIsoSubspace_injective (Classical.choose_spec hex).symm)

/-- Parameter structure for the $60$ two-qubit stabilizer subgroups (states): a maximal isotropic
subspace $I \subseteq E$ together with an outcome assignment $\gamma : E \to \mathbb{Z}_2$
supported on $I$. -/
@[ext]
structure StabilizerParam where
  /-- The underlying maximal isotropic subspace $I \subseteq E$. -/
  I : Finset PauliIdx
  /-- Outcome assignment $\gamma : E \to \mathbb{Z}_2$ supported on $I$. -/
  γ : PauliIdx → ZMod 2
  /-- Proof that $I$ is maximal isotropic. -/
  hI : IsMaxIsotropic I
  /-- Proof that $\gamma$ is an outcome assignment on $I$. -/
  hγ : IsOutcomeAssignment (I : Set PauliIdx) γ
  /-- Support condition $\gamma(a) = 0$ for $a \notin I$. -/
  hsupp : ∀ a ∉ I, γ a = 0

/-- Decidable equality on `StabilizerParam`. -/
instance instDecidableEqStabilizerParam : DecidableEq StabilizerParam := fun s1 s2 =>
  decidable_of_iff (s1.I = s2.I ∧ s1.γ = s2.γ) StabilizerParam.ext_iff.symm

/-- Canonical assignment $\gamma : E \to \mathbb{Z}_2$ on a maximal isotropic subspace $I$
determined by values $(c_1, c_2) \in \mathbb{Z}_2 \times \mathbb{Z}_2$ on `isoSubspaceGens I`. -/
noncomputable def mkStabilizerGamma
    (I : Finset PauliIdx) (c1 c2 : ZMod 2) (a : PauliIdx) : ZMod 2 :=
  let g := isoSubspaceGens I
  if a = g.1 then c1
  else if a = g.2 then c2
  else if a = g.1 + g.2 then c1 + c2 + pauliBeta g.1 g.2
  else 0

/-- Specification of `mkStabilizerGamma` on any maximal isotropic subspace `I`. -/
lemma mkStabilizerGamma_spec {I : Finset PauliIdx}
    (hI : IsMaxIsotropic I) (c1 c2 : ZMod 2) :
    let γ := mkStabilizerGamma I c1 c2
    γ 0 = 0 ∧
      γ (isoSubspaceGens I).1 = c1 ∧
      γ (isoSubspaceGens I).2 = c2 ∧
      γ ((isoSubspaceGens I).1 + (isoSubspaceGens I).2) =
        c1 + c2 + pauliBeta (isoSubspaceGens I).1 (isoSubspaceGens I).2 ∧
      IsOutcomeAssignment (I : Set PauliIdx) γ ∧
      (∀ a ∉ I, γ a = 0) := by
  obtain ⟨heq, hg1, hg2, hg12, hsum0, hsum1, hsum2, hω⟩ := isoSubspaceGens_spec hI
  set g := isoSubspaceGens I
  have h0 : mkStabilizerGamma I c1 c2 0 = 0 := by
    simp [mkStabilizerGamma, g, hg1.symm, hg2.symm, hsum0.symm]
  have hc1 : mkStabilizerGamma I c1 c2 g.1 = c1 := by
    simp [mkStabilizerGamma, g]
  have hc2 : mkStabilizerGamma I c1 c2 g.2 = c2 := by
    simp [mkStabilizerGamma, g, hg12.symm]
  have hcsum : mkStabilizerGamma I c1 c2 (g.1 + g.2) = c1 + c2 + pauliBeta g.1 g.2 := by
    simp [mkStabilizerGamma, g, hsum1, hsum2]
  have hout : IsOutcomeAssignment (I : Set PauliIdx) (mkStabilizerGamma I c1 c2) := by
    have h4 := outcomeAssignment_of_four_elements (γ := mkStabilizerGamma I c1 c2) hω h0
      (by rw [hc1, hc2, hcsum])
    intro x hx y hy hxy
    have hx' : x ∈ ({0, g.1, g.2, g.1 + g.2} : Set PauliIdx) := by
      simpa [heq] using hx
    have hy' : y ∈ ({0, g.1, g.2, g.1 + g.2} : Set PauliIdx) := by
      simpa [heq] using hy
    exact h4 x hx' y hy' hxy
  have hsupp : ∀ a ∉ I, mkStabilizerGamma I c1 c2 a = 0 := by
    intro a ha
    rw [heq] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    simp [mkStabilizerGamma, g, ha.2.1, ha.2.2.1, ha.2.2.2]
  exact ⟨h0, hc1, hc2, hcsum, hout, hsupp⟩

/-- Explicit bijection between `StabilizerParam` and
`{I : Finset PauliIdx // IsMaxIsotropic I} × (ZMod 2 × ZMod 2)`. -/
noncomputable def stabilizerParamEquiv :
    StabilizerParam ≃ {I : Finset PauliIdx // IsMaxIsotropic I} × (ZMod 2 × ZMod 2) where
  toFun s := (⟨s.I, s.hI⟩, (s.γ (isoSubspaceGens s.I).1, s.γ (isoSubspaceGens s.I).2))
  invFun p :=
    let h := mkStabilizerGamma_spec p.1.2 p.2.1 p.2.2
    ⟨p.1.1, mkStabilizerGamma p.1.1 p.2.1 p.2.2, p.1.2, h.2.2.2.2.1, h.2.2.2.2.2⟩
  left_inv s := by
    ext a
    · rfl
    · dsimp only
      obtain ⟨heq, _, _, _, _, _, _, hω⟩ := isoSubspaceGens_spec s.hI
      set g := isoSubspaceGens s.I
      have h0 : s.γ 0 = 0 := s.hγ.map_zero s.hI.1
      have hg1I : g.1 ∈ s.I := by rw [heq]; simp
      have hg2I : g.2 ∈ s.I := by rw [heq]; simp
      have hsum : s.γ (g.1 + g.2) = s.γ g.1 + s.γ g.2 + pauliBeta g.1 g.2 := by
        have h20 : (2 : ZMod 2) = 0 := rfl
        have h := s.hγ g.1 hg1I g.2 hg2I hω
        rw [h]; ring_nf; simp [h20]
      by_cases ha : a ∈ s.I
      · have ha4 : a ∈ ({0, g.1, g.2, g.1 + g.2} : Finset PauliIdx) := by
          simpa [heq] using ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha4
        have hspec := mkStabilizerGamma_spec s.hI (s.γ g.1) (s.γ g.2)
        rcases ha4 with rfl | rfl | rfl | rfl
        · exact hspec.1.trans h0.symm
        · exact hspec.2.1
        · exact hspec.2.2.1
        · exact hspec.2.2.2.1.trans hsum.symm
      · exact (mkStabilizerGamma_spec s.hI (s.γ g.1) (s.γ g.2)).2.2.2.2.2 a ha |>.trans
          (s.hsupp a ha).symm
  right_inv p := by
    rcases p with ⟨⟨I, hI⟩, ⟨c1, c2⟩⟩
    have hspec := mkStabilizerGamma_spec hI c1 c2
    ext <;> simp [hspec.2.1, hspec.2.2.1]

/-- Finite-type instance on `{I : Finset PauliIdx // IsMaxIsotropic I}` of cardinality $15$. -/
instance instFintypeMaxIsotropic : Fintype {I : Finset PauliIdx // IsMaxIsotropic I} :=
  Fintype.ofFinset (p := {I | IsMaxIsotropic I}) maxIsotropicFinset
    (fun I => (isMaxIsotropic_iff_mem_maxIsotropicFinset I).symm)

/-- Finite-type instance on `{I : Finset PauliIdx // IsLocalMaxIsotropic I}` of cardinality $9$. -/
instance instFintypeLocalMaxIsotropic : Fintype {I : Finset PauliIdx // IsLocalMaxIsotropic I} :=
  Fintype.ofFinset (p := {I | IsLocalMaxIsotropic I}) localMaxIsotropicFinset
    (fun I => (isLocalMaxIsotropic_iff_mem I).symm)

/-- Finite-type instance on `{I : Finset PauliIdx // IsNonLocalMaxIsotropic I}` of cardinality
$6$. -/
instance instFintypeNonLocalMaxIsotropic :
    Fintype {I : Finset PauliIdx // IsNonLocalMaxIsotropic I} :=
  Fintype.ofFinset (p := {I | IsNonLocalMaxIsotropic I}) nonLocalMaxIsotropicFinset
    (fun I => (isNonLocalMaxIsotropic_iff_mem I).symm)

/-- Finite-type instance on `StabilizerParam`. -/
noncomputable instance instFintypeStabilizerParam : Fintype StabilizerParam :=
  Fintype.ofEquiv _ stabilizerParamEquiv.symm

/-- Finite-type instance on `{s : StabilizerParam // IsLocalMaxIsotropic s.I}`. -/
noncomputable instance instFintypeLocalStabilizerParam :
    Fintype {s : StabilizerParam // IsLocalMaxIsotropic s.I} :=
  @Subtype.fintype _ _ (Classical.decPred _) instFintypeStabilizerParam

/-- Finite-type instance on `{s : StabilizerParam // IsNonLocalMaxIsotropic s.I}`. -/
noncomputable instance instFintypeNonLocalStabilizerParam :
    Fintype {s : StabilizerParam // IsNonLocalMaxIsotropic s.I} :=
  @Subtype.fintype _ _ (Classical.decPred _) instFintypeStabilizerParam

/-- There are $60$ two-qubit stabilizer parameters ($15 \times 4 = 60$). -/
theorem card_stabilizerParam : Fintype.card StabilizerParam = 60 := by
  rw [Fintype.card_congr stabilizerParamEquiv, Fintype.card_prod]
  have hI : Fintype.card {I : Finset PauliIdx // IsMaxIsotropic I} = 15 :=
    (Fintype.card_ofFinset (p := {I | IsMaxIsotropic I}) maxIsotropicFinset _).trans
      maxIsotropicFinset_card
  rw [hI]
  decide

/-- There are $36$ local two-qubit stabilizer parameters ($9 \times 4 = 36$). -/
theorem card_localStabilizerParam :
    Fintype.card {s : StabilizerParam // IsLocalMaxIsotropic s.I} = 36 := by
  have heq :
      {s : StabilizerParam // IsLocalMaxIsotropic s.I} ≃
        {I : Finset PauliIdx // IsLocalMaxIsotropic I} × (ZMod 2 × ZMod 2) :=
    { toFun := fun s => (⟨s.1.I, s.2⟩,
        (s.1.γ (isoSubspaceGens s.1.I).1, s.1.γ (isoSubspaceGens s.1.I).2))
      invFun := fun p => ⟨stabilizerParamEquiv.symm (⟨p.1.1, p.1.2.1⟩, p.2), p.1.2⟩
      left_inv := fun s => Subtype.ext (stabilizerParamEquiv.symm_apply_apply s.1)
      right_inv := fun p => by
        rcases p with ⟨⟨I, hI⟩, c1, c2⟩
        have hspec := mkStabilizerGamma_spec hI.1 c1 c2
        ext
        · rfl
        · exact hspec.2.1
        · exact hspec.2.2.1 }
  rw [Fintype.card_congr heq, Fintype.card_prod]
  have hI : Fintype.card {I : Finset PauliIdx // IsLocalMaxIsotropic I} = 9 :=
    (Fintype.card_ofFinset (p := {I | IsLocalMaxIsotropic I}) localMaxIsotropicFinset _).trans
      localMaxIsotropicFinset_card
  rw [hI]
  decide

/-- There are $24$ non-local two-qubit stabilizer parameters ($6 \times 4 = 24$). -/
theorem card_nonLocalStabilizerParam :
    Fintype.card {s : StabilizerParam // IsNonLocalMaxIsotropic s.I} = 24 := by
  have heq :
      {s : StabilizerParam // IsNonLocalMaxIsotropic s.I} ≃
        {I : Finset PauliIdx // IsNonLocalMaxIsotropic I} × (ZMod 2 × ZMod 2) :=
    { toFun := fun s => (⟨s.1.I, s.2⟩,
        (s.1.γ (isoSubspaceGens s.1.I).1, s.1.γ (isoSubspaceGens s.1.I).2))
      invFun := fun p => ⟨stabilizerParamEquiv.symm (⟨p.1.1, p.1.2.1⟩, p.2), p.1.2⟩
      left_inv := fun s => Subtype.ext (stabilizerParamEquiv.symm_apply_apply s.1)
      right_inv := fun p => by
        rcases p with ⟨⟨I, hI⟩, c1, c2⟩
        have hspec := mkStabilizerGamma_spec hI.1 c1 c2
        ext
        · rfl
        · exact hspec.2.1
        · exact hspec.2.2.1 }
  rw [Fintype.card_congr heq, Fintype.card_prod]
  have hI : Fintype.card {I : Finset PauliIdx // IsNonLocalMaxIsotropic I} = 6 :=
    (Fintype.card_ofFinset (p := {I | IsNonLocalMaxIsotropic I}) nonLocalMaxIsotropicFinset _).trans
      nonLocalMaxIsotropicFinset_card
  rw [hI]
  decide

/-- Stabilizer state projector $\Pi_s = \frac{1}{4} \sum_{a \in I} (-1)^{\gamma(a)} T_a$
associated with $s = (I, \gamma)$. -/
noncomputable def stabilizerProjector (s : StabilizerParam) : Qubit2Op :=
  (1 / 4 : ℂ) • ∑ a ∈ s.I, (-1 : ℂ) ^ (s.γ a).val • pauli2Op a

/-- Definitional expansion of `stabilizerProjector`. -/
lemma stabilizerProjector_def (s : StabilizerParam) :
    stabilizerProjector s = (1 / 4 : ℂ) • ∑ a ∈ s.I, (-1 : ℂ) ^ (s.γ a).val • pauli2Op a := rfl

/-- Every stabilizer projector $\Pi_s$ is Hermitian. -/
lemma stabilizerProjector_isHermitian (s : StabilizerParam) :
    (stabilizerProjector s).IsHermitian := by
  rw [Matrix.IsHermitian, stabilizerProjector, Matrix.conjTranspose_smul, star_div₀, star_one,
    star_ofNat, Matrix.conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_smul, pauli2Op_conjTranspose]
  congr 1
  rcases zmod2_cases (s.γ a) with h | h <;> simp [h]

/-- Every stabilizer projector $\Pi_s$ is idempotent: $\Pi_s^2 = \Pi_s$. -/
theorem stabilizerProjector_mul_self (s : StabilizerParam) :
    stabilizerProjector s * stabilizerProjector s = stabilizerProjector s := by
  rw [stabilizerProjector, smul_mul_assoc, mul_smul_comm, smul_smul, Finset.sum_mul]
  have hinner :
      (∑ a ∈ s.I, ((-1 : ℂ) ^ (s.γ a).val • pauli2Op a) *
        ∑ b ∈ s.I, (-1 : ℂ) ^ (s.γ b).val • pauli2Op b) =
      (4 : ℂ) • ∑ c ∈ s.I, (-1 : ℂ) ^ (s.γ c).val • pauli2Op c := by
    have hterm :
        ∀ a ∈ s.I,
          ((-1 : ℂ) ^ (s.γ a).val • pauli2Op a) *
            (∑ b ∈ s.I, (-1 : ℂ) ^ (s.γ b).val • pauli2Op b) =
          ∑ c ∈ s.I, (-1 : ℂ) ^ (s.γ c).val • pauli2Op c := by
      intro a ha
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun b _ => a + b) (fun b hb => s.hI.2.1 a ha b hb)
        (fun b1 _ b2 _ h => add_left_cancel h)
        (fun c hc => ⟨a + c, s.hI.2.1 a ha c hc, by
          rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]⟩)
        (fun b hb => ?_)
      rw [smul_mul_assoc, mul_smul_comm, smul_smul,
        pauli2Op_mul_of_commutes (s.hI.2.2.1 a ha b hb), smul_smul,
        ← neg_one_pow_zmod2_add, ← neg_one_pow_zmod2_add, s.hγ a ha b hb (s.hI.2.2.1 a ha b hb)]
      have hcancel : pauliBeta a b + s.γ (a + b) + pauliBeta a b = s.γ (a + b) := by
        have h20 : (2 : ZMod 2) = 0 := rfl
        ring_nf; simp [h20]
      rw [hcancel]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, s.hI.2.2.2]
    exact (Nat.cast_smul_eq_nsmul ℂ 4 _).symm
  rw [hinner, smul_smul]
  norm_num

/-- Every stabilizer projector $\Pi_s$ has unit trace: $\mathrm{Tr}(\Pi_s) = 1$. -/
theorem trace_stabilizerProjector (s : StabilizerParam) :
    Matrix.trace (stabilizerProjector s) = 1 := by
  rw [stabilizerProjector, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
  have hsum :
      (∑ a ∈ s.I, Matrix.trace ((-1 : ℂ) ^ (s.γ a).val • pauli2Op a)) = 4 := by
    rw [← Finset.add_sum_erase _ _ s.hI.1]
    have h0 : Matrix.trace ((-1 : ℂ) ^ (s.γ 0).val • pauli2Op 0) = 4 := by
      rw [s.hγ.map_zero s.hI.1, ZMod.val_zero, pow_zero, one_smul, pauli2Op_zero,
        Matrix.trace_one, Fintype.card_prod, Fintype.card_fin]
      norm_num
    have hrest :
        (∑ a ∈ s.I.erase 0, Matrix.trace ((-1 : ℂ) ^ (s.γ a).val • pauli2Op a)) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hne : a ≠ 0 := Finset.ne_of_mem_erase ha
      rw [Matrix.trace_smul, smul_eq_mul, trace_pauli2Op]
      simp [hne]
    rw [h0, hrest, add_zero]
  rw [hsum]
  norm_num

/-- Every stabilizer projector $\Pi_s$ defines a quantum density operator on
$\ell^2(\mathrm{Fin}\,2 \times \mathrm{Fin}\,2, \mathbb{C})$. -/
theorem stabilizerProjector_isDensityOperator (s : StabilizerParam) :
    QuantumInformation.IsDensityOperator (Matrix.toEuclideanLin (stabilizerProjector s)) := by
  rw [QuantumInformation.isDensityOperator_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.isPositive_toEuclideanLin_iff]
    have hpos : ((stabilizerProjector s)ᴴ * stabilizerProjector s).PosSemidef :=
      Matrix.posSemidef_conjTranspose_mul_self (stabilizerProjector s)
    rwa [(stabilizerProjector_isHermitian s).eq, stabilizerProjector_mul_self] at hpos
  · rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq,
      trace_stabilizerProjector]

/-- Trace of $\Pi_s T_a$: equals $(-1)^{\gamma(a)}$ if $a \in I$ and $0$ otherwise. -/
theorem trace_stabilizerProjector_mul_pauli2Op (s : StabilizerParam) (a : PauliIdx) :
    Matrix.trace (stabilizerProjector s * pauli2Op a) =
      if a ∈ s.I then (-1 : ℂ) ^ (s.γ a).val else 0 := by
  rw [stabilizerProjector, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, Finset.sum_mul,
    Matrix.trace_sum]
  have hsum :
      (∑ b ∈ s.I, Matrix.trace (((-1 : ℂ) ^ (s.γ b).val • pauli2Op b) * pauli2Op a)) =
        if a ∈ s.I then 4 * (-1 : ℂ) ^ (s.γ a).val else 0 := by
    have h1 :
        (∑ b ∈ s.I, Matrix.trace (((-1 : ℂ) ^ (s.γ b).val • pauli2Op b) * pauli2Op a)) =
          ∑ b ∈ s.I, (if b = a then 4 * (-1 : ℂ) ^ (s.γ b).val else 0) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, trace_pauli2Op_mul_pauli2Op]
      split_ifs <;> ring
    rw [h1, Finset.sum_ite_eq']
  rw [hsum]
  split_ifs <;> ring

end Papers.arxiv_2312_10734
