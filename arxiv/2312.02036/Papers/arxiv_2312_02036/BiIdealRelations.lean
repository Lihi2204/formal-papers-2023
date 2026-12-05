module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minnumol P K, P G Romeo, "On bi-ideals of
   ordered full transformation semigroups", arXiv:2312.02036, https://arxiv.org/abs/2312.02036.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02036.OrderedGreenIdeals

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card

/-!
# Equivalence Relations on $\mathcal{B}(S)$ and Example 2.6

This module formalizes Section 2 of Minnumol P K and P G Romeo, *On bi-ideals of ordered full
transformation semigroups* (`arXiv:2312.02036`):

1. **Hausdorff-type Green relations `BiIdealGreenLPrime` ($\mathscr{L}'$) and `BiIdealGreenRPrime`
   ($\mathscr{R}'$)**: definitions and equivalence-relation proofs on `BiIdeal S` for any ordered
   semigroup $S$ (Propositions 2.1 and 2.3, `biIdealGreenLPrime_equivalence`,
   `biIdealGreenRPrime_equivalence`).
2. **Comparison with Green's relations on `BiIdeal S` (Propositions 2.2, 2.4, and Remark 2.5)**:
   - General quasi-order Hausdorff inclusion (`greenL_biIdeal_implies_principalLeftIdeal_subset`,
     `greenR_biIdeal_implies_principalRightIdeal_subset`).
   - Full proofs of Propositions 2.2 and 2.4 (`biIdealGreenLPrime_of_greenL`,
     `biIdealGreenRPrime_of_greenR`) in every ordered regular semigroup $S$:
     $\mathscr{L}_{\mathcal{B}(S)} \subseteq \mathscr{L}'$ and
     $\mathscr{R}_{\mathcal{B}(S)} \subseteq \mathscr{R}'$.
   - Exact equivalence on principal bi-ideals in any ordered regular semigroup
     (`greenL_principalBiIdeal_iff_ordGreenL`, `greenR_principalBiIdeal_iff_ordGreenR`,
     `biIdealGreenLPrime_principalBiIdeal_implies_greenL`,
     `biIdealGreenRPrime_principalBiIdeal_implies_greenR`).
   - Compiling counterexample (`errata_remark26_counterexample`) showing why Remark 2.5 fails
     when ordered regularity is dropped.
3. **Example 2.6 (the $5$-element non-regular ordered semigroup)**: full construction of
   $S = \{a, b, c, d, e\}$, proof that $S$ is not ordered regular (`Ex27.not_isOrdRegular`),
   complete enumeration of its six bi-ideals $B_1, \dots, B_6$ (`Ex27.biIdeal_eq_cases`),
   verification of all $36$ entries of the Cayley table (`Ex27.cayley_table`), and proof that
   $(B_1, B_2) \in \mathscr{L}' \setminus \mathscr{L}_{\mathcal{B}(S)}$
   (`not_biIdealGreenLPrime_subset_greenL`).

## Main declarations

- `BiIdealGreenLPrime`, `biIdealGreenLPrime_equivalence`, `BiIdealGreenRPrime`,
  `biIdealGreenRPrime_equivalence`.
- `greenL_biIdeal_implies_principalLeftIdeal_subset`,
  `greenR_biIdeal_implies_principalRightIdeal_subset`,
  `biIdealGreenLPrime_of_greenL`, `biIdealGreenRPrime_of_greenR`,
  `greenL_principalBiIdeal_iff_ordGreenL`, `greenR_principalBiIdeal_iff_ordGreenR`,
  `biIdealGreenLPrime_principalBiIdeal_implies_greenL`,
  `biIdealGreenRPrime_principalBiIdeal_implies_greenR`.
- `Ex27`, `Ex27.not_isOrdRegular`, `Ex27.B1`, `Ex27.B2`, `Ex27.B3`, `Ex27.B4`, `Ex27.B5`,
  `Ex27.B6`, `Ex27.biIdeal_eq_cases`, `Ex27.cayley_table`, `Ex27.B1_biIdealGreenLPrime_B2`,
  `Ex27.not_greenL_B1_B2`, `not_biIdealGreenLPrime_subset_greenL`.
- `errata_remark26_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2312.02036`):
  - Proposition 2.1 (`\label{a}`): `BiIdealGreenLPrime`, `biIdealGreenLPrime_equivalence`.
  - Proposition 2.2 (`\label{2}`): `biIdealGreenLPrime_of_greenL`,
    `greenL_principalBiIdeal_iff_ordGreenL`.
  - Proposition 2.3 (`\label{r}`): `BiIdealGreenRPrime`, `biIdealGreenRPrime_equivalence`.
  - Proposition 2.4: `biIdealGreenRPrime_of_greenR`, `greenR_principalBiIdeal_iff_ordGreenR`.
  - Remark 2.5: `errata_remark26_counterexample` (see `README.md#formalization-notes`).
  - Example 2.6: `Ex27`, `Ex27.B1`–`Ex27.B6`, `Ex27.cayley_table`,
    `not_biIdealGreenLPrime_subset_greenL`.
-/

@[expose] public section

namespace Papers.arxiv_2312_02036

open scoped Pointwise

/-! ### 1. The Equivalence Relations $\mathscr{L}'$ and $\mathscr{R}'$ on $\mathcal{B}(S)$ -/

section EquivalenceRelations

variable {S : Type*} [Semigroup S] [PartialOrder S]

/-- Proposition 2.1 (`\label{a}`): the relation $\mathscr{L}'$ on $\mathcal{B}(S)$ defined by
$A \mathrel{\mathscr{L}'} B$ iff every element of $A$ is $\mathscr{L}_S$-related to some element
of $B$ and vice versa. -/
def BiIdealGreenLPrime (A B : BiIdeal S) : Prop :=
  (∀ a ∈ A, ∃ b ∈ B, OrdGreenL a b) ∧ (∀ b ∈ B, ∃ a ∈ A, OrdGreenL a b)

/-- Definitional unfolding of `BiIdealGreenLPrime`. -/
lemma biIdealGreenLPrime_def (A B : BiIdeal S) :
    BiIdealGreenLPrime A B =
      ((∀ a ∈ A, ∃ b ∈ B, OrdGreenL a b) ∧ (∀ b ∈ B, ∃ a ∈ A, OrdGreenL a b)) := rfl

/-- Simp characterization of `BiIdealGreenLPrime`. -/
@[simp, grind =] theorem biIdealGreenLPrime_iff {A B : BiIdeal S} :
    BiIdealGreenLPrime A B ↔
      (∀ a ∈ A, ∃ b ∈ B, OrdGreenL a b) ∧ (∀ b ∈ B, ∃ a ∈ A, OrdGreenL a b) := Iff.rfl

/-- Reflexivity of `BiIdealGreenLPrime`. -/
@[refl] theorem BiIdealGreenLPrime.refl (A : BiIdeal S) : BiIdealGreenLPrime A A :=
  ⟨fun a ha ↦ ⟨a, ha, rfl⟩, fun a ha ↦ ⟨a, ha, rfl⟩⟩

/-- Symmetry of `BiIdealGreenLPrime`. -/
@[symm] theorem BiIdealGreenLPrime.symm {A B : BiIdeal S} (h : BiIdealGreenLPrime A B) :
    BiIdealGreenLPrime B A :=
  ⟨fun b hb ↦ (h.2 b hb).imp fun _ ha ↦ ⟨ha.1, ha.2.symm⟩,
   fun a ha ↦ (h.1 a ha).imp fun _ hb ↦ ⟨hb.1, hb.2.symm⟩⟩

/-- Transitivity of `BiIdealGreenLPrime`. -/
theorem BiIdealGreenLPrime.trans {A B C : BiIdeal S}
    (hAB : BiIdealGreenLPrime A B) (hBC : BiIdealGreenLPrime B C) :
    BiIdealGreenLPrime A C :=
  ⟨fun a ha ↦ let ⟨b, hb, hab⟩ := hAB.1 a ha; let ⟨c, hc, hbc⟩ := hBC.1 b hb
     ⟨c, hc, hab.trans hbc⟩,
   fun c hc ↦ let ⟨b, hb, hbc⟩ := hBC.2 c hc; let ⟨a, ha, hab⟩ := hAB.2 b hb
     ⟨a, ha, hab.trans hbc⟩⟩

/-- Proposition 2.1 (`\label{a}`): `BiIdealGreenLPrime` is an equivalence relation on
`BiIdeal S`. -/
theorem biIdealGreenLPrime_equivalence : Equivalence (BiIdealGreenLPrime (S := S)) where
  refl := .refl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- Proposition 2.3 (`\label{r}`): the relation $\mathscr{R}'$ on $\mathcal{B}(S)$ defined by
$A \mathrel{\mathscr{R}'} B$ iff every element of $A$ is $\mathscr{R}_S$-related to some element
of $B$ and vice versa. -/
def BiIdealGreenRPrime (A B : BiIdeal S) : Prop :=
  (∀ a ∈ A, ∃ b ∈ B, OrdGreenR a b) ∧ (∀ b ∈ B, ∃ a ∈ A, OrdGreenR a b)

/-- Definitional unfolding of `BiIdealGreenRPrime`. -/
lemma biIdealGreenRPrime_def (A B : BiIdeal S) :
    BiIdealGreenRPrime A B =
      ((∀ a ∈ A, ∃ b ∈ B, OrdGreenR a b) ∧ (∀ b ∈ B, ∃ a ∈ A, OrdGreenR a b)) := rfl

/-- Simp characterization of `BiIdealGreenRPrime`. -/
@[simp, grind =] theorem biIdealGreenRPrime_iff {A B : BiIdeal S} :
    BiIdealGreenRPrime A B ↔
      (∀ a ∈ A, ∃ b ∈ B, OrdGreenR a b) ∧ (∀ b ∈ B, ∃ a ∈ A, OrdGreenR a b) := Iff.rfl

/-- Reflexivity of `BiIdealGreenRPrime`. -/
@[refl] theorem BiIdealGreenRPrime.refl (A : BiIdeal S) : BiIdealGreenRPrime A A :=
  ⟨fun a ha ↦ ⟨a, ha, rfl⟩, fun a ha ↦ ⟨a, ha, rfl⟩⟩

/-- Symmetry of `BiIdealGreenRPrime`. -/
@[symm] theorem BiIdealGreenRPrime.symm {A B : BiIdeal S} (h : BiIdealGreenRPrime A B) :
    BiIdealGreenRPrime B A :=
  ⟨fun b hb ↦ (h.2 b hb).imp fun _ ha ↦ ⟨ha.1, ha.2.symm⟩,
   fun a ha ↦ (h.1 a ha).imp fun _ hb ↦ ⟨hb.1, hb.2.symm⟩⟩

/-- Transitivity of `BiIdealGreenRPrime`. -/
theorem BiIdealGreenRPrime.trans {A B C : BiIdeal S}
    (hAB : BiIdealGreenRPrime A B) (hBC : BiIdealGreenRPrime B C) :
    BiIdealGreenRPrime A C :=
  ⟨fun a ha ↦ let ⟨b, hb, hab⟩ := hAB.1 a ha; let ⟨c, hc, hbc⟩ := hBC.1 b hb
     ⟨c, hc, hab.trans hbc⟩,
   fun c hc ↦ let ⟨b, hb, hbc⟩ := hBC.2 c hc; let ⟨a, ha, hab⟩ := hAB.2 b hb
     ⟨a, ha, hab.trans hbc⟩⟩

/-- Proposition 2.3 (`\label{r}`): `BiIdealGreenRPrime` is an equivalence relation on
`BiIdeal S`. -/
theorem biIdealGreenRPrime_equivalence : Equivalence (BiIdealGreenRPrime (S := S)) where
  refl := .refl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

end EquivalenceRelations

/-! ### 2. Quasi-Order Bounds and Principal Bi-Ideal Characterization -/

section PrincipalCoincidence

variable {S : Type*} [Semigroup S] [PartialOrder S]

private lemma principalLeftIdeal_subset_of_le_mul [MulLeftMono S] {a b x : S} (h : a ≤ x * b) :
    principalLeftIdeal a ⊆ principalLeftIdeal b := by
  intro t ht
  rcases mem_principalLeftIdeal_iff.mp ht with hta | ⟨s, htsa⟩
  · exact mem_principalLeftIdeal_iff.mpr (Or.inr ⟨x, hta.trans h⟩)
  · refine mem_principalLeftIdeal_iff.mpr (Or.inr ⟨s * x, ?_⟩)
    rw [mul_assoc]
    exact htsa.trans (mul_le_mul_right h s)

private lemma principalRightIdeal_subset_of_le_mul [MulRightMono S] {a b u : S} (h : a ≤ b * u) :
    principalRightIdeal a ⊆ principalRightIdeal b := by
  intro t ht
  rcases mem_principalRightIdeal_iff.mp ht with hta | ⟨s, htas⟩
  · exact mem_principalRightIdeal_iff.mpr (Or.inr ⟨u, hta.trans h⟩)
  · refine mem_principalRightIdeal_iff.mpr (Or.inr ⟨u * s, ?_⟩)
    rw [← mul_assoc]
    exact htas.trans (mul_le_mul_left h s)

variable [MulLeftMono S] [MulRightMono S]

/-- In any ordered semigroup $S$, $A \mathrel{\mathscr{L}_{\mathcal{B}(S)}} B$ implies that every
element of $A$ has its principal left ideal contained in that of some element of $B$, and vice
versa. -/
theorem greenL_biIdeal_implies_principalLeftIdeal_subset {A B : BiIdeal S}
    (hAB : Semigroup.GreenL A B) :
    (∀ a ∈ A, ∃ b ∈ B, principalLeftIdeal a ⊆ principalLeftIdeal b) ∧
      (∀ b ∈ B, ∃ a ∈ A, principalLeftIdeal b ⊆ principalLeftIdeal a) := by
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rcases hAB.1 with ⟨u, hu⟩
    cases u with
    | one =>
      rw [one_mul, WithOne.coe_inj] at hu
      exact ⟨a, hu ▸ ha, Set.Subset.rfl⟩
    | coe X =>
      rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
      have ha' : a ∈ X * B := hu ▸ ha
      rcases BiIdeal.mem_mul_iff.mp ha' with ⟨x, _, b, hb, haxb⟩
      exact ⟨b, hb, principalLeftIdeal_subset_of_le_mul haxb⟩
  · rcases hAB.2 with ⟨v, hv⟩
    cases v with
    | one =>
      rw [one_mul, WithOne.coe_inj] at hv
      exact ⟨b, hv ▸ hb, Set.Subset.rfl⟩
    | coe Y =>
      rw [← WithOne.coe_mul, WithOne.coe_inj] at hv
      have hb' : b ∈ Y * A := hv ▸ hb
      rcases BiIdeal.mem_mul_iff.mp hb' with ⟨y, _, a, ha, hbya⟩
      exact ⟨a, ha, principalLeftIdeal_subset_of_le_mul hbya⟩

/-- In any ordered semigroup $S$, $A \mathrel{\mathscr{R}_{\mathcal{B}(S)}} B$ implies that every
element of $A$ has its principal right ideal contained in that of some element of $B$, and vice
versa. -/
theorem greenR_biIdeal_implies_principalRightIdeal_subset {A B : BiIdeal S}
    (hAB : Semigroup.GreenR A B) :
    (∀ a ∈ A, ∃ b ∈ B, principalRightIdeal a ⊆ principalRightIdeal b) ∧
      (∀ b ∈ B, ∃ a ∈ A, principalRightIdeal b ⊆ principalRightIdeal a) := by
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rcases hAB.1 with ⟨u, hu⟩
    cases u with
    | one =>
      rw [mul_one, WithOne.coe_inj] at hu
      exact ⟨a, hu ▸ ha, Set.Subset.rfl⟩
    | coe X =>
      rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
      have ha' : a ∈ B * X := hu ▸ ha
      rcases BiIdeal.mem_mul_iff.mp ha' with ⟨b, hb, x, _, habx⟩
      exact ⟨b, hb, principalRightIdeal_subset_of_le_mul habx⟩
  · rcases hAB.2 with ⟨v, hv⟩
    cases v with
    | one =>
      rw [mul_one, WithOne.coe_inj] at hv
      exact ⟨b, hv ▸ hb, Set.Subset.rfl⟩
    | coe Y =>
      rw [← WithOne.coe_mul, WithOne.coe_inj] at hv
      have hb' : b ∈ A * Y := hv ▸ hb
      rcases BiIdeal.mem_mul_iff.mp hb' with ⟨a, ha, y, _, hbay⟩
      exact ⟨a, ha, principalRightIdeal_subset_of_le_mul hbay⟩

private lemma exists_mem_ordGreenL_of_mem_mul (hS : IsOrdRegular S) {A B X : BiIdeal S}
    (hA : A = X * B) {a : S} (ha : a ∈ A) :
    ∃ b ∈ B, OrdGreenL a b := by
  have ha' : a ∈ X * B := hA ▸ ha
  rcases BiIdeal.mem_mul_iff.mp ha' with ⟨x, _, b₁, hb₁, haxb₁⟩
  obtain ⟨u, hu⟩ := hS a
  refine ⟨b₁ * u * a, ?_, (ordGreenL_iff_exists_le_mul hS).mpr ⟨x, b₁ * u, ?_, ?_⟩⟩
  · have hmem : b₁ * (u * x) * b₁ ∈ B :=
      B.mul_subset' (Set.mul_mem_mul (Set.mul_mem_mul hb₁ (Set.mem_univ _)) hb₁)
    have hle : b₁ * u * a ≤ b₁ * (u * x) * b₁ := by
      have h1 : b₁ * u * a ≤ b₁ * u * (x * b₁) := mul_le_mul_right haxb₁ (b₁ * u)
      simpa only [mul_assoc] using h1
    exact B.isLowerSet hle hmem
  · have h1 : a ≤ (x * b₁) * (u * a) := by
      rw [mul_assoc] at hu
      exact hu.trans (mul_le_mul_left haxb₁ (u * a))
    simpa only [mul_assoc] using h1
  · exact le_rfl

/-- Proposition 2.2 (`\label{2}`): in any ordered regular semigroup $S$,
$\mathscr{L}_{\mathcal{B}(S)} \subseteq \mathscr{L}'$. -/
theorem biIdealGreenLPrime_of_greenL (hS : IsOrdRegular S) {A B : BiIdeal S}
    (hAB : Semigroup.GreenL A B) : BiIdealGreenLPrime A B := by
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rcases hAB.1 with ⟨u, hu⟩
    cases u with
    | one =>
      rw [one_mul, WithOne.coe_inj] at hu
      exact ⟨a, hu ▸ ha, rfl⟩
    | coe X =>
      rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
      exact exists_mem_ordGreenL_of_mem_mul hS hu.symm ha
  · rcases hAB.2 with ⟨v, hv⟩
    cases v with
    | one =>
      rw [one_mul, WithOne.coe_inj] at hv
      exact ⟨b, hv ▸ hb, rfl⟩
    | coe Y =>
      rw [← WithOne.coe_mul, WithOne.coe_inj] at hv
      obtain ⟨a, ha, hba⟩ := exists_mem_ordGreenL_of_mem_mul hS hv.symm hb
      exact ⟨a, ha, hba.symm⟩

private lemma exists_mem_ordGreenR_of_mem_mul (hS : IsOrdRegular S) {A B X : BiIdeal S}
    (hA : A = B * X) {a : S} (ha : a ∈ A) :
    ∃ b ∈ B, OrdGreenR a b := by
  have ha' : a ∈ B * X := hA ▸ ha
  rcases BiIdeal.mem_mul_iff.mp ha' with ⟨b₁, hb₁, x, _, hab₁x⟩
  obtain ⟨u, hu⟩ := hS a
  refine ⟨a * u * b₁, ?_, (ordGreenR_iff_exists_le_mul hS).mpr ⟨x, u * b₁, ?_, ?_⟩⟩
  · have hmem : b₁ * (x * u) * b₁ ∈ B :=
      B.mul_subset' (Set.mul_mem_mul (Set.mul_mem_mul hb₁ (Set.mem_univ _)) hb₁)
    have hle : a * u * b₁ ≤ b₁ * (x * u) * b₁ := by
      have h1 : a * u * b₁ ≤ (b₁ * x) * u * b₁ :=
        mul_le_mul_left (mul_le_mul_left hab₁x u) b₁
      simpa only [mul_assoc] using h1
    exact B.isLowerSet hle hmem
  · have h1 : a ≤ a * u * (b₁ * x) := hu.trans (mul_le_mul_right hab₁x (a * u))
    simpa only [mul_assoc] using h1
  · simpa only [mul_assoc] using (le_rfl : a * u * b₁ ≤ a * u * b₁)

/-- Proposition 2.4: in any ordered regular semigroup $S$,
$\mathscr{R}_{\mathcal{B}(S)} \subseteq \mathscr{R}'$. -/
theorem biIdealGreenRPrime_of_greenR (hS : IsOrdRegular S) {A B : BiIdeal S}
    (hAB : Semigroup.GreenR A B) : BiIdealGreenRPrime A B := by
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rcases hAB.1 with ⟨u, hu⟩
    cases u with
    | one =>
      rw [mul_one, WithOne.coe_inj] at hu
      exact ⟨a, hu ▸ ha, rfl⟩
    | coe X =>
      rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
      exact exists_mem_ordGreenR_of_mem_mul hS hu.symm ha
  · rcases hAB.2 with ⟨v, hv⟩
    cases v with
    | one =>
      rw [mul_one, WithOne.coe_inj] at hv
      exact ⟨b, hv ▸ hb, rfl⟩
    | coe Y =>
      rw [← WithOne.coe_mul, WithOne.coe_inj] at hv
      obtain ⟨a, ha, hba⟩ := exists_mem_ordGreenR_of_mem_mul hS hv.symm hb
      exact ⟨a, ha, hba.symm⟩

private lemma principalRightIdeal_mul_principalBiIdeal_eq (hS : IsOrdRegular S) {a b x y : S}
    (haxb : a ≤ x * b) (hbya : b ≤ y * a) :
    BiIdeal.ofIsBiIdeal (principalRightIdeal_isOrdRightIdeal a).isBiIdeal * principalBiIdeal b =
      principalBiIdeal a := by
  apply BiIdeal.ext
  intro z
  rw [BiIdeal.mem_mul_iff, mem_principalBiIdeal_iff_of_isOrdRegular hS]
  refine ⟨?_, ?_⟩
  · rintro ⟨r, hr, t, ht, hzrt⟩
    rcases (mem_principalBiIdeal_iff_of_isOrdRegular hS).mp ht with ⟨v, htv⟩
    have hrs : ∃ s : S, r ≤ a * s := by
      rcases mem_principalRightIdeal_iff.mp hr with hra | ⟨s, hrs⟩
      · obtain ⟨u, hu⟩ := hS a
        rw [mul_assoc] at hu
        exact ⟨u * a, hra.trans hu⟩
      · exact ⟨s, hrs⟩
    rcases hrs with ⟨s, hrs⟩
    have hle1 : r * t ≤ (a * s) * (b * v * b) :=
      (mul_le_mul_left hrs t).trans (mul_le_mul_right htv (a * s))
    have hle2 : (a * s) * (b * v * b) ≤ a * (s * b * v * y) * a := by
      have h3 := mul_le_mul_right hbya ((a * s) * (b * v))
      simpa only [mul_assoc] using h3
    exact ⟨s * b * v * y, hzrt.trans (hle1.trans hle2)⟩
  · rintro ⟨s, hzs⟩
    obtain ⟨u, hu⟩ := hS a
    have ha' : a ≤ (a * (u * x)) * b := by
      have h1 : a ≤ a * u * (x * b) := hu.trans (mul_le_mul_right haxb (a * u))
      simpa only [mul_assoc] using h1
    have hzs' : z ≤ (a * (u * x * b * s * x)) * b := by
      have h1 : z ≤ ((a * (u * x)) * b) * (s * a) := by
        have h2 : a * s * a = a * (s * a) := mul_assoc a s a
        rw [h2] at hzs
        exact hzs.trans (mul_le_mul_left ha' (s * a))
      have h2 : ((a * (u * x)) * b) * (s * a) ≤ ((a * (u * x)) * b) * (s * (x * b)) :=
        mul_le_mul_right (mul_le_mul_right haxb s) ((a * (u * x)) * b)
      simpa only [mul_assoc] using h1.trans h2
    exact ⟨a * (u * x * b * s * x), mem_principalRightIdeal_iff.mpr (Or.inr ⟨_, le_rfl⟩),
      b, self_mem_principalBiIdeal b, hzs'⟩

private lemma principalBiIdeal_mul_principalLeftIdeal_eq (hS : IsOrdRegular S) {a b u v : S}
    (habu : a ≤ b * u) (hbav : b ≤ a * v) :
    principalBiIdeal b * BiIdeal.ofIsBiIdeal (principalLeftIdeal_isOrdLeftIdeal a).isBiIdeal =
      principalBiIdeal a := by
  apply BiIdeal.ext
  intro z
  rw [BiIdeal.mem_mul_iff, mem_principalBiIdeal_iff_of_isOrdRegular hS]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ht, l, hl, hztl⟩
    rcases (mem_principalBiIdeal_iff_of_isOrdRegular hS).mp ht with ⟨s, hts⟩
    have hlr : ∃ r : S, l ≤ r * a := by
      rcases mem_principalLeftIdeal_iff.mp hl with hla | ⟨r, hlr⟩
      · obtain ⟨w, hw⟩ := hS a
        exact ⟨a * w, hla.trans hw⟩
      · exact ⟨r, hlr⟩
    rcases hlr with ⟨r, hlr⟩
    have hle1 : t * l ≤ (b * s * b) * (r * a) :=
      (mul_le_mul_left hts l).trans (mul_le_mul_right hlr (b * s * b))
    have hle2 : (b * s * b) * (r * a) ≤ a * (v * s * b * r) * a := by
      have h3 := mul_le_mul_left hbav (s * b * (r * a))
      simpa only [mul_assoc] using h3
    exact ⟨v * s * b * r, hztl.trans (hle1.trans hle2)⟩
  · rintro ⟨s, hzs⟩
    obtain ⟨w, hw⟩ := hS a
    have ha' : a ≤ b * ((u * w) * a) := by
      have h1 : a ≤ (b * u) * (w * a) := by
        have h2 : a * w * a = a * (w * a) := mul_assoc a w a
        rw [h2] at hw
        exact hw.trans (mul_le_mul_left habu (w * a))
      simpa only [mul_assoc] using h1
    have hzs' : z ≤ b * ((u * s * b * u * w) * a) := by
      have h1 : z ≤ (a * s) * (b * ((u * w) * a)) :=
        hzs.trans (mul_le_mul_right ha' (a * s))
      have h2 : (a * s) * (b * ((u * w) * a)) ≤ ((b * u) * s) * (b * ((u * w) * a)) :=
        mul_le_mul_left (mul_le_mul_left habu s) (b * ((u * w) * a))
      simpa only [mul_assoc] using h1.trans h2
    exact ⟨b, self_mem_principalBiIdeal b,
      (u * s * b * u * w) * a, mem_principalLeftIdeal_iff.mpr (Or.inr ⟨_, le_rfl⟩), hzs'⟩

/-- In an ordered regular semigroup $S$, $B(a) \mathrel{\mathscr{L}_{\mathcal{B}(S)}} B(b)$ if and
only if $a \mathrel{\mathscr{L}_S} b$. -/
theorem greenL_principalBiIdeal_iff_ordGreenL (hS : IsOrdRegular S) {a b : S} :
    Semigroup.GreenL (principalBiIdeal a) (principalBiIdeal b) ↔ OrdGreenL a b := by
  refine ⟨fun h ↦ ?_, fun hab ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := greenL_biIdeal_implies_principalLeftIdeal_subset h
    obtain ⟨b', hb', hLb'⟩ := h1 a (self_mem_principalBiIdeal a)
    obtain ⟨a', ha', hLa'⟩ := h2 b (self_mem_principalBiIdeal b)
    rcases (mem_principalBiIdeal_iff_of_isOrdRegular hS).mp hb' with ⟨s, hb's⟩
    rcases (mem_principalBiIdeal_iff_of_isOrdRegular hS).mp ha' with ⟨t, ha't⟩
    have hLb'b : principalLeftIdeal b' ⊆ principalLeftIdeal b :=
      principalLeftIdeal_subset_of_le_mul hb's
    have hLa'a : principalLeftIdeal a' ⊆ principalLeftIdeal a :=
      principalLeftIdeal_subset_of_le_mul ha't
    exact Set.Subset.antisymm (hLb'.trans hLb'b) (hLa'.trans hLa'a)
  · obtain ⟨x, y, haxb, hbya⟩ := (ordGreenL_iff_exists_le_mul hS).mp hab
    have h1 := principalRightIdeal_mul_principalBiIdeal_eq hS haxb hbya
    have h2 := principalRightIdeal_mul_principalBiIdeal_eq hS hbya haxb
    exact ⟨⟨_, (WithOne.coe_mul _ _).symm.trans (congrArg _ h1)⟩,
      ⟨_, (WithOne.coe_mul _ _).symm.trans (congrArg _ h2)⟩⟩

/-- In an ordered regular semigroup $S$, $B(a) \mathrel{\mathscr{R}_{\mathcal{B}(S)}} B(b)$ if and
only if $a \mathrel{\mathscr{R}_S} b$. -/
theorem greenR_principalBiIdeal_iff_ordGreenR (hS : IsOrdRegular S) {a b : S} :
    Semigroup.GreenR (principalBiIdeal a) (principalBiIdeal b) ↔ OrdGreenR a b := by
  refine ⟨fun h ↦ ?_, fun hab ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := greenR_biIdeal_implies_principalRightIdeal_subset h
    obtain ⟨b', hb', hRb'⟩ := h1 a (self_mem_principalBiIdeal a)
    obtain ⟨a', ha', hRa'⟩ := h2 b (self_mem_principalBiIdeal b)
    rcases (mem_principalBiIdeal_iff_of_isOrdRegular hS).mp hb' with ⟨s, hb's⟩
    rcases (mem_principalBiIdeal_iff_of_isOrdRegular hS).mp ha' with ⟨t, ha't⟩
    have hRb'b : principalRightIdeal b' ⊆ principalRightIdeal b :=
      principalRightIdeal_subset_of_le_mul (by simpa only [mul_assoc] using hb's)
    have hRa'a : principalRightIdeal a' ⊆ principalRightIdeal a :=
      principalRightIdeal_subset_of_le_mul (by simpa only [mul_assoc] using ha't)
    exact Set.Subset.antisymm (hRb'.trans hRb'b) (hRa'.trans hRa'a)
  · obtain ⟨u, v, habu, hbav⟩ := (ordGreenR_iff_exists_le_mul hS).mp hab
    have h1 := principalBiIdeal_mul_principalLeftIdeal_eq hS habu hbav
    have h2 := principalBiIdeal_mul_principalLeftIdeal_eq hS hbav habu
    exact ⟨⟨_, (WithOne.coe_mul _ _).symm.trans (congrArg _ h1)⟩,
      ⟨_, (WithOne.coe_mul _ _).symm.trans (congrArg _ h2)⟩⟩

/-- If $B(a) \mathrel{\mathscr{L}'} B(b)$ in an ordered regular semigroup $S$, then
$a \mathrel{\mathscr{L}_S} b$ and hence $B(a) \mathrel{\mathscr{L}_{\mathcal{B}(S)}} B(b)$. -/
theorem biIdealGreenLPrime_principalBiIdeal_implies_greenL (hS : IsOrdRegular S) {a b : S}
    (h : BiIdealGreenLPrime (principalBiIdeal a) (principalBiIdeal b)) :
    Semigroup.GreenL (principalBiIdeal a) (principalBiIdeal b) := by
  obtain ⟨b', hb', hLab'⟩ := h.1 a (self_mem_principalBiIdeal a)
  obtain ⟨a', ha', hLba'⟩ := h.2 b (self_mem_principalBiIdeal b)
  rcases (mem_principalBiIdeal_iff_of_isOrdRegular hS).mp hb' with ⟨s, hb's⟩
  rcases (mem_principalBiIdeal_iff_of_isOrdRegular hS).mp ha' with ⟨t, ha't⟩
  have hLb'b : principalLeftIdeal b' ⊆ principalLeftIdeal b :=
    principalLeftIdeal_subset_of_le_mul hb's
  have hLa'a : principalLeftIdeal a' ⊆ principalLeftIdeal a :=
    principalLeftIdeal_subset_of_le_mul ha't
  have hab : OrdGreenL a b :=
    Set.Subset.antisymm ((le_of_eq hLab').trans hLb'b) ((le_of_eq hLba'.symm).trans hLa'a)
  exact (greenL_principalBiIdeal_iff_ordGreenL hS).mpr hab

/-- If $B(a) \mathrel{\mathscr{R}'} B(b)$ in an ordered regular semigroup $S$, then
$a \mathrel{\mathscr{R}_S} b$ and hence $B(a) \mathrel{\mathscr{R}_{\mathcal{B}(S)}} B(b)$. -/
theorem biIdealGreenRPrime_principalBiIdeal_implies_greenR (hS : IsOrdRegular S) {a b : S}
    (h : BiIdealGreenRPrime (principalBiIdeal a) (principalBiIdeal b)) :
    Semigroup.GreenR (principalBiIdeal a) (principalBiIdeal b) := by
  obtain ⟨b', hb', hRab'⟩ := h.1 a (self_mem_principalBiIdeal a)
  obtain ⟨a', ha', hRba'⟩ := h.2 b (self_mem_principalBiIdeal b)
  rcases (mem_principalBiIdeal_iff_of_isOrdRegular hS).mp hb' with ⟨s, hb's⟩
  rcases (mem_principalBiIdeal_iff_of_isOrdRegular hS).mp ha' with ⟨t, ha't⟩
  have hRb'b : principalRightIdeal b' ⊆ principalRightIdeal b :=
    principalRightIdeal_subset_of_le_mul (by simpa only [mul_assoc] using hb's)
  have hRa'a : principalRightIdeal a' ⊆ principalRightIdeal a :=
    principalRightIdeal_subset_of_le_mul (by simpa only [mul_assoc] using ha't)
  have hab : OrdGreenR a b :=
    Set.Subset.antisymm ((le_of_eq hRab').trans hRb'b) ((le_of_eq hRba'.symm).trans hRa'a)
  exact (greenR_principalBiIdeal_iff_ordGreenR hS).mpr hab

end PrincipalCoincidence

/-! ### 3. Example 2.6: The 5-Element Non-Regular Ordered Semigroup -/

section Example27

/-- Carrier type for Example 2.6: `0 = a, 1 = b, 2 = c, 3 = d, 4 = e`. -/
structure Ex27 where
  /-- Index in `Fin 5`. -/
  val : Fin 5
deriving DecidableEq

namespace Ex27

instance : Fintype Ex27 where
  elems := {⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩}
  complete x := by
    cases x with | mk x =>
    fin_cases x <;> simp

/-- Multiplication table on `Fin 5` for Example 2.6 (`0=a, 1=b, 2=c, 3=d, 4=e`). -/
def mulFin : Fin 5 → Fin 5 → Fin 5
  | 0, j => j
  | 1, j => j
  | 2, _ => 2
  | 3, _ => 3
  | 4, _ => 2

/-- Partial order table on `Fin 5` for Example 2.6 (`c ≤ a, b, d, e` and `e ≤ b, d`). -/
def leFin (x y : Fin 5) : Bool :=
  (x == y) ||
  (x == 2 && (y == 0 || y == 1 || y == 3 || y == 4)) ||
  (x == 4 && (y == 1 || y == 3))

/-- Associativity of `mulFin` on `Fin 5`. -/
theorem mulFin_assoc :
    ∀ x y z : Fin 5, mulFin (mulFin x y) z = mulFin x (mulFin y z) := by decide

/-- Reflexivity of `leFin` on `Fin 5`. -/
theorem leFin_refl : ∀ x : Fin 5, leFin x x = true := by decide

/-- Transitivity of `leFin` on `Fin 5`. -/
theorem leFin_trans :
    ∀ x y z : Fin 5, leFin x y = true → leFin y z = true → leFin x z = true := by decide

/-- Antisymmetry of `leFin` on `Fin 5`. -/
theorem leFin_antisymm :
    ∀ x y : Fin 5, leFin x y = true → leFin y x = true → x = y := by decide

/-- Left multiplication monotonicity of `leFin` on `Fin 5`. -/
theorem leFin_mul_left :
    ∀ a b c : Fin 5, leFin b c = true → leFin (mulFin a b) (mulFin a c) = true := by decide

/-- Right multiplication monotonicity of `leFin` on `Fin 5`. -/
theorem leFin_mul_right :
    ∀ c a b : Fin 5, leFin a b = true → leFin (mulFin a c) (mulFin b c) = true := by decide

instance : Mul Ex27 where
  mul x y := ⟨mulFin x.val y.val⟩

instance : Semigroup Ex27 where
  mul_assoc x y z := congrArg Ex27.mk (mulFin_assoc x.val y.val z.val)

instance : PartialOrder Ex27 where
  le x y := leFin x.val y.val = true
  le_refl x := leFin_refl x.val
  le_trans x y z hxy hyz := leFin_trans x.val y.val z.val hxy hyz
  le_antisymm x y hxy hyx := congrArg Ex27.mk (leFin_antisymm x.val y.val hxy hyx)

instance : DecidableRel (α := Ex27) (· ≤ ·) :=
  fun x y ↦ inferInstanceAs (Decidable (leFin x.val y.val = true))

instance : MulLeftMono Ex27 where
  elim a b c hbc := leFin_mul_left a.val b.val c.val hbc

instance : MulRightMono Ex27 where
  elim c a b hab := leFin_mul_right c.val a.val b.val hab

/-- Element `a` (`0`) of `Ex27`. -/
def a : Ex27 := ⟨0⟩
/-- Element `b` (`1`) of `Ex27`. -/
def b : Ex27 := ⟨1⟩
/-- Element `c` (`2`) of `Ex27`. -/
def c : Ex27 := ⟨2⟩
/-- Element `d` (`3`) of `Ex27`. -/
def d : Ex27 := ⟨3⟩
/-- Element `e` (`4`) of `Ex27`. -/
def e : Ex27 := ⟨4⟩

/-- For `e = 4`, `e * x * e = 2` for every `x`, and `e ≰ c`. -/
theorem not_leFin_four : ∀ x : Fin 5, leFin 4 (mulFin (mulFin 4 x) 4) = false := by decide

/-- Example 2.6: `Ex27` is not an ordered regular semigroup (`e = 4` has no `x` with
`e ≤ e * x * e`, since `e * x * e = c` and `e ≰ c`). -/
theorem not_isOrdRegular : ¬ IsOrdRegular Ex27 := by
  intro hReg
  obtain ⟨x, hx⟩ := hReg e
  have hfalse : leFin 4 (mulFin (mulFin 4 x.val) 4) = false := not_leFin_four x.val
  change leFin 4 (mulFin (mulFin 4 x.val) 4) = true at hx
  rw [hfalse] at hx
  cases hx

/-- Boolean indicator for a subset of `Ex27`. -/
def memFin (P : Fin 5 → Bool) : Set Ex27 := {x | P x.val = true}

/-- Construct a `BiIdeal Ex27` from a boolean predicate `P : Fin 5 → Bool`. -/
def biIdealOfBool (P : Fin 5 → Bool) (hne : P 2 = true)
    (hmul : ∀ u s v : Fin 5, P u = true → P v = true → P (mulFin (mulFin u s) v) = true)
    (hlow : ∀ x y : Fin 5, leFin x y = true → P y = true → P x = true) : BiIdeal Ex27 where
  carrier := memFin P
  nonempty' := ⟨c, hne⟩
  mul_subset' := by
    rintro _ ⟨_, ⟨u, hu, s, _, rfl⟩, v, hv, rfl⟩
    exact hmul u.val s.val v.val hu hv
  isLowerSet' _ _ hxy hy := hlow _ _ hxy hy

/-- Indicator for $B_1 = \{c\}$. -/
def pB1 (x : Fin 5) : Bool := x == 2
/-- Indicator for $B_2 = \{c, e\}$. -/
def pB2 (x : Fin 5) : Bool := x == 2 || x == 4
/-- Indicator for $B_3 = \{c, d, e\}$. -/
def pB3 (x : Fin 5) : Bool := x == 2 || x == 3 || x == 4
/-- Indicator for $B_4 = \{a, c, d, e\}$. -/
def pB4 (x : Fin 5) : Bool := x == 0 || x == 2 || x == 3 || x == 4
/-- Indicator for $B_5 = \{b, c, d, e\}$. -/
def pB5 (x : Fin 5) : Bool := x == 1 || x == 2 || x == 3 || x == 4
/-- Indicator for $B_6 = \{a, b, c, d, e\}$. -/
def pB6 (x : Fin 5) : Bool := x == 0 || x == 1 || x == 2 || x == 3 || x == 4

/-- Bi-ideal $B_1 = \{c\}$ of `Ex27`. -/
def B1 : BiIdeal Ex27 := biIdealOfBool pB1 rfl (by decide) (by decide)
/-- Bi-ideal $B_2 = \{c, e\}$ of `Ex27`. -/
def B2 : BiIdeal Ex27 := biIdealOfBool pB2 rfl (by decide) (by decide)
/-- Bi-ideal $B_3 = \{c, d, e\}$ of `Ex27`. -/
def B3 : BiIdeal Ex27 := biIdealOfBool pB3 rfl (by decide) (by decide)
/-- Bi-ideal $B_4 = \{a, c, d, e\}$ of `Ex27`. -/
def B4 : BiIdeal Ex27 := biIdealOfBool pB4 rfl (by decide) (by decide)
/-- Bi-ideal $B_5 = \{b, c, d, e\}$ of `Ex27`. -/
def B5 : BiIdeal Ex27 := biIdealOfBool pB5 rfl (by decide) (by decide)
/-- Bi-ideal $B_6 = \{a, b, c, d, e\}$ of `Ex27`. -/
def B6 : BiIdeal Ex27 := biIdealOfBool pB6 rfl (by decide) (by decide)

/-- Element `c = 2` is the bottom element of `Ex27`. -/
theorem c_le_all : ∀ x : Fin 5, leFin 2 x = true := by decide

private theorem mem_B1 (x : Ex27) : x ∈ B1 ↔ pB1 x.val = true := Iff.rfl
private theorem mem_B2 (x : Ex27) : x ∈ B2 ↔ pB2 x.val = true := Iff.rfl
private theorem mem_B3 (x : Ex27) : x ∈ B3 ↔ pB3 x.val = true := Iff.rfl
private theorem mem_B4 (x : Ex27) : x ∈ B4 ↔ pB4 x.val = true := Iff.rfl
private theorem mem_B5 (x : Ex27) : x ∈ B5 ↔ pB5 x.val = true := Iff.rfl
private theorem mem_B6 (x : Ex27) : x ∈ B6 ↔ pB6 x.val = true := Iff.rfl

/-- Complete classification of bi-ideals of `Ex27`: every bi-ideal equals one of
$B_1, B_2, B_3, B_4, B_5, B_6$. -/
theorem biIdeal_eq_cases (B : BiIdeal Ex27) :
    B = B1 ∨ B = B2 ∨ B = B3 ∨ B = B4 ∨ B = B5 ∨ B = B6 := by
  have hc : c ∈ B := by
    obtain ⟨⟨x⟩, hx⟩ := B.nonempty
    exact B.isLowerSet (c_le_all x) hx
  by_cases ha : a ∈ B
  · have hd : d ∈ B :=
      B.mul_subset' (Set.mul_mem_mul (Set.mul_mem_mul ha (Set.mem_univ d)) ha)
    have he : e ∈ B := B.isLowerSet (show e ≤ d by rfl) hd
    by_cases hb : b ∈ B
    · right; right; right; right; right
      ext ⟨x⟩
      fin_cases x
      · exact ⟨fun _ ↦ rfl, fun _ ↦ ha⟩
      · exact ⟨fun _ ↦ rfl, fun _ ↦ hb⟩
      · exact ⟨fun _ ↦ rfl, fun _ ↦ hc⟩
      · exact ⟨fun _ ↦ rfl, fun _ ↦ hd⟩
      · exact ⟨fun _ ↦ rfl, fun _ ↦ he⟩
    · right; right; right; left
      ext ⟨x⟩
      fin_cases x
      · exact ⟨fun _ ↦ rfl, fun _ ↦ ha⟩
      · exact ⟨fun h ↦ absurd h hb, fun h ↦ by cases h⟩
      · exact ⟨fun _ ↦ rfl, fun _ ↦ hc⟩
      · exact ⟨fun _ ↦ rfl, fun _ ↦ hd⟩
      · exact ⟨fun _ ↦ rfl, fun _ ↦ he⟩
  · by_cases hb : b ∈ B
    · have hd : d ∈ B :=
        B.mul_subset' (Set.mul_mem_mul (Set.mul_mem_mul hb (Set.mem_univ d)) hb)
      have he : e ∈ B := B.isLowerSet (show e ≤ d by rfl) hd
      right; right; right; right; left
      ext ⟨x⟩
      fin_cases x
      · exact ⟨fun h ↦ absurd h ha, fun h ↦ by cases h⟩
      · exact ⟨fun _ ↦ rfl, fun _ ↦ hb⟩
      · exact ⟨fun _ ↦ rfl, fun _ ↦ hc⟩
      · exact ⟨fun _ ↦ rfl, fun _ ↦ hd⟩
      · exact ⟨fun _ ↦ rfl, fun _ ↦ he⟩
    · by_cases hd : d ∈ B
      · have he : e ∈ B := B.isLowerSet (show e ≤ d by rfl) hd
        right; right; left
        ext ⟨x⟩
        fin_cases x
        · exact ⟨fun h ↦ absurd h ha, fun h ↦ by cases h⟩
        · exact ⟨fun h ↦ absurd h hb, fun h ↦ by cases h⟩
        · exact ⟨fun _ ↦ rfl, fun _ ↦ hc⟩
        · exact ⟨fun _ ↦ rfl, fun _ ↦ hd⟩
        · exact ⟨fun _ ↦ rfl, fun _ ↦ he⟩
      · by_cases he : e ∈ B
        · right; left
          ext ⟨x⟩
          fin_cases x
          · exact ⟨fun h ↦ absurd h ha, fun h ↦ by cases h⟩
          · exact ⟨fun h ↦ absurd h hb, fun h ↦ by cases h⟩
          · exact ⟨fun _ ↦ rfl, fun _ ↦ hc⟩
          · exact ⟨fun h ↦ absurd h hd, fun h ↦ by cases h⟩
          · exact ⟨fun _ ↦ rfl, fun _ ↦ he⟩
        · left
          ext ⟨x⟩
          fin_cases x
          · exact ⟨fun h ↦ absurd h ha, fun h ↦ by cases h⟩
          · exact ⟨fun h ↦ absurd h hb, fun h ↦ by cases h⟩
          · exact ⟨fun _ ↦ rfl, fun _ ↦ hc⟩
          · exact ⟨fun h ↦ absurd h hd, fun h ↦ by cases h⟩
          · exact ⟨fun h ↦ absurd h he, fun h ↦ by cases h⟩

/-- Boolean indicator for the bi-ideal product `(P * Q]`. -/
def pMul (P Q : Fin 5 → Bool) (x : Fin 5) : Bool :=
  (List.finRange 5).any fun u ↦ P u && (List.finRange 5).any fun v ↦ Q v && leFin x (mulFin u v)

private theorem biIdeal_mul_eq_of_pMul (A B C : BiIdeal Ex27) (P Q R : Fin 5 → Bool)
    (hA : ∀ x : Ex27, x ∈ A ↔ P x.val = true)
    (hB : ∀ x : Ex27, x ∈ B ↔ Q x.val = true)
    (hC : ∀ x : Ex27, x ∈ C ↔ R x.val = true)
    (hPQR : pMul P Q = R) : A * B = C := by
  ext x
  rw [BiIdeal.mem_mul_iff, hC]
  simp only [hA, hB]
  refine ⟨fun ⟨⟨u⟩, hu, ⟨v⟩, hv, hle⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hp : pMul P Q x.val = true := by
      simp only [pMul, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
      exact ⟨u, hu, v, hv, hle⟩
    rwa [hPQR] at hp
  · have hp : pMul P Q x.val = true := hPQR ▸ h
    simp only [pMul, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at hp
    rcases hp with ⟨u, hu, v, hv, hle⟩
    exact ⟨⟨u⟩, hu, ⟨v⟩, hv, hle⟩

private theorem pMul_table :
    (pMul pB1 pB1 = pB1 ∧ pMul pB1 pB2 = pB1 ∧ pMul pB1 pB3 = pB1 ∧
      pMul pB1 pB4 = pB1 ∧ pMul pB1 pB5 = pB1 ∧ pMul pB1 pB6 = pB1) ∧
    (pMul pB2 pB1 = pB1 ∧ pMul pB2 pB2 = pB1 ∧ pMul pB2 pB3 = pB1 ∧
      pMul pB2 pB4 = pB1 ∧ pMul pB2 pB5 = pB1 ∧ pMul pB2 pB6 = pB1) ∧
    (pMul pB3 pB1 = pB3 ∧ pMul pB3 pB2 = pB3 ∧ pMul pB3 pB3 = pB3 ∧
      pMul pB3 pB4 = pB3 ∧ pMul pB3 pB5 = pB3 ∧ pMul pB3 pB6 = pB3) ∧
    (pMul pB4 pB1 = pB3 ∧ pMul pB4 pB2 = pB3 ∧ pMul pB4 pB3 = pB3 ∧
      pMul pB4 pB4 = pB4 ∧ pMul pB4 pB5 = pB5 ∧ pMul pB4 pB6 = pB6) ∧
    (pMul pB5 pB1 = pB3 ∧ pMul pB5 pB2 = pB3 ∧ pMul pB5 pB3 = pB3 ∧
      pMul pB5 pB4 = pB4 ∧ pMul pB5 pB5 = pB5 ∧ pMul pB5 pB6 = pB6) ∧
    (pMul pB6 pB1 = pB3 ∧ pMul pB6 pB2 = pB3 ∧ pMul pB6 pB3 = pB3 ∧
      pMul pB6 pB4 = pB4 ∧ pMul pB6 pB5 = pB5 ∧ pMul pB6 pB6 = pB6) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
  · funext x; fin_cases x <;> rfl

/-- Verification of all $36$ entries of the Cayley table of $\mathcal{B}(\mathrm{Ex27})$
(Example 2.6). -/
theorem cayley_table :
    (B1 * B1 = B1 ∧ B1 * B2 = B1 ∧ B1 * B3 = B1 ∧ B1 * B4 = B1 ∧ B1 * B5 = B1 ∧ B1 * B6 = B1) ∧
    (B2 * B1 = B1 ∧ B2 * B2 = B1 ∧ B2 * B3 = B1 ∧ B2 * B4 = B1 ∧ B2 * B5 = B1 ∧ B2 * B6 = B1) ∧
    (B3 * B1 = B3 ∧ B3 * B2 = B3 ∧ B3 * B3 = B3 ∧ B3 * B4 = B3 ∧ B3 * B5 = B3 ∧ B3 * B6 = B3) ∧
    (B4 * B1 = B3 ∧ B4 * B2 = B3 ∧ B4 * B3 = B3 ∧ B4 * B4 = B4 ∧ B4 * B5 = B5 ∧ B4 * B6 = B6) ∧
    (B5 * B1 = B3 ∧ B5 * B2 = B3 ∧ B5 * B3 = B3 ∧ B5 * B4 = B4 ∧ B5 * B5 = B5 ∧ B5 * B6 = B6) ∧
    (B6 * B1 = B3 ∧ B6 * B2 = B3 ∧ B6 * B3 = B3 ∧ B6 * B4 = B4 ∧ B6 * B5 = B5 ∧ B6 * B6 = B6) :=
  ⟨⟨biIdeal_mul_eq_of_pMul B1 B1 B1 pB1 pB1 pB1 mem_B1 mem_B1 mem_B1 pMul_table.1.1,
    biIdeal_mul_eq_of_pMul B1 B2 B1 pB1 pB2 pB1 mem_B1 mem_B2 mem_B1 pMul_table.1.2.1,
    biIdeal_mul_eq_of_pMul B1 B3 B1 pB1 pB3 pB1 mem_B1 mem_B3 mem_B1 pMul_table.1.2.2.1,
    biIdeal_mul_eq_of_pMul B1 B4 B1 pB1 pB4 pB1 mem_B1 mem_B4 mem_B1 pMul_table.1.2.2.2.1,
    biIdeal_mul_eq_of_pMul B1 B5 B1 pB1 pB5 pB1 mem_B1 mem_B5 mem_B1 pMul_table.1.2.2.2.2.1,
    biIdeal_mul_eq_of_pMul B1 B6 B1 pB1 pB6 pB1 mem_B1 mem_B6 mem_B1 pMul_table.1.2.2.2.2.2⟩,
   ⟨biIdeal_mul_eq_of_pMul B2 B1 B1 pB2 pB1 pB1 mem_B2 mem_B1 mem_B1 pMul_table.2.1.1,
    biIdeal_mul_eq_of_pMul B2 B2 B1 pB2 pB2 pB1 mem_B2 mem_B2 mem_B1 pMul_table.2.1.2.1,
    biIdeal_mul_eq_of_pMul B2 B3 B1 pB2 pB3 pB1 mem_B2 mem_B3 mem_B1 pMul_table.2.1.2.2.1,
    biIdeal_mul_eq_of_pMul B2 B4 B1 pB2 pB4 pB1 mem_B2 mem_B4 mem_B1 pMul_table.2.1.2.2.2.1,
    biIdeal_mul_eq_of_pMul B2 B5 B1 pB2 pB5 pB1 mem_B2 mem_B5 mem_B1 pMul_table.2.1.2.2.2.2.1,
    biIdeal_mul_eq_of_pMul B2 B6 B1 pB2 pB6 pB1 mem_B2 mem_B6 mem_B1 pMul_table.2.1.2.2.2.2.2⟩,
   ⟨biIdeal_mul_eq_of_pMul B3 B1 B3 pB3 pB1 pB3 mem_B3 mem_B1 mem_B3 pMul_table.2.2.1.1,
    biIdeal_mul_eq_of_pMul B3 B2 B3 pB3 pB2 pB3 mem_B3 mem_B2 mem_B3 pMul_table.2.2.1.2.1,
    biIdeal_mul_eq_of_pMul B3 B3 B3 pB3 pB3 pB3 mem_B3 mem_B3 mem_B3 pMul_table.2.2.1.2.2.1,
    biIdeal_mul_eq_of_pMul B3 B4 B3 pB3 pB4 pB3 mem_B3 mem_B4 mem_B3 pMul_table.2.2.1.2.2.2.1,
    biIdeal_mul_eq_of_pMul B3 B5 B3 pB3 pB5 pB3 mem_B3 mem_B5 mem_B3 pMul_table.2.2.1.2.2.2.2.1,
    biIdeal_mul_eq_of_pMul B3 B6 B3 pB3 pB6 pB3 mem_B3 mem_B6 mem_B3 pMul_table.2.2.1.2.2.2.2.2⟩,
   ⟨biIdeal_mul_eq_of_pMul B4 B1 B3 pB4 pB1 pB3 mem_B4 mem_B1 mem_B3 pMul_table.2.2.2.1.1,
    biIdeal_mul_eq_of_pMul B4 B2 B3 pB4 pB2 pB3 mem_B4 mem_B2 mem_B3 pMul_table.2.2.2.1.2.1,
    biIdeal_mul_eq_of_pMul B4 B3 B3 pB4 pB3 pB3 mem_B4 mem_B3 mem_B3 pMul_table.2.2.2.1.2.2.1,
    biIdeal_mul_eq_of_pMul B4 B4 B4 pB4 pB4 pB4 mem_B4 mem_B4 mem_B4 pMul_table.2.2.2.1.2.2.2.1,
    biIdeal_mul_eq_of_pMul B4 B5 B5 pB4 pB5 pB5 mem_B4 mem_B5 mem_B5 pMul_table.2.2.2.1.2.2.2.2.1,
    biIdeal_mul_eq_of_pMul B4 B6 B6 pB4 pB6 pB6 mem_B4 mem_B6 mem_B6 pMul_table.2.2.2.1.2.2.2.2.2⟩,
   ⟨biIdeal_mul_eq_of_pMul B5 B1 B3 pB5 pB1 pB3 mem_B5 mem_B1 mem_B3 pMul_table.2.2.2.2.1.1,
    biIdeal_mul_eq_of_pMul B5 B2 B3 pB5 pB2 pB3 mem_B5 mem_B2 mem_B3 pMul_table.2.2.2.2.1.2.1,
    biIdeal_mul_eq_of_pMul B5 B3 B3 pB5 pB3 pB3 mem_B5 mem_B3 mem_B3 pMul_table.2.2.2.2.1.2.2.1,
    biIdeal_mul_eq_of_pMul B5 B4 B4 pB5 pB4 pB4 mem_B5 mem_B4 mem_B4
      pMul_table.2.2.2.2.1.2.2.2.1,
    biIdeal_mul_eq_of_pMul B5 B5 B5 pB5 pB5 pB5 mem_B5 mem_B5 mem_B5
      pMul_table.2.2.2.2.1.2.2.2.2.1,
    biIdeal_mul_eq_of_pMul B5 B6 B6 pB5 pB6 pB6 mem_B5 mem_B6 mem_B6
      pMul_table.2.2.2.2.1.2.2.2.2.2⟩,
   ⟨biIdeal_mul_eq_of_pMul B6 B1 B3 pB6 pB1 pB3 mem_B6 mem_B1 mem_B3 pMul_table.2.2.2.2.2.1,
    biIdeal_mul_eq_of_pMul B6 B2 B3 pB6 pB2 pB3 mem_B6 mem_B2 mem_B3 pMul_table.2.2.2.2.2.2.1,
    biIdeal_mul_eq_of_pMul B6 B3 B3 pB6 pB3 pB3 mem_B6 mem_B3 mem_B3 pMul_table.2.2.2.2.2.2.2.1,
    biIdeal_mul_eq_of_pMul B6 B4 B4 pB6 pB4 pB4 mem_B6 mem_B4 mem_B4
      pMul_table.2.2.2.2.2.2.2.2.1,
    biIdeal_mul_eq_of_pMul B6 B5 B5 pB6 pB5 pB5 mem_B6 mem_B5 mem_B5
      pMul_table.2.2.2.2.2.2.2.2.2.1,
    biIdeal_mul_eq_of_pMul B6 B6 B6 pB6 pB6 pB6 mem_B6 mem_B6 mem_B6
      pMul_table.2.2.2.2.2.2.2.2.2.2⟩⟩

/-- In `Ex27`, $c$ and $e$ are $\mathscr{L}_S$-related ($L(c) = \{c, d, e\} = L(e)$). -/
theorem ordGreenL_c_e : OrdGreenL c e := by
  ext ⟨x⟩
  simp only [mem_principalLeftIdeal_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases hx with h2 | ⟨⟨s⟩, hs⟩
    · fin_cases x <;> dsimp only [id_eq] at *
      · cases h2
      · cases h2
      · exact Or.inr ⟨d, rfl⟩
      · exact Or.inr ⟨d, rfl⟩
      · exact Or.inl rfl
    · fin_cases x <;> dsimp only [id_eq] at *
      · fin_cases s <;> cases hs
      · fin_cases s <;> cases hs
      · exact Or.inr ⟨d, rfl⟩
      · exact Or.inr ⟨d, rfl⟩
      · exact Or.inl rfl
  · rcases hx with h4 | ⟨⟨s⟩, hs⟩
    · fin_cases x <;> dsimp only [id_eq] at *
      · cases h4
      · cases h4
      · exact Or.inl rfl
      · exact Or.inr ⟨d, rfl⟩
      · exact Or.inr ⟨d, rfl⟩
    · fin_cases x <;> dsimp only [id_eq] at *
      · fin_cases s <;> cases hs
      · fin_cases s <;> cases hs
      · exact Or.inl rfl
      · exact Or.inr ⟨d, rfl⟩
      · exact Or.inr ⟨d, rfl⟩

/-- Example 2.6: $(B_1, B_2) \in \mathscr{L}'$. -/
theorem B1_biIdealGreenLPrime_B2 : BiIdealGreenLPrime B1 B2 := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have hx' : x = c := by
      cases x with | mk x =>
      fin_cases x <;> first | rfl | cases hx
    exact ⟨c, rfl, hx' ▸ rfl⟩
  · have hy' : y = c ∨ y = e := by
      cases y with | mk y =>
      fin_cases y <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hy
    rcases hy' with rfl | rfl
    · exact ⟨c, rfl, rfl⟩
    · exact ⟨c, rfl, ordGreenL_c_e⟩

/-- Example 2.6: $(B_1, B_2) \notin \mathscr{L}_{\mathcal{B}(S)}$. -/
theorem not_greenL_B1_B2 : ¬ Semigroup.GreenL B1 B2 := by
  rintro ⟨_, ⟨v, hv⟩⟩
  have heB2 : e ∈ B2 := rfl
  have hdB3 : d ∈ B3 := rfl
  cases v with
  | one =>
    rw [one_mul, WithOne.coe_inj] at hv
    have heB1 : e ∈ B1 := hv ▸ heB2
    cases heB1
  | coe X =>
    rw [← WithOne.coe_mul, WithOne.coe_inj] at hv
    rcases biIdeal_eq_cases X with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [cayley_table.1.1] at hv
      have heB1 : e ∈ B1 := hv ▸ heB2; cases heB1
    · rw [cayley_table.2.1.1] at hv
      have heB1 : e ∈ B1 := hv ▸ heB2; cases heB1
    · rw [cayley_table.2.2.1.1] at hv
      have hdB2 : d ∈ B2 := hv ▸ hdB3; cases hdB2
    · rw [cayley_table.2.2.2.1.1] at hv
      have hdB2 : d ∈ B2 := hv ▸ hdB3; cases hdB2
    · rw [cayley_table.2.2.2.2.1.1] at hv
      have hdB2 : d ∈ B2 := hv ▸ hdB3; cases hdB2
    · rw [cayley_table.2.2.2.2.2.1] at hv
      have hdB2 : d ∈ B2 := hv ▸ hdB3; cases hdB2

end Ex27

end Example27

/-- Example 2.6: $\mathscr{L}' \not\subseteq \mathscr{L}_{\mathcal{B}(S)}$ in general. -/
theorem not_biIdealGreenLPrime_subset_greenL :
    ¬ ∀ (S : Type) [Semigroup S] [PartialOrder S] [MulLeftMono S] [MulRightMono S]
        (A B : BiIdeal S), BiIdealGreenLPrime A B → Semigroup.GreenL A B := by
  intro h
  exact Ex27.not_greenL_B1_B2 (h Ex27 Ex27.B1 Ex27.B2 Ex27.B1_biIdealGreenLPrime_B2)

/-! ### 4. Counterexample for Remark 2.5 -/

/-- $3$-element discrete ordered semigroup refuting Remark 2.5 (dually for Proposition 2.4) when
regularity is omitted. -/
structure ErrataRem26Elem where
  /-- Index in `Fin 3`. -/
  val : Fin 3
deriving DecidableEq

namespace ErrataRem26Elem

instance : Nonempty ErrataRem26Elem := ⟨⟨0⟩⟩

instance : Fintype ErrataRem26Elem where
  elems := {⟨0⟩, ⟨1⟩, ⟨2⟩}
  complete x := by
    cases x with | mk x =>
    fin_cases x <;> simp

instance : Mul ErrataRem26Elem where
  mul x y :=
    ⟨match x.val, y.val with
     | _, 0 => 0
     | 0, 1 => 0
     | 1, 1 => 0
     | 2, 1 => 1
     | 0, 2 => 0
     | 1, 2 => 0
     | 2, 2 => 2⟩

instance : Semigroup ErrataRem26Elem where
  mul_assoc x y z := by
    cases x with | mk x =>
    cases y with | mk y =>
    cases z with | mk z =>
    fin_cases x <;> fin_cases y <;> fin_cases z <;> rfl

instance : PartialOrder ErrataRem26Elem where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

instance : MulLeftMono ErrataRem26Elem where
  elim _ _ _ h := h ▸ rfl

instance : MulRightMono ErrataRem26Elem where
  elim _ _ _ h := h ▸ rfl

/-- Bi-ideal $A = \{0, 2\}$. -/
def A : BiIdeal ErrataRem26Elem where
  carrier := {⟨0⟩, ⟨2⟩}
  nonempty' := ⟨⟨0⟩, Or.inl rfl⟩
  mul_subset' := by
    rintro _ ⟨_, ⟨u, hu, s, _, rfl⟩, v, hv, rfl⟩
    cases s with | mk s =>
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> fin_cases s
    all_goals first | exact Or.inl rfl | exact Or.inr rfl
  isLowerSet' := fun _ _ h hy ↦ h ▸ hy

/-- Bi-ideal $B = \{0, 1, 2\}$. -/
def B : BiIdeal ErrataRem26Elem := BiIdeal.topOfNonempty

theorem A_mul_B : A * B = B := by
  ext ⟨x⟩
  rw [BiIdeal.mem_mul_iff]
  refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
  fin_cases x
  · exact ⟨⟨0⟩, Or.inl rfl, ⟨0⟩, Set.mem_univ _, rfl⟩
  · exact ⟨⟨2⟩, Or.inr rfl, ⟨1⟩, Set.mem_univ _, rfl⟩
  · exact ⟨⟨2⟩, Or.inr rfl, ⟨2⟩, Set.mem_univ _, rfl⟩

theorem B_mul_A : B * A = A := by
  ext ⟨x⟩
  rw [BiIdeal.mem_mul_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨u⟩, _, v, hv, hle⟩
    cases hle
    rcases hv with rfl | rfl
    · exact Or.inl rfl
    · fin_cases u
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  · rintro (h0 | h2)
    · injection h0 with hx; subst hx
      exact ⟨⟨0⟩, Set.mem_univ _, ⟨0⟩, Or.inl rfl, rfl⟩
    · injection h2 with hx; subst hx
      exact ⟨⟨2⟩, Set.mem_univ _, ⟨2⟩, Or.inr rfl, rfl⟩

end ErrataRem26Elem

/-- Counterexample related to Remark 2.5: without ordered regularity,
$\mathscr{R}_{\mathcal{B}(S)} \subseteq \mathscr{R}'$ fails on `ErrataRem26Elem`. -/
theorem errata_remark26_counterexample :
    ∃ (A B : BiIdeal ErrataRem26Elem),
      Semigroup.GreenR A B ∧ ¬ BiIdealGreenRPrime A B := by
  refine ⟨ErrataRem26Elem.A, ErrataRem26Elem.B, ?_, ?_⟩
  · exact ⟨⟨ErrataRem26Elem.A, (WithOne.coe_mul _ _).symm.trans
        (congrArg _ ErrataRem26Elem.B_mul_A)⟩,
      ⟨ErrataRem26Elem.B, (WithOne.coe_mul _ _).symm.trans
        (congrArg _ ErrataRem26Elem.A_mul_B)⟩⟩
  · rintro ⟨_, h2⟩
    have hB1 : (⟨1⟩ : ErrataRem26Elem) ∈ ErrataRem26Elem.B := Set.mem_univ _
    obtain ⟨a, ha, hRa⟩ := h2 ⟨1⟩ hB1
    rcases ha with rfl | rfl
    · have h1 : (⟨1⟩ : ErrataRem26Elem) ∈ principalRightIdeal ⟨0⟩ :=
        hRa ▸ self_mem_principalRightIdeal (⟨1⟩ : ErrataRem26Elem)
      rw [mem_principalRightIdeal_iff] at h1
      rcases h1 with h | ⟨⟨s⟩, hs⟩
      · cases h
      · fin_cases s <;> cases hs
    · have h2' : (⟨2⟩ : ErrataRem26Elem) ∈ principalRightIdeal ⟨1⟩ :=
        hRa.symm ▸ self_mem_principalRightIdeal (⟨2⟩ : ErrataRem26Elem)
      rw [mem_principalRightIdeal_iff] at h2'
      rcases h2' with h | ⟨⟨s⟩, hs⟩
      · cases h
      · fin_cases s <;> cases hs

end Papers.arxiv_2312_02036
