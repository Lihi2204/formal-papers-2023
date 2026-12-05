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

public import PaperLib.GroupTheory.Semigroup.Regular
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Order.UpperLower.Closure

/-!
# Ordered Semigroups, Bi-Ideals, and the Semigroup $\mathcal{B}(S)$

This module formalizes the foundational definitions and Mallick–Hansda structure theorems of
Section 1 of Minnumol P K and P G Romeo, *On bi-ideals of ordered full transformation semigroups*
(`arXiv:2312.02036`):

1. **Ordered ideals and bi-ideals**: `IsOrdLeftIdeal`, `IsOrdRightIdeal`, `IsOrdIdeal`,
   `IsBiIdeal`, and `IsSubidempotentBiIdeal`.
2. **Ordered regularity and intra-regularity**: `IsOrdRegular`, `IsOrdIntraRegular`, their
   downward-closure characterizations (`isOrdRegular_iff_mem_lowerClosure`,
   `isOrdIntraRegular_iff_mem_lowerClosure`), and the equivalence of bi-ideals and subidempotent
   bi-ideals in ordered regular semigroups (`isBiIdeal_iff_isSubidempotentBiIdeal_of_isOrdRegular`).
3. **The semigroup of bi-ideals `BiIdeal S`**: ordered semigroup structure on `BiIdeal S` with
   multiplication $A * B = (AB]$, together with Mallick–Hansda's characterizations of ordered
   regularity (`isOrdRegular_iff_isRegular_biIdeal`) and band structure
   (`isOrdRegular_and_isOrdIntraRegular_iff_isBand_biIdeal`).

## Main declarations

- `IsOrdLeftIdeal`, `IsOrdRightIdeal`, `IsOrdIdeal`, `IsBiIdeal`, `IsSubidempotentBiIdeal`.
- `IsOrdRegular`, `IsOrdIntraRegular`, `isOrdRegular_iff_mem_lowerClosure`,
  `isOrdIntraRegular_iff_mem_lowerClosure`, `isBiIdeal_iff_isSubidempotentBiIdeal_of_isOrdRegular`.
- `BiIdeal`, `isOrdRegular_iff_isRegular_biIdeal`,
  `isOrdRegular_and_isOrdIntraRegular_iff_isBand_biIdeal`.

## Source correspondence

- `main.tex` (`arXiv:2312.02036`):
  - Section 1 (`\label{b}`): Definitions 1.1–1.4, Theorem 1.5, and Theorem 1.6.
-/

@[expose] public section

namespace Papers.arxiv_2312_02036

open scoped Pointwise

private lemma mem_coe_lowerClosure {α : Type*} [Preorder α] {s : Set α} {x : α} :
    x ∈ (lowerClosure s : Set α) ↔ ∃ a ∈ s, x ≤ a := Iff.rfl

/-! ### 1. Ideals, Bi-Ideals, Regularity, and Intra-Regularity -/

section IdealsAndRegularity

variable {S : Type*} [Semigroup S] [PartialOrder S]

/-- A nonempty subset $A \subseteq S$ is an *ordered left ideal* of $S$ if $S A \subseteq A$ and
$(A] = A$. -/
def IsOrdLeftIdeal (A : Set S) : Prop :=
  A.Nonempty ∧ Set.univ * A ⊆ A ∧ (lowerClosure A : Set S) = A

/-- Definitional unfolding of `IsOrdLeftIdeal`. -/
lemma isOrdLeftIdeal_def (A : Set S) :
    IsOrdLeftIdeal A = (A.Nonempty ∧ Set.univ * A ⊆ A ∧ (lowerClosure A : Set S) = A) := rfl

/-- Simp characterization of `IsOrdLeftIdeal`. -/
@[simp, grind =] theorem isOrdLeftIdeal_iff {A : Set S} :
    IsOrdLeftIdeal A ↔ A.Nonempty ∧ Set.univ * A ⊆ A ∧ (lowerClosure A : Set S) = A := Iff.rfl

/-- An ordered left ideal is downward closed (`IsLowerSet`). -/
theorem IsOrdLeftIdeal.isLowerSet {A : Set S} (hA : IsOrdLeftIdeal A) : IsLowerSet A := by
  rw [← hA.2.2]
  exact (lowerClosure A).lower

/-- A nonempty subset $A \subseteq S$ is an *ordered right ideal* of $S$ if $A S \subseteq A$ and
$(A] = A$. -/
def IsOrdRightIdeal (A : Set S) : Prop :=
  A.Nonempty ∧ A * Set.univ ⊆ A ∧ (lowerClosure A : Set S) = A

/-- Definitional unfolding of `IsOrdRightIdeal`. -/
lemma isOrdRightIdeal_def (A : Set S) :
    IsOrdRightIdeal A = (A.Nonempty ∧ A * Set.univ ⊆ A ∧ (lowerClosure A : Set S) = A) := rfl

/-- Simp characterization of `IsOrdRightIdeal`. -/
@[simp, grind =] theorem isOrdRightIdeal_iff {A : Set S} :
    IsOrdRightIdeal A ↔ A.Nonempty ∧ A * Set.univ ⊆ A ∧ (lowerClosure A : Set S) = A := Iff.rfl

/-- An ordered right ideal is downward closed (`IsLowerSet`). -/
theorem IsOrdRightIdeal.isLowerSet {A : Set S} (hA : IsOrdRightIdeal A) : IsLowerSet A := by
  rw [← hA.2.2]
  exact (lowerClosure A).lower

/-- A nonempty subset $A \subseteq S$ is a two-sided *ordered ideal* of $S$ if it is both an
ordered left ideal and an ordered right ideal. -/
def IsOrdIdeal (A : Set S) : Prop :=
  IsOrdLeftIdeal A ∧ IsOrdRightIdeal A

/-- Definitional unfolding of `IsOrdIdeal`. -/
lemma isOrdIdeal_def (A : Set S) : IsOrdIdeal A = (IsOrdLeftIdeal A ∧ IsOrdRightIdeal A) := rfl

/-- Simp characterization of `IsOrdIdeal`. -/
@[simp, grind =] theorem isOrdIdeal_iff {A : Set S} :
    IsOrdIdeal A ↔ IsOrdLeftIdeal A ∧ IsOrdRightIdeal A := Iff.rfl

/-- A nonempty subset $A \subseteq S$ is a *bi-ideal* of $S$ if $A S A \subseteq A$ and
$(A] = A$. -/
def IsBiIdeal (A : Set S) : Prop :=
  A.Nonempty ∧ A * Set.univ * A ⊆ A ∧ (lowerClosure A : Set S) = A

/-- Definitional unfolding of `IsBiIdeal`. -/
lemma isBiIdeal_def (A : Set S) :
    IsBiIdeal A = (A.Nonempty ∧ A * Set.univ * A ⊆ A ∧ (lowerClosure A : Set S) = A) := rfl

/-- Simp characterization of `IsBiIdeal`. -/
@[simp, grind =] theorem isBiIdeal_iff {A : Set S} :
    IsBiIdeal A ↔ A.Nonempty ∧ A * Set.univ * A ⊆ A ∧ (lowerClosure A : Set S) = A := Iff.rfl

/-- Every ordered left ideal is a bi-ideal. -/
theorem IsOrdLeftIdeal.isBiIdeal {A : Set S} (hA : IsOrdLeftIdeal A) : IsBiIdeal A := by
  refine ⟨hA.1, ?_, hA.2.2⟩
  rintro x ⟨u, ⟨a, _, s, _, rfl⟩, b, hb, rfl⟩
  have h1 : a * (s * b) ∈ A :=
    hA.2.1 (Set.mul_mem_mul (Set.mem_univ a) (hA.2.1 (Set.mul_mem_mul (Set.mem_univ s) hb)))
  simpa only [mul_assoc] using h1

/-- Every ordered right ideal is a bi-ideal. -/
theorem IsOrdRightIdeal.isBiIdeal {A : Set S} (hA : IsOrdRightIdeal A) : IsBiIdeal A := by
  refine ⟨hA.1, ?_, hA.2.2⟩
  rintro x ⟨u, ⟨a, ha, s, _, rfl⟩, b, _, rfl⟩
  exact hA.2.1 (Set.mul_mem_mul (hA.2.1 (Set.mul_mem_mul ha (Set.mem_univ s))) (Set.mem_univ b))

/-- A bi-ideal $A \subseteq S$ is *subidempotent* if $A^2 \subseteq A$. -/
def IsSubidempotentBiIdeal (A : Set S) : Prop :=
  IsBiIdeal A ∧ A * A ⊆ A

/-- Definitional unfolding of `IsSubidempotentBiIdeal`. -/
lemma isSubidempotentBiIdeal_def (A : Set S) :
    IsSubidempotentBiIdeal A = (IsBiIdeal A ∧ A * A ⊆ A) := rfl

/-- Simp characterization of `IsSubidempotentBiIdeal`. -/
@[simp, grind =] theorem isSubidempotentBiIdeal_iff {A : Set S} :
    IsSubidempotentBiIdeal A ↔ IsBiIdeal A ∧ A * A ⊆ A := Iff.rfl

end IdealsAndRegularity

section RegularityDefs

/-- An ordered semigroup $S$ is *ordered regular* if for every $a \in S$ there exists $x \in S$
such that $a \le a x a$. -/
def IsOrdRegular (S : Type*) [Semigroup S] [PartialOrder S] : Prop :=
  ∀ a : S, ∃ x : S, a ≤ a * x * a

/-- An ordered semigroup $S$ is *ordered intra-regular* if for every $a \in S$ there exist
$x, y \in S$ such that $a \le x a^2 y$. -/
def IsOrdIntraRegular (S : Type*) [Semigroup S] [PartialOrder S] : Prop :=
  ∀ a : S, ∃ x y : S, a ≤ x * (a * a) * y

end RegularityDefs

section IdealsAndRegularity

variable {S : Type*} [Semigroup S] [PartialOrder S]

/-- Definitional unfolding of `IsOrdRegular`. -/
lemma isOrdRegular_def : IsOrdRegular S = ∀ a : S, ∃ x : S, a ≤ a * x * a := rfl

/-- Simp characterization of `IsOrdRegular`. -/
@[simp, grind =] theorem isOrdRegular_iff : IsOrdRegular S ↔ ∀ a : S, ∃ x : S, a ≤ a * x * a :=
  Iff.rfl

/-- Equivalent downward-closure characterization of `IsOrdRegular`:
$S$ is ordered regular iff $a \in (a S a]$ for every $a \in S$. -/
theorem isOrdRegular_iff_mem_lowerClosure :
    IsOrdRegular S ↔ ∀ a : S, a ∈ (lowerClosure ({a} * Set.univ * {a} : Set S) : Set S) := by
  simp only [isOrdRegular_iff, mem_coe_lowerClosure]
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h a
    exact ⟨a * x * a, ⟨a * x, ⟨a, rfl, x, trivial, rfl⟩, a, rfl, rfl⟩, hx⟩
  · rcases h a with ⟨_, ⟨_, ⟨_, rfl, x, _, rfl⟩, _, rfl, rfl⟩, hx⟩
    exact ⟨x, hx⟩

/-- Definitional unfolding of `IsOrdIntraRegular`. -/
lemma isOrdIntraRegular_def :
    IsOrdIntraRegular S = ∀ a : S, ∃ x y : S, a ≤ x * (a * a) * y := rfl

/-- Simp characterization of `IsOrdIntraRegular`. -/
@[simp, grind =] theorem isOrdIntraRegular_iff :
    IsOrdIntraRegular S ↔ ∀ a : S, ∃ x y : S, a ≤ x * (a * a) * y := Iff.rfl

/-- Equivalent downward-closure characterization of `IsOrdIntraRegular`:
$S$ is ordered intra-regular iff $a \in (S a^2 S]$ for every $a \in S$. -/
theorem isOrdIntraRegular_iff_mem_lowerClosure :
    IsOrdIntraRegular S ↔
      ∀ a : S, a ∈ (lowerClosure (Set.univ * {a * a} * Set.univ : Set S) : Set S) := by
  simp only [isOrdIntraRegular_iff, mem_coe_lowerClosure]
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨x, y, hxy⟩ := h a
    exact ⟨x * (a * a) * y,
      ⟨x * (a * a), ⟨x, trivial, a * a, rfl, rfl⟩, y, trivial, rfl⟩, hxy⟩
  · rcases h a with ⟨_, ⟨_, ⟨x, _, _, rfl, rfl⟩, y, _, rfl⟩, hxy⟩
    exact ⟨x, y, hxy⟩

/-- In an ordered regular semigroup $S$, every bi-ideal is subidempotent ($A^2 \subseteq A$). -/
theorem IsBiIdeal.isSubidempotentBiIdeal_of_isOrdRegular [MulRightMono S]
    (hS : IsOrdRegular S) {A : Set S} (hA : IsBiIdeal A) : IsSubidempotentBiIdeal A := by
  refine ⟨hA, ?_⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  obtain ⟨x, hx⟩ := hS a
  have hle : a * b ≤ a * x * a * b := mul_le_mul_left hx b
  have hmem : a * x * a * b ∈ A := by
    have h1 : a * (x * a) * b ∈ A * Set.univ * A :=
      Set.mul_mem_mul (Set.mul_mem_mul ha (Set.mem_univ (x * a))) hb
    have h2 : a * x * a * b = a * (x * a) * b := by simp only [mul_assoc]
    rw [h2]
    exact hA.2.1 h1
  rw [← hA.2.2]
  exact ⟨a * x * a * b, hmem, hle⟩

/-- In an ordered regular semigroup, bi-ideals and subidempotent bi-ideals coincide. -/
theorem isBiIdeal_iff_isSubidempotentBiIdeal_of_isOrdRegular [MulRightMono S]
    (hS : IsOrdRegular S) {A : Set S} :
    IsBiIdeal A ↔ IsSubidempotentBiIdeal A :=
  ⟨fun hA ↦ hA.isSubidempotentBiIdeal_of_isOrdRegular hS, fun hA ↦ hA.1⟩

end IdealsAndRegularity

/-! ### 2. The Semigroup of Bi-Ideals `BiIdeal S` -/

section SemigroupOfBiIdeals

/-- The type $\mathcal{B}(S)$ of all bi-ideals of an ordered semigroup $(S, \cdot, \le)$. -/
structure BiIdeal (S : Type*) [Semigroup S] [PartialOrder S] where
  /-- The underlying subset of `S`. -/
  carrier : Set S
  /-- Nonemptiness of the bi-ideal. -/
  nonempty' : carrier.Nonempty
  /-- Closure under $A S A \subseteq A$. -/
  mul_subset' : carrier * Set.univ * carrier ⊆ carrier
  /-- Downward closure $(A] = A$. -/
  isLowerSet' : IsLowerSet carrier

namespace BiIdeal

variable {S : Type*} [Semigroup S] [PartialOrder S]

instance : SetLike (BiIdeal S) S where
  coe := BiIdeal.carrier
  coe_injective p q h := by cases p; cases q; congr

@[ext]
theorem ext {A B : BiIdeal S} (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B :=
  SetLike.ext h

/-- The underlying set of a `BiIdeal S` is nonempty. -/
theorem nonempty (A : BiIdeal S) : (A : Set S).Nonempty := A.nonempty'

/-- Every `BiIdeal S` is downward closed. -/
theorem isLowerSet (A : BiIdeal S) : IsLowerSet (A : Set S) := A.isLowerSet'

/-- The downward closure of a `BiIdeal S` equals itself. -/
@[simp, grind =] theorem lowerClosure_coe (A : BiIdeal S) :
    (lowerClosure (A : Set S) : Set S) = (A : Set S) :=
  A.isLowerSet.lowerClosure

/-- Every `BiIdeal S` satisfies the unbundled `IsBiIdeal` predicate. -/
theorem isBiIdeal (A : BiIdeal S) : IsBiIdeal (A : Set S) :=
  ⟨A.nonempty, A.mul_subset', A.lowerClosure_coe⟩

/-- Construct a `BiIdeal S` from a set satisfying `IsBiIdeal`. -/
def ofIsBiIdeal {A : Set S} (hA : IsBiIdeal A) : BiIdeal S where
  carrier := A
  nonempty' := hA.1
  mul_subset' := hA.2.1
  isLowerSet' := by rw [← hA.2.2]; exact (lowerClosure A).lower

@[simp, grind =] theorem coe_ofIsBiIdeal {A : Set S} (hA : IsBiIdeal A) :
    (ofIsBiIdeal hA : Set S) = A := rfl

/-- The set `Set.univ` is a bi-ideal of any nonempty ordered semigroup. -/
def topOfNonempty [Nonempty S] : BiIdeal S where
  carrier := Set.univ
  nonempty' := Set.univ_nonempty
  mul_subset' := Set.subset_univ _
  isLowerSet' := isLowerSet_univ

@[simp, grind =] theorem coe_topOfNonempty [Nonempty S] :
    ((topOfNonempty : BiIdeal S) : Set S) = Set.univ := rfl

/-- Inclusion partial order on $\mathcal{B}(S)$. -/
instance : PartialOrder (BiIdeal S) :=
  PartialOrder.lift (fun A : BiIdeal S ↦ (A : Set S)) SetLike.coe_injective

@[simp, grind =] theorem coe_le_coe {A B : BiIdeal S} : (A : Set S) ≤ (B : Set S) ↔ A ≤ B :=
  Iff.rfl

section MulAndOrder

variable [MulLeftMono S] [MulRightMono S]

/-- Multiplication $A * B = (AB]$ on $\mathcal{B}(S)$. -/
instance : Mul (BiIdeal S) where
  mul A B :=
    { carrier := (lowerClosure ((A : Set S) * (B : Set S)) : Set S)
      nonempty' := by
        obtain ⟨a, ha⟩ := A.nonempty
        obtain ⟨b, hb⟩ := B.nonempty
        exact ⟨a * b, subset_lowerClosure (Set.mul_mem_mul ha hb)⟩
      mul_subset' := by
        rintro x ⟨u, ⟨v, hv, s, _, rfl⟩, w, hw, rfl⟩
        rcases hv with ⟨_, ⟨a, ha, b, hb, rfl⟩, huv⟩
        rcases hw with ⟨_, ⟨a', ha', b', hb', rfl⟩, hwu⟩
        have hle1 : v * s * w ≤ a * b * s * (a' * b') :=
          (mul_le_mul_left (mul_le_mul_left huv s) w).trans
            (mul_le_mul_right hwu (a * b * s))
        have hmid : a * (b * s) * a' ∈ (A : Set S) :=
          A.mul_subset' (Set.mul_mem_mul (Set.mul_mem_mul ha (Set.mem_univ (b * s))) ha')
        have hprod : a * b * s * (a' * b') ∈ (A : Set S) * (B : Set S) := by
          have heq : a * b * s * (a' * b') = (a * (b * s) * a') * b' := by simp only [mul_assoc]
          rw [heq]
          exact Set.mul_mem_mul hmid hb'
        exact ⟨a * b * s * (a' * b'), hprod, hle1⟩
      isLowerSet' := (lowerClosure _).lower }

/-- Carrier of the product $A * B = (AB]$ in $\mathcal{B}(S)$. -/
@[simp, grind =] theorem coe_mul (A B : BiIdeal S) :
    ((A * B : BiIdeal S) : Set S) = (lowerClosure ((A : Set S) * (B : Set S)) : Set S) := rfl

/-- Membership characterization for $A * B = (AB]$ in $\mathcal{B}(S)$. -/
@[simp, grind =] theorem mem_mul_iff {A B : BiIdeal S} {x : S} :
    x ∈ A * B ↔ ∃ a ∈ A, ∃ b ∈ B, x ≤ a * b := by
  change x ∈ (lowerClosure ((A : Set S) * (B : Set S)) : Set S) ↔ _
  rw [mem_coe_lowerClosure]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, hle⟩
    exact ⟨a, ha, b, hb, hle⟩
  · rintro ⟨a, ha, b, hb, hle⟩
    exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, hle⟩

omit [MulLeftMono S] in
private theorem lowerClosure_mul_eq (A B C : Set S) :
    (lowerClosure ((lowerClosure (A * B) : Set S) * C) : Set S) =
      (lowerClosure (A * B * C) : Set S) := by
  ext x
  rw [mem_coe_lowerClosure, mem_coe_lowerClosure]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨u, hu, c, hc, rfl⟩, hxu⟩
    rw [mem_coe_lowerClosure] at hu
    rcases hu with ⟨_, ⟨a, ha, b, hb, rfl⟩, hua⟩
    exact ⟨a * b * c, ⟨a * b, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩,
      hxu.trans (mul_le_mul_left hua c)⟩
  · rintro ⟨_, ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩, hx⟩
    exact ⟨a * b * c, ⟨a * b, subset_lowerClosure ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩, hx⟩

omit [MulRightMono S] in
private theorem mul_lowerClosure_eq (A B C : Set S) :
    (lowerClosure (A * (lowerClosure (B * C) : Set S)) : Set S) =
      (lowerClosure (A * (B * C)) : Set S) := by
  ext x
  rw [mem_coe_lowerClosure, mem_coe_lowerClosure]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, ha, v, hv, rfl⟩, hxu⟩
    rw [mem_coe_lowerClosure] at hv
    rcases hv with ⟨_, ⟨b, hb, c, hc, rfl⟩, hvb⟩
    exact ⟨a * (b * c), ⟨a, ha, b * c, ⟨b, hb, c, hc, rfl⟩, rfl⟩,
      hxu.trans (mul_le_mul_right hvb a)⟩
  · rintro ⟨_, ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, rfl⟩, hx⟩
    exact ⟨a * (b * c), ⟨a, ha, b * c, subset_lowerClosure ⟨b, hb, c, hc, rfl⟩, rfl⟩, hx⟩

/-- $\mathcal{B}(S)$ is a semigroup under $A * B = (AB]$. -/
instance : Semigroup (BiIdeal S) where
  mul_assoc A B C := by
    apply SetLike.coe_injective
    simp only [coe_mul]
    rw [lowerClosure_mul_eq, mul_lowerClosure_eq, mul_assoc]

instance : MulLeftMono (BiIdeal S) where
  elim _ _ _ hBC := lowerClosure_mono (Set.mul_subset_mul_left hBC)

instance : MulRightMono (BiIdeal S) where
  elim _ _ _ hAB := lowerClosure_mono (Set.mul_subset_mul_right hAB)

/-- In an ordered regular semigroup $S$, $A * A \le A$ for every $A \in \mathcal{B}(S)$. -/
theorem mul_self_le_of_isOrdRegular (hS : IsOrdRegular S) (A : BiIdeal S) : A * A ≤ A := by
  intro x hx
  rcases mem_mul_iff.mp hx with ⟨a, ha, b, hb, hle⟩
  have hab : a * b ∈ A :=
    (A.isBiIdeal.isSubidempotentBiIdeal_of_isOrdRegular hS).2 (Set.mul_mem_mul ha hb)
  exact A.isLowerSet hle hab

end MulAndOrder

end BiIdeal

end SemigroupOfBiIdeals

/-! ### 3. Mallick–Hansda Regularity and Band Theorems for $\mathcal{B}(S)$ -/

section MallickHansdaTheorems

variable {S : Type*} [Semigroup S] [PartialOrder S] [MulLeftMono S] [MulRightMono S]

private def singletonPrincipalBiIdeal (a : S) : BiIdeal S where
  carrier := (lowerClosure ({a} ∪ {a} * Set.univ * {a}) : Set S)
  nonempty' := ⟨a, subset_lowerClosure (Or.inl rfl)⟩
  mul_subset' := by
    rintro _ ⟨_, ⟨x, hx, s, _, rfl⟩, y, hy, rfl⟩
    have hx' : x ≤ a ∨ ∃ u : S, x ≤ a * u * a := by
      rw [mem_coe_lowerClosure] at hx
      rcases hx with ⟨z, rfl | ⟨_, ⟨_, rfl, u, _, rfl⟩, _, rfl, rfl⟩, hxz⟩
      · exact Or.inl hxz
      · exact Or.inr ⟨u, hxz⟩
    have hy' : y ≤ a ∨ ∃ v : S, y ≤ a * v * a := by
      rw [mem_coe_lowerClosure] at hy
      rcases hy with ⟨z, rfl | ⟨_, ⟨_, rfl, v, _, rfl⟩, _, rfl, rfl⟩, hyz⟩
      · exact Or.inl hyz
      · exact Or.inr ⟨v, hyz⟩
    obtain ⟨w, hw⟩ : ∃ w : S, x * s * y ≤ a * w * a := by
      rcases hx' with hxa | ⟨u, hxu⟩ <;> rcases hy' with hya | ⟨v, hyv⟩
      · exact ⟨s, (mul_le_mul_left (mul_le_mul_left hxa s) y).trans
          (mul_le_mul_right hya (a * s))⟩
      · refine ⟨s * a * v, ?_⟩
        have h1 : x * s * y ≤ a * s * (a * v * a) :=
          (mul_le_mul_left (mul_le_mul_left hxa s) y).trans (mul_le_mul_right hyv (a * s))
        simpa only [mul_assoc] using h1
      · refine ⟨u * a * s, ?_⟩
        have h1 : x * s * y ≤ (a * u * a) * s * a :=
          (mul_le_mul_left (mul_le_mul_left hxu s) y).trans
            (mul_le_mul_right hya (a * u * a * s))
        simpa only [mul_assoc] using h1
      · refine ⟨u * a * s * a * v, ?_⟩
        have h1 : x * s * y ≤ (a * u * a) * s * (a * v * a) :=
          (mul_le_mul_left (mul_le_mul_left hxu s) y).trans
            (mul_le_mul_right hyv (a * u * a * s))
        simpa only [mul_assoc] using h1
    refine ⟨a * w * a, Or.inr ⟨a * w, ⟨a, rfl, w, trivial, rfl⟩, a, rfl, rfl⟩, hw⟩
  isLowerSet' := (lowerClosure _).lower

private lemma mem_singletonPrincipalBiIdeal_iff {a x : S} :
    x ∈ singletonPrincipalBiIdeal a ↔ x ≤ a ∨ ∃ s : S, x ≤ a * s * a := by
  change x ∈ (lowerClosure ({a} ∪ {a} * Set.univ * {a}) : Set S) ↔ _
  rw [mem_coe_lowerClosure]
  constructor
  · rintro ⟨y, rfl | ⟨_, ⟨_, rfl, s, _, rfl⟩, _, rfl, rfl⟩, hxy⟩
    · exact Or.inl hxy
    · exact Or.inr ⟨s, hxy⟩
  · rintro (hxa | ⟨s, hxasa⟩)
    · exact ⟨a, Or.inl rfl, hxa⟩
    · exact ⟨a * s * a, Or.inr ⟨a * s, ⟨a, rfl, s, trivial, rfl⟩, a, rfl, rfl⟩, hxasa⟩

/-- Theorem 1.5 (Mallick & Hansda): an ordered semigroup $S$ is ordered regular if and only if
$\mathcal{B}(S)$ is a von Neumann regular semigroup. -/
theorem isOrdRegular_iff_isRegular_biIdeal :
    IsOrdRegular S ↔ Semigroup.IsRegular (BiIdeal S) := by
  refine ⟨fun hS B ↦ ?_, fun hReg a ↦ ?_⟩
  · have huniv : IsBiIdeal (Set.univ : Set S) :=
      ⟨B.nonempty.mono (Set.subset_univ _), Set.subset_univ _, isLowerSet_univ.lowerClosure⟩
    refine ⟨BiIdeal.ofIsBiIdeal huniv, ?_⟩
    apply BiIdeal.ext
    intro x
    simp only [BiIdeal.mem_mul_iff]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨_, ⟨b₁, hb₁, s, _, h1⟩, b₂, hb₂, h2⟩
      have hle : x ≤ b₁ * s * b₂ := h2.trans (mul_le_mul_left h1 b₂)
      have hmem : b₁ * s * b₂ ∈ B :=
        B.mul_subset' (Set.mul_mem_mul (Set.mul_mem_mul hb₁ (Set.mem_univ s)) hb₂)
      exact B.isLowerSet hle hmem
    · obtain ⟨u, hu⟩ := hS x
      exact ⟨x * u, ⟨x, hx, u, trivial, le_rfl⟩, x, hx, hu⟩
  · obtain ⟨X, hX⟩ := hReg (singletonPrincipalBiIdeal a)
    have ha : a ∈ singletonPrincipalBiIdeal a * X * singletonPrincipalBiIdeal a := by
      rw [hX]
      exact mem_singletonPrincipalBiIdeal_iff.mpr (Or.inl le_rfl)
    rcases BiIdeal.mem_mul_iff.mp ha with ⟨_, huvx, v, hv, h2⟩
    rcases BiIdeal.mem_mul_iff.mp huvx with ⟨u, hu, x, _, h1⟩
    have huxv : a ≤ u * x * v := h2.trans (mul_le_mul_left h1 v)
    rcases mem_singletonPrincipalBiIdeal_iff.mp hu with hua | ⟨s, hus⟩ <;>
      rcases mem_singletonPrincipalBiIdeal_iff.mp hv with hva | ⟨t, hvt⟩
    · exact ⟨x, huxv.trans ((mul_le_mul_left (mul_le_mul_left hua x) v).trans
        (mul_le_mul_right hva (a * x)))⟩
    · refine ⟨x * a * t, huxv.trans ?_⟩
      have hle := (mul_le_mul_left (mul_le_mul_left hua x) v).trans
        (mul_le_mul_right hvt (a * x))
      simpa only [mul_assoc] using hle
    · refine ⟨s * a * x, huxv.trans ?_⟩
      have hle := (mul_le_mul_left (mul_le_mul_left hus x) v).trans
        (mul_le_mul_right hva (a * s * a * x))
      simpa only [mul_assoc] using hle
    · refine ⟨s * a * x * a * t, huxv.trans ?_⟩
      have hle := (mul_le_mul_left (mul_le_mul_left hus x) v).trans
        (mul_le_mul_right hvt (a * s * a * x))
      simpa only [mul_assoc] using hle

/-- Theorem 1.6 (`\label{b}`, Mallick & Hansda): an ordered semigroup $S$ is both ordered regular
and ordered intra-regular if and only if $\mathcal{B}(S)$ is a band ($B * B = B$ for all
$B \in \mathcal{B}(S)$). -/
theorem isOrdRegular_and_isOrdIntraRegular_iff_isBand_biIdeal :
    (IsOrdRegular S ∧ IsOrdIntraRegular S) ↔ ∀ B : BiIdeal S, B * B = B := by
  refine ⟨fun ⟨hReg, hIntra⟩ B ↦ ?_, fun hBand ↦ ?_⟩
  · apply le_antisymm (B.mul_self_le_of_isOrdRegular hReg)
    intro b hb
    obtain ⟨x, hx⟩ := hReg b
    obtain ⟨u, v, huv⟩ := hIntra b
    have hb₁ : b * (x * u) * b ∈ B :=
      B.mul_subset' (Set.mul_mem_mul (Set.mul_mem_mul hb (Set.mem_univ (x * u))) hb)
    have hb₂ : b * (v * x) * b ∈ B :=
      B.mul_subset' (Set.mul_mem_mul (Set.mul_mem_mul hb (Set.mem_univ (v * x))) hb)
    refine BiIdeal.mem_mul_iff.mpr ⟨b * (x * u) * b, hb₁, b * (v * x) * b, hb₂, ?_⟩
    have hstep1 : b ≤ (b * x * b) * x * b :=
      hx.trans (mul_le_mul_left (mul_le_mul_left hx x) b)
    have hstep2 : (b * x * b) * x * b ≤ b * x * (u * (b * b) * v) * x * b :=
      mul_le_mul_left (mul_le_mul_left (mul_le_mul_right huv (b * x)) x) b
    have heq : b * x * (u * (b * b) * v) * x * b =
        (b * (x * u) * b) * (b * (v * x) * b) := by
      simp only [mul_assoc]
    rw [← heq]
    exact hstep1.trans hstep2
  · refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
    · have ha : a ∈ singletonPrincipalBiIdeal a * singletonPrincipalBiIdeal a := by
        rw [hBand]
        exact mem_singletonPrincipalBiIdeal_iff.mpr (Or.inl le_rfl)
      rcases BiIdeal.mem_mul_iff.mp ha with ⟨u, hu, v, hv, hauv⟩
      rcases mem_singletonPrincipalBiIdeal_iff.mp hu with hua | ⟨s, hus⟩ <;>
        rcases mem_singletonPrincipalBiIdeal_iff.mp hv with hva | ⟨t, hvt⟩
      · have haa : a ≤ a * a :=
          hauv.trans ((mul_le_mul_left hua v).trans (mul_le_mul_right hva a))
        exact ⟨a, haa.trans (mul_le_mul_left haa a)⟩
      · refine ⟨a * t, hauv.trans ?_⟩
        have h1 := (mul_le_mul_left hua v).trans (mul_le_mul_right hvt a)
        simpa only [mul_assoc] using h1
      · refine ⟨s * a, hauv.trans ?_⟩
        have h1 := (mul_le_mul_left hus v).trans (mul_le_mul_right hva (a * s * a))
        simpa only [mul_assoc] using h1
      · refine ⟨s * a * a * t, hauv.trans ?_⟩
        have h1 := (mul_le_mul_left hus v).trans (mul_le_mul_right hvt (a * s * a))
        simpa only [mul_assoc] using h1
    · have ha : a ∈ singletonPrincipalBiIdeal a * singletonPrincipalBiIdeal a := by
        rw [hBand]
        exact mem_singletonPrincipalBiIdeal_iff.mpr (Or.inl le_rfl)
      rcases BiIdeal.mem_mul_iff.mp ha with ⟨u, hu, v, hv, hauv⟩
      rcases mem_singletonPrincipalBiIdeal_iff.mp hu with hua | ⟨s, hus⟩ <;>
        rcases mem_singletonPrincipalBiIdeal_iff.mp hv with hva | ⟨t, hvt⟩
      · have haa : a ≤ a * a :=
          hauv.trans ((mul_le_mul_left hua v).trans (mul_le_mul_right hva a))
        have ha3 : a ≤ a * (a * a) := haa.trans (mul_le_mul_right haa a)
        refine ⟨a, a, ?_⟩
        calc a ≤ a * a := haa
          _ ≤ a * (a * (a * a)) := mul_le_mul_right ha3 a
          _ = a * (a * a) * a := by simp only [mul_assoc]
      · have ha2ta : a ≤ a * (a * (t * a)) := by
          have h1 := (mul_le_mul_left hua v).trans (mul_le_mul_right hvt a)
          simpa only [mul_assoc] using hauv.trans h1
        refine ⟨a * a * t, t * a, ?_⟩
        calc a ≤ a * (a * (t * a)) := ha2ta
          _ ≤ a * (a * (t * (a * (a * (t * a))))) :=
              mul_le_mul_right (mul_le_mul_right (mul_le_mul_right ha2ta t) a) a
          _ = (a * a * t) * (a * a) * (t * a) := by simp only [mul_assoc]
      · have hasa2 : a ≤ a * s * (a * a) := by
          have h1 := (mul_le_mul_left hus v).trans (mul_le_mul_right hva (a * s * a))
          simpa only [mul_assoc] using hauv.trans h1
        refine ⟨a * s, s * a * a, ?_⟩
        calc a ≤ a * s * (a * a) := hasa2
          _ ≤ (a * s * (a * a)) * s * (a * a) :=
              mul_le_mul_left (mul_le_mul_left hasa2 s) (a * a)
          _ = (a * s) * (a * a) * (s * a * a) := by simp only [mul_assoc]
      · refine ⟨a * s, t * a, hauv.trans ?_⟩
        have h1 := (mul_le_mul_left hus v).trans (mul_le_mul_right hvt (a * s * a))
        simpa only [mul_assoc] using h1

end MallickHansdaTheorems

end Papers.arxiv_2312_02036
