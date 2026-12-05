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

public import Papers.arxiv_2312_10734.PauliBasis

import Mathlib.Tactic.FinCases

/-!
# Local and Non-Local Two-Qubit Pauli Partition and Named Operators

This module re-exports the two-qubit Pauli operator basis (`PauliBasis`) and formalizes the
partition $E = \{0\} \sqcup E^{\mathrm{loc}} \sqcup E^{\mathrm{nl}}$ of the $16$ two-qubit Pauli
indices into the identity ($0$), the $6$ local Pauli operators, and the $9$ non-local Pauli
operators, together with subtypes, finite sets, named Pauli constants, and $(3 \times 3)$ grid
parameterizations, under standard Lean axioms.

## Main declarations

- `IsLocalPauli`, `IsNonLocalPauli`, `NonZeroPauli`, `LocalPauli`, `NonLocalPauli`:
  predicates and subtypes for non-identity ($15$), local ($6$), and non-local ($9$) two-qubit
  Pauli operators, with trichotomy (`pauliIdx_trichotomy`).
- `localPauliFinset`, `nonLocalPauliFinset`, `nonZeroPauliFinset`, `univ_pauliIdx_eq_union`:
  finite sets $E^{\mathrm{loc}}$, $E^{\mathrm{nl}}$, and $E \setminus \{0\}$ and their disjoint
  partition of $E$.
- `pXI`–`pZZ`, `idxII`–`idxZZ`, `nzXI`–`nzZZ`, `aliceIdx`, `bobIdx`, `aliceLocalPauli`,
  `bobLocalPauli`, `jointNonLocalPauli`, `singleNonZeroEquiv`, `nonLocalPauliEquiv`:
  named two-qubit Pauli constants and $(3 \times 3)$ Bell-scenario indexing equivalences.

## Source correspondence

- `ClassInt-v32.tex` (`arXiv:2312.10734v1`):
  - Section 2.1 (lines 341–354), Equations (2)–(3): partition of non-identity two-qubit Pauli
    operators into $6$ local and $9$ non-local operators.
  - Section 3 (lines 603–607): disjoint decomposition
    $E = \{0\} \sqcup E^{\mathrm{loc}} \sqcup E^{\mathrm{nl}}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_10734

/-- A two-qubit Pauli index $a \in E$ is local ($a \in E^{\mathrm{loc}}$) if $a \ne 0$ and at least
one tensor factor is the identity ($a_1 = 0$ or $a_2 = 0$). -/
def IsLocalPauli (a : PauliIdx) : Prop :=
  a ≠ 0 ∧ (a.1 = 0 ∨ a.2 = 0)

/-- Defining equivalence for `IsLocalPauli`. -/
@[simp, grind =]
lemma isLocalPauli_iff (a : PauliIdx) :
    IsLocalPauli a ↔ a ≠ 0 ∧ (a.1 = 0 ∨ a.2 = 0) := Iff.rfl

/-- A two-qubit Pauli index $a \in E$ is non-local ($a \in E^{\mathrm{nl}}$) if both tensor factors
are non-identity ($a_1 \ne 0$ and $a_2 \ne 0$). -/
def IsNonLocalPauli (a : PauliIdx) : Prop :=
  a.1 ≠ 0 ∧ a.2 ≠ 0

/-- Defining equivalence for `IsNonLocalPauli`. -/
@[simp, grind =]
lemma isNonLocalPauli_iff (a : PauliIdx) :
    IsNonLocalPauli a ↔ a.1 ≠ 0 ∧ a.2 ≠ 0 := Iff.rfl

/-- Decidability of `IsLocalPauli`. -/
instance instDecidablePredIsLocalPauli : DecidablePred IsLocalPauli := fun a =>
  inferInstanceAs (Decidable (a ≠ 0 ∧ (a.1 = 0 ∨ a.2 = 0)))

/-- Decidability of `IsNonLocalPauli`. -/
instance instDecidablePredIsNonLocalPauli : DecidablePred IsNonLocalPauli := fun a =>
  inferInstanceAs (Decidable (a.1 ≠ 0 ∧ a.2 ≠ 0))

/-- Every local Pauli index is nonzero. -/
lemma IsLocalPauli.ne_zero {a : PauliIdx} (ha : IsLocalPauli a) : a ≠ 0 :=
  ha.1

/-- Every non-local Pauli index is nonzero. -/
lemma IsNonLocalPauli.ne_zero {a : PauliIdx} (ha : IsNonLocalPauli a) : a ≠ 0 :=
  fun h => ha.1 (congrArg Prod.fst h)

/-- A local Pauli index cannot be non-local. -/
lemma not_isNonLocalPauli_of_isLocalPauli {a : PauliIdx} (ha : IsLocalPauli a) :
    ¬ IsNonLocalPauli a := by
  rintro ⟨h1, h2⟩
  rcases ha.2 with h | h
  · exact h1 h
  · exact h2 h

/-- Trichotomy on $E$: every $a \in E$ is either $0$, local, or non-local. -/
lemma pauliIdx_trichotomy (a : PauliIdx) :
    a = 0 ∨ IsLocalPauli a ∨ IsNonLocalPauli a := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · by_cases h1 : a.1 = 0
    · exact Or.inr (Or.inl ⟨ha, Or.inl h1⟩)
    · by_cases h2 : a.2 = 0
      · exact Or.inr (Or.inl ⟨ha, Or.inr h2⟩)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)

/-- Subtype of the $15$ non-identity two-qubit Pauli indices $E \setminus \{0\}$. -/
abbrev NonZeroPauli := {a : PauliIdx // a ≠ 0}

/-- Subtype of the $6$ local two-qubit Pauli indices $E^{\mathrm{loc}}$. -/
abbrev LocalPauli := {a : PauliIdx // IsLocalPauli a}

/-- Subtype of the $9$ non-local two-qubit Pauli indices $E^{\mathrm{nl}}$. -/
abbrev NonLocalPauli := {a : PauliIdx // IsNonLocalPauli a}

/-- Canonical injection from `LocalPauli` into `NonZeroPauli`. -/
def LocalPauli.toNonZeroPauli (a : LocalPauli) : NonZeroPauli :=
  ⟨a.1, a.2.ne_zero⟩

@[simp]
lemma LocalPauli.coe_toNonZeroPauli (a : LocalPauli) :
    (a.toNonZeroPauli : PauliIdx) = a.1 := rfl

/-- Canonical injection from `NonLocalPauli` into `NonZeroPauli`. -/
def NonLocalPauli.toNonZeroPauli (a : NonLocalPauli) : NonZeroPauli :=
  ⟨a.1, a.2.ne_zero⟩

@[simp]
lemma NonLocalPauli.coe_toNonZeroPauli (a : NonLocalPauli) :
    (a.toNonZeroPauli : PauliIdx) = a.1 := rfl

/-- Injectivity of `NonLocalPauli.toNonZeroPauli`. -/
lemma NonLocalPauli.toNonZeroPauli_injective :
    Function.Injective NonLocalPauli.toNonZeroPauli :=
  fun _ _ h => Subtype.ext (congrArg (Subtype.val : NonZeroPauli → PauliIdx) h)

/-- Finite set $E^{\mathrm{loc}}$ of the $6$ local two-qubit Pauli indices. -/
def localPauliFinset : Finset PauliIdx :=
  Finset.univ.filter IsLocalPauli

/-- Finite set $E^{\mathrm{nl}}$ of the $9$ non-local two-qubit Pauli indices. -/
def nonLocalPauliFinset : Finset PauliIdx :=
  Finset.univ.filter IsNonLocalPauli

/-- Finite set $E \setminus \{0\}$ of the $15$ non-identity two-qubit Pauli indices. -/
def nonZeroPauliFinset : Finset PauliIdx :=
  Finset.univ.filter (fun a : PauliIdx => a ≠ 0)

@[simp, grind =]
lemma mem_localPauliFinset_iff {a : PauliIdx} : a ∈ localPauliFinset ↔ IsLocalPauli a := by
  simp [localPauliFinset]

@[simp, grind =]
lemma mem_nonLocalPauliFinset_iff {a : PauliIdx} :
    a ∈ nonLocalPauliFinset ↔ IsNonLocalPauli a := by
  simp [nonLocalPauliFinset]

@[simp, grind =]
lemma mem_nonZeroPauliFinset_iff {a : PauliIdx} : a ∈ nonZeroPauliFinset ↔ a ≠ 0 := by
  simp [nonZeroPauliFinset]

/-- There are $6$ local two-qubit Pauli indices. -/
lemma localPauliFinset_card : localPauliFinset.card = 6 := by decide

/-- There are $9$ non-local two-qubit Pauli indices. -/
lemma nonLocalPauliFinset_card : nonLocalPauliFinset.card = 9 := by decide

/-- There are $15$ non-identity two-qubit Pauli indices. -/
lemma nonZeroPauliFinset_card : nonZeroPauliFinset.card = 15 := by decide

/-- Cardinality of `NonZeroPauli` is $15$. -/
lemma card_nonZeroPauli : Fintype.card NonZeroPauli = 15 := by
  rw [Fintype.card_subtype]
  exact nonZeroPauliFinset_card

/-- Cardinality of `LocalPauli` is $6$. -/
lemma card_localPauli : Fintype.card LocalPauli = 6 := by
  rw [Fintype.card_subtype]
  exact localPauliFinset_card

/-- Cardinality of `NonLocalPauli` is $9$. -/
lemma card_nonLocalPauli : Fintype.card NonLocalPauli = 9 := by
  rw [Fintype.card_subtype]
  exact nonLocalPauliFinset_card

/-- `{0}` and `localPauliFinset` are disjoint. -/
lemma disjoint_zero_localPauli : Disjoint ({0} : Finset PauliIdx) localPauliFinset := by
  rw [Finset.disjoint_singleton_left]
  simp

/-- `{0}` and `nonLocalPauliFinset` are disjoint. -/
lemma disjoint_zero_nonLocalPauli : Disjoint ({0} : Finset PauliIdx) nonLocalPauliFinset := by
  rw [Finset.disjoint_singleton_left]
  simp

/-- `localPauliFinset` and `nonLocalPauliFinset` are disjoint. -/
lemma disjoint_localPauli_nonLocalPauli : Disjoint localPauliFinset nonLocalPauliFinset := by
  rw [Finset.disjoint_left]
  intro a ha1 ha2
  exact not_isNonLocalPauli_of_isLocalPauli (mem_localPauliFinset_iff.mp ha1)
    (mem_nonLocalPauliFinset_iff.mp ha2)

/-- Disjoint partition $E = \{0\} \sqcup E^{\mathrm{loc}} \sqcup E^{\mathrm{nl}}$. -/
theorem univ_pauliIdx_eq_union :
    (Finset.univ : Finset PauliIdx) = {0} ∪ localPauliFinset ∪ nonLocalPauliFinset := by
  ext a
  simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
    mem_localPauliFinset_iff, mem_nonLocalPauliFinset_iff, true_iff]
  rcases pauliIdx_trichotomy a with h0 | hloc | hnl
  · exact Or.inl (Or.inl h0)
  · exact Or.inl (Or.inr hloc)
  · exact Or.inr hnl

/-- Named `LocalPauli` constant $X \otimes I$. -/
def pXI : LocalPauli := ⟨((0, 1), (0, 0)), by decide⟩
/-- Named `LocalPauli` constant $Y \otimes I$. -/
def pYI : LocalPauli := ⟨((1, 1), (0, 0)), by decide⟩
/-- Named `LocalPauli` constant $Z \otimes I$. -/
def pZI : LocalPauli := ⟨((1, 0), (0, 0)), by decide⟩
/-- Named `LocalPauli` constant $I \otimes X$. -/
def pIX : LocalPauli := ⟨((0, 0), (0, 1)), by decide⟩
/-- Named `LocalPauli` constant $I \otimes Y$. -/
def pIY : LocalPauli := ⟨((0, 0), (1, 1)), by decide⟩
/-- Named `LocalPauli` constant $I \otimes Z$. -/
def pIZ : LocalPauli := ⟨((0, 0), (1, 0)), by decide⟩

/-- Named `NonLocalPauli` constant $X \otimes X$. -/
def pXX : NonLocalPauli := ⟨((0, 1), (0, 1)), by decide⟩
/-- Named `NonLocalPauli` constant $X \otimes Y$. -/
def pXY : NonLocalPauli := ⟨((0, 1), (1, 1)), by decide⟩
/-- Named `NonLocalPauli` constant $X \otimes Z$. -/
def pXZ : NonLocalPauli := ⟨((0, 1), (1, 0)), by decide⟩
/-- Named `NonLocalPauli` constant $Y \otimes X$. -/
def pYX : NonLocalPauli := ⟨((1, 1), (0, 1)), by decide⟩
/-- Named `NonLocalPauli` constant $Y \otimes Y$. -/
def pYY : NonLocalPauli := ⟨((1, 1), (1, 1)), by decide⟩
/-- Named `NonLocalPauli` constant $Y \otimes Z$. -/
def pYZ : NonLocalPauli := ⟨((1, 1), (1, 0)), by decide⟩
/-- Named `NonLocalPauli` constant $Z \otimes X$. -/
def pZX : NonLocalPauli := ⟨((1, 0), (0, 1)), by decide⟩
/-- Named `NonLocalPauli` constant $Z \otimes Y$. -/
def pZY : NonLocalPauli := ⟨((1, 0), (1, 1)), by decide⟩
/-- Named `NonLocalPauli` constant $Z \otimes Z$. -/
def pZZ : NonLocalPauli := ⟨((1, 0), (1, 0)), by decide⟩

/-- Named `PauliIdx` constant $I \otimes I$. -/
def idxII : PauliIdx := 0
/-- Named `PauliIdx` constant $X \otimes I$. -/
def idxXI : PauliIdx := pXI.1
/-- Named `PauliIdx` constant $Y \otimes I$. -/
def idxYI : PauliIdx := pYI.1
/-- Named `PauliIdx` constant $Z \otimes I$. -/
def idxZI : PauliIdx := pZI.1
/-- Named `PauliIdx` constant $I \otimes X$. -/
def idxIX : PauliIdx := pIX.1
/-- Named `PauliIdx` constant $I \otimes Y$. -/
def idxIY : PauliIdx := pIY.1
/-- Named `PauliIdx` constant $I \otimes Z$. -/
def idxIZ : PauliIdx := pIZ.1
/-- Named `PauliIdx` constant $X \otimes X$. -/
def idxXX : PauliIdx := pXX.1
/-- Named `PauliIdx` constant $X \otimes Y$. -/
def idxXY : PauliIdx := pXY.1
/-- Named `PauliIdx` constant $X \otimes Z$. -/
def idxXZ : PauliIdx := pXZ.1
/-- Named `PauliIdx` constant $Y \otimes X$. -/
def idxYX : PauliIdx := pYX.1
/-- Named `PauliIdx` constant $Y \otimes Y$. -/
def idxYY : PauliIdx := pYY.1
/-- Named `PauliIdx` constant $Y \otimes Z$. -/
def idxYZ : PauliIdx := pYZ.1
/-- Named `PauliIdx` constant $Z \otimes X$. -/
def idxZX : PauliIdx := pZX.1
/-- Named `PauliIdx` constant $Z \otimes Y$. -/
def idxZY : PauliIdx := pZY.1
/-- Named `PauliIdx` constant $Z \otimes Z$. -/
def idxZZ : PauliIdx := pZZ.1

/-- Named `NonZeroPauli` constant $X \otimes I$. -/
def nzXI : NonZeroPauli := pXI.toNonZeroPauli
/-- Named `NonZeroPauli` constant $Y \otimes I$. -/
def nzYI : NonZeroPauli := pYI.toNonZeroPauli
/-- Named `NonZeroPauli` constant $Z \otimes I$. -/
def nzZI : NonZeroPauli := pZI.toNonZeroPauli
/-- Named `NonZeroPauli` constant $I \otimes X$. -/
def nzIX : NonZeroPauli := pIX.toNonZeroPauli
/-- Named `NonZeroPauli` constant $I \otimes Y$. -/
def nzIY : NonZeroPauli := pIY.toNonZeroPauli
/-- Named `NonZeroPauli` constant $I \otimes Z$. -/
def nzIZ : NonZeroPauli := pIZ.toNonZeroPauli
/-- Named `NonZeroPauli` constant $X \otimes X$. -/
def nzXX : NonZeroPauli := pXX.toNonZeroPauli
/-- Named `NonZeroPauli` constant $X \otimes Y$. -/
def nzXY : NonZeroPauli := pXY.toNonZeroPauli
/-- Named `NonZeroPauli` constant $X \otimes Z$. -/
def nzXZ : NonZeroPauli := pXZ.toNonZeroPauli
/-- Named `NonZeroPauli` constant $Y \otimes X$. -/
def nzYX : NonZeroPauli := pYX.toNonZeroPauli
/-- Named `NonZeroPauli` constant $Y \otimes Y$. -/
def nzYY : NonZeroPauli := pYY.toNonZeroPauli
/-- Named `NonZeroPauli` constant $Y \otimes Z$. -/
def nzYZ : NonZeroPauli := pYZ.toNonZeroPauli
/-- Named `NonZeroPauli` constant $Z \otimes X$. -/
def nzZX : NonZeroPauli := pZX.toNonZeroPauli
/-- Named `NonZeroPauli` constant $Z \otimes Y$. -/
def nzZY : NonZeroPauli := pZY.toNonZeroPauli
/-- Named `NonZeroPauli` constant $Z \otimes Z$. -/
def nzZZ : NonZeroPauli := pZZ.toNonZeroPauli

/-- Exhaustive enumeration of the $9$ elements of `NonLocalPauli`. -/
lemma nonLocalPauli_cases (a : NonLocalPauli) :
    a = pXX ∨ a = pXY ∨ a = pXZ ∨ a = pYX ∨ a = pYY ∨ a = pYZ ∨
      a = pZX ∨ a = pZY ∨ a = pZZ := by
  rcases a with ⟨⟨a1, a2⟩, ha1, ha2⟩
  rcases singlePauliIdx_cases a1 with rfl | rfl | rfl | rfl <;>
    rcases singlePauliIdx_cases a2 with rfl | rfl | rfl | rfl
  all_goals
    first
    | exact absurd rfl ha1
    | exact absurd rfl ha2
    | simp [Subtype.ext_iff, pXX, pXY, pXZ, pYX, pYY, pYZ, pZX, pZY, pZZ]

/-- Alice's $i$-th local Pauli index ($X \otimes I, Y \otimes I, Z \otimes I$). -/
def aliceIdx : Fin 3 → PauliIdx
  | 0 => idxXI
  | 1 => idxYI
  | 2 => idxZI

/-- Bob's $j$-th local Pauli index ($I \otimes X, I \otimes Y, I \otimes Z$). -/
def bobIdx : Fin 3 → PauliIdx
  | 0 => idxIX
  | 1 => idxIY
  | 2 => idxIZ

/-- Alice's $i$-th local Pauli operator ($X \otimes I, Y \otimes I, Z \otimes I$)
as `NonZeroPauli`. -/
def aliceLocalPauli : Fin 3 → NonZeroPauli
  | 0 => nzXI
  | 1 => nzYI
  | 2 => nzZI

/-- Bob's $j$-th local Pauli operator ($I \otimes X, I \otimes Y, I \otimes Z$)
as `NonZeroPauli`. -/
def bobLocalPauli : Fin 3 → NonZeroPauli
  | 0 => nzIX
  | 1 => nzIY
  | 2 => nzIZ

/-- Joint $(i, j)$-th non-local Pauli operator $A_i \otimes B_j$ as `NonZeroPauli`. -/
def jointNonLocalPauli (i j : Fin 3) : NonZeroPauli :=
  ⟨aliceIdx i + bobIdx j, by fin_cases i <;> fin_cases j <;> decide⟩

@[simp]
lemma aliceLocalPauli_coe (i : Fin 3) : (aliceLocalPauli i : PauliIdx) = aliceIdx i := by
  fin_cases i <;> rfl

@[simp]
lemma bobLocalPauli_coe (j : Fin 3) : (bobLocalPauli j : PauliIdx) = bobIdx j := by
  fin_cases j <;> rfl

@[simp]
lemma jointNonLocalPauli_coe (i j : Fin 3) :
    (jointNonLocalPauli i j : PauliIdx) = aliceIdx i + bobIdx j := rfl

/-- `aliceLocalPauli i` is a local Pauli index. -/
lemma isLocalPauli_aliceLocalPauli (i : Fin 3) : IsLocalPauli (aliceLocalPauli i).1 := by
  fin_cases i <;> decide

/-- `bobLocalPauli j` is a local Pauli index. -/
lemma isLocalPauli_bobLocalPauli (j : Fin 3) : IsLocalPauli (bobLocalPauli j).1 := by
  fin_cases j <;> decide

/-- `jointNonLocalPauli i j` is a non-local Pauli index. -/
lemma isNonLocalPauli_jointNonLocalPauli (i j : Fin 3) :
    IsNonLocalPauli (jointNonLocalPauli i j).1 := by
  fin_cases i <;> fin_cases j <;> decide

/-- Joint $(i, j)$-th non-local Pauli operator $A_i \otimes B_j$ as `NonLocalPauli`. -/
def jointNonLocal (i j : Fin 3) : NonLocalPauli :=
  ⟨(jointNonLocalPauli i j).1, isNonLocalPauli_jointNonLocalPauli i j⟩

@[simp]
lemma jointNonLocal_toNonZeroPauli (i j : Fin 3) :
    (jointNonLocal i j).toNonZeroPauli = jointNonLocalPauli i j := rfl

/-- Bijection between nonzero single-qubit Pauli indices $\{X, Y, Z\}$ and $\mathrm{Fin}\,3$. -/
def singleNonZeroEquiv : {u : SinglePauliIdx // u ≠ 0} ≃ Fin 3 where
  toFun u :=
    if u.1 = (0, 1) then 0
    else if u.1 = (1, 1) then 1
    else 2
  invFun
    | 0 => ⟨(0, 1), by decide⟩
    | 1 => ⟨(1, 1), by decide⟩
    | 2 => ⟨(1, 0), by decide⟩
  left_inv u := by
    rcases u with ⟨u, hu⟩
    rcases singlePauliIdx_cases u with rfl | rfl | rfl | rfl
    · exact absurd rfl hu
    · simp
    · simp
    · simp
  right_inv i := by fin_cases i <;> simp

@[simp]
lemma singleNonZeroEquiv_X : singleNonZeroEquiv ⟨(0, 1), by decide⟩ = 0 := rfl

@[simp]
lemma singleNonZeroEquiv_Y : singleNonZeroEquiv ⟨(1, 1), by decide⟩ = 1 := rfl

@[simp]
lemma singleNonZeroEquiv_Z : singleNonZeroEquiv ⟨(1, 0), by decide⟩ = 2 := rfl

/-- Bijection between `NonLocalPauli` and $\mathrm{Fin}\,3 \times \mathrm{Fin}\,3$ matching
$A_i \otimes B_j$. -/
def nonLocalPauliEquiv : NonLocalPauli ≃ Fin 3 × Fin 3 where
  toFun a := (singleNonZeroEquiv ⟨a.1.1, a.2.1⟩, singleNonZeroEquiv ⟨a.1.2, a.2.2⟩)
  invFun p := jointNonLocal p.1 p.2
  left_inv a := by
    rcases nonLocalPauli_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  right_inv p := by
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> decide

end Papers.arxiv_2312_10734
