module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon T. Butler, Tsutomu Sasao, Shinobu
   Nagayama, "On the distribution of sensitivities of symmetric Boolean functions",
   arXiv:2306.14401, https://arxiv.org/abs/2306.14401. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.InformationTheory.Hamming
public import PaperLib.Combinatorics.BooleanFunction.SymmetricSensitivity

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Section 2: Notation, Symmetric Boolean Functions, and Sensitivity

This module formalizes Section 2 ("Notation") of Butler, Sasao, and Nagayama (`arXiv:2306.14401`,
`TOC_Submitted.tex:84-106`), together with the canonical bridges to `Cslib`, `CslibFrontier`, and
`PaperLib`:

* **Definition 2.1 (`TOC_Submitted.tex:86-88`)**: permutation-invariant symmetric Boolean functions
  `IsPermSymmetric` and equivalence with `Cslib.BooleanFunction.IsSymmetric`
  (`isSymmetric_iff_isPermSymmetric`).
* **Example 2.1 (`TOC_Submitted.tex:92-94`)**: the 2-variable AND function `and2` ($f_1 = x_1 x_2$)
  is symmetric (`isPermSymmetric_and2`, `isSymmetric_and2`).
* **Definition 2.2 (`TOC_Submitted.tex:96-101`)**: Hamming-distance-1 neighbors (`IsNeighbor`,
  `neighbors`), pointwise neighbor sensitivity `neighborSensitivityAt` ($s(f, \vec x)$), global
  neighbor sensitivity `neighborSensitivity` ($s(f)$), and exact equality with
  `Cslib.BitString.sensitivityAt` and `Cslib.BitString.sensitivity`.
* **Example 2.2 (`TOC_Submitted.tex:103-105`)**: for `and2` at input `11` (`ones2`),
  $s(f_1, 11) = 2$ and $s(f_1) = 2$.
-/

public section

namespace Papers.arxiv_2306_14401

open Cslib Cslib.BitString Finset PaperLib

/-! ### 1. Definition 2.1 and Example 2.1: Symmetric Boolean Functions -/

/-- An $n$-bit input vector $\vec x \in \{0, 1\}^n$ (`Cslib.BitString n`). -/
public abbrev InputVector (n : ℕ) := Cslib.BitString n

/-- An $n$-variable Boolean function $f : \{0, 1\}^n \to \{0, 1\}$ (`Cslib.BooleanFunction n`). -/
public abbrev BooleanFn (n : ℕ) := Cslib.BooleanFunction n

/-- **Definition 2.1 (`TOC_Submitted.tex:86-88`)**: a Boolean function $f : \{0, 1\}^n \to \{0, 1\}$
is symmetric if its value is unchanged by every permutation of the input variables. -/
def IsPermSymmetric {n : ℕ} (f : Cslib.BooleanFunction n) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)) (x : Cslib.BitString n), f (x ∘ π) = f x

/-- Weight-invariance symmetry predicate from `CslibFrontier`
(`Cslib.BooleanFunction.IsSymmetric`). -/
public abbrev IsSymmetric {n : ℕ} (f : Cslib.BooleanFunction n) : Prop :=
  Cslib.BooleanFunction.IsSymmetric f

/-- Weight-invariance (`Cslib.BooleanFunction.IsSymmetric`) is equivalent to Definition 2.1
(`IsPermSymmetric`). -/
theorem isSymmetric_iff_isPermSymmetric {n : ℕ} {f : Cslib.BooleanFunction n} :
    IsSymmetric f ↔ IsPermSymmetric f :=
  PaperLib.BooleanFunction.isSymmetric_iff_perm_invariant

/-- **Example 2.1 (`TOC_Submitted.tex:92-94`)**: the 2-variable AND function $f_1(x_1, x_2) =
x_1 x_2$. -/
def and2 : Cslib.BooleanFunction 2 :=
  fun x ↦ x 0 && x 1

/-- **Example 2.1 (`TOC_Submitted.tex:92-94`)**: $f_1 = x_1 x_2$ is invariant under all input
permutations. -/
theorem isPermSymmetric_and2 : IsPermSymmetric and2 := by
  intro π x
  dsimp [and2]
  rcases eq_or_ne (π 0 : ℕ) 0 with h0 | h0
  · have hp0 : π 0 = 0 := Fin.ext h0
    have hp1 : π 1 = 1 := by
      rcases eq_or_ne (π 1 : ℕ) 0 with h1 | h1
      · exact False.elim ((by decide : (1 : Fin 2) ≠ 0) (π.injective ((Fin.ext h1).trans hp0.symm)))
      · have := (π 1).2
        exact Fin.ext (by simp; omega)
    simp [hp0, hp1]
  · have h0lt := (π 0).2
    have hp0 : π 0 = 1 := Fin.ext (by simp; omega)
    have hp1 : π 1 = 0 := by
      rcases eq_or_ne (π 1 : ℕ) 0 with h1 | h1
      · exact Fin.ext h1
      · have := (π 1).2
        have h1eq : π 1 = 1 := Fin.ext (by simp; omega)
        exact False.elim ((by decide : (1 : Fin 2) ≠ 0) (π.injective (h1eq.trans hp0.symm)))
    simp [hp0, hp1, Bool.and_comm]

/-- **Example 2.1 (`TOC_Submitted.tex:92-94`)**: $f_1 = x_1 x_2$ satisfies `IsSymmetric`. -/
theorem isSymmetric_and2 : IsSymmetric and2 :=
  isSymmetric_iff_isPermSymmetric.mpr isPermSymmetric_and2

/-! ### 2. Definition 2.2 and Example 2.2: Neighbors and Sensitivity -/

/-- **Definition 2.2 (`TOC_Submitted.tex:98`)**: an input vector $\vec y$ is a **neighbor** of
$\vec x$ if $\vec y$ differs from $\vec x$ in exactly one bit (`hammingDist x y = 1`). -/
def IsNeighbor {n : ℕ} (x y : Cslib.BitString n) : Prop :=
  hammingDist x y = 1

/-- Finite set of all neighbors $\vec y \in \{0, 1\}^n$ of $\vec x$. -/
def neighbors {n : ℕ} (x : Cslib.BitString n) : Finset (Cslib.BitString n) :=
  Finset.univ.filter fun y ↦ hammingDist x y = 1

/-- Membership in `neighbors x` iff `IsNeighbor x y`. -/
@[simp]
theorem mem_neighbors_iff {n : ℕ} {x y : Cslib.BitString n} :
    y ∈ neighbors x ↔ IsNeighbor x y := by
  simp [neighbors, IsNeighbor]

/-- **Definition 2.2 (`TOC_Submitted.tex:98-100`)**: $s(f, \vec x)$, the sensitivity of input vector
$\vec x$ in $f$, defined as the number of neighbors $\vec y$ of $\vec x$ with $f(\vec x) \ne
f(\vec y)$. -/
def neighborSensitivityAt {n : ℕ} (f : Cslib.BooleanFunction n) (x : Cslib.BitString n) : ℕ :=
  #((neighbors x).filter fun y ↦ f x ≠ f y)

/-- **Definition 2.2 (`TOC_Submitted.tex:100-101`)**: $s(f)$, the sensitivity of $f$, defined as the
maximum of $s(f, \vec x)$ over all input vectors $\vec x \in \{0, 1\}^n$. -/
def neighborSensitivity {n : ℕ} (f : Cslib.BooleanFunction n) : ℕ :=
  Finset.univ.sup (neighborSensitivityAt f)

/-- A vector $\vec y$ differs from $\vec x$ in exactly one coordinate iff $\vec y$ is obtained by
flipping a single bit $i$ of $\vec x$. -/
theorem isNeighbor_iff_exists_update_not {n : ℕ} (x y : Cslib.BitString n) :
    IsNeighbor x y ↔ ∃ i : Fin n, y = Function.update x i (!x i) := by
  unfold IsNeighbor hammingDist
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, funext fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji
      have hmem : j ∈ Finset.univ.filter (fun k ↦ x k ≠ y k) := hi ▸ Finset.mem_singleton_self j
      have hne : x j ≠ y j := (Finset.mem_filter.mp hmem).2
      rw [Function.update_self]
      cases hxj : x j <;> cases hyj : y j <;> simp_all
    · rw [Function.update_of_ne hji]
      by_contra hne
      have hmem : j ∈ Finset.univ.filter (fun k ↦ x k ≠ y k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, Ne.symm hne⟩
      rw [hi, Finset.mem_singleton] at hmem
      exact hji hmem
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hji : j = i
    · subst hji
      simp
    · simp [hji]

/-- Definition 2.2's neighbor-counting sensitivity $s(f, \vec x)$ coincides identically with
`Cslib.BitString.sensitivityAt f x`. -/
theorem neighborSensitivityAt_eq_sensitivityAt {n : ℕ} (f : Cslib.BooleanFunction n)
    (x : Cslib.BitString n) :
    neighborSensitivityAt f x = Cslib.BitString.sensitivityAt f x := by
  unfold neighborSensitivityAt
  change #((neighbors x).filter fun y ↦ f x ≠ f y) = #(sensitiveCoords f x)
  symm
  refine Finset.card_bij (fun i _ ↦ Function.update x i (!x i)) ?_ ?_ ?_
  · intro i hi
    have hne : f (Function.update x i (!x i)) ≠ f x := mem_sensitiveCoords.mp hi
    rw [Finset.mem_filter, mem_neighbors_iff, isNeighbor_iff_exists_update_not]
    exact ⟨⟨i, rfl⟩, hne.symm⟩
  · intro i₁ _ i₂ _ heq
    by_contra h12
    have hval := congrFun heq i₁
    rw [Function.update_self, Function.update_of_ne h12] at hval
    cases x i₁ <;> simp at hval
  · intro y hy
    obtain ⟨hnb, hfne⟩ := Finset.mem_filter.mp hy
    obtain ⟨i, rfl⟩ := (isNeighbor_iff_exists_update_not x y).mp (mem_neighbors_iff.mp hnb)
    refine ⟨i, ?_, rfl⟩
    rw [mem_sensitiveCoords]
    exact hfne.symm

/-- Definition 2.2's global sensitivity $s(f)$ coincides identically with
`Cslib.BitString.sensitivity f`. -/
theorem neighborSensitivity_eq_sensitivity {n : ℕ} (f : Cslib.BooleanFunction n) :
    neighborSensitivity f = Cslib.BitString.sensitivity f := by
  unfold neighborSensitivity
  change Finset.univ.sup (neighborSensitivityAt f) =
    Finset.univ.sup (Cslib.BitString.sensitivityAt f)
  congr 1 with x
  exact neighborSensitivityAt_eq_sensitivityAt f x

/-- The all-ones 2-bit input vector $11$ in Example 2.2 (`TOC_Submitted.tex:103-105`). -/
def ones2 : Cslib.BitString 2 :=
  fun _ ↦ true

/-- **Example 2.2 (`TOC_Submitted.tex:103-105`)**: at input $x_1 x_2 = 11$, the 2-variable AND
function $f_1$ has pointwise sensitivity $s(f_1, 11) = 2$. -/
theorem sensitivityAt_and2_ones2 :
    Cslib.BitString.sensitivityAt and2 ones2 = 2 := by
  decide

/-- **Example 2.2 (`TOC_Submitted.tex:103-105`)**: neighbor-form pointwise sensitivity
$s(f_1, 11) = 2$. -/
theorem neighborSensitivityAt_and2_ones2 :
    neighborSensitivityAt and2 ones2 = 2 := by
  rw [neighborSensitivityAt_eq_sensitivityAt, sensitivityAt_and2_ones2]

/-- **Example 2.2 (`TOC_Submitted.tex:103-105`)**: the 2-variable AND function $f_1$ has global
sensitivity $s(f_1) = 2$. -/
theorem sensitivity_and2 :
    Cslib.BitString.sensitivity and2 = 2 := by
  decide

/-- **Example 2.2 (`TOC_Submitted.tex:103-105`)**: neighbor-form global sensitivity $s(f_1) = 2$. -/
theorem neighborSensitivity_and2 :
    neighborSensitivity and2 = 2 := by
  rw [neighborSensitivity_eq_sensitivity, sensitivity_and2]

/-! ### 3. Compact Truth Tables and Run-Length Compositions (Section 3 Carriers) -/

/-- Compact truth table $(f(0), f(1), \dots, f(n)) \in \{0, 1\}^{n + 1}$ of an $n$-variable Boolean
function (`TOC_Submitted.tex:152-155`). -/
public abbrev compactTruthTable {n : ℕ} (f : Cslib.BooleanFunction n) : Fin (n + 1) → Bool :=
  PaperLib.BooleanFunction.compactTruthTable f

/-- Symmetric Boolean function on $n$ variables induced by a compact truth table of length
$n + 1$. -/
public abbrev ofCompactTruthTable {n : ℕ} (w : Fin (n + 1) → Bool) : Cslib.BooleanFunction n :=
  PaperLib.BooleanFunction.ofCompactTruthTable w

/-- Run-length composition of $n + 1$ associated to $f$'s compact truth table
(`TOC_Submitted.tex:154-155`). -/
public abbrev compositionOf {n : ℕ} (f : Cslib.BooleanFunction n) : Composition (n + 1) :=
  PaperLib.BooleanFunction.symmComposition f

/-- Smallest summand of a composition of $n + 1$ (`TOC_Submitted.tex:162`). -/
public abbrev minSummand {n : ℕ} (c : Composition (n + 1)) : ℕ :=
  PaperLib.Enumerative.Composition.minPart c

attribute [nolint defsWithUnderscore]
  InputVector BooleanFn IsPermSymmetric IsSymmetric and2 IsNeighbor neighbors
  neighborSensitivityAt neighborSensitivity ones2 compactTruthTable ofCompactTruthTable
  compositionOf minSummand

end Papers.arxiv_2306_14401
