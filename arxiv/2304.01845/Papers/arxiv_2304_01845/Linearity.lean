module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu, "Quotient
   quantum-Wajsberg algebras", arXiv:2304.01845, https://arxiv.org/abs/2304.01845. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2304_01845/README.md.
-/

public import Papers.arxiv_2304_01845.Congruences
public import Papers.arxiv_2304_01845.DeductiveSystems
public import Papers.arxiv_2304_01845.Preliminaries

import Mathlib.Tactic.TFAE

/-!
# Linearity, Prime Deductive Systems, and Quasi-Linearity in Quantum-Wajsberg Algebras

Formalization of Section 5 of Lavinia Corina Ciungu, "Quotient quantum-Wajsberg algebras"
(`arXiv:2304.01845`), covering the failure of $\le_Q$-linearity in non-commutative
quantum-Wajsberg algebras, weakly linear quantum-Wajsberg algebras and their algebraic properties,
prime deductive systems and their quotient characterizations, quasi-linear quantum-Wajsberg
algebras and their equivalences, coincidence of the three linearity notions in the commutative
case, and the five-element non-commutative weakly linear and quasi-linear quantum-Wajsberg algebra
witness.

Because the implication order $\le$ ($x \le y \iff x \to y = 1$) on a general BE or
quantum-Wajsberg algebra need not be antisymmetric or transitive, the strict relation $y < x$ in
quasi-linearity denotes `ltBE y x` ($y \le x \land y \neq x$), matching $y <_Q x$ (`ltQ y x`,
meaning $y \le_Q x \land y \neq x$). Whenever $\le$ is antisymmetric (in particular, in every
commutative quantum-Wajsberg algebra), `ltBE y x` agrees with $y \le x \land x \nleq y$, and under
$x \nleq_Q y$ it is equivalent to $y \le x$ because $\le_Q$ is reflexive.

## Main declarations

- `IsLinearlyOrderedQW`, `isLinearlyOrderedQW_def`, `isLinearlyOrderedQW_iff`,
  `cap_comm_of_isLinearlyOrderedQW`, `cup_comm_of_isLinearlyOrderedQW`,
  `isSupComm_of_isLinearlyOrderedQW`, `not_isLinearlyOrderedQW_of_not_isSupComm`,
  `not_isLinearlyOrderedQW_of_exists_cap_ne`: $\le_Q$-linearity and its collapse to
  commutativity of $\Cap$ and $\Cup$.
- `IsWeaklyLinearQW`, `isWeaklyLinearQW_def`, `isWeaklyLinearQW_iff`,
  `isWeaklyLinearQW_iff_le_total`, `isWeaklyLinearQW_tfae`, `isWeaklyLinearQW_iff_cup`,
  `isWeaklyLinearQW_iff_cap`, `cap_imp_imp_eq_of_isWeaklyLinearQW`,
  `cap_imp_eq_bCompl_of_cap_eq_zero`, `cap_cap_eq_zero_swap`,
  `eq_one_of_dualPerspective_of_cup_eq_one`, `not_isWeaklyLinearQW_sixElemOMLQW`,
  `not_isLinearlyOrderedQW_sixElemOMLQW`: weakly linear quantum-Wajsberg algebras, their
  join/meet characterizations, arithmetic identities, and separation on `SixElemOMLQW`.
- `IsPrimeDeductive`, `isPrimeDeductive_def`, `isPrimeDeductive_iff`,
  `isPrimeDeductive_of_isWeaklyLinearQW`, `isPrimeDeductive_iff_cup_mem`,
  `isPrimeDeductive_iff_isWeaklyLinearQW_quotient`,
  `isPrimeDeductive_iff_isLinearlyOrderedQW_quotient`,
  `isPrimeDeductive_iff_le_total_quotient`, `isPrimeDeductive_singleton_one_bool`,
  `isLinearlyOrderedQW_quotient_singleton_one_bool`,
  `not_isPrimeDeductive_singleton_one_sixElemOMLQW`,
  `not_isWeaklyLinearQW_quotient_singleton_one_sixElemOMLQW`: prime deductive systems, their
  join-disjunction and quotient linearity characterizations, and concrete witnesses on `Bool` and
  `SixElemOMLQW`.
- `ltBE`, `ltBE_def`, `ltBE_iff`, `instDecidableLtBE`,
  `ltBE_iff_le_and_not_le_of_antisymm`, `ltQ`, `ltQ_def`, `ltQ_iff`, `instDecidableLtQ`,
  `ltQ_iff_leQ_and_not_leQ`, `IsQuasiLinearQW`, `isQuasiLinearQW_def`, `isQuasiLinearQW_iff`,
  `isQuasiLinearQW_iff_not_leQ_imp_le`, `isQuasiLinearQW_tfae`,
  `isQuasiLinearQW_iff_not_le_imp_ltQ`, `isQuasiLinearQW_iff_imp_left_inj_ne_one`,
  `linearlyOrdered_weaklyLinear_quasiLinear_tfae`,
  `isLinearlyOrderedQW_iff_isWeaklyLinearQW_of_isSupComm`,
  `isLinearlyOrderedQW_iff_isQuasiLinearQW_of_isSupComm`,
  `isWeaklyLinearQW_iff_isQuasiLinearQW_of_isSupComm`: strict BE and $\le_Q$ relations,
  quasi-linear quantum-Wajsberg algebras, their three-way equivalence, and their coincidence with
  $\le_Q$-linearity and weak linearity in the commutative case.
- `FiveElemQW`, `FiveElemQW.instFintype`, `FiveElemQW.instNontrivial`, `FiveElemQW.instOne`,
  `FiveElemQW.instZero`, `FiveElemQW.impTable`, `FiveElemQW.capTable`, `FiveElemQW.instLE`,
  `FiveElemQW.instDecidableLE`, `FiveElemQW.instBEAlgebra`, `FiveElemQW.instBoundedBEAlgebra`,
  `FiveElemQW.instInvolutiveBEAlgebra`, `FiveElemQW.imp_eq`, `FiveElemQW.bCompl_eq`,
  `FiveElemQW.one_eq`, `FiveElemQW.zero_eq`, `FiveElemQW.cap_eq`,
  `FiveElemQW.instQuantumWajsbergAlgebra`, `not_leQ_a_c_fiveElemQW`, `not_leQ_c_a_fiveElemQW`,
  `not_isLinearlyOrderedQW_fiveElemQW`, `not_isSupComm_fiveElemQW`,
  `isWeaklyLinearQW_fiveElemQW`, `isQuasiLinearQW_fiveElemQW`: five-element non-commutative
  quantum-Wajsberg algebra witness that is both weakly linear and quasi-linear yet not
  $\le_Q$-linearly ordered.

## Source correspondence

Corresponds to `main.tex`, Section 5 (`arXiv:2304.01845`,
lines 913–1100):

- Lines 921–925 (introductory observation on $(X, \le_Q)$): `IsLinearlyOrderedQW`,
  `cap_comm_of_isLinearlyOrderedQW`, `cup_comm_of_isLinearlyOrderedQW`,
  `isSupComm_of_isLinearlyOrderedQW`, `not_isLinearlyOrderedQW_of_not_isSupComm`,
  `not_isLinearlyOrderedQW_of_exists_cap_ne`.
- `\label{wlqbe-10}`: `IsWeaklyLinearQW`, `isWeaklyLinearQW_iff_le_total`.
- `\label{wlqbe-20}`: `isWeaklyLinearQW_tfae`, `isWeaklyLinearQW_iff_cup`,
  `isWeaklyLinearQW_iff_cap`.
- `\label{wlqbe-30}` (clauses `(1)`–`(4)`): `cap_imp_imp_eq_of_isWeaklyLinearQW`,
  `cap_imp_eq_bCompl_of_cap_eq_zero`, `cap_cap_eq_zero_swap`,
  `eq_one_of_dualPerspective_of_cup_eq_one`.
- `\label{wlqbe-40}`: `IsPrimeDeductive`.
- `\label{wlqbe-50}`: `isPrimeDeductive_iff_cup_mem`.
- `\label{wlqbe-60}`: `isPrimeDeductive_iff_isWeaklyLinearQW_quotient`.
- `\label{wlqbe-70}`: `isPrimeDeductive_iff_isLinearlyOrderedQW_quotient`,
  `isPrimeDeductive_iff_le_total_quotient`.
- `\label{qlqbe-10}`: `ltBE`, `ltQ`, `IsQuasiLinearQW`.
- `\label{qlqbe-20}`: `isQuasiLinearQW_tfae`, `isQuasiLinearQW_iff_not_le_imp_ltQ`,
  `isQuasiLinearQW_iff_imp_left_inj_ne_one`.
- `\label{qlqbe-30}`: `linearlyOrdered_weaklyLinear_quasiLinear_tfae`,
  `isLinearlyOrderedQW_iff_isWeaklyLinearQW_of_isSupComm`,
  `isLinearlyOrderedQW_iff_isQuasiLinearQW_of_isSupComm`,
  `isWeaklyLinearQW_iff_isQuasiLinearQW_of_isSupComm`.
- `\label{qlqbe-40}`: `FiveElemQW`, `FiveElemQW.instQuantumWajsbergAlgebra`,
  `not_leQ_a_c_fiveElemQW`, `not_leQ_c_a_fiveElemQW`, `not_isLinearlyOrderedQW_fiveElemQW`,
  `not_isSupComm_fiveElemQW`, `isWeaklyLinearQW_fiveElemQW`, `isQuasiLinearQW_fiveElemQW`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_01845

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra QuantumWajsbergAlgebra

/-! ### Failure of Quantum-Order Linearity in Proper QW Algebras -/

section LinearlyOrderedQW

/-- An involutive BE algebra (or quantum-Wajsberg algebra) is *linearly ordered* with respect to
$\le_Q$ if every pair of elements is $\le_Q$-comparable: $x \le_Q y$ or $y \le_Q x$. -/
def IsLinearlyOrderedQW (X : Type*) [InvolutiveBEAlgebra X] : Prop :=
  ∀ x y : X, leQ x y ∨ leQ y x

/-- Definitional unfolding of `IsLinearlyOrderedQW`. -/
lemma isLinearlyOrderedQW_def (X : Type*) [InvolutiveBEAlgebra X] :
    IsLinearlyOrderedQW X = ∀ x y : X, leQ x y ∨ leQ y x := rfl

/-- Characterization of `IsLinearlyOrderedQW`. -/
@[simp, grind =]
lemma isLinearlyOrderedQW_iff (X : Type*) [InvolutiveBEAlgebra X] :
    IsLinearlyOrderedQW X ↔ ∀ x y : X, leQ x y ∨ leQ y x := Iff.rfl

/-- If $(X, \le_Q)$ is linearly ordered, then $\Cap$ is commutative on $X$. -/
theorem cap_comm_of_isLinearlyOrderedQW {X : Type*} [InvolutiveBEAlgebra X]
    (h : IsLinearlyOrderedQW X) (x y : X) : cap x y = cap y x := by
  rcases (isLinearlyOrderedQW_iff X).1 h x y with hxy | hyx
  · rw [← (InvolutiveBEAlgebra.leQ_iff x y).1 hxy, ← (leQ_imp_cap_comm_and_cup hxy).1]
  · rw [← (InvolutiveBEAlgebra.leQ_iff y x).1 hyx, ← (leQ_imp_cap_comm_and_cup hyx).1]

/-- If $(X, \le_Q)$ is linearly ordered, then $\Cup$ is commutative on $X$. -/
theorem cup_comm_of_isLinearlyOrderedQW {X : Type*} [InvolutiveBEAlgebra X]
    (h : IsLinearlyOrderedQW X) (x y : X) : cup x y = cup y x := by
  rw [cup_eq_bCompl_cap_bCompl, cap_comm_of_isLinearlyOrderedQW h (bCompl x) (bCompl y),
    ← cup_eq_bCompl_cap_bCompl]

/-- If $(X, \le_Q)$ is linearly ordered, then $X$ is join-commutative (`BEAlgebra.IsSupComm`). -/
theorem isSupComm_of_isLinearlyOrderedQW {X : Type*} [InvolutiveBEAlgebra X]
    (h : IsLinearlyOrderedQW X) : BEAlgebra.IsSupComm X :=
  BEAlgebra.isSupComm_iff.2 (cup_comm_of_isLinearlyOrderedQW h)

/-- No non-commutative involutive BE (or quantum-Wajsberg) algebra is $\le_Q$-linearly ordered. -/
theorem not_isLinearlyOrderedQW_of_not_isSupComm {X : Type*} [InvolutiveBEAlgebra X]
    (h : ¬ BEAlgebra.IsSupComm X) : ¬ IsLinearlyOrderedQW X :=
  fun hlin ↦ h (isSupComm_of_isLinearlyOrderedQW hlin)

/-- If $\Cap$ fails to commute on $X$, then $(X, \le_Q)$ is not linearly ordered. -/
theorem not_isLinearlyOrderedQW_of_exists_cap_ne {X : Type*} [InvolutiveBEAlgebra X]
    (h : ∃ x y : X, cap x y ≠ cap y x) : ¬ IsLinearlyOrderedQW X := by
  intro hlin
  rcases h with ⟨x, y, hne⟩
  exact hne (cap_comm_of_isLinearlyOrderedQW hlin x y)

end LinearlyOrderedQW

/-! ### Weakly Linear Quantum-Wajsberg Algebras -/

section WeaklyLinearQW

/-- A BE (or quantum-Wajsberg) algebra $X$ is *weakly linear* if for all $x, y \in X$,
$x \to y = 1$ or $y \to x = 1$ (equivalently, $x \le y$ or $y \le x$). -/
def IsWeaklyLinearQW (X : Type*) [BEAlgebra X] : Prop :=
  ∀ x y : X, imp x y = 1 ∨ imp y x = 1

/-- Definitional unfolding of `IsWeaklyLinearQW`. -/
lemma isWeaklyLinearQW_def (X : Type*) [BEAlgebra X] :
    IsWeaklyLinearQW X = ∀ x y : X, imp x y = 1 ∨ imp y x = 1 := rfl

/-- Characterization of `IsWeaklyLinearQW`. -/
@[simp, grind =]
lemma isWeaklyLinearQW_iff (X : Type*) [BEAlgebra X] :
    IsWeaklyLinearQW X ↔ ∀ x y : X, imp x y = 1 ∨ imp y x = 1 := Iff.rfl

/-- Weak linearity in terms of the BE relation $\le$: $x \le y$ or $y \le x$ for all
$x, y \in X$. -/
theorem isWeaklyLinearQW_iff_le_total (X : Type*) [BEAlgebra X] :
    IsWeaklyLinearQW X ↔ ∀ x y : X, x ≤ y ∨ y ≤ x := by
  simp only [isWeaklyLinearQW_iff, BEAlgebra.le_iff_imp_eq_one]

/-- Three-way characterization of weakly linear quantum-Wajsberg algebras via implication, join
absorption, and meet absorption. -/
theorem isWeaklyLinearQW_tfae (X : Type*) [QuantumWajsbergAlgebra X] :
    List.TFAE
      [ IsWeaklyLinearQW X,
        ∀ x y : X, cup x y = y ∨ cup y x = x,
        ∀ x y : X, cap x y = y ∨ cap y x = x ] := by
  tfae_have 1 → 2 := by
    intro hwl x y
    rcases (isWeaklyLinearQW_iff X).1 hwl x y with hxy | hyx
    · left
      rw [BEAlgebra.cup_def, hxy, BEAlgebra.one_imp]
    · right
      rw [BEAlgebra.cup_def, hyx, BEAlgebra.one_imp]
  tfae_have 2 → 1 := by
    intro hcup x y
    rcases hcup x y with hxy | hyx
    · left
      have himp := (cup_imp_right x y).1
      rw [hxy, BEAlgebra.imp_self] at himp
      exact himp.symm
    · right
      have himp := (cup_imp_right y x).1
      rw [hyx, BEAlgebra.imp_self] at himp
      exact himp.symm
  tfae_have 1 → 3 := by
    intro hwl x y
    rcases (isWeaklyLinearQW_iff X).1 hwl x y with hxy | hyx
    · right
      exact (le_iff_cap_eq x y).1 ((BEAlgebra.le_iff_imp_eq_one x y).2 hxy)
    · left
      exact (le_iff_cap_eq y x).1 ((BEAlgebra.le_iff_imp_eq_one y x).2 hyx)
  tfae_have 3 → 1 := by
    intro hcap x y
    rcases hcap x y with hxy | hyx
    · right
      rw [← imp_cap_right y x, hxy, BEAlgebra.imp_self]
    · left
      rw [← imp_cap_right x y, hyx, BEAlgebra.imp_self]
  tfae_finish

/-- Characterization of weak linearity in a quantum-Wajsberg algebra via
$x \Cup y = y$ or $y \Cup x = x$. -/
theorem isWeaklyLinearQW_iff_cup (X : Type*) [QuantumWajsbergAlgebra X] :
    IsWeaklyLinearQW X ↔ ∀ x y : X, cup x y = y ∨ cup y x = x :=
  (isWeaklyLinearQW_tfae X).out 1 2

/-- Characterization of weak linearity in a quantum-Wajsberg algebra via
$x \Cap y = y$ or $y \Cap x = x$. -/
theorem isWeaklyLinearQW_iff_cap (X : Type*) [QuantumWajsbergAlgebra X] :
    IsWeaklyLinearQW X ↔ ∀ x y : X, cap x y = y ∨ cap y x = x :=
  (isWeaklyLinearQW_tfae X).out 1 3

/-- In a weakly linear quantum-Wajsberg algebra,
$((x \to y) \to z) \Cap ((y \to x) \to z) = z$ for all $x, y, z$. -/
theorem cap_imp_imp_eq_of_isWeaklyLinearQW {X : Type*} [QuantumWajsbergAlgebra X]
    (hwl : IsWeaklyLinearQW X) (x y z : X) :
    cap (imp (imp x y) z) (imp (imp y x) z) = z := by
  rcases (isWeaklyLinearQW_iff X).1 hwl x y with hxy | hyx
  · rw [hxy, BEAlgebra.one_imp]
    exact ((InvolutiveBEAlgebra.leQ_iff z (imp (imp y x) z)).1 (leQ_imp z (imp y x))).symm
  · rw [hyx, BEAlgebra.one_imp]
    exact (leQ_imp_cap_comm_and_cup (leQ_imp z (imp x y))).1.symm

/-- In a weakly linear quantum-Wajsberg algebra, $x \Cap y = 0$ implies
$(z \to x) \Cap (z \to y) = z^*$ for all $z$. -/
theorem cap_imp_eq_bCompl_of_cap_eq_zero {X : Type*} [QuantumWajsbergAlgebra X]
    (hwl : IsWeaklyLinearQW X) {x y : X} (h : cap x y = 0) (z : X) :
    cap (imp z x) (imp z y) = bCompl z := by
  have hyx0 : cap y x = 0 := (cap_eq_zero_iff x y).1 h
  have hxy : bCompl (imp x y) = x := by
    rw [← imp_cap_right x y, hyx0, ← bCompl_def, InvolutiveBEAlgebra.bCompl_bCompl]
  have hyx : bCompl (imp y x) = y := by
    rw [← imp_cap_right y x, h, ← bCompl_def, InvolutiveBEAlgebra.bCompl_bCompl]
  have h1 : imp z x = imp (imp x y) (bCompl z) := by
    conv_lhs => rw [← hxy]
    exact imp_bCompl_comm z (imp x y)
  have h2 : imp z y = imp (imp y x) (bCompl z) := by
    conv_lhs => rw [← hyx]
    exact imp_bCompl_comm z (imp y x)
  rw [h1, h2]
  exact cap_imp_imp_eq_of_isWeaklyLinearQW hwl x y (bCompl z)

/-- In a weakly linear quantum-Wajsberg algebra, $x \Cap (y \Cap z) = 0$ implies
$x \Cap (z \Cap y) = 0$. -/
theorem cap_cap_eq_zero_swap {X : Type*} [QuantumWajsbergAlgebra X] (hwl : IsWeaklyLinearQW X)
    {x y z : X} (h : cap x (cap y z) = 0) : cap x (cap z y) = 0 := by
  let u : X := cup (bCompl x) (bCompl (cap z y))
  have hux : imp (bCompl u) x = 1 := by
    rw [bCompl_imp_comm u x]
    exact (BEAlgebra.le_iff_imp_eq_one (bCompl x) u).1 (le_cup_left (bCompl x) (bCompl (cap z y)))
  have huyz : imp (bCompl u) (cap y z) = 1 := by
    rw [bCompl_imp_comm u (cap y z)]
    change imp (bCompl (cap y z)) (cup (bCompl x) (bCompl (cap z y))) = 1
    rw [BEAlgebra.cup_def, BEAlgebra.imp_left_comm, bCompl_cap_imp_bCompl_cap_eq_one y z,
      BEAlgebra.imp_one]
  have hcap := cap_imp_eq_bCompl_of_cap_eq_zero hwl h (bCompl u)
  rw [hux, huyz, cap_one, InvolutiveBEAlgebra.bCompl_bCompl] at hcap
  have hzero : cap x (cap z y) = bCompl u := by
    rw [cap_eq_bCompl_cup_bCompl]
  rw [hzero, ← hcap, BoundedBEAlgebra.bCompl_one]

/-- In a weakly linear quantum-Wajsberg algebra, if $x \sim y$ and $x \Cup y = 1$, then
$x = 1$ and $y = 1$. -/
theorem eq_one_of_dualPerspective_of_cup_eq_one {X : Type*} [QuantumWajsbergAlgebra X]
    (hwl : IsWeaklyLinearQW X) {x y : X} (hdp : DualPerspective x y) (hcup : cup x y = 1) :
    x = 1 ∧ y = 1 := by
  have hcup' : cup y x = 1 := (cup_eq_one_iff x y).1 hcup
  have himp_yx : imp y x = x := by
    have h := imp_imp_cap (bCompl x) (bCompl y)
    rw [InvolutiveBEAlgebra.bCompl_imp_bCompl, ← InvolutiveBEAlgebra.bCompl_cup, hcup',
      BoundedBEAlgebra.bCompl_one, ← bCompl_def] at h
    exact InvolutiveBEAlgebra.bCompl_injective h
  have himp_xy : imp x y = y := by
    have h := imp_imp_cap (bCompl y) (bCompl x)
    rw [InvolutiveBEAlgebra.bCompl_imp_bCompl, ← InvolutiveBEAlgebra.bCompl_cup, hcup,
      BoundedBEAlgebra.bCompl_one, ← bCompl_def] at h
    exact InvolutiveBEAlgebra.bCompl_injective h
  rcases (dualPerspective_iff x y).1 hdp with ⟨a, hxa, hax, hya, hay⟩
  have hxa1 : imp x a = 1 := (BEAlgebra.le_iff_imp_eq_one x a).1 hxa
  have hya1 : imp y a = 1 := (BEAlgebra.le_iff_imp_eq_one y a).1 hya
  have h1 := cap_imp_imp_eq_of_isWeaklyLinearQW hwl x y a
  rw [himp_xy, himp_yx, hya1, hxa1, cap_one] at h1
  have ha1 : a = 1 := h1.symm
  rw [ha1] at hax hay
  exact ⟨BEAlgebra.eq_one_of_one_le hax, BEAlgebra.eq_one_of_one_le hay⟩

/-- The six-element orthomodular quantum-Wajsberg algebra `SixElemOMLQW` is not weakly linear. -/
theorem not_isWeaklyLinearQW_sixElemOMLQW : ¬ IsWeaklyLinearQW SixElemOMLQW := by
  intro hwl
  rcases (isWeaklyLinearQW_iff SixElemOMLQW).1 hwl .a .c with h | h
  · rw [SixElemOMLQW.imp_eq] at h
    cases h
  · rw [SixElemOMLQW.imp_eq] at h
    cases h

/-- The six-element orthomodular quantum-Wajsberg algebra `SixElemOMLQW` is not $\le_Q$-linearly
ordered. -/
theorem not_isLinearlyOrderedQW_sixElemOMLQW : ¬ IsLinearlyOrderedQW SixElemOMLQW := by
  apply not_isLinearlyOrderedQW_of_exists_cap_ne
  refine ⟨.a, .b, ?_⟩
  rw [SixElemOMLQW.cap_eq, SixElemOMLQW.cap_eq]
  decide

end WeaklyLinearQW

/-! ### Prime Deductive Systems -/

section PrimeDeductiveSystems

/-- A deductive system $F$ of a BE (or quantum-Wajsberg) algebra $X$ is *prime* if for all
$x, y \in X$, $x \to y \in F$ or $y \to x \in F$. -/
def IsPrimeDeductive {X : Type*} [BEAlgebra X] (F : Set X) : Prop :=
  IsDeductive F ∧ ∀ x y : X, imp x y ∈ F ∨ imp y x ∈ F

/-- Definitional unfolding of `IsPrimeDeductive`. -/
lemma isPrimeDeductive_def {X : Type*} [BEAlgebra X] (F : Set X) :
    IsPrimeDeductive F = (IsDeductive F ∧ ∀ x y : X, imp x y ∈ F ∨ imp y x ∈ F) := rfl

/-- Characterization of `IsPrimeDeductive`. -/
@[simp, grind =]
lemma isPrimeDeductive_iff {X : Type*} [BEAlgebra X] (F : Set X) :
    IsPrimeDeductive F ↔ IsDeductive F ∧ ∀ x y : X, imp x y ∈ F ∨ imp y x ∈ F := Iff.rfl

/-- Every deductive system of a weakly linear BE algebra is prime. -/
theorem isPrimeDeductive_of_isWeaklyLinearQW {X : Type*} [BEAlgebra X]
    (hwl : IsWeaklyLinearQW X) {F : Set X} (hF : IsDeductive F) : IsPrimeDeductive F := by
  refine (isPrimeDeductive_iff F).2 ⟨hF, fun x y ↦ ?_⟩
  rcases (isWeaklyLinearQW_iff X).1 hwl x y with hxy | hyx
  · exact Or.inl (hxy.symm ▸ ((isDeductive_iff F).1 hF).1)
  · exact Or.inr (hyx.symm ▸ ((isDeductive_iff F).1 hF).1)

/-- In a quantum-Wajsberg algebra, a deductive system $F$ is prime if and only if
$x \Cup y \in F$ implies $x \in F$ or $y \in F$ for all $x, y \in X$. -/
theorem isPrimeDeductive_iff_cup_mem {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X}
    (hF : IsDeductive F) :
    IsPrimeDeductive F ↔ ∀ x y : X, cup x y ∈ F → x ∈ F ∨ y ∈ F := by
  constructor
  · intro hp x y hcup
    rcases ((isPrimeDeductive_iff F).1 hp).2 x y with hxy | hyx
    · right
      have heq : odot (cup x y) (imp x y) = y := by
        rw [BEAlgebra.cup_def]
        exact imp_odot_eq_of_leQ (leQ_imp y x)
      exact heq ▸ odot_mem_of_isDeductive hF hcup hxy
    · left
      have hcup' : cup y x ∈ F := (cup_mem_comm_of_isDeductive hF x y).1 hcup
      have heq : odot (cup y x) (imp y x) = x := by
        rw [BEAlgebra.cup_def]
        exact imp_odot_eq_of_leQ (leQ_imp x y)
      exact heq ▸ odot_mem_of_isDeductive hF hcup' hyx
  · intro hcup
    refine (isPrimeDeductive_iff F).2 ⟨hF, fun x y ↦ ?_⟩
    have hmem : cup (imp x y) (imp y x) ∈ F := by
      rw [imp_cup_imp]
      exact ((isDeductive_iff F).1 hF).1
    exact hcup (imp x y) (imp y x) hmem

/-- For any deductive system $F$ of a quantum-Wajsberg algebra $X$, $F$ is prime if and only if
the quotient quantum-Wajsberg algebra $X / F$ is weakly linear. -/
theorem isPrimeDeductive_iff_isWeaklyLinearQW_quotient {X : Type*} [QuantumWajsbergAlgebra X]
    {F : Set X} (hF : IsDeductive F) :
    IsPrimeDeductive F ↔ IsWeaklyLinearQW (QuotientQW F hF) := by
  rw [isPrimeDeductive_iff, isWeaklyLinearQW_iff]
  constructor
  · rintro ⟨_, hp⟩ q₁ q₂
    induction q₁ with | _ x =>
    induction q₂ with | _ y =>
    simp only [QuotientQW.mk_imp, QuotientQW.mk_eq_one_iff]
    exact hp x y
  · intro hwl
    refine ⟨hF, fun x y ↦ ?_⟩
    simpa only [QuotientQW.mk_imp, QuotientQW.mk_eq_one_iff] using
      hwl (QuotientQW.mk F hF x) (QuotientQW.mk F hF y)

/-- If $X$ is commutative and $F$ is a deductive system of $X$, then $F$ is prime if and only if
the quotient quantum-Wajsberg algebra $X / F$ is linearly ordered with respect to $\le_Q$. -/
theorem isPrimeDeductive_iff_isLinearlyOrderedQW_quotient {X : Type*}
    [QuantumWajsbergAlgebra X] (hcomm : BEAlgebra.IsSupComm X) {F : Set X}
    (hF : IsDeductive F) :
    IsPrimeDeductive F ↔ IsLinearlyOrderedQW (QuotientQW F hF) := by
  rw [isPrimeDeductive_iff_isWeaklyLinearQW_quotient hF, isWeaklyLinearQW_iff_le_total,
    isLinearlyOrderedQW_iff]
  have hord := (isSupComm_iff_le_iff_leQ (QuotientQW F hF)).1
    (QuotientQW.isSupComm_quotientQW hcomm F hF)
  simp only [hord]

/-- If $X$ is commutative and $F$ is a deductive system of $X$, then $F$ is prime if and only if
the BCK partial order induced on $X / F$ is total. -/
theorem isPrimeDeductive_iff_le_total_quotient {X : Type*} [QuantumWajsbergAlgebra X]
    (hcomm : BEAlgebra.IsSupComm X) {F : Set X} (hF : IsDeductive F) :
    IsPrimeDeductive F ↔
      ∀ q₁ q₂ : QuotientQW F hF,
        @LE.le (QuotientQW F hF)
          (@bckToPartialOrder (QuotientQW F hF)
            (supCommBEToBCKAlgebra (QuotientQW F hF)
              (QuotientQW.isSupComm_quotientQW hcomm F hF))).toLE q₁ q₂ ∨
        @LE.le (QuotientQW F hF)
          (@bckToPartialOrder (QuotientQW F hF)
            (supCommBEToBCKAlgebra (QuotientQW F hF)
              (QuotientQW.isSupComm_quotientQW hcomm F hF))).toLE q₂ q₁ := by
  rw [isPrimeDeductive_iff_isWeaklyLinearQW_quotient hF, isWeaklyLinearQW_iff_le_total]

/-- On `Bool`, the deductive system $\{1\}$ is prime. -/
theorem isPrimeDeductive_singleton_one_bool :
    IsPrimeDeductive ({(1 : Bool)} : Set Bool) := by
  refine isPrimeDeductive_of_isWeaklyLinearQW ?_ (isDeductive_singleton_one Bool)
  rw [isWeaklyLinearQW_iff]
  intro a b
  cases a <;> cases b <;> decide

/-- The quotient `Bool / {1}` is $\le_Q$-linearly ordered. -/
theorem isLinearlyOrderedQW_quotient_singleton_one_bool :
    IsLinearlyOrderedQW
      (QuotientQW ({(1 : Bool)} : Set Bool) (isDeductive_singleton_one Bool)) :=
  (isPrimeDeductive_iff_isLinearlyOrderedQW_quotient Bool.isSupComm
    (isDeductive_singleton_one Bool)).1 isPrimeDeductive_singleton_one_bool

/-- In `SixElemOMLQW`, the deductive system $\{1\}$ is not prime. -/
theorem not_isPrimeDeductive_singleton_one_sixElemOMLQW :
    ¬ IsPrimeDeductive ({(1 : SixElemOMLQW)} : Set SixElemOMLQW) := by
  intro hp
  rcases ((isPrimeDeductive_iff _).1 hp).2 .a .c with h | h <;>
    · rw [SixElemOMLQW.imp_eq, Set.mem_singleton_iff, SixElemOMLQW.one_eq] at h
      cases h

/-- The quotient `SixElemOMLQW / {1}` is not weakly linear. -/
theorem not_isWeaklyLinearQW_quotient_singleton_one_sixElemOMLQW :
    ¬ IsWeaklyLinearQW
      (QuotientQW ({(1 : SixElemOMLQW)} : Set SixElemOMLQW)
        (isDeductive_singleton_one SixElemOMLQW)) := by
  rw [← isPrimeDeductive_iff_isWeaklyLinearQW_quotient
    (isDeductive_singleton_one SixElemOMLQW)]
  exact not_isPrimeDeductive_singleton_one_sixElemOMLQW

end PrimeDeductiveSystems

/-! ### Quasi-Linear Quantum-Wajsberg Algebras -/

section QuasiLinearQW

/-- Strict BE relation $x < y$ defined by $x \le y \land x \neq y$. On any algebra whose BE
relation $\le$ is antisymmetric, this coincides with $x \le y \land y \nleq x$. -/
def ltBE {X : Type*} [BEAlgebra X] (x y : X) : Prop :=
  x ≤ y ∧ x ≠ y

/-- Definitional unfolding of `ltBE`. -/
lemma ltBE_def {X : Type*} [BEAlgebra X] (x y : X) :
    ltBE x y = (x ≤ y ∧ x ≠ y) := rfl

/-- Characterization of `ltBE`. -/
@[simp, grind =]
lemma ltBE_iff {X : Type*} [BEAlgebra X] (x y : X) :
    ltBE x y ↔ x ≤ y ∧ x ≠ y := Iff.rfl

/-- Decidability of `ltBE` when equality and `≤` on `X` are decidable. -/
instance instDecidableLtBE {X : Type*} [BEAlgebra X] [DecidableEq X] (x y : X)
    [Decidable (x ≤ y)] : Decidable (ltBE x y) :=
  inferInstanceAs (Decidable (x ≤ y ∧ x ≠ y))

/-- Whenever the BE relation $\le$ is antisymmetric, `ltBE x y` coincides with
$x \le y \land y \nleq x$. -/
theorem ltBE_iff_le_and_not_le_of_antisymm {X : Type*} [BEAlgebra X]
    (hanti : ∀ ⦃x y : X⦄, x ≤ y → y ≤ x → x = y) (x y : X) :
    ltBE x y ↔ x ≤ y ∧ ¬ y ≤ x := by
  refine ⟨fun ⟨hxy, hne⟩ ↦ ⟨hxy, fun hyx ↦ hne (hanti hxy hyx)⟩, ?_⟩
  rintro ⟨hxy, hnyx⟩
  exact ⟨hxy, fun heq ↦ hnyx (heq ▸ BEAlgebra.le_refl x)⟩

/-- Strict quantum order relation $x <_Q y$ defined by $x \le_Q y \land x \neq y$. -/
def ltQ {X : Type*} [InvolutiveBEAlgebra X] (x y : X) : Prop :=
  leQ x y ∧ x ≠ y

/-- Definitional unfolding of `ltQ`. -/
lemma ltQ_def {X : Type*} [InvolutiveBEAlgebra X] (x y : X) :
    ltQ x y = (leQ x y ∧ x ≠ y) := rfl

/-- Characterization of `ltQ`. -/
@[simp, grind =]
lemma ltQ_iff {X : Type*} [InvolutiveBEAlgebra X] (x y : X) :
    ltQ x y ↔ leQ x y ∧ x ≠ y := Iff.rfl

/-- Decidability of `ltQ` when equality on `X` is decidable. -/
instance instDecidableLtQ {X : Type*} [InvolutiveBEAlgebra X] [DecidableEq X] (x y : X) :
    Decidable (ltQ x y) :=
  inferInstanceAs (Decidable (leQ x y ∧ x ≠ y))

/-- In any involutive BE algebra, `ltQ x y` coincides with $x \le_Q y \land y \nleq_Q x$. -/
theorem ltQ_iff_leQ_and_not_leQ {X : Type*} [InvolutiveBEAlgebra X] (x y : X) :
    ltQ x y ↔ leQ x y ∧ ¬ leQ y x := by
  refine ⟨fun ⟨hxy, hne⟩ ↦ ⟨hxy, fun hyx ↦ hne (leQ_antisymm hxy hyx)⟩, ?_⟩
  rintro ⟨hxy, hnyx⟩
  exact ⟨hxy, fun heq ↦ hnyx (heq ▸ leQ_refl x)⟩

/-- A quantum-Wajsberg algebra $X$ is *quasi-linear* if for all $x, y \in X$, $x \nleq_Q y$
implies $y < x$ (`ltBE y x`). -/
def IsQuasiLinearQW (X : Type*) [InvolutiveBEAlgebra X] : Prop :=
  ∀ x y : X, ¬ leQ x y → ltBE y x

/-- Definitional unfolding of `IsQuasiLinearQW`. -/
lemma isQuasiLinearQW_def (X : Type*) [InvolutiveBEAlgebra X] :
    IsQuasiLinearQW X = ∀ x y : X, ¬ leQ x y → ltBE y x := rfl

/-- Characterization of `IsQuasiLinearQW`. -/
@[simp, grind =]
lemma isQuasiLinearQW_iff (X : Type*) [InvolutiveBEAlgebra X] :
    IsQuasiLinearQW X ↔ ∀ x y : X, ¬ leQ x y → ltBE y x := Iff.rfl

/-- Since $\le_Q$ is reflexive, $x \nleq_Q y$ automatically guarantees $y \neq x$, so
quasi-linearity is equivalent to $\forall x\, y,\, x \nleq_Q y \implies y \le x$. -/
theorem isQuasiLinearQW_iff_not_leQ_imp_le (X : Type*) [InvolutiveBEAlgebra X] :
    IsQuasiLinearQW X ↔ ∀ x y : X, ¬ leQ x y → y ≤ x := by
  constructor
  · intro hql x y hnleQ
    exact ((ltBE_iff y x).1 ((isQuasiLinearQW_iff X).1 hql x y hnleQ)).1
  · intro hle
    refine (isQuasiLinearQW_iff X).2 fun x y hnleQ ↦ (ltBE_iff y x).2 ⟨hle x y hnleQ, ?_⟩
    intro heq
    exact hnleQ (heq ▸ leQ_refl x)

/-- Three-way characterization of quasi-linear quantum-Wajsberg algebras. -/
theorem isQuasiLinearQW_tfae (X : Type*) [QuantumWajsbergAlgebra X] :
    List.TFAE
      [ IsQuasiLinearQW X,
        ∀ x y : X, ¬ x ≤ y → ltQ y x,
        ∀ x y z : X, imp z x = imp z y → imp z x ≠ 1 → x = y ] := by
  tfae_have 1 → 2 := by
    intro hql x y hnle
    by_contra hnltQ
    have hne : y ≠ x := fun heq ↦ hnle (heq ▸ BEAlgebra.le_refl y)
    have hnleQ : ¬ leQ y x := fun hleQ ↦ hnltQ ((ltQ_iff y x).2 ⟨hleQ, hne⟩)
    exact hnle ((isQuasiLinearQW_iff_not_leQ_imp_le X).1 hql y x hnleQ)
  tfae_have 2 → 3 := by
    intro hltQ x y z heq hne1
    have hzx : ¬ z ≤ x := fun h ↦ hne1 ((BEAlgebra.le_iff_imp_eq_one z x).1 h)
    have hzy : ¬ z ≤ y := fun h ↦ hne1 (heq.trans ((BEAlgebra.le_iff_imp_eq_one z y).1 h))
    have hxz : leQ x z := ((ltQ_iff x z).1 (hltQ z x hzx)).1
    have hyz : leQ y z := ((ltQ_iff y z).1 (hltQ z y hzy)).1
    exact eq_of_leQ_of_imp_eq hxz hyz heq
  tfae_have 3 → 1 := by
    intro hc
    refine (isQuasiLinearQW_iff_not_leQ_imp_le X).2 fun x y hnleQ ↦ ?_
    by_contra hnle
    have hne1 : imp y x ≠ 1 := fun h1 ↦ hnle ((BEAlgebra.le_iff_imp_eq_one y x).2 h1)
    have hxy_eq : x = cap x y := hc x (cap x y) y (imp_cap_right y x).symm hne1
    exact hnleQ ((InvolutiveBEAlgebra.leQ_iff x y).2 hxy_eq)
  tfae_finish

/-- Characterization of quasi-linearity via $x \nleq y \implies y <_Q x$. -/
theorem isQuasiLinearQW_iff_not_le_imp_ltQ (X : Type*) [QuantumWajsbergAlgebra X] :
    IsQuasiLinearQW X ↔ ∀ x y : X, ¬ x ≤ y → ltQ y x :=
  (isQuasiLinearQW_tfae X).out 1 2

/-- Characterization of quasi-linearity via left-implication injectivity away from $1$:
$z \to x = z \to y \neq 1 \implies x = y$. -/
theorem isQuasiLinearQW_iff_imp_left_inj_ne_one (X : Type*) [QuantumWajsbergAlgebra X] :
    IsQuasiLinearQW X ↔ ∀ x y z : X, imp z x = imp z y → imp z x ≠ 1 → x = y :=
  (isQuasiLinearQW_tfae X).out 1 3

/-- In a commutative quantum-Wajsberg algebra (`BEAlgebra.IsSupComm`), $\le_Q$-linearity, weak
linearity, and quasi-linearity all coincide. -/
theorem linearlyOrdered_weaklyLinear_quasiLinear_tfae {X : Type*} [QuantumWajsbergAlgebra X]
    (hcomm : BEAlgebra.IsSupComm X) :
    List.TFAE [IsLinearlyOrderedQW X, IsWeaklyLinearQW X, IsQuasiLinearQW X] := by
  have hord := (isSupComm_iff_le_iff_leQ X).1 hcomm
  tfae_have 1 → 2 := by
    intro hlin
    refine (isWeaklyLinearQW_iff_le_total X).2 fun x y ↦ ?_
    rcases (isLinearlyOrderedQW_iff X).1 hlin x y with hxy | hyx
    · exact Or.inl ((hord x y).2 hxy)
    · exact Or.inr ((hord y x).2 hyx)
  tfae_have 2 → 1 := by
    intro hwl x y
    rcases (isWeaklyLinearQW_iff_le_total X).1 hwl x y with hxy | hyx
    · exact Or.inl ((hord x y).1 hxy)
    · exact Or.inr ((hord y x).1 hyx)
  tfae_have 1 → 3 := by
    intro hlin
    refine (isQuasiLinearQW_iff_not_leQ_imp_le X).2 fun x y hnleQ ↦ ?_
    rcases (isLinearlyOrderedQW_iff X).1 hlin x y with hxy | hyx
    · exact False.elim (hnleQ hxy)
    · exact (hord y x).2 hyx
  tfae_have 3 → 1 := by
    intro hql x y
    by_cases hxy : leQ x y
    · exact Or.inl hxy
    · exact Or.inr ((hord y x).1 ((isQuasiLinearQW_iff_not_leQ_imp_le X).1 hql x y hxy))
  tfae_finish

/-- Equivalence of $\le_Q$-linearity and weak linearity in a commutative quantum-Wajsberg
algebra. -/
theorem isLinearlyOrderedQW_iff_isWeaklyLinearQW_of_isSupComm {X : Type*}
    [QuantumWajsbergAlgebra X] (hcomm : BEAlgebra.IsSupComm X) :
    IsLinearlyOrderedQW X ↔ IsWeaklyLinearQW X :=
  (linearlyOrdered_weaklyLinear_quasiLinear_tfae hcomm).out 1 2

/-- Equivalence of $\le_Q$-linearity and quasi-linearity in a commutative quantum-Wajsberg
algebra. -/
theorem isLinearlyOrderedQW_iff_isQuasiLinearQW_of_isSupComm {X : Type*}
    [QuantumWajsbergAlgebra X] (hcomm : BEAlgebra.IsSupComm X) :
    IsLinearlyOrderedQW X ↔ IsQuasiLinearQW X :=
  (linearlyOrdered_weaklyLinear_quasiLinear_tfae hcomm).out 1 3

/-- Equivalence of weak linearity and quasi-linearity in a commutative quantum-Wajsberg
algebra. -/
theorem isWeaklyLinearQW_iff_isQuasiLinearQW_of_isSupComm {X : Type*}
    [QuantumWajsbergAlgebra X] (hcomm : BEAlgebra.IsSupComm X) :
    IsWeaklyLinearQW X ↔ IsQuasiLinearQW X :=
  (linearlyOrdered_weaklyLinear_quasiLinear_tfae hcomm).out 2 3

end QuasiLinearQW

/-! ### Five-Element Non-Commutative Weakly Linear and Quasi-Linear QW Algebra -/

section FiveElementExample

/-- Five-element non-commutative quantum-Wajsberg algebra that is both weakly linear and
quasi-linear without being $\le_Q$-linearly ordered. -/
inductive FiveElemQW : Type
  | zero | a | b | c | one
  deriving DecidableEq, Repr

namespace FiveElemQW

/-- Finite enumeration of all five elements of `FiveElemQW`. -/
instance instFintype : Fintype FiveElemQW where
  elems := {.zero, .a, .b, .c, .one}
  complete x := by cases x <;> simp

/-- `FiveElemQW` is nontrivial ($0 \neq 1$). -/
instance instNontrivial : Nontrivial FiveElemQW := ⟨⟨.zero, .one, by decide⟩⟩

/-- Top element $1$ of `FiveElemQW`. -/
instance instOne : One FiveElemQW := ⟨.one⟩

/-- Bottom element $0$ of `FiveElemQW`. -/
instance instZero : Zero FiveElemQW := ⟨.zero⟩

/-- Implication Cayley table of `FiveElemQW`. -/
def impTable : FiveElemQW → FiveElemQW → FiveElemQW
  | .zero, _ => .one
  | .a, .zero => .b | .a, .b => .a | .a, _ => .one
  | .b, .zero => .a | .b, _ => .one
  | .c, .zero => .c | .c, _ => .one
  | .one, y => y

/-- Derived meet Cayley table of `FiveElemQW`. -/
def capTable : FiveElemQW → FiveElemQW → FiveElemQW
  | .zero, _ | _, .zero => .zero
  | .one, y => y
  | x, .one => x
  | .a, .a => .a | .a, .b => .b | .a, .c => .c
  | .b, .a => .b | .b, .b => .b | .b, .c => .c
  | .c, .a => .a | .c, .b => .b | .c, .c => .c

/-- Order relation $x \le y \iff x \to y = 1$ on `FiveElemQW`. -/
instance instLE : LE FiveElemQW := ⟨fun x y ↦ impTable x y = .one⟩

/-- Decidability of `≤` on `FiveElemQW`. -/
instance instDecidableLE (x y : FiveElemQW) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (impTable x y = .one))

private lemma impTable_self_all : ∀ x : FiveElemQW, impTable x x = .one := by decide
private lemma impTable_one_all : ∀ x : FiveElemQW, impTable x .one = .one := by decide
private lemma one_impTable_all : ∀ x : FiveElemQW, impTable .one x = x := by decide
private lemma zero_impTable_all : ∀ x : FiveElemQW, impTable .zero x = .one := by decide
private lemma bComplTable_bComplTable_all :
    ∀ x : FiveElemQW, impTable (impTable x .zero) .zero = x := by decide
private lemma impTable_left_comm_all :
    ∀ x y z : FiveElemQW, impTable x (impTable y z) = impTable y (impTable x z) := by decide
private lemma cap_eq_capTable_all :
    ∀ x y : FiveElemQW,
      impTable (impTable (impTable (impTable x .zero) (impTable y .zero))
        (impTable y .zero)) .zero = capTable x y := by decide
private lemma impTable_capTable_capTable_all :
    ∀ x y z : FiveElemQW,
      impTable x (capTable (capTable x y) (capTable z x)) =
        capTable (impTable x y) (impTable x z) := by decide

/-- `FiveElemQW` is a BE algebra. -/
instance instBEAlgebra : BEAlgebra FiveElemQW where
  imp := impTable
  imp_self x := by exact impTable_self_all x
  imp_one x := by exact impTable_one_all x
  one_imp x := by exact one_impTable_all x
  imp_left_comm x y z := by exact impTable_left_comm_all x y z
  le_iff_imp_eq_one _ _ := by exact Iff.rfl

/-- `FiveElemQW` is a bounded BE algebra. -/
instance instBoundedBEAlgebra : BoundedBEAlgebra FiveElemQW where
  zero_le x := by exact zero_impTable_all x

/-- `FiveElemQW` is an involutive BE algebra. -/
instance instInvolutiveBEAlgebra : InvolutiveBEAlgebra FiveElemQW where
  bCompl_bCompl x := by
    rw [bCompl_def, bCompl_def]
    exact bComplTable_bComplTable_all x

/-- Evaluation of `imp` on `FiveElemQW`. -/
@[simp] lemma imp_eq (x y : FiveElemQW) : imp x y = impTable x y := rfl

/-- Evaluation of `bCompl` on `FiveElemQW`. -/
@[simp] lemma bCompl_eq (x : FiveElemQW) : bCompl x = impTable x .zero := by
  rw [bCompl_def]; rfl

/-- Top constant `1` on `FiveElemQW`. -/
@[simp] lemma one_eq : (1 : FiveElemQW) = .one := rfl

/-- Bottom constant `0` on `FiveElemQW`. -/
@[simp] lemma zero_eq : (0 : FiveElemQW) = .zero := rfl

/-- Evaluation of `cap` on `FiveElemQW` matches `capTable`. -/
@[simp]
lemma cap_eq (x y : FiveElemQW) : cap x y = capTable x y := by
  rw [cap_def, bCompl_eq, bCompl_eq, bCompl_eq, imp_eq, imp_eq]
  exact cap_eq_capTable_all x y

/-- `FiveElemQW` is a quantum-Wajsberg algebra. -/
instance instQuantumWajsbergAlgebra : QuantumWajsbergAlgebra FiveElemQW where
  imp_cap_cap x y z := by
    simp only [cap_eq, imp_eq]
    exact impTable_capTable_capTable_all x y z

end FiveElemQW

/-- In `FiveElemQW`, $a \nleq_Q c$. -/
theorem not_leQ_a_c_fiveElemQW : ¬ leQ FiveElemQW.a .c := by
  rw [InvolutiveBEAlgebra.leQ_iff, FiveElemQW.cap_eq]
  decide

/-- In `FiveElemQW`, $c \nleq_Q a$. -/
theorem not_leQ_c_a_fiveElemQW : ¬ leQ FiveElemQW.c .a := by
  rw [InvolutiveBEAlgebra.leQ_iff, FiveElemQW.cap_eq]
  decide

/-- `FiveElemQW` is not $\le_Q$-linearly ordered. -/
theorem not_isLinearlyOrderedQW_fiveElemQW : ¬ IsLinearlyOrderedQW FiveElemQW := by
  intro hlin
  rcases (isLinearlyOrderedQW_iff FiveElemQW).1 hlin .a .c with h | h
  · exact not_leQ_a_c_fiveElemQW h
  · exact not_leQ_c_a_fiveElemQW h

/-- `FiveElemQW` is not join-commutative (`BEAlgebra.IsSupComm`). -/
theorem not_isSupComm_fiveElemQW : ¬ BEAlgebra.IsSupComm FiveElemQW := by
  intro hcomm
  have heq := (BEAlgebra.isSupComm_iff.1 hcomm) FiveElemQW.a .c
  have hne : cup FiveElemQW.a .c ≠ cup .c .a := by
    rw [BEAlgebra.cup_def, BEAlgebra.cup_def, FiveElemQW.imp_eq, FiveElemQW.imp_eq]
    decide
  exact hne heq

/-- `FiveElemQW` is weakly linear. -/
theorem isWeaklyLinearQW_fiveElemQW : IsWeaklyLinearQW FiveElemQW := by
  rw [isWeaklyLinearQW_iff]
  simp only [FiveElemQW.imp_eq, FiveElemQW.one_eq]
  decide

/-- `FiveElemQW` is quasi-linear. -/
theorem isQuasiLinearQW_fiveElemQW : IsQuasiLinearQW FiveElemQW := by
  rw [isQuasiLinearQW_iff_not_leQ_imp_le]
  intro x y hnleQ
  have hall : ∀ u v : FiveElemQW, u ≠ cap u v → imp v u = .one := by
    simp only [FiveElemQW.cap_eq, FiveElemQW.imp_eq]
    decide
  rw [BEAlgebra.le_iff_imp_eq_one, FiveElemQW.imp_eq, FiveElemQW.one_eq]
  exact hall x y fun h ↦ hnleQ ((InvolutiveBEAlgebra.leQ_iff x y).2 h)

/-- In `FiveElemQW`, `a` and `c` are distinct dual-perspective elements. -/
theorem dualPerspective_a_c_fiveElemQW :
    DualPerspective FiveElemQW.a .c ∧ FiveElemQW.a ≠ .c :=
  ⟨dualPerspective_of_imp_eq_one (by rw [FiveElemQW.imp_eq]; decide)
      (by rw [FiveElemQW.imp_eq]; decide),
   by decide⟩

/-- In the non-commutative quantum-Wajsberg algebra `FiveElemQW`, `{1}` is a proper prime
deductive system. -/
theorem isPrimeDeductive_singleton_one_fiveElemQW :
    IsPrimeDeductive ({(1 : FiveElemQW)} : Set FiveElemQW) :=
  isPrimeDeductive_of_isWeaklyLinearQW isWeaklyLinearQW_fiveElemQW
    (isDeductive_singleton_one FiveElemQW)

/-- The quotient `FiveElemQW / {1}` is weakly linear. -/
theorem isWeaklyLinearQW_quotient_singleton_one_fiveElemQW :
    IsWeaklyLinearQW
      (QuotientQW ({(1 : FiveElemQW)} : Set FiveElemQW)
        (isDeductive_singleton_one FiveElemQW)) :=
  (isPrimeDeductive_iff_isWeaklyLinearQW_quotient
    (isDeductive_singleton_one FiveElemQW)).1 isPrimeDeductive_singleton_one_fiveElemQW

/-- The quotient `FiveElemQW / {1}` is not $\le_Q$-linearly ordered, showing that weak linearity
of a quotient $X / F$ does not collapse to $\le_Q$-linearity without commutativity. -/
theorem not_isLinearlyOrderedQW_quotient_singleton_one_fiveElemQW :
    ¬ IsLinearlyOrderedQW
      (QuotientQW ({(1 : FiveElemQW)} : Set FiveElemQW)
        (isDeductive_singleton_one FiveElemQW)) := by
  intro hlin
  let F : Set FiveElemQW := {(1 : FiveElemQW)}
  have hF : IsDeductive F := isDeductive_singleton_one FiveElemQW
  rcases (isLinearlyOrderedQW_iff (QuotientQW F hF)).1 hlin
      (QuotientQW.mk F hF .a) (QuotientQW.mk F hF .c) with hac | hca
  · rw [QuotientQW.mk_leQ_mk_iff, qwRel_singleton_one_iff] at hac
    exact not_leQ_a_c_fiveElemQW ((InvolutiveBEAlgebra.leQ_iff _ _).2 hac)
  · rw [QuotientQW.mk_leQ_mk_iff, qwRel_singleton_one_iff] at hca
    exact not_leQ_c_a_fiveElemQW ((InvolutiveBEAlgebra.leQ_iff _ _).2 hca)

end FiveElementExample

end Papers.arxiv_2304_01845

end
