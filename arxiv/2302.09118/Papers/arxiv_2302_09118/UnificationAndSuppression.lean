module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Muhammad Ali Rushdi, "An Overview of
   Recent Developments in Big Boolean Equations", arXiv:2302.09118,
   https://arxiv.org/abs/2302.09118. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09118.Defs
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Tactic.Push

/-!
# Equation Unification, Variable Suppression, Digital Circuit Problems, and VEKM Folding

This module formalizes Sections 2, 3.1, 3.2, and 4 of `arXiv:2302.09118` (*An Overview of Recent
Developments in 'Big' Boolean Equations* by Ali Muhammad Ali Rushdi):

## Main definitions

* `unifyEqOne`, `unifyEqZero`: reduction of a vector Boolean equation `s = t` to a single
  equation `h = ⊤` via XNOR/AND (Eq. 2b) or `r = ⊥` via XOR/OR (Eq. 3b).
* `suppressZero`, `suppressOne`: Brown's disjunctive variable suppression (Eq. 4b) and its
  conjunctive dual (Eq. 5b).
* `derivedZero`, `derivedOne`, `liftXY`, `embedIndepY`: suppression of intermediate variables `Y`
  from parent equations over `FB(X, Y)` to derived equations over `FB(X)` (Sections 2 and 3.2).
* `patchVars`, `partialMinterm`: Variable-Entered Karnaugh Map (VEKM) partition into map
  variables `M` and entered variables `Mᶜ` (Section 4).

## Main results

* `unifyEqOne_eq_top_iff`, `unifyEqZero_eq_bot_iff`, `compl_unifyEqOne_eq_unifyEqZero`:
  equivalence of a system of `l` Boolean equations with a single equation and De Morgan duality
  (Section 3.1, Eqs. 1–3).
* `suppressZero_eq_bot_iff`, `suppressOne_eq_top_iff`, `suppressZero_freeBoolAlg_iff`,
  `suppressOne_freeBoolAlg_iff`: Brown (2011) variable suppression and its dual both over
  arbitrary Boolean algebras and over `FB(X, Y)` vs. `FB(X)` (Section 3.2, Eqs. 4–5).
* `jevons_inverse_iff`, `ledley_type1_unique`, `ledley_type2_exists_iff`,
  `ledley_type3_iff_suppressed_eq`, `ledley_type3_sneaky_iff`: Jevons's inverse problem and
  Ledley's three elementary problems of digital circuit design (Section 2).
* `vekm_expansion`, `card_vekm_partitions`, `foldSup_isBooleanFunc`, `foldInf_isBooleanFunc`:
  the `2ⁿ` VEKM representations and map folding for join/meet differentiation (Section 4).
-/

public section

namespace Papers.arxiv_2302_09118

open Cslib

universe u

/-! ### Private lattice-complement helpers -/

private theorem compl_finset_inf {B : Type u} [BooleanAlgebra B] {ι : Type*}
    (s : Finset ι) (f : ι → B) :
    (s.inf f)ᶜ = s.sup (fun i ↦ (f i)ᶜ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.inf_insert, Finset.sup_insert, compl_inf, ih]

private theorem compl_finset_sup {B : Type u} [BooleanAlgebra B] {ι : Type*}
    (s : Finset ι) (f : ι → B) :
    (s.sup f)ᶜ = s.inf (fun i ↦ (f i)ᶜ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sup_insert, Finset.inf_insert, compl_sup, ih]

private theorem finset_inf_sup_left' {B : Type u} [BooleanAlgebra B] {ι : Type*}
    (x : B) (s : Finset ι) (f : ι → B) :
    x ⊓ s.sup f = s.sup (fun i ↦ x ⊓ f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sup_insert, inf_sup_left, ih]

/-! ### Section 3.1: Unifying specifications into a single Boolean equation (Eqs. 1–3) -/

/-- Complementary relation between XNOR (`bihimp`) and XOR (`symmDiff`) in any Boolean algebra
(Section 3.1, line 96). -/
theorem compl_bihimp_eq_symmDiff {B : Type u} [BooleanAlgebra B] (a b : B) :
    (bihimp a b)ᶜ = symmDiff a b := by
  rw [bihimp_eq, compl_inf, compl_sup, compl_sup, compl_compl, compl_compl,
    symmDiff_def, sdiff_eq, sdiff_eq, inf_comm aᶜ b, inf_comm bᶜ a, sup_comm]

/-- Complementary relation between XOR (`symmDiff`) and XNOR (`bihimp`) in any Boolean algebra
(Section 3.1, line 96). -/
private theorem compl_symmDiff_eq_bihimp {B : Type u} [BooleanAlgebra B] (a b : B) :
    (symmDiff a b)ᶜ = bihimp a b := by
  rw [← compl_bihimp_eq_symmDiff, compl_compl]

/-- Order-duality relation between XOR (`symmDiff`) and XNOR (`bihimp`) (Section 3.1, line 96). -/
theorem toDual_symmDiff_eq_bihimp {B : Type u} [BooleanAlgebra B] (a b : B) :
    OrderDual.toDual (symmDiff a b) = bihimp (OrderDual.toDual a) (OrderDual.toDual b) :=
  toDual_symmDiff a b

/-- Characterization of `bihimp a b = ⊤` as equality `a = b` in any Boolean algebra. -/
private theorem bihimp_eq_top_iff {B : Type u} [BooleanAlgebra B] (a b : B) :
    bihimp a b = ⊤ ↔ a = b := by
  rw [← compl_eq_bot, compl_bihimp_eq_symmDiff, symmDiff_eq_bot]

/-- Unification of a system of `l` scalar Boolean equations `sᵢ = tᵢ` into `h = ⊤` via
`h = ⋀_{i=1}^l (sᵢ ⊙ tᵢ)` (Eq. 2b). -/
def unifyEqOne {B : Type u} [BooleanAlgebra B] {l : ℕ} (s t : Fin l → B) : B :=
  Finset.univ.inf (fun i ↦ bihimp (s i) (t i))

/-- Unification of a system of `l` scalar Boolean equations `sᵢ = tᵢ` into `r = ⊥` via
`r = ⋁_{i=1}^l (sᵢ ⊕ tᵢ)` (Eq. 3b). -/
def unifyEqZero {B : Type u} [BooleanAlgebra B] {l : ℕ} (s t : Fin l → B) : B :=
  Finset.univ.sup (fun i ↦ symmDiff (s i) (t i))

/-- De Morgan duality between Equations (2b) and (3b): `hᶜ = r`. -/
theorem compl_unifyEqOne_eq_unifyEqZero {B : Type u} [BooleanAlgebra B] {l : ℕ}
    (s t : Fin l → B) :
    (unifyEqOne s t)ᶜ = unifyEqZero s t := by
  unfold unifyEqOne unifyEqZero
  rw [compl_finset_inf]
  refine Finset.sup_congr rfl fun i _ ↦ compl_bihimp_eq_symmDiff (s i) (t i)

/-- De Morgan duality between Equations (3b) and (2b): `rᶜ = h`. -/
theorem compl_unifyEqZero_eq_unifyEqOne {B : Type u} [BooleanAlgebra B] {l : ℕ}
    (s t : Fin l → B) :
    (unifyEqZero s t)ᶜ = unifyEqOne s t := by
  rw [← compl_unifyEqOne_eq_unifyEqZero, compl_compl]

/-- A vector system `s = t` (Eqs. 1a–1b) is equivalent to the single Boolean equation
`unifyEqOne s t = ⊤` (Eqs. 2a–2b) in any Boolean algebra. -/
theorem unifyEqOne_eq_top_iff {B : Type u} [BooleanAlgebra B] {l : ℕ} (s t : Fin l → B) :
    unifyEqOne s t = ⊤ ↔ s = t := by
  unfold unifyEqOne
  rw [Finset.inf_eq_top_iff]
  constructor
  · intro h
    ext i
    exact (bihimp_eq_top_iff (s i) (t i)).mp (h i (Finset.mem_univ i))
  · rintro rfl i _
    exact (bihimp_eq_top_iff (s i) (s i)).mpr rfl

/-- A vector system `s = t` (Eqs. 1a–1b) is equivalent to the single Boolean equation
`unifyEqZero s t = ⊥` (Eqs. 3a–3b) in any Boolean algebra. -/
theorem unifyEqZero_eq_bot_iff {B : Type u} [BooleanAlgebra B] {l : ℕ} (s t : Fin l → B) :
    unifyEqZero s t = ⊥ ↔ s = t := by
  rw [← compl_unifyEqOne_eq_unifyEqZero, compl_eq_bot, unifyEqOne_eq_top_iff]

/-- Finite conjunction of Boolean functions is a Boolean function. -/
theorem isBooleanFunc_finset_inf {B : Type u} [BooleanAlgebra B] {n : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → (Fin n → B) → B) (hf : ∀ i ∈ s, IsBooleanFunc (f i)) :
    IsBooleanFunc (fun Z ↦ s.inf (fun i ↦ f i Z)) := by
  classical
  induction s using Finset.induction with
  | empty =>
      simpa using isBooleanFunc_const (B := B) (n := n) ⊤
  | @insert i s hi ih =>
      have h1 : IsBooleanFunc (f i) := hf i (Finset.mem_insert_self i s)
      have h2 : IsBooleanFunc (fun Z ↦ s.inf (fun j ↦ f j Z)) :=
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      simpa only [Finset.inf_insert] using h1.inf h2

/-- Finite disjunction of Boolean functions is a Boolean function. -/
theorem isBooleanFunc_finset_sup {B : Type u} [BooleanAlgebra B] {n : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → (Fin n → B) → B) (hf : ∀ i ∈ s, IsBooleanFunc (f i)) :
    IsBooleanFunc (fun Z ↦ s.sup (fun i ↦ f i Z)) := by
  classical
  induction s using Finset.induction with
  | empty =>
      simpa using isBooleanFunc_const (B := B) (n := n) ⊥
  | @insert i s hi ih =>
      have h1 : IsBooleanFunc (f i) := hf i (Finset.mem_insert_self i s)
      have h2 : IsBooleanFunc (fun Z ↦ s.sup (fun j ↦ f j Z)) :=
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      simpa only [Finset.sup_insert] using h1.sup h2

/-- Unifying Boolean functions via `unifyEqOne` preserves `IsBooleanFunc`. -/
theorem unifyEqOne_isBooleanFunc {B : Type u} [BooleanAlgebra B] {n l : ℕ}
    (s t : Fin l → (Fin n → B) → B)
    (hs : ∀ i, IsBooleanFunc (s i)) (ht : ∀ i, IsBooleanFunc (t i)) :
    IsBooleanFunc (fun Z ↦ unifyEqOne (fun i ↦ s i Z) (fun i ↦ t i Z)) := by
  unfold unifyEqOne
  exact isBooleanFunc_finset_inf Finset.univ (fun i Z ↦ bihimp (s i Z) (t i Z))
    fun i _ ↦ (hs i).bihimp (ht i)

/-- Unifying Boolean functions via `unifyEqZero` preserves `IsBooleanFunc`. -/
theorem unifyEqZero_isBooleanFunc {B : Type u} [BooleanAlgebra B] {n l : ℕ}
    (s t : Fin l → (Fin n → B) → B)
    (hs : ∀ i, IsBooleanFunc (s i)) (ht : ∀ i, IsBooleanFunc (t i)) :
    IsBooleanFunc (fun Z ↦ unifyEqZero (fun i ↦ s i Z) (fun i ↦ t i Z)) := by
  unfold unifyEqZero
  exact isBooleanFunc_finset_sup Finset.univ (fun i Z ↦ symmDiff (s i Z) (t i Z))
    fun i _ ↦ (hs i).symmDiff (ht i)

/-! ### Section 3.2: Suppression of variables (Eqs. 4–5, Brown 2011 and dual) -/

/-- Resultant of suppressing `m` variables from a zero-form Boolean equation `r(Y) = ⊥`:
`⋁_{A ∈ {0,1}ᵐ} r(A)` (Eq. 4b). -/
def suppressZero {B : Type u} [BooleanAlgebra B] {m : ℕ} (r : (Fin m → B) → B) : B :=
  Finset.univ.sup (fun A : BitString m ↦ r (ofBitString A))

/-- Resultant of suppressing `m` variables from a one-form Boolean equation `h(Y) = ⊤`:
`⋀_{A ∈ {0,1}ᵐ} h(A)` (Eq. 5b). -/
def suppressOne {B : Type u} [BooleanAlgebra B] {m : ℕ} (h : (Fin m → B) → B) : B :=
  Finset.univ.inf (fun A : BitString m ↦ h (ofBitString A))

/-- De Morgan duality between Equations (4b) and (5b). -/
theorem compl_suppressOne_eq_suppressZero {B : Type u} [BooleanAlgebra B] {m : ℕ}
    (h : (Fin m → B) → B) :
    (suppressOne h)ᶜ = suppressZero (fun Y ↦ (h Y)ᶜ) := by
  unfold suppressOne suppressZero
  exact compl_finset_inf Finset.univ (fun A : BitString m ↦ h (ofBitString A))

/-- De Morgan duality between Equations (5b) and (4b). -/
theorem compl_suppressZero_eq_suppressOne {B : Type u} [BooleanAlgebra B] {m : ℕ}
    (r : (Fin m → B) → B) :
    (suppressZero r)ᶜ = suppressOne (fun Y ↦ (r Y)ᶜ) := by
  unfold suppressZero suppressOne
  exact compl_finset_sup Finset.univ (fun A : BitString m ↦ r (ofBitString A))

/-- Brown (2011) variable suppression theorem (Eqs. 4a–4b) in any Boolean algebra:
for a Boolean function `r : Bᵐ → B`, `⋁_{A ∈ {0,1}ᵐ} r(A) = ⊥` iff `r(Y) = ⊥` for all `Y ∈ Bᵐ`. -/
theorem suppressZero_eq_bot_iff {B : Type u} [BooleanAlgebra B] {m : ℕ}
    {r : (Fin m → B) → B} (hr : IsBooleanFunc r) :
    suppressZero r = ⊥ ↔ ∀ Y : Fin m → B, r Y = ⊥ := by
  unfold suppressZero
  rw [Finset.sup_eq_bot_iff]
  constructor
  · intro h Y
    rw [hr.eq_mcf Y]
    exact mcf_eq_bot_of_forall (fun A ↦ h A (Finset.mem_univ A)) Y
  · intro h A _
    exact h (ofBitString A)

/-- Dual variable suppression theorem (Eqs. 5a–5b) in any Boolean algebra:
for a Boolean function `h : Bᵐ → B`, `⋀_{A ∈ {0,1}ᵐ} h(A) = ⊤` iff `h(Y) = ⊤` for all `Y ∈ Bᵐ`. -/
theorem suppressOne_eq_top_iff {B : Type u} [BooleanAlgebra B] {m : ℕ}
    {h : (Fin m → B) → B} (hh : IsBooleanFunc h) :
    suppressOne h = ⊤ ↔ ∀ Y : Fin m → B, h Y = ⊤ := by
  rw [← compl_eq_bot, compl_suppressOne_eq_suppressZero,
    suppressZero_eq_bot_iff hh.compl]
  refine forall_congr' fun Y ↦ ?_
  exact compl_eq_bot

/-- Derived two-valued equation `f(X, Z) = ⋁_{A ∈ {0,1}ᵐ} r(X, A, Z)` after suppressing `Y`
(Eq. 4b). -/
noncomputable def derivedZero {k m n : ℕ} (r₀ : BitString k → BitString m → BitString n → Bool)
    (x : BitString k) (z : BitString n) : Bool :=
  Finset.univ.sup (fun A : BitString m ↦ r₀ x A z)

/-- Derived two-valued equation `g(X, Z) = ⋀_{A ∈ {0,1}ᵐ} h(X, A, Z)` after suppressing `Y`
(Eq. 5b). -/
noncomputable def derivedOne {k m n : ℕ} (h₀ : BitString k → BitString m → BitString n → Bool)
    (x : BitString k) (z : BitString n) : Bool :=
  Finset.univ.inf (fun A : BitString m ↦ h₀ x A z)

/-- Lift a two-valued parent function `h₀(X, Y, Z)` to a big Boolean function over `FB(X, Y)`. -/
def liftXY {k m n : ℕ} (h₀ : BitString k → BitString m → BitString n → Bool)
    (Z : Fin n → FreeBoolAlg (k + m)) : FreeBoolAlg (k + m) :=
  fun xy ↦ h₀ (fun i ↦ xy (Fin.castAdd m i)) (fun j ↦ xy (Fin.natAdd k j)) (fun u ↦ Z u xy)

/-- Embed a candidate solution `Z ∈ FB(X)ⁿ` into `FB(X, Y)ⁿ` as a `Y`-independent tuple. -/
def embedIndepY {k m n : ℕ} (Z : Fin n → FreeBoolAlg k) : Fin n → FreeBoolAlg (k + m) :=
  fun u xy ↦ Z u (fun i ↦ xy (Fin.castAdd m i))

/-- Brown (2011) variable suppression over free Boolean algebras (Eqs. 4a–4b): the solutions of
the derived equation `f(X, Z) = 0` over `FB(X)` are precisely the `Y`-independent solutions of
the parent equation `r(X, Y, Z) = 0` over `FB(X, Y)`. -/
theorem suppressZero_freeBoolAlg_iff {k m n : ℕ}
    (r₀ : BitString k → BitString m → BitString n → Bool) (Z : Fin n → FreeBoolAlg k) :
    liftToFreeBoolAlg (derivedZero r₀) Z = ⊥ ↔ liftXY r₀ (embedIndepY Z) = ⊥ := by
  constructor
  · intro h
    ext xy
    let x : BitString k := fun i ↦ xy (Fin.castAdd m i)
    let y : BitString m := fun j ↦ xy (Fin.natAdd k j)
    have hx : (Finset.univ.sup fun A : BitString m ↦ r₀ x A (fun u ↦ Z u x)) = ⊥ := by
      have := congr_fun h x
      simpa only [liftToFreeBoolAlg_apply, derivedZero, Pi.bot_apply] using this
    rw [Finset.sup_eq_bot_iff] at hx
    exact hx y (Finset.mem_univ y)
  · intro h
    ext x
    rw [liftToFreeBoolAlg_apply, Pi.bot_apply]
    unfold derivedZero
    rw [Finset.sup_eq_bot_iff]
    intro A _
    have hxy := congr_fun h (Fin.append x A)
    have hcast : (fun i : Fin k ↦ Fin.append x A (Fin.castAdd m i)) = x := by
      ext i
      exact Fin.append_left x A i
    have hnat : (fun j : Fin m ↦ Fin.append x A (Fin.natAdd k j)) = A := by
      ext j
      exact Fin.append_right x A j
    simpa only [liftXY, embedIndepY, hcast, hnat, Pi.bot_apply] using hxy

/-- Dual variable suppression over free Boolean algebras (Eqs. 5a–5b): the solutions of the
derived equation `g(X, Z) = 1` over `FB(X)` are precisely the `Y`-independent solutions of the
parent equation `h(X, Y, Z) = 1` over `FB(X, Y)`. -/
theorem suppressOne_freeBoolAlg_iff {k m n : ℕ}
    (h₀ : BitString k → BitString m → BitString n → Bool) (Z : Fin n → FreeBoolAlg k) :
    liftToFreeBoolAlg (derivedOne h₀) Z = ⊤ ↔ liftXY h₀ (embedIndepY Z) = ⊤ := by
  constructor
  · intro h
    ext xy
    let x : BitString k := fun i ↦ xy (Fin.castAdd m i)
    let y : BitString m := fun j ↦ xy (Fin.natAdd k j)
    have hx : (Finset.univ.inf fun A : BitString m ↦ h₀ x A (fun u ↦ Z u x)) = ⊤ := by
      have := congr_fun h x
      simpa only [liftToFreeBoolAlg_apply, derivedOne, Pi.top_apply] using this
    rw [Finset.inf_eq_top_iff] at hx
    exact hx y (Finset.mem_univ y)
  · intro h
    ext x
    rw [liftToFreeBoolAlg_apply, Pi.top_apply]
    unfold derivedOne
    rw [Finset.inf_eq_top_iff]
    intro A _
    have hxy := congr_fun h (Fin.append x A)
    have hcast : (fun i : Fin k ↦ Fin.append x A (Fin.castAdd m i)) = x := by
      ext i
      exact Fin.append_left x A i
    have hnat : (fun j : Fin m ↦ Fin.append x A (Fin.natAdd k j)) = A := by
      ext j
      exact Fin.append_right x A j
    simpa only [liftXY, embedIndepY, hcast, hnat, Pi.top_apply] using hxy

/-! ### Section 2: Jevons's inverse problem and Ledley's digital circuit design problems -/

/-- Jevons's inverse problem of logic (Section 2, line 36): given a forward switching map
`Z₀ : B₂ᵏ → B₂ⁿ`, a tuple `X ∈ FB(Z)ᵏ` is a right-inverse (`∀ z, Z₀ (X z) = z`) iff it solves
the big Boolean equation `g(Z; X) = ⊤` over `FB(Z)` with `g₀ z x = unifyEqOne (Z₀ x) z`. -/
theorem jevons_inverse_iff {k n : ℕ} (Z₀ : BitString k → BitString n)
    (X : Fin k → FreeBoolAlg n) :
    (∀ z : BitString n, Z₀ (fun i ↦ X i z) = z) ↔
      liftToFreeBoolAlg (fun z x ↦ unifyEqOne (Z₀ x) z) X = ⊤ := by
  constructor
  · intro h
    ext z
    rw [liftToFreeBoolAlg_apply, Pi.top_apply]
    exact (unifyEqOne_eq_top_iff _ _).mpr (h z)
  · intro h z
    have hz : unifyEqOne (Z₀ (fun i ↦ X i z)) z = ⊤ := by
      simpa only [liftToFreeBoolAlg_apply, Pi.top_apply] using congr_fun h z
    exact (unifyEqOne_eq_top_iff _ _).mp hz

/-- Ledley's Type-1 elementary problem (Section 2, line 43): given `Z(X)` and `s(Y, Z)`, the
overall output `t(X, Y)` is uniquely determined by direct substitution. -/
theorem ledley_type1_unique {k m n l : ℕ}
    (Z : BitString k → BitString n) (s : BitString m → BitString n → BitString l) :
    ∃! t : BitString k → BitString m → BitString l, ∀ x y, s y (Z x) = t x y :=
  ⟨fun x y ↦ s y (Z x), fun _ _ ↦ rfl, fun _ ht ↦ funext fun x ↦ funext fun y ↦ (ht x y).symm⟩

/-- Ledley's Type-2 elementary problem (Section 2, line 44): given `Z(X)` and `t(X, Y)`, a
subnetwork `s(Y, Z)` with `s(Y, Z(X)) = t(X, Y)` exists iff `t(X, Y)` respects the fibers of
`Z(X)`. -/
theorem ledley_type2_exists_iff {k m n l : ℕ}
    (Z : BitString k → BitString n) (t : BitString k → BitString m → BitString l) :
    (∃ s : BitString m → BitString n → BitString l, ∀ x y, s y (Z x) = t x y) ↔
      ∀ x₁ x₂ y, Z x₁ = Z x₂ → t x₁ y = t x₂ y := by
  classical
  constructor
  · rintro ⟨s, hs⟩ x₁ x₂ y hZ
    rw [← hs x₁ y, ← hs x₂ y, hZ]
  · intro hcompat
    refine ⟨fun y z ↦ if h : ∃ x, Z x = z then t (Classical.choose h) y else fun _ ↦ false, ?_⟩
    intro x y
    have hex : ∃ x', Z x' = Z x := ⟨x, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact hcompat (Classical.choose hex) x y (Classical.choose_spec hex)

/-- Ledley's Type-3 elementary problem (Section 2, line 45 & Section 3.1–3.2): given `s(Y, Z)`
and `t(X, Y)`, finding subnetwork `Z(X) ∈ FB(X)ⁿ` such that `s(Y, Z(X)) = t(X, Y)` for all
`X, Y` is equivalent to solving the suppressed big Boolean equation `g(X; Z) = ⊤` over `FB(X)`. -/
theorem ledley_type3_iff_suppressed_eq {k m n l : ℕ}
    (s : BitString m → BitString n → BitString l)
    (t : BitString k → BitString m → BitString l)
    (Z : Fin n → FreeBoolAlg k) :
    (∀ x y, s y (fun j ↦ Z j x) = t x y) ↔
      liftToFreeBoolAlg
        (derivedOne (fun x y z ↦ unifyEqOne (s y z) (t x y))) Z = ⊤ := by
  rw [suppressOne_freeBoolAlg_iff]
  constructor
  · intro h
    ext xy
    change unifyEqOne (s (fun j ↦ xy (Fin.natAdd k j))
      (fun u ↦ Z u (fun i ↦ xy (Fin.castAdd m i))))
      (t (fun i ↦ xy (Fin.castAdd m i)) (fun j ↦ xy (Fin.natAdd k j))) = ⊤
    exact (unifyEqOne_eq_top_iff _ _).mpr (h _ _)
  · intro h x y
    have hxy := congr_fun h (Fin.append x y)
    have hcast : (fun i : Fin k ↦ Fin.append x y (Fin.castAdd m i)) = x := by
      ext i
      exact Fin.append_left x y i
    have hnat : (fun j : Fin m ↦ Fin.append x y (Fin.natAdd k j)) = y := by
      ext j
      exact Fin.append_right x y j
    have heq : unifyEqOne (s y (fun j ↦ Z j x)) (t x y) = ⊤ := by
      simpa only [liftXY, embedIndepY, hcast, hnat, Pi.top_apply] using hxy
    exact (unifyEqOne_eq_top_iff _ _).mp heq

/-- Brown's generalized ("sneaky translator") Type-3 problem (Section 2, line 46): with the sneaky
path `s(X, Y, Z)` replacing `s(Y, Z)`, finding `Z(X) ∈ FB(X)ⁿ` with `s(X, Y, Z(X)) = t(X, Y)` is
equivalent to solving the suppressed big Boolean equation over `FB(X)`. -/
theorem ledley_type3_sneaky_iff {k m n l : ℕ}
    (s : BitString k → BitString m → BitString n → BitString l)
    (t : BitString k → BitString m → BitString l)
    (Z : Fin n → FreeBoolAlg k) :
    (∀ x y, s x y (fun j ↦ Z j x) = t x y) ↔
      liftToFreeBoolAlg
        (derivedOne (fun x y z ↦ unifyEqOne (s x y z) (t x y))) Z = ⊤ := by
  rw [suppressOne_freeBoolAlg_iff]
  constructor
  · intro h
    ext xy
    change unifyEqOne (s (fun i ↦ xy (Fin.castAdd m i)) (fun j ↦ xy (Fin.natAdd k j))
      (fun u ↦ Z u (fun i ↦ xy (Fin.castAdd m i))))
      (t (fun i ↦ xy (Fin.castAdd m i)) (fun j ↦ xy (Fin.natAdd k j))) = ⊤
    exact (unifyEqOne_eq_top_iff _ _).mpr (h _ _)
  · intro h x y
    have hxy := congr_fun h (Fin.append x y)
    have hcast : (fun i : Fin k ↦ Fin.append x y (Fin.castAdd m i)) = x := by
      ext i
      exact Fin.append_left x y i
    have hnat : (fun j : Fin m ↦ Fin.append x y (Fin.natAdd k j)) = y := by
      ext j
      exact Fin.append_right x y j
    have heq : unifyEqOne (s x y (fun j ↦ Z j x)) (t x y) = ⊤ := by
      simpa only [liftXY, embedIndepY, hcast, hnat, Pi.top_apply] using hxy
    exact (unifyEqOne_eq_top_iff _ _).mp heq

/-! ### Section 4: VEKM partial expansion (`2ⁿ` representations) and map folding -/

/-- Patching a subset `M ⊆ Fin n` of map variables with Boolean constants `A : M → Bool` while
keeping entered variables in `Mᶜ` as `Z` (Section 4). -/
def patchVars {B : Type u} [LE B] [BoundedOrder B] {n : ℕ}
    (M : Finset (Fin n)) (A : M → Bool) (Z : Fin n → B) : Fin n → B :=
  fun j ↦ if hj : j ∈ M then ofBool (A ⟨j, hj⟩) else Z j

/-- Partial minterm over the subset `M ⊆ Fin n` of map variables. -/
def partialMinterm {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (M : Finset (Fin n)) (Z : Fin n → B) (A : M → Bool) : B :=
  M.attach.inf (fun j ↦ literal (Z j.val) (A j))

/-- A Boolean function of `n` variables admits `2ⁿ` VEKM partitions into map and entered
variables (Section 4, line 323). -/
theorem card_vekm_partitions (n : ℕ) : Fintype.card (Finset (Fin n)) = 2 ^ n := by
  simp

private theorem minterm_eq_partial_inf_compl {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (M : Finset (Fin n)) (Z : Fin n → B) (A : BitString n) :
    minterm Z A =
      partialMinterm M Z (fun j ↦ A j.val) ⊓
      Mᶜ.inf (fun j ↦ literal (Z j) (A j)) := by
  rw [minterm_split M]
  congr 1
  unfold partialMinterm
  rw [← Finset.inf_attach]

/-- Variable-Entered Karnaugh Map (VEKM) expansion theorem (Section 4, line 323): for every
choice of map variables `M ⊆ Fin n`, any Boolean function `g : Bⁿ → B` expands over the cells
`A : M → Bool` of its VEKM with entered-variable subfunctions `g (patchVars M A Z)`. -/
theorem vekm_expansion {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (M : Finset (Fin n)) {g : (Fin n → B) → B} (hg : IsBooleanFunc g) (Z : Fin n → B) :
    g Z = Finset.univ.sup (fun A : M → Bool ↦ g (patchVars M A Z) ⊓ partialMinterm M Z A) := by
  rw [hg.eq_mcf Z]
  apply le_antisymm
  · rw [mcf_le_iff]
    intro A
    let AM : M → Bool := fun j ↦ A j.val
    have hcell : g (ofBitString A) ⊓ minterm Z A ≤
        g (patchVars M AM Z) ⊓ partialMinterm M Z AM := by
      rw [hg.eq_mcf (patchVars M AM Z)]
      have hmin_patch : minterm (patchVars M AM Z) A = Mᶜ.inf (fun j ↦ literal (Z j) (A j)) := by
        rw [minterm_eq_partial_inf_compl M]
        have h1 : partialMinterm M (patchVars M AM Z) (fun j ↦ A j.val) = ⊤ := by
          unfold partialMinterm
          rw [Finset.inf_eq_top_iff]
          intro j _
          simp [patchVars, AM, j.prop]
        have h2 : Mᶜ.inf (fun j ↦ literal (patchVars M AM Z j) (A j)) =
            Mᶜ.inf (fun j ↦ literal (Z j) (A j)) := by
          refine Finset.inf_congr rfl fun j hj ↦ ?_
          have hnot : j ∉ M := Finset.mem_compl.mp hj
          simp [patchVars, hnot]
        rw [h1, top_inf_eq, h2]
      have hle_mcf : g (ofBitString A) ⊓ minterm (patchVars M AM Z) A ≤
          mcf (fun A' ↦ g (ofBitString A')) (patchVars M AM Z) :=
        le_mcf (fun A' ↦ g (ofBitString A')) (patchVars M AM Z) A
      rw [minterm_eq_partial_inf_compl M, ← hmin_patch]
      calc
        g (ofBitString A) ⊓ (partialMinterm M Z AM ⊓ minterm (patchVars M AM Z) A)
            = (g (ofBitString A) ⊓ minterm (patchVars M AM Z) A) ⊓ partialMinterm M Z AM := by
                ac_rfl
        _ ≤ _ := inf_le_inf_right _ hle_mcf
    exact hcell.trans (Finset.le_sup
      (f := fun A' : M → Bool ↦ g (patchVars M A' Z) ⊓ partialMinterm M Z A')
      (Finset.mem_univ AM))
  · refine Finset.sup_le fun AM _ ↦ ?_
    rw [hg.eq_mcf (patchVars M AM Z), inf_comm, inf_mcf_left]
    refine Finset.sup_le fun A _ ↦ ?_
    by_cases hagree : ∀ j : M, A j.val = AM j
    · have hmin_eq : partialMinterm M Z AM ⊓ minterm (patchVars M AM Z) A = minterm Z A := by
        rw [minterm_eq_partial_inf_compl M (patchVars M AM Z) A]
        have h1 : partialMinterm M (patchVars M AM Z) (fun j ↦ A j.val) = ⊤ := by
          unfold partialMinterm
          rw [Finset.inf_eq_top_iff]
          intro j _
          simp [patchVars, j.prop, hagree j]
        have h2 : Mᶜ.inf (fun j ↦ literal (patchVars M AM Z j) (A j)) =
            Mᶜ.inf (fun j ↦ literal (Z j) (A j)) := by
          refine Finset.inf_congr rfl fun j hj ↦ ?_
          have hnot : j ∉ M := Finset.mem_compl.mp hj
          simp [patchVars, hnot]
        have h3 : (fun j : M ↦ A j.val) = AM := funext hagree
        rw [h1, top_inf_eq, h2, minterm_eq_partial_inf_compl M Z A, h3]
      calc
        partialMinterm M Z AM ⊓ (g (ofBitString A) ⊓ minterm (patchVars M AM Z) A)
            = g (ofBitString A) ⊓ (partialMinterm M Z AM ⊓ minterm (patchVars M AM Z) A) := by
                ac_rfl
        _ = g (ofBitString A) ⊓ minterm Z A := by rw [hmin_eq]
        _ ≤ mcf (fun A' ↦ g (ofBitString A')) Z := le_mcf (fun A' ↦ g (ofBitString A')) Z A
    · push Not at hagree
      obtain ⟨j, hj⟩ := hagree
      have hbot : minterm (patchVars M AM Z) A = ⊥ := by
        refine le_bot_iff.mp ?_
        have hle := minterm_le_literal (patchVars M AM Z) A j.val
        have hval : patchVars M AM Z j.val = ofBool (AM j) := by
          simp [patchVars, j.prop]
        rw [hval, literal_ofBool] at hle
        have hbeq : (AM j == A j.val) = false := by
          cases h1 : AM j <;> cases h2 : A j.val <;> simp_all
        simpa [hbeq] using hle
      rw [hbot, inf_bot_eq, inf_bot_eq]
      exact bot_le

/-- The purely algebraic extreme (`M = ∅`) of the VEKM expansion recovers `g Z` directly
(Section 4, line 323). -/
theorem vekm_empty_eq {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (g : (Fin n → B) → B) (Z : Fin n → B) :
    Finset.univ.sup (fun A : (∅ : Finset (Fin n)) → Bool ↦
      g (patchVars ∅ A Z) ⊓ partialMinterm ∅ Z A) = g Z := by
  have hpart : ∀ A : (∅ : Finset (Fin n)) → Bool,
      patchVars ∅ A Z = Z ∧ partialMinterm ∅ Z A = ⊤ := by
    intro A
    refine ⟨?_, ?_⟩
    · ext j
      simp [patchVars]
    · simp [partialMinterm]
  have huniv : (Finset.univ : Finset ((∅ : Finset (Fin n)) → Bool)) =
      {fun j ↦ False.elim (Finset.notMem_empty j.val j.prop)} := by
    ext A
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext j
    exact False.elim (Finset.notMem_empty j.val j.prop)
  rw [huniv, Finset.sup_singleton, (hpart _).1, (hpart _).2, inf_top_eq]

/-- Map folding (join derivative / disjunctive elimination) along coordinate `j`:
`g(Zⱼ := ⊥) ⊔ g(Zⱼ := ⊤)` (Section 4, line 321). -/
def foldSup {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (g : (Fin n → B) → B) (j : Fin n) (Z : Fin n → B) : B :=
  g (Function.update Z j ⊥) ⊔ g (Function.update Z j ⊤)

/-- Map folding (meet derivative / conjunctive elimination) along coordinate `j`:
`g(Zⱼ := ⊥) ⊓ g(Zⱼ := ⊤)` (Section 4, line 321). -/
def foldInf {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (g : (Fin n → B) → B) (j : Fin n) (Z : Fin n → B) : B :=
  g (Function.update Z j ⊥) ⊓ g (Function.update Z j ⊤)

/-- Substituting a single Boolean constant `c` at coordinate `j` preserves `IsBooleanFunc`. -/
theorem IsBooleanFunc.fixCoord {B : Type u} [BooleanAlgebra B] {n : ℕ}
    {g : (Fin n → B) → B} (hg : IsBooleanFunc g) (j : Fin n) (c : Bool) :
    IsBooleanFunc (fun Z ↦ g (Function.update Z j (ofBool c))) := by
  rw [isBooleanFunc_iff]
  intro Z
  rw [hg.eq_mcf (Function.update Z j (ofBool c))]
  apply le_antisymm
  · rw [mcf_le_iff]
    intro A
    by_cases hAj : A j = c
    · have hupd_bit : Function.update (ofBitString (B := B) A) j (ofBool c) = ofBitString A := by
        ext i
        by_cases hij : i = j
        · subst hij
          simp [hAj]
        · simp [Function.update, hij]
      have hmin_le : minterm (Function.update Z j (ofBool c)) A ≤
          minterm Z A ⊔ minterm Z (Function.update A j (!c)) := by
        have hsplit : minterm (Function.update Z j (ofBool c)) A =
            (Finset.univ.erase j).inf (fun i ↦ literal (Z i) (A i)) := by
          rw [minterm_eq_literal_inf_erase _ _ j]
          have hhead : literal (Function.update Z j (ofBool c) j) (A j) = ⊤ := by
            simp [hAj]
          rw [hhead, top_inf_eq]
          refine Finset.inf_congr rfl fun i hi ↦ ?_
          have hne : i ≠ j := (Finset.mem_erase.mp hi).1
          simp [Function.update, hne]
        have h1 : minterm Z A =
            literal (Z j) c ⊓ (Finset.univ.erase j).inf (fun i ↦ literal (Z i) (A i)) := by
          rw [minterm_eq_literal_inf_erase _ _ j, hAj]
        have h2 : minterm Z (Function.update A j (!c)) =
            literal (Z j) (!c) ⊓ (Finset.univ.erase j).inf (fun i ↦ literal (Z i) (A i)) := by
          rw [minterm_eq_literal_inf_erase _ _ j]
          simp only [Function.update_self]
          congr 1
          refine Finset.inf_congr rfl fun i hi ↦ ?_
          have hne : i ≠ j := (Finset.mem_erase.mp hi).1
          simp [Function.update, hne]
        rw [hsplit, h1, h2, ← inf_sup_right]
        have htop : literal (Z j) c ⊔ literal (Z j) (!c) = ⊤ := by
          cases c <;> simp [sup_comm]
        rw [htop, top_inf_eq]
      have hupd_flip : Function.update (ofBitString (B := B) (Function.update A j (!c))) j
          (ofBool c) = ofBitString A := by
        ext i
        by_cases hij : i = j
        · subst hij
          simp [hAj]
        · simp [Function.update, hij]
      calc
        g (ofBitString A) ⊓ minterm (Function.update Z j (ofBool c)) A
            ≤ g (ofBitString A) ⊓ (minterm Z A ⊔ minterm Z (Function.update A j (!c))) :=
              inf_le_inf_left _ hmin_le
        _ = (g (ofBitString A) ⊓ minterm Z A) ⊔
            (g (ofBitString A) ⊓ minterm Z (Function.update A j (!c))) := inf_sup_left _ _ _
        _ ≤ mcf (fun A' ↦ g (Function.update (ofBitString A') j (ofBool c))) Z := by
              refine sup_le ?_ ?_
              · rw [← hupd_bit]
                exact le_mcf (fun A' ↦ g (Function.update (ofBitString A') j (ofBool c))) Z A
              · rw [← hupd_flip]
                exact le_mcf (fun A' ↦ g (Function.update (ofBitString A') j (ofBool c))) Z
                  (Function.update A j (!c))
    · have hbot : minterm (Function.update Z j (ofBool c)) A = ⊥ := by
        refine le_bot_iff.mp ?_
        have hle := minterm_le_literal (Function.update Z j (ofBool c)) A j
        simp only [Function.update_self, literal_ofBool] at hle
        have hbeq : (c == A j) = false := by
          cases hc : c <;> cases hA : A j <;> simp_all
        simpa [hbeq] using hle
      rw [hbot, inf_bot_eq]
      exact bot_le
  · rw [mcf_le_iff]
    intro A
    let A' : BitString n := Function.update A j c
    have hupd : Function.update (ofBitString (B := B) A) j (ofBool c) = ofBitString A' := by
      ext i
      by_cases hij : i = j
      · subst hij
        simp [A']
      · simp [Function.update, A', hij]
    have hmin_le : minterm Z A ≤ minterm (Function.update Z j (ofBool c)) A' := by
      rw [le_minterm_iff]
      intro i
      by_cases hij : i = j
      · subst hij
        simp [A']
      · simpa [Function.update, A', hij] using minterm_le_literal Z A i
    calc
      g (Function.update (ofBitString A) j (ofBool c)) ⊓ minterm Z A
          ≤ g (ofBitString A') ⊓ minterm (Function.update Z j (ofBool c)) A' := by
            rw [hupd]
            exact inf_le_inf_left _ hmin_le
      _ ≤ mcf (fun A'' ↦ g (ofBitString A'')) (Function.update Z j (ofBool c)) :=
          le_mcf (fun A'' ↦ g (ofBitString A'')) (Function.update Z j (ofBool c)) A'

/-- Map folding via disjunction (`foldSup`) preserves `IsBooleanFunc` (Section 4). -/
theorem foldSup_isBooleanFunc {B : Type u} [BooleanAlgebra B] {n : ℕ}
    {g : (Fin n → B) → B} (hg : IsBooleanFunc g) (j : Fin n) :
    IsBooleanFunc (foldSup g j) :=
  (hg.fixCoord j false).sup (hg.fixCoord j true)

/-- Map folding via conjunction (`foldInf`) preserves `IsBooleanFunc` (Section 4). -/
theorem foldInf_isBooleanFunc {B : Type u} [BooleanAlgebra B] {n : ℕ}
    {g : (Fin n → B) → B} (hg : IsBooleanFunc g) (j : Fin n) :
    IsBooleanFunc (foldInf g j) :=
  (hg.fixCoord j false).inf (hg.fixCoord j true)

end Papers.arxiv_2302_09118
