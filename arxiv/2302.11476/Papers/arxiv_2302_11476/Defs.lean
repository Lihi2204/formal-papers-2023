module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Jarosław Błasiok, "Matrix
   Multiplication and Number On the Forehead Communication", arXiv:2302.11476,
   https://arxiv.org/abs/2302.11476. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Indicator
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Lattice.Nat

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Combinatorial and Tensor Definitions

This module establishes the foundational combinatorial and algebraic definitions for the
formalization of Josh Alman and Jarosław Błasiok, *"Matrix Multiplication and Number On the
Forehead Communication"* (`arXiv:2302.11476`), covering Sections 1 and 2 (`math.tex:3-134`):

- Three-party promise number-in-hand problems (`PromiseProblem`) and their colored communication
  tensors (`PromiseProblem.commTensor`, `PromiseProblem.acceptTensor`), built on
  `Cslib.Tensor` and `Cslib.Tensor.indicatorThreeTensor`.
- Kronecker products (`PromiseProblem.kronecker`) and Kronecker powers
  (`PromiseProblem.kroneckerPow`), compatible with `Cslib.Tensor.tprod` and `Cslib.Tensor.tpow`.
- Permutations of identity tensors (`IsPermIdentity`), zeroing outs (`zeroOutSet`,
  `tensorZeroOut`, `IsTensorZeroingOut`), independent sets (`IsIndependentSet`), independence
  number (`indepNum`, `α`), zeroing-out subrank (`zeroOutSubrank`, `Q_zo`), proper colorings
  (`IsProperColoring`), and chromatic number (`chromaticNum`, `χ`).
- Injection and permutation problems (`IsInjectionProblem`, `IsPermutationProblem`), the cyclic
  matrix multiplication tensor (`mmSet`, `mmPromise`, `mmTensor`, bridged to `Cslib.Tensor.mm`),
  the lifting of 3-party NOF problems into promise-NIH problems (`nofLift`,
  `IsNOFPermutationProblem`), and group evaluation problems (`evalNOF`).
- Minimum tensor rank (`tensorRank`) built directly on `Cslib.Tensor.Rank`.

All declarations are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2302_11476

open Finset
open Cslib (Tensor)

/-! ### Promise Problems and Colored Tensors -/

/-- A three-party promise number-in-hand problem `(I, P)` over alphabets `A`, `B`, `C`,
equivalently a `{0, 1}`-valued colored tensor whose non-zero terms are `promise` and whose green
(accepting) terms are `accept ⊆ promise`. -/
@[ext]
structure PromiseProblem (A B C : Type*) where
  /-- Set of accepting instances (green terms). -/
  accept : Finset (A × B × C)
  /-- Set of allowed instances (the promise). -/
  promise : Finset (A × B × C)
  /-- Every accepting instance lies in the promise. -/
  accept_subset : accept ⊆ promise

namespace PromiseProblem

variable {A B C A₁ B₁ C₁ A₂ B₂ C₂ : Type*}

/-- View an ordinary `{0, 1}`-valued tensor `P` as a colored tensor in which every non-zero term
is green. -/
@[expose] def ofPromise (P : Finset (A × B × C)) : PromiseProblem A B C where
  accept := P
  promise := P
  accept_subset := Subset.rfl

@[simp] theorem ofPromise_accept (P : Finset (A × B × C)) :
    (ofPromise P).accept = P := by rfl

@[simp] theorem ofPromise_promise (P : Finset (A × B × C)) :
    (ofPromise P).promise = P := by rfl

/-- The promise tensor `T_P ∈ K^{A × B × C}` associated to a promise problem `(I, P)`. -/
@[expose] noncomputable def commTensor (K : Type*) [Zero K] [One K]
    (T : PromiseProblem A B C) : Tensor K A B C :=
  Tensor.indicatorThreeTensor K (T.promise : Set (A × B × C))

/-- The accepting-set tensor `T_I ∈ K^{A × B × C}` associated to a promise problem `(I, P)`. -/
@[expose] noncomputable def acceptTensor (K : Type*) [Zero K] [One K]
    (T : PromiseProblem A B C) : Tensor K A B C :=
  Tensor.indicatorThreeTensor K (T.accept : Set (A × B × C))

/-- Pointwise evaluation of `T.commTensor K`: `1` on `T.promise` and `0` outside. -/
theorem commTensor_apply_eq_ite (K : Type*) [Zero K] [One K] (T : PromiseProblem A B C)
    (a : A) (b : B) (c : C) [Decidable ((a, b, c) ∈ T.promise)] :
    T.commTensor K a b c = if (a, b, c) ∈ T.promise then 1 else 0 := by
  classical
  simp only [commTensor, Tensor.indicatorThreeTensor_apply, mem_coe]

/-- Pointwise evaluation of `T.acceptTensor K`: `1` on `T.accept` and `0` outside. -/
theorem acceptTensor_apply_eq_ite (K : Type*) [Zero K] [One K] (T : PromiseProblem A B C)
    (a : A) (b : B) (c : C) [Decidable ((a, b, c) ∈ T.accept)] :
    T.acceptTensor K a b c = if (a, b, c) ∈ T.accept then 1 else 0 := by
  classical
  simp only [acceptTensor, Tensor.indicatorThreeTensor_apply, mem_coe]

/-- If `T.promise = P`, then `T.commTensor K` is the indicator tensor of `P`. -/
theorem commTensor_eq_indicatorThreeTensor_of_eq (K : Type*) [Zero K] [One K]
    {T : PromiseProblem A B C} {P : Finset (A × B × C)} (h : T.promise = P) :
    T.commTensor K = Tensor.indicatorThreeTensor K (P : Set (A × B × C)) := by
  rw [commTensor, h]

/-- The coordinatewise Kronecker product of two finite subsets of triples. -/
def kroneckerFinset (S₁ : Finset (A₁ × B₁ × C₁)) (S₂ : Finset (A₂ × B₂ × C₂)) :
    Finset ((A₁ × A₂) × (B₁ × B₂) × (C₁ × C₂)) :=
  (S₁ ×ˢ S₂).map
    ⟨fun p => ((p.1.1, p.2.1), (p.1.2.1, p.2.2.1), (p.1.2.2, p.2.2.2)), by
      rintro ⟨⟨a₁, b₁, c₁⟩, ⟨a₂, b₂, c₂⟩⟩ ⟨⟨a₁', b₁', c₁'⟩, ⟨a₂', b₂', c₂'⟩⟩ h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      rfl⟩

@[simp] theorem mem_kroneckerFinset {S₁ : Finset (A₁ × B₁ × C₁)} {S₂ : Finset (A₂ × B₂ × C₂)}
    {a : A₁ × A₂} {b : B₁ × B₂} {c : C₁ × C₂} :
    (a, b, c) ∈ kroneckerFinset S₁ S₂ ↔
      (a.1, b.1, c.1) ∈ S₁ ∧ (a.2, b.2, c.2) ∈ S₂ := by
  simp only [kroneckerFinset, Finset.mem_map, mem_product, Prod.exists]
  constructor
  · rintro ⟨a₁, b₁, c₁, a₂, b₂, c₂, ⟨h₁, h₂⟩, hEq⟩
    cases hEq
    exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨a.1, b.1, c.1, a.2, b.2, c.2, ⟨h₁, h₂⟩, rfl⟩

@[simp] theorem card_kroneckerFinset (S₁ : Finset (A₁ × B₁ × C₁))
    (S₂ : Finset (A₂ × B₂ × C₂)) :
    (kroneckerFinset S₁ S₂).card = S₁.card * S₂.card := by
  rw [kroneckerFinset, card_map, card_product]

/-- The Kronecker product `(I₁, P₁) ⊗ (I₂, P₂)` of two colored tensors / promise problems. -/
def kronecker (T₁ : PromiseProblem A₁ B₁ C₁) (T₂ : PromiseProblem A₂ B₂ C₂) :
    PromiseProblem (A₁ × A₂) (B₁ × B₂) (C₁ × C₂) where
  accept := kroneckerFinset T₁.accept T₂.accept
  promise := kroneckerFinset T₁.promise T₂.promise
  accept_subset := by
    intro ⟨a, b, c⟩ h
    rw [mem_kroneckerFinset] at h ⊢
    exact ⟨T₁.accept_subset h.1, T₂.accept_subset h.2⟩

@[simp] theorem kronecker_accept (T₁ : PromiseProblem A₁ B₁ C₁) (T₂ : PromiseProblem A₂ B₂ C₂) :
    (T₁.kronecker T₂).accept = kroneckerFinset T₁.accept T₂.accept := by rfl

@[simp] theorem kronecker_promise (T₁ : PromiseProblem A₁ B₁ C₁) (T₂ : PromiseProblem A₂ B₂ C₂) :
    (T₁.kronecker T₂).promise = kroneckerFinset T₁.promise T₂.promise := by rfl

/-- The communication tensor of a Kronecker product is the tensor product `Cslib.Tensor.tprod`. -/
theorem commTensor_kronecker (K : Type*) [MulZeroOneClass K]
    (T₁ : PromiseProblem A₁ B₁ C₁) (T₂ : PromiseProblem A₂ B₂ C₂) :
    (T₁.kronecker T₂).commTensor K = Tensor.tprod (T₁.commTensor K) (T₂.commTensor K) := by
  classical
  funext a b c
  simp only [commTensor, Tensor.tprod_apply, Tensor.indicatorThreeTensor_apply, mem_coe,
    kronecker_promise, mem_kroneckerFinset]
  by_cases h₁ : (a.1, b.1, c.1) ∈ T₁.promise <;>
    by_cases h₂ : (a.2, b.2, c.2) ∈ T₂.promise <;> simp [h₁, h₂]

/-- The `n`-th Kronecker power of a finite set of triples over finite alphabets. -/
noncomputable def kroneckerPowFinset [Fintype A] [Fintype B] [Fintype C]
    (n : ℕ) (S : Finset (A × B × C)) :
    Finset ((Fin n → A) × (Fin n → B) × (Fin n → C)) := by
  classical
  exact Finset.univ.filter fun t => ∀ i : Fin n, (t.1 i, t.2.1 i, t.2.2 i) ∈ S

@[simp] theorem mem_kroneckerPowFinset [Fintype A] [Fintype B] [Fintype C]
    {n : ℕ} {S : Finset (A × B × C)} {a : Fin n → A} {b : Fin n → B} {c : Fin n → C} :
    (a, b, c) ∈ kroneckerPowFinset n S ↔ ∀ i : Fin n, (a i, b i, c i) ∈ S := by
  classical
  simp [kroneckerPowFinset]

@[simp] theorem card_kroneckerPowFinset [Fintype A] [Fintype B] [Fintype C]
    (n : ℕ) (S : Finset (A × B × C)) :
    (kroneckerPowFinset n S).card = S.card ^ n := by
  classical
  let e : ((Fin n → A) × (Fin n → B) × (Fin n → C)) ≃ (Fin n → A × B × C) :=
    { toFun := fun t i => (t.1 i, t.2.1 i, t.2.2 i)
      invFun := fun f => (fun i => (f i).1, fun i => (f i).2.1, fun i => (f i).2.2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun _ => rfl }
  have hcard : (kroneckerPowFinset n S).card = (Fintype.piFinset fun _ : Fin n => S).card := by
    refine Finset.card_bij (fun t _ => e t) (fun t ht => ?_)
      (fun _ _ _ _ h => e.injective h) (fun f hf => ?_)
    · rw [Fintype.mem_piFinset]
      intro i
      exact (mem_kroneckerPowFinset.mp ht) i
    · refine ⟨e.symm f, ?_, e.apply_symm_apply f⟩
      rw [mem_kroneckerPowFinset]
      intro i
      exact (Fintype.mem_piFinset.mp hf) i
  rw [hcard, Fintype.card_piFinset_const]

/-- The `n`-th Kronecker power `(I, P)^{\otimes n}` of a promise problem over finite alphabets. -/
noncomputable def kroneckerPow [Fintype A] [Fintype B] [Fintype C]
    (n : ℕ) (T : PromiseProblem A B C) :
    PromiseProblem (Fin n → A) (Fin n → B) (Fin n → C) where
  accept := kroneckerPowFinset n T.accept
  promise := kroneckerPowFinset n T.promise
  accept_subset := by
    intro ⟨a, b, c⟩ h
    rw [mem_kroneckerPowFinset] at h ⊢
    exact fun i => T.accept_subset (h i)

@[simp] theorem kroneckerPow_accept [Fintype A] [Fintype B] [Fintype C]
    (n : ℕ) (T : PromiseProblem A B C) :
    (T.kroneckerPow n).accept = kroneckerPowFinset n T.accept := by rfl

@[simp] theorem kroneckerPow_promise [Fintype A] [Fintype B] [Fintype C]
    (n : ℕ) (T : PromiseProblem A B C) :
    (T.kroneckerPow n).promise = kroneckerPowFinset n T.promise := by rfl

/-- The communication tensor of `T.kroneckerPow n` is `Cslib.Tensor.tpow n (T.commTensor K)`. -/
theorem commTensor_kroneckerPow [Fintype A] [Fintype B] [Fintype C]
    (K : Type*) [CommMonoidWithZero K] (n : ℕ) (T : PromiseProblem A B C) :
    (T.kroneckerPow n).commTensor K = Tensor.tpow n (T.commTensor K) := by
  classical
  funext a b c
  simp only [commTensor, Tensor.tpow_apply, Tensor.indicatorThreeTensor_apply, mem_coe,
    kroneckerPow_promise, mem_kroneckerPowFinset]
  by_cases h : ∀ i : Fin n, (a i, b i, c i) ∈ T.promise
  · rw [ite_eq_left h]
    exact (Finset.prod_eq_one fun i _ => ite_eq_left (h i)).symm
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

/-- Reindex a promise problem along equivalences on the three coordinates. -/
def reindex (eA : A₁ ≃ A₂) (eB : B₁ ≃ B₂) (eC : C₁ ≃ C₂)
    (T : PromiseProblem A₁ B₁ C₁) : PromiseProblem A₂ B₂ C₂ where
  accept := T.accept.map (Equiv.prodCongr eA (Equiv.prodCongr eB eC)).toEmbedding
  promise := T.promise.map (Equiv.prodCongr eA (Equiv.prodCongr eB eC)).toEmbedding
  accept_subset := Finset.map_subset_map.mpr T.accept_subset

@[simp] theorem mem_reindex_accept (eA : A₁ ≃ A₂) (eB : B₁ ≃ B₂) (eC : C₁ ≃ C₂)
    (T : PromiseProblem A₁ B₁ C₁) (a : A₂) (b : B₂) (c : C₂) :
    (a, b, c) ∈ (T.reindex eA eB eC).accept ↔ (eA.symm a, eB.symm b, eC.symm c) ∈ T.accept := by
  simp only [reindex, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.prodCongr_apply,
    Prod.map_apply, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨a₁, b₁, c₁, h, rfl, rfl, rfl⟩
    simpa using h
  · intro h
    exact ⟨eA.symm a, eB.symm b, eC.symm c, h, by simp⟩

@[simp] theorem mem_reindex_promise (eA : A₁ ≃ A₂) (eB : B₁ ≃ B₂) (eC : C₁ ≃ C₂)
    (T : PromiseProblem A₁ B₁ C₁) (a : A₂) (b : B₂) (c : C₂) :
    (a, b, c) ∈ (T.reindex eA eB eC).promise ↔ (eA.symm a, eB.symm b, eC.symm c) ∈ T.promise := by
  simp only [reindex, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.prodCongr_apply,
    Prod.map_apply, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨a₁, b₁, c₁, h, rfl, rfl, rfl⟩
    simpa using h
  · intro h
    exact ⟨eA.symm a, eB.symm b, eC.symm c, h, by simp⟩

end PromiseProblem

/-! ### Identity Tensors, Zeroing Outs, Independent Sets, and Colorings -/

section Combinatorics

variable {A B C : Type*}

/-- A finite set of triples `S ⊆ A × B × C` is a permutation of an identity tensor if each
coordinate projection `π₁, π₂, π₃` is injective on `S`. -/
@[expose] def IsPermIdentity (S : Finset (A × B × C)) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, x.1 = y.1 → x = y) ∧
  (∀ x ∈ S, ∀ y ∈ S, x.2.1 = y.2.1 → x = y) ∧
  (∀ x ∈ S, ∀ y ∈ S, x.2.2 = y.2.2 → x = y)

theorem isPermIdentity_empty : IsPermIdentity (∅ : Finset (A × B × C)) :=
  ⟨fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _),
    fun _ h => absurd h (notMem_empty _)⟩

theorem isPermIdentity_singleton (t : A × B × C) : IsPermIdentity ({t} : Finset (A × B × C)) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro x hx y hy _ <;>
    rw [mem_singleton.mp hx, mem_singleton.mp hy]

theorem IsPermIdentity.subset {S₁ S₂ : Finset (A × B × C)} (h : IsPermIdentity S₂)
    (hsub : S₁ ⊆ S₂) : IsPermIdentity S₁ :=
  ⟨fun _ hx _ hy => h.1 _ (hsub hx) _ (hsub hy),
   fun _ hx _ hy => h.2.1 _ (hsub hx) _ (hsub hy),
   fun _ hx _ hy => h.2.2 _ (hsub hx) _ (hsub hy)⟩

theorem IsPermIdentity.kronecker {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    {S₁ : Finset (A₁ × B₁ × C₁)} {S₂ : Finset (A₂ × B₂ × C₂)}
    (h₁ : IsPermIdentity S₁) (h₂ : IsPermIdentity S₂) :
    IsPermIdentity (PromiseProblem.kroneckerFinset S₁ S₂) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩⟩ hx ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩, ⟨c₁', c₂'⟩⟩ hy hfst
    rw [PromiseProblem.mem_kroneckerFinset] at hx hy
    simp only [Prod.mk.injEq] at hfst
    have e₁ := h₁.1 _ hx.1 _ hy.1 hfst.1
    have e₂ := h₂.1 _ hx.2 _ hy.2 hfst.2
    simp only [Prod.mk.injEq] at e₁ e₂
    rcases e₁ with ⟨rfl, rfl, rfl⟩; rcases e₂ with ⟨rfl, rfl, rfl⟩; rfl
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩⟩ hx ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩, ⟨c₁', c₂'⟩⟩ hy hsnd
    rw [PromiseProblem.mem_kroneckerFinset] at hx hy
    simp only [Prod.mk.injEq] at hsnd
    have e₁ := h₁.2.1 _ hx.1 _ hy.1 hsnd.1
    have e₂ := h₂.2.1 _ hx.2 _ hy.2 hsnd.2
    simp only [Prod.mk.injEq] at e₁ e₂
    rcases e₁ with ⟨rfl, rfl, rfl⟩; rcases e₂ with ⟨rfl, rfl, rfl⟩; rfl
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩⟩ hx ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩, ⟨c₁', c₂'⟩⟩ hy htrd
    rw [PromiseProblem.mem_kroneckerFinset] at hx hy
    simp only [Prod.mk.injEq] at htrd
    have e₁ := h₁.2.2 _ hx.1 _ hy.1 htrd.1
    have e₂ := h₂.2.2 _ hx.2 _ hy.2 htrd.2
    simp only [Prod.mk.injEq] at e₁ e₂
    rcases e₁ with ⟨rfl, rfl, rfl⟩; rcases e₂ with ⟨rfl, rfl, rfl⟩; rfl

/-- Zeroing out a `{0, 1}`-valued tensor (represented as a finset of triples) to coordinate
subsets `A' ⊆ A`, `B' ⊆ B`, `C' ⊆ C`. -/
noncomputable def zeroOutSet (P : Finset (A × B × C)) (A' : Set A) (B' : Set B) (C' : Set C) :
    Finset (A × B × C) := by
  classical
  exact P.filter fun t => t.1 ∈ A' ∧ t.2.1 ∈ B' ∧ t.2.2 ∈ C'

@[simp] theorem mem_zeroOutSet {P : Finset (A × B × C)} {A' : Set A} {B' : Set B} {C' : Set C}
    {t : A × B × C} :
    t ∈ zeroOutSet P A' B' C' ↔ t ∈ P ∧ t.1 ∈ A' ∧ t.2.1 ∈ B' ∧ t.2.2 ∈ C' := by
  classical
  simp [zeroOutSet]

/-- Zeroing out an arbitrary order-3 tensor `T : Tensor K A B C` to subsets `A'`, `B'`, `C'`. -/
@[expose] noncomputable def tensorZeroOut {K : Type*} [Zero K] (T : Tensor K A B C)
    (A' : Set A) (B' : Set B) (C' : Set C) : Tensor K A B C := by
  classical
  exact fun a b c => if a ∈ A' ∧ b ∈ B' ∧ c ∈ C' then T a b c else 0

/-- Pointwise evaluation of `tensorZeroOut T A' B' C'`. -/
theorem tensorZeroOut_apply_eq_ite {K : Type*} [Zero K] (T : Tensor K A B C)
    (A' : Set A) (B' : Set B) (C' : Set C) (a : A) (b : B) (c : C)
    [Decidable (a ∈ A' ∧ b ∈ B' ∧ c ∈ C')] :
    tensorZeroOut T A' B' C' a b c = if a ∈ A' ∧ b ∈ B' ∧ c ∈ C' then T a b c else 0 := by
  classical
  simp only [tensorZeroOut]
  split_ifs <;> rfl

/-- `T'` is a zeroing out of `T` if `T' = tensorZeroOut T A' B' C'` for some subsets
`A'`, `B'`, `C'`. -/
@[expose] def IsTensorZeroingOut {K : Type*} [Zero K] (T' T : Tensor K A B C) : Prop :=
  ∃ (A' : Set A) (B' : Set B) (C' : Set C), T' = tensorZeroOut T A' B' C'

/-- Zeroing out an indicator tensor corresponds to `zeroOutSet`. -/
theorem indicatorThreeTensor_zeroOutSet (K : Type*) [Zero K] [One K]
    (P : Finset (A × B × C)) (A' : Set A) (B' : Set B) (C' : Set C) :
    Tensor.indicatorThreeTensor K (zeroOutSet P A' B' C' : Set (A × B × C)) =
      tensorZeroOut (Tensor.indicatorThreeTensor K (P : Set (A × B × C))) A' B' C' := by
  classical
  funext a b c
  simp only [Tensor.indicatorThreeTensor_apply, tensorZeroOut, mem_coe, mem_zeroOutSet]
  by_cases hP : (a, b, c) ∈ P <;> by_cases hA : a ∈ A' <;> by_cases hB : b ∈ B' <;>
    by_cases hC : c ∈ C' <;> simp [hP, hA, hB, hC]

/-- A subset `S ⊆ T.accept` of green terms is an *independent set* in a colored tensor `T` if
`S` is a permutation of an identity tensor and `T.promise` restricted to `π₁(S) × π₂(S) × π₃(S)`
equals `S`. -/
@[expose] def IsIndependentSet (T : PromiseProblem A B C) (S : Finset (A × B × C)) : Prop :=
  S ⊆ T.accept ∧ IsPermIdentity S ∧
    ∀ t ∈ T.promise,
      (∃ u ∈ S, u.1 = t.1) → (∃ v ∈ S, v.2.1 = t.2.1) → (∃ w ∈ S, w.2.2 = t.2.2) → t ∈ S

theorem isIndependentSet_empty (T : PromiseProblem A B C) : IsIndependentSet T ∅ :=
  ⟨empty_subset _, isPermIdentity_empty, fun _ _ ⟨_, hu, _⟩ => absurd hu (notMem_empty _)⟩

theorem isIndependentSet_singleton {T : PromiseProblem A B C} {t : A × B × C}
    (ht : t ∈ T.accept) : IsIndependentSet T {t} := by
  refine ⟨singleton_subset_iff.mpr ht, isPermIdentity_singleton t, ?_⟩
  rintro ⟨a, b, c⟩ _ ⟨u, hu, hu1⟩ ⟨v, hv, hv2⟩ ⟨w, hw, hw3⟩
  rw [mem_singleton] at hu hv hw ⊢
  subst hu; subst hv; subst hw
  exact Prod.ext hu1.symm (Prod.ext hv2.symm hw3.symm)

theorem IsIndependentSet.subset {T : PromiseProblem A B C} {S₁ S₂ : Finset (A × B × C)}
    (h : IsIndependentSet T S₂) (hsub : S₁ ⊆ S₂) : IsIndependentSet T S₁ := by
  refine ⟨hsub.trans h.1, h.2.1.subset hsub, ?_⟩
  intro t ht ⟨u, hu, hu1⟩ ⟨v, hv, hv2⟩ ⟨w, hw, hw3⟩
  have htS₂ : t ∈ S₂ :=
    h.2.2 t ht ⟨u, hsub hu, hu1⟩ ⟨v, hsub hv, hv2⟩ ⟨w, hsub hw, hw3⟩
  have htu : t = u := h.2.1.1 t htS₂ u (hsub hu) hu1.symm
  exact htu ▸ hu

/-- Characterization of independent sets for injection problems (`math.tex:109-112`):
`S ⊆ T.accept` is independent iff every promise term in `π₁(S) × π₂(S) × π₃(S)` lies in
`T.accept`. -/
theorem isIndependentSet_iff_of_isPermIdentity {T : PromiseProblem A B C}
    (hinj : IsPermIdentity T.accept) {S : Finset (A × B × C)} (hS : S ⊆ T.accept) :
    IsIndependentSet T S ↔
      ∀ t ∈ T.promise,
        (∃ u ∈ S, u.1 = t.1) → (∃ v ∈ S, v.2.1 = t.2.1) → (∃ w ∈ S, w.2.2 = t.2.2) →
          t ∈ T.accept := by
  constructor
  · intro h t ht hu hv hw
    exact hS (h.2.2 t ht hu hv hw)
  · intro h
    refine ⟨hS, hinj.subset hS, fun t ht hu hv hw => ?_⟩
    have htI : t ∈ T.accept := h t ht hu hv hw
    obtain ⟨u, huS, hu1⟩ := hu
    exact (hinj.1 t htI u (hS huS) hu1.symm) ▸ huS

/-- A subset of green terms is independent iff it is a permutation of an identity tensor equal to
the zeroing out of `T.promise` onto its coordinate projections. -/
theorem isIndependentSet_iff_zeroOutSet {T : PromiseProblem A B C} {S : Finset (A × B × C)} :
    IsIndependentSet T S ↔
      S ⊆ T.accept ∧ IsPermIdentity S ∧
        zeroOutSet T.promise (Prod.fst '' (S : Set (A × B × C)))
          ((fun t : A × B × C => t.2.1) '' (S : Set (A × B × C)))
          ((fun t : A × B × C => t.2.2) '' (S : Set (A × B × C))) = S := by
  constructor
  · rintro ⟨hsub, hperm, hclosed⟩
    refine ⟨hsub, hperm, Finset.ext fun t => ?_⟩
    rw [mem_zeroOutSet]
    constructor
    · rintro ⟨htP, ⟨u, hu, hu1⟩, ⟨v, hv, hv2⟩, ⟨w, hw, hw3⟩⟩
      exact hclosed t htP ⟨u, hu, hu1⟩ ⟨v, hv, hv2⟩ ⟨w, hw, hw3⟩
    · intro htS
      exact ⟨T.accept_subset (hsub htS), ⟨t, htS, rfl⟩, ⟨t, htS, rfl⟩, ⟨t, htS, rfl⟩⟩
  · rintro ⟨hsub, hperm, hzero⟩
    refine ⟨hsub, hperm, fun t htP ⟨u, hu, hu1⟩ ⟨v, hv, hv2⟩ ⟨w, hw, hw3⟩ => ?_⟩
    rw [← hzero, mem_zeroOutSet]
    exact ⟨htP, ⟨u, hu, hu1⟩, ⟨v, hv, hv2⟩, ⟨w, hw, hw3⟩⟩

/-- The independence number `α(T)` of a colored tensor `T`: the size of its largest independent
set. -/
noncomputable def indepNum (T : PromiseProblem A B C) : ℕ := by
  classical
  exact (T.accept.powerset.filter (IsIndependentSet T)).sup Finset.card

theorem card_le_indepNum {T : PromiseProblem A B C} {S : Finset (A × B × C)}
    (hS : IsIndependentSet T S) : S.card ≤ indepNum T := by
  classical
  exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hS.1, hS⟩)

theorem exists_isIndependentSet_card_eq_indepNum (T : PromiseProblem A B C) :
    ∃ S : Finset (A × B × C), IsIndependentSet T S ∧ S.card = indepNum T := by
  classical
  have hne : (T.accept.powerset.filter (IsIndependentSet T)).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), isIndependentSet_empty T⟩⟩
  obtain ⟨S, hSmem, hSmax⟩ :=
    Finset.exists_max_image (T.accept.powerset.filter (IsIndependentSet T)) Finset.card hne
  refine ⟨S, (mem_filter.mp hSmem).2, le_antisymm (card_le_indepNum (mem_filter.mp hSmem).2) ?_⟩
  exact Finset.sup_le fun S' hS' => hSmax S' hS'

theorem indepNum_le_card_accept (T : PromiseProblem A B C) : indepNum T ≤ T.accept.card := by
  obtain ⟨S, hS, hcard⟩ := exists_isIndependentSet_card_eq_indepNum T
  exact hcard ▸ Finset.card_le_card hS.1

theorem indepNum_pos_of_nonempty {T : PromiseProblem A B C} (hne : T.accept.Nonempty) :
    0 < indepNum T := by
  obtain ⟨t, ht⟩ := hne
  exact lt_of_lt_of_le Nat.zero_lt_one (card_le_indepNum (isIndependentSet_singleton ht))

/-- The zeroing-out subrank `Q_{zo}(P)` of a `{0, 1}`-valued tensor `P`, defined as
`α(P, P)` (`math.tex:18, 107`). -/
@[expose] noncomputable def zeroOutSubrank (P : Finset (A × B × C)) : ℕ :=
  indepNum (PromiseProblem.ofPromise P)

/-- There exists an independent set in `PromiseProblem.ofPromise P` achieving `zeroOutSubrank P`. -/
theorem exists_isIndependentSet_card_eq_zeroOutSubrank (P : Finset (A × B × C)) :
    ∃ S : Finset (A × B × C),
      IsIndependentSet (PromiseProblem.ofPromise P) S ∧ S.card = zeroOutSubrank P :=
  exists_isIndependentSet_card_eq_indepNum (PromiseProblem.ofPromise P)

/-- Every independent set in `PromiseProblem.ofPromise P` has size at most `zeroOutSubrank P`. -/
theorem card_le_zeroOutSubrank {P S : Finset (A × B × C)}
    (hS : IsIndependentSet (PromiseProblem.ofPromise P) S) :
    S.card ≤ zeroOutSubrank P :=
  card_le_indepNum hS

/-- The zeroing-out subrank of `P` is at most `|P|`. -/
theorem zeroOutSubrank_le_card (P : Finset (A × B × C)) : zeroOutSubrank P ≤ P.card := by
  simpa [zeroOutSubrank] using indepNum_le_card_accept (PromiseProblem.ofPromise P)

/-- If `T.accept = T.promise`, then `zeroOutSubrank T.promise = indepNum T`. -/
theorem zeroOutSubrank_eq_indepNum_of_accept_eq_promise {T : PromiseProblem A B C}
    (h : T.accept = T.promise) :
    zeroOutSubrank T.promise = indepNum T := by
  have hEq : PromiseProblem.ofPromise T.promise = T := by
    ext t
    · simp [h]
    · simp
  rw [zeroOutSubrank, hEq]

theorem indepNum_le_zeroOutSubrank (T : PromiseProblem A B C) :
    indepNum T ≤ zeroOutSubrank T.promise := by
  obtain ⟨S, hS, hcard⟩ := exists_isIndependentSet_card_eq_indepNum T
  rw [← hcard]
  exact card_le_indepNum ⟨hS.1.trans T.accept_subset, hS.2.1, hS.2.2⟩

/-- `S` is a zeroing out of `P` to a permutation of an identity tensor iff `S` is an independent
set in `ofPromise P`. -/
theorem exists_zeroOutSet_isPermIdentity_iff (P : Finset (A × B × C)) (k : ℕ) :
    (∃ (A' : Set A) (B' : Set B) (C' : Set C),
      IsPermIdentity (zeroOutSet P A' B' C') ∧ (zeroOutSet P A' B' C').card = k) ↔
      ∃ S : Finset (A × B × C), IsIndependentSet (PromiseProblem.ofPromise P) S ∧ S.card = k := by
  constructor
  · rintro ⟨A', B', C', hperm, hcard⟩
    refine ⟨zeroOutSet P A' B' C', ?_, hcard⟩
    refine ⟨fun t ht => (mem_zeroOutSet.mp ht).1, hperm, ?_⟩
    intro t htP ⟨u, hu, hu1⟩ ⟨v, hv, hv2⟩ ⟨w, hw, hw3⟩
    rw [mem_zeroOutSet] at hu hv hw ⊢
    exact ⟨htP, hu1 ▸ hu.2.1, hv2 ▸ hv.2.2.1, hw3 ▸ hw.2.2.2⟩
  · rintro ⟨S, hS, hcard⟩
    rw [isIndependentSet_iff_zeroOutSet, PromiseProblem.ofPromise_promise] at hS
    refine ⟨Prod.fst '' (S : Set (A × B × C)), (fun t : A × B × C => t.2.1) '' (S : Set _),
      (fun t : A × B × C => t.2.2) '' (S : Set _), ?_, ?_⟩
    · rw [hS.2.2]; exact hS.2.1
    · rw [hS.2.2]; exact hcard

theorem card_le_zeroOutSubrank_of_zeroOut {P : Finset (A × B × C)} {A' : Set A} {B' : Set B}
    {C' : Set C} (hperm : IsPermIdentity (zeroOutSet P A' B' C')) :
    (zeroOutSet P A' B' C').card ≤ zeroOutSubrank P := by
  obtain ⟨S, hS, hcard⟩ :=
    (exists_zeroOutSet_isPermIdentity_iff P _).mp ⟨A', B', C', hperm, rfl⟩
  exact hcard ▸ card_le_indepNum hS

/-- Reindexing preserves independent sets. -/
theorem isIndependentSet_reindex_iff {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    (eA : A₁ ≃ A₂) (eB : B₁ ≃ B₂) (eC : C₁ ≃ C₂) (T : PromiseProblem A₁ B₁ C₁)
    (S : Finset (A₁ × B₁ × C₁)) :
    IsIndependentSet (T.reindex eA eB eC)
      (S.map (Equiv.prodCongr eA (Equiv.prodCongr eB eC)).toEmbedding) ↔
      IsIndependentSet T S := by
  let e := Equiv.prodCongr eA (Equiv.prodCongr eB eC)
  constructor
  · rintro ⟨hsub, hperm, hclosed⟩
    refine ⟨fun x hx => ?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · have h := hsub (mem_map_of_mem e.toEmbedding hx)
      rcases x with ⟨a, b, c⟩
      simpa [e] using (PromiseProblem.mem_reindex_accept eA eB eC T (eA a) (eB b) (eC c)).mp h
    · intro x hx y hy h1
      have := hperm.1 _ (mem_map_of_mem e.toEmbedding hx) _ (mem_map_of_mem e.toEmbedding hy)
        (by simpa [e] using congrArg eA h1)
      exact e.injective this
    · intro x hx y hy h2
      have := hperm.2.1 _ (mem_map_of_mem e.toEmbedding hx) _ (mem_map_of_mem e.toEmbedding hy)
        (by simpa [e] using congrArg eB h2)
      exact e.injective this
    · intro x hx y hy h3
      have := hperm.2.2 _ (mem_map_of_mem e.toEmbedding hx) _ (mem_map_of_mem e.toEmbedding hy)
        (by simpa [e] using congrArg eC h3)
      exact e.injective this
    · intro ⟨a, b, c⟩ ht ⟨u, hu, hu1⟩ ⟨v, hv, hv2⟩ ⟨w, hw, hw3⟩
      have hmem := hclosed (eA a, eB b, eC c)
        (by rw [PromiseProblem.mem_reindex_promise]; simpa using ht)
        ⟨e u, mem_map_of_mem e.toEmbedding hu, by simp [e, hu1]⟩
        ⟨e v, mem_map_of_mem e.toEmbedding hv, by simp [e, hv2]⟩
        ⟨e w, mem_map_of_mem e.toEmbedding hw, by simp [e, hw3]⟩
      rw [Finset.mem_map] at hmem
      obtain ⟨x, hxS, hx⟩ := hmem
      have : x = (a, b, c) := e.injective hx
      exact this ▸ hxS
  · rintro ⟨hsub, hperm, hclosed⟩
    refine ⟨Finset.map_subset_map.mpr hsub, ⟨?_, ?_, ?_⟩, ?_⟩
    · rintro _ hx _ hy h1
      rw [Finset.mem_map] at hx hy
      obtain ⟨x, hxS, rfl⟩ := hx; obtain ⟨y, hyS, rfl⟩ := hy
      have : x = y := hperm.1 x hxS y hyS (eA.injective h1)
      rw [this]
    · rintro _ hx _ hy h2
      rw [Finset.mem_map] at hx hy
      obtain ⟨x, hxS, rfl⟩ := hx; obtain ⟨y, hyS, rfl⟩ := hy
      have : x = y := hperm.2.1 x hxS y hyS (eB.injective h2)
      rw [this]
    · rintro _ hx _ hy h3
      rw [Finset.mem_map] at hx hy
      obtain ⟨x, hxS, rfl⟩ := hx; obtain ⟨y, hyS, rfl⟩ := hy
      have : x = y := hperm.2.2 x hxS y hyS (eC.injective h3)
      rw [this]
    · rintro ⟨a, b, c⟩ ht ⟨_, hu, hu1⟩ ⟨_, hv, hv2⟩ ⟨_, hw, hw3⟩
      rw [PromiseProblem.mem_reindex_promise] at ht
      rw [Finset.mem_map] at hu hv hw ⊢
      obtain ⟨u, huS, rfl⟩ := hu; obtain ⟨v, hvS, rfl⟩ := hv; obtain ⟨w, hwS, rfl⟩ := hw
      have h1 : u.1 = eA.symm a := by simpa [e] using congrArg eA.symm hu1
      have h2 : v.2.1 = eB.symm b := by simpa [e] using congrArg eB.symm hv2
      have h3 : w.2.2 = eC.symm c := by simpa [e] using congrArg eC.symm hw3
      exact ⟨(eA.symm a, eB.symm b, eC.symm c),
        hclosed _ ht ⟨u, huS, h1⟩ ⟨v, hvS, h2⟩ ⟨w, hwS, h3⟩, by simp⟩

theorem indepNum_reindex {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    (eA : A₁ ≃ A₂) (eB : B₁ ≃ B₂) (eC : C₁ ≃ C₂) (T : PromiseProblem A₁ B₁ C₁) :
    indepNum (T.reindex eA eB eC) = indepNum T := by
  let e := Equiv.prodCongr eA (Equiv.prodCongr eB eC)
  apply le_antisymm
  · obtain ⟨S, hS, hcard⟩ := exists_isIndependentSet_card_eq_indepNum (T.reindex eA eB eC)
    have hpre : IsIndependentSet T (S.map e.symm.toEmbedding) := by
      have hmap : (S.map e.symm.toEmbedding).map e.toEmbedding = S := by
        ext ⟨a, b, c⟩
        simp [e]
      exact (isIndependentSet_reindex_iff eA eB eC T _).mp (hmap.symm ▸ hS)
    have := card_le_indepNum hpre
    simpa [hcard] using this
  · obtain ⟨S, hS, hcard⟩ := exists_isIndependentSet_card_eq_indepNum T
    have himg := (isIndependentSet_reindex_iff eA eB eC T S).mpr hS
    have := card_le_indepNum himg
    simpa [hcard] using this

/-- A coloring `τ : {t // t ∈ T.accept} → κ` of the green terms of `T` is *proper* if every color
class is an independent set in `T`. -/
@[expose] def IsProperColoring (T : PromiseProblem A B C) {κ : Type*}
    (τ : {t // t ∈ T.accept} → κ) : Prop :=
  ∀ c : κ,
    (∀ x y : {t // t ∈ T.accept}, τ x = c → τ y = c →
      (x.1.1 = y.1.1 ∨ x.1.2.1 = y.1.2.1 ∨ x.1.2.2 = y.1.2.2) → x = y) ∧
    (∀ t ∈ T.promise,
      (∃ u : {t // t ∈ T.accept}, τ u = c ∧ u.1.1 = t.1) →
      (∃ v : {t // t ∈ T.accept}, τ v = c ∧ v.1.2.1 = t.2.1) →
      (∃ w : {t // t ∈ T.accept}, τ w = c ∧ w.1.2.2 = t.2.2) →
      ∃ h : t ∈ T.accept, τ ⟨t, h⟩ = c)

/-- A colored tensor admits a proper `k`-coloring iff `T.accept` can be covered by `k`
independent sets. -/
theorem exists_isProperColoring_iff_cover (T : PromiseProblem A B C) (k : ℕ) :
    (∃ τ : {t // t ∈ T.accept} → Fin k, IsProperColoring T τ) ↔
      ∃ f : Fin k → Finset (A × B × C),
        (∀ c, IsIndependentSet T (f c)) ∧ ∀ t ∈ T.accept, ∃ c, t ∈ f c := by
  classical
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨fun c => (T.accept.attach.filter fun x => τ x = c).map
      ⟨Subtype.val, Subtype.val_injective⟩, fun c => ?_, fun t ht => ?_⟩
    · refine ⟨fun t ht => ?_, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [Finset.mem_map] at ht
        obtain ⟨x, -, rfl⟩ := ht
        exact x.2
      · intro x hx y hy h1
        rw [Finset.mem_map] at hx hy
        obtain ⟨x, hx, rfl⟩ := hx; obtain ⟨y, hy, rfl⟩ := hy
        exact congrArg Subtype.val
          ((hτ c).1 x y (mem_filter.mp hx).2 (mem_filter.mp hy).2 (Or.inl h1))
      · intro x hx y hy h2
        rw [Finset.mem_map] at hx hy
        obtain ⟨x, hx, rfl⟩ := hx; obtain ⟨y, hy, rfl⟩ := hy
        exact congrArg Subtype.val
          ((hτ c).1 x y (mem_filter.mp hx).2 (mem_filter.mp hy).2 (Or.inr (Or.inl h2)))
      · intro x hx y hy h3
        rw [Finset.mem_map] at hx hy
        obtain ⟨x, hx, rfl⟩ := hx; obtain ⟨y, hy, rfl⟩ := hy
        exact congrArg Subtype.val
          ((hτ c).1 x y (mem_filter.mp hx).2 (mem_filter.mp hy).2 (Or.inr (Or.inr h3)))
      · intro t htP ⟨u, hu, hu1⟩ ⟨v, hv, hv2⟩ ⟨w, hw, hw3⟩
        rw [Finset.mem_map] at hu hv hw ⊢
        obtain ⟨u, hu, rfl⟩ := hu; obtain ⟨v, hv, rfl⟩ := hv; obtain ⟨w, hw, rfl⟩ := hw
        obtain ⟨htA, hcol⟩ := (hτ c).2 t htP
          ⟨u, (mem_filter.mp hu).2, hu1⟩ ⟨v, (mem_filter.mp hv).2, hv2⟩
          ⟨w, (mem_filter.mp hw).2, hw3⟩
        exact ⟨⟨t, htA⟩, mem_filter.mpr ⟨mem_attach _ _, hcol⟩, rfl⟩
    · exact ⟨τ ⟨t, ht⟩, Finset.mem_map.mpr ⟨⟨t, ht⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, rfl⟩⟩
  · rintro ⟨f, hind, hcov⟩
    choose color hcolor using hcov
    refine ⟨fun x => color x.1 x.2, fun c => ⟨?_, ?_⟩⟩
    · intro x y hx hy hcoord
      have hx' : x.1 ∈ f c := hx ▸ hcolor x.1 x.2
      have hy' : y.1 ∈ f c := hy ▸ hcolor y.1 y.2
      apply Subtype.ext
      rcases hcoord with h1 | h2 | h3
      · exact (hind c).2.1.1 x.1 hx' y.1 hy' h1
      · exact (hind c).2.1.2.1 x.1 hx' y.1 hy' h2
      · exact (hind c).2.1.2.2 x.1 hx' y.1 hy' h3
    · intro t htP ⟨u, hu, hu1⟩ ⟨v, hv, hv2⟩ ⟨w, hw, hw3⟩
      have ht_fc : t ∈ f c := (hind c).2.2 t htP
        ⟨u.1, hu ▸ hcolor u.1 u.2, hu1⟩ ⟨v.1, hv ▸ hcolor v.1 v.2, hv2⟩
        ⟨w.1, hw ▸ hcolor w.1 w.2, hw3⟩
      have htA : t ∈ T.accept := (hind c).1 ht_fc
      have htu : t = u.1 := (hind c).2.1.1 t ht_fc u.1 (hu ▸ hcolor u.1 u.2) hu1.symm
      refine ⟨htA, ?_⟩
      have hsub : (⟨t, htA⟩ : {t // t ∈ T.accept}) = u := Subtype.ext htu
      rw [hsub]
      exact hu

theorem exists_isProperColoring_card (T : PromiseProblem A B C) :
    ∃ k : ℕ, ∃ τ : {t // t ∈ T.accept} → Fin k, IsProperColoring T τ := by
  classical
  refine ⟨T.accept.card, ?_⟩
  rw [exists_isProperColoring_iff_cover]
  let e : {t // t ∈ T.accept} ≃ Fin T.accept.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe T.accept)
  refine ⟨fun c => {(e.symm c).1}, fun c => isIndependentSet_singleton (e.symm c).2,
    fun t ht => ⟨e ⟨t, ht⟩, by simp⟩⟩

/-- The chromatic number `χ(T)` of a colored tensor `T`: the smallest `k` admitting a proper
`k`-coloring of `T.accept`. -/
noncomputable def chromaticNum (T : PromiseProblem A B C) : ℕ :=
  sInf {k : ℕ | ∃ τ : {t // t ∈ T.accept} → Fin k, IsProperColoring T τ}

theorem chromaticNum_spec (T : PromiseProblem A B C) :
    ∃ τ : {t // t ∈ T.accept} → Fin (chromaticNum T), IsProperColoring T τ := by
  obtain ⟨k, hk⟩ := exists_isProperColoring_card T
  exact Nat.sInf_mem (s := {k : ℕ | ∃ τ : {t // t ∈ T.accept} → Fin k, IsProperColoring T τ})
    ⟨k, hk⟩

theorem chromaticNum_le_of_isProperColoring {T : PromiseProblem A B C} {k : ℕ}
    {τ : {t // t ∈ T.accept} → Fin k} (hτ : IsProperColoring T τ) :
    chromaticNum T ≤ k :=
  Nat.sInf_le ⟨τ, hτ⟩

theorem chromaticNum_le_of_cover {T : PromiseProblem A B C} {k : ℕ}
    (f : Fin k → Finset (A × B × C)) (hind : ∀ c, IsIndependentSet T (f c))
    (hcov : ∀ t ∈ T.accept, ∃ c, t ∈ f c) :
    chromaticNum T ≤ k :=
  chromaticNum_le_of_isProperColoring
    ((exists_isProperColoring_iff_cover T k).mpr ⟨f, hind, hcov⟩).choose_spec

theorem chromaticNum_le_iff {T : PromiseProblem A B C} {k : ℕ} :
    chromaticNum T ≤ k ↔ ∃ τ : {t // t ∈ T.accept} → Fin k, IsProperColoring T τ := by
  constructor
  · intro hle
    obtain ⟨τ, hτ⟩ := chromaticNum_spec T
    refine ⟨fun x => Fin.castLE hle (τ x), fun c => ⟨?_, ?_⟩⟩
    · intro x y hx hy hcoord
      have hc : c.val < chromaticNum T := by simp [← hx]
      have hx' : τ x = ⟨c.val, hc⟩ := Fin.ext (by simpa using congrArg Fin.val hx)
      have hy' : τ y = ⟨c.val, hc⟩ := Fin.ext (by simpa using congrArg Fin.val hy)
      exact (hτ ⟨c.val, hc⟩).1 x y hx' hy' hcoord
    · intro t htP ⟨u, hu, hu1⟩ ⟨v, hv, hv2⟩ ⟨w, hw, hw3⟩
      have hc : c.val < chromaticNum T := by simp [← hu]
      obtain ⟨htA, hcol⟩ := (hτ ⟨c.val, hc⟩).2 t htP
        ⟨u, Fin.ext (by simpa using congrArg Fin.val hu), hu1⟩
        ⟨v, Fin.ext (by simpa using congrArg Fin.val hv), hv2⟩
        ⟨w, Fin.ext (by simpa using congrArg Fin.val hw), hw3⟩
      exact ⟨htA, Fin.ext (by simpa using congrArg Fin.val hcol)⟩
  · rintro ⟨τ, hτ⟩
    exact chromaticNum_le_of_isProperColoring hτ

theorem chromaticNum_eq_zero_iff {T : PromiseProblem A B C} :
    chromaticNum T = 0 ↔ T.accept = ∅ := by
  rw [← Nat.le_zero, chromaticNum_le_iff]
  constructor
  · rintro ⟨τ, -⟩
    by_contra hne
    obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    exact Fin.elim0 (τ ⟨t, ht⟩)
  · intro h
    refine ⟨fun ⟨t, ht⟩ => absurd (by rwa [h] at ht) (notMem_empty _), fun c => Fin.elim0 c⟩

theorem chromaticNum_pos_of_nonempty {T : PromiseProblem A B C} (hne : T.accept.Nonempty) :
    0 < chromaticNum T :=
  Nat.pos_of_ne_zero (fun h => hne.ne_empty (chromaticNum_eq_zero_iff.mp h))

theorem chromaticNum_le_one_of_isIndependentSet {T : PromiseProblem A B C}
    (h : IsIndependentSet T T.accept) : chromaticNum T ≤ 1 :=
  chromaticNum_le_of_cover (fun _ : Fin 1 => T.accept) (fun _ => h) fun _ ht => ⟨0, ht⟩

/-- Pigeonhole bound: `|T.accept| ≤ χ(T) · α(T)`. -/
theorem card_accept_le_chromaticNum_mul_indepNum (T : PromiseProblem A B C) :
    T.accept.card ≤ chromaticNum T * indepNum T := by
  classical
  obtain ⟨τ, hτ⟩ := chromaticNum_spec T
  obtain ⟨f, hind, hcov⟩ := (exists_isProperColoring_iff_cover T _).mp ⟨τ, hτ⟩
  have hsub : T.accept ⊆ Finset.univ.biUnion f := by
    intro t ht
    obtain ⟨c, hc⟩ := hcov t ht
    exact mem_biUnion.mpr ⟨c, mem_univ c, hc⟩
  calc T.accept.card
      ≤ (Finset.univ.biUnion f).card := Finset.card_le_card hsub
    _ ≤ ∑ c : Fin (chromaticNum T), (f c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c : Fin (chromaticNum T), indepNum T :=
        Finset.sum_le_sum fun c _ => card_le_indepNum (hind c)
    _ = chromaticNum T * indepNum T := by simp

/-- Reindexing preserves the chromatic number. -/
theorem chromaticNum_reindex {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    (eA : A₁ ≃ A₂) (eB : B₁ ≃ B₂) (eC : C₁ ≃ C₂) (T : PromiseProblem A₁ B₁ C₁) :
    chromaticNum (T.reindex eA eB eC) = chromaticNum T := by
  let e := Equiv.prodCongr eA (Equiv.prodCongr eB eC)
  apply le_antisymm
  · obtain ⟨τ, hτ⟩ := chromaticNum_spec T
    obtain ⟨f, hind, hcov⟩ := (exists_isProperColoring_iff_cover T _).mp ⟨τ, hτ⟩
    refine chromaticNum_le_of_cover (fun c => (f c).map e.toEmbedding)
      (fun c => (isIndependentSet_reindex_iff eA eB eC T (f c)).mpr (hind c)) ?_
    rintro ⟨a, b, c⟩ ht
    rw [PromiseProblem.mem_reindex_accept] at ht
    obtain ⟨col, hcol⟩ := hcov _ ht
    exact ⟨col, Finset.mem_map.mpr ⟨_, hcol, by simp [e]⟩⟩
  · obtain ⟨τ, hτ⟩ := chromaticNum_spec (T.reindex eA eB eC)
    obtain ⟨f, hind, hcov⟩ :=
      (exists_isProperColoring_iff_cover (T.reindex eA eB eC) _).mp ⟨τ, hτ⟩
    refine chromaticNum_le_of_cover (fun c => (f c).map e.symm.toEmbedding) (fun c => ?_) ?_
    · have hmap : ((f c).map e.symm.toEmbedding).map e.toEmbedding = f c := by
        ext ⟨a, b, c⟩; simp [e]
      exact (isIndependentSet_reindex_iff eA eB eC T _).mp (hmap.symm ▸ hind c)
    · rintro ⟨a, b, c⟩ ht
      have ht' : (eA a, eB b, eC c) ∈ (T.reindex eA eB eC).accept := by
        rw [PromiseProblem.mem_reindex_accept]; simpa using ht
      obtain ⟨col, hcol⟩ := hcov _ ht'
      exact ⟨col, Finset.mem_map.mpr ⟨_, hcol, by simp [e]⟩⟩

end Combinatorics

/-! ### Injection Problems, Permutation Problems, Matrix Multiplication, and NOF Lift -/

section NOFAndMatrixMul

/-- `(I, P)` is an *injection problem* if `I` is a permutation of an identity tensor
(`math.tex:66-73`). -/
@[expose] def IsInjectionProblem {A B C : Type*} (T : PromiseProblem A B C) : Prop :=
  IsPermIdentity T.accept

/-- `(I, P)` over `α × α × α` is a *permutation problem* if it is an injection problem and
`|I| = |α|` (`math.tex:75-77`). -/
@[expose] def IsPermutationProblem {α : Type*} [Fintype α] (T : PromiseProblem α α α) : Prop :=
  IsInjectionProblem T ∧ T.accept.card = Fintype.card α

/-- The support of the cyclic matrix multiplication tensor `⟨p, q, r⟩ = ∑ x_{i,j} y_{j,k} z_{k,i}`
(`math.tex:11, 84`). -/
def mmSet (p q r : ℕ) :
    Finset ((Fin p × Fin q) × (Fin q × Fin r) × (Fin r × Fin p)) :=
  (Finset.univ : Finset (Fin p × Fin q × Fin r)).map
    ⟨fun t => ((t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)), by
      rintro ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩ h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, ⟨-, rfl⟩, _⟩
      rfl⟩

@[simp] theorem mem_mmSet {p q r : ℕ} {a : Fin p × Fin q} {b : Fin q × Fin r}
    {c : Fin r × Fin p} :
    (a, b, c) ∈ mmSet p q r ↔ a.2 = b.1 ∧ b.2 = c.1 ∧ c.2 = a.1 := by
  simp only [mmSet, Finset.mem_map, mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨i, j, k, hEq⟩
    cases hEq
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨a.1, a.2, b.2, Prod.ext (Prod.ext rfl rfl) (Prod.ext (Prod.ext h1 rfl)
      (Prod.ext h2 h3.symm))⟩

@[simp] theorem card_mmSet (p q r : ℕ) : (mmSet p q r).card = p * q * r := by
  rw [mmSet, card_map, card_univ, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, mul_assoc]

/-- The matrix multiplication promise set `⟨N, N, N⟩` (`P_NOF` over `Fin N`, `math.tex:84-86`). -/
@[expose] def mmPromise (N : ℕ) :
    Finset ((Fin N × Fin N) × (Fin N × Fin N) × (Fin N × Fin N)) :=
  mmSet N N N

/-- Membership in `mmPromise N` characterizes cyclic index triples `(i, j), (j, k), (k, i)`. -/
theorem mem_mmPromise {N : ℕ} {a b c : Fin N × Fin N} :
    (a, b, c) ∈ mmPromise N ↔ a.2 = b.1 ∧ b.2 = c.1 ∧ c.2 = a.1 :=
  mem_mmSet

/-- Cardinality of `mmPromise N` equals `N ^ 3`. -/
theorem card_mmPromise (N : ℕ) : (mmPromise N).card = N ^ 3 := by
  rw [mmPromise, card_mmSet]; ring

/-- The cyclic matrix multiplication tensor `⟨p, q, r⟩` over `K`. -/
@[expose] noncomputable def mmTensor (K : Type*) [Zero K] [One K] (p q r : ℕ) :
    Tensor K (Fin p × Fin q) (Fin q × Fin r) (Fin r × Fin p) :=
  Tensor.indicatorThreeTensor K (mmSet p q r : Set _)

/-- Pointwise evaluation of `mmTensor K p q r`. -/
theorem mmTensor_apply_eq_ite (K : Type*) [Zero K] [One K] (p q r : ℕ)
    (a : Fin p × Fin q) (b : Fin q × Fin r) (c : Fin r × Fin p) :
    mmTensor K p q r a b c = if a.2 = b.1 ∧ b.2 = c.1 ∧ c.2 = a.1 then 1 else 0 := by
  classical
  simp only [mmTensor, Tensor.indicatorThreeTensor_apply, mem_coe, mem_mmSet]

/-- Any promise problem with promise `mmPromise N` has communication tensor `mmTensor K N N N`. -/
theorem commTensor_eq_mmTensor_of_promise_eq (K : Type*) [Zero K] [One K] {N : ℕ}
    {T : PromiseProblem (Fin N × Fin N) (Fin N × Fin N) (Fin N × Fin N)}
    (h : T.promise = mmPromise N) :
    T.commTensor K = mmTensor K N N N := by
  classical
  funext a b c
  simp only [PromiseProblem.commTensor_apply_eq_ite, mmTensor_apply_eq_ite, h, mem_mmPromise]

/-- The cyclic matrix multiplication tensor `mmTensor K p q r` equals `Cslib.Tensor.mm p q r`
after swapping the two coordinates of the third leg. -/
theorem mmTensor_eq_reindex_mm (K : Type*) [Zero K] [One K] (p q r : ℕ) :
    mmTensor K p q r =
      Tensor.reindex (Equiv.refl _) (Equiv.refl _) (Equiv.prodComm (Fin p) (Fin r))
        (Tensor.mm p q r) := by
  classical
  funext a b c
  simp only [mmTensor, Tensor.indicatorThreeTensor_apply, mem_coe, mem_mmSet,
    Tensor.reindex_apply, Equiv.refl_symm, Equiv.coe_refl, id_eq, Equiv.prodComm_symm,
    Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Tensor.mm_apply]
  refine if_congr ?_ rfl rfl
  tauto

/-- The NOF promise set `P_NOF` over an arbitrary finite alphabet `α`. -/
def nofPromise (α : Type*) [Fintype α] :
    Finset ((α × α) × (α × α) × (α × α)) :=
  (Finset.univ : Finset (α × α × α)).map
    ⟨fun t => ((t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)), by
      rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, ⟨-, rfl⟩, _⟩
      rfl⟩

@[simp] theorem mem_nofPromise {α : Type*} [Fintype α] {a b c : α × α} :
    (a, b, c) ∈ nofPromise α ↔ a.2 = b.1 ∧ b.2 = c.1 ∧ c.2 = a.1 := by
  simp only [nofPromise, Finset.mem_map, mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨x, y, z, hEq⟩
    cases hEq
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨a.1, a.2, b.2, Prod.ext (Prod.ext rfl rfl) (Prod.ext (Prod.ext h1 rfl)
      (Prod.ext h2 h3.symm))⟩

@[simp] theorem card_nofPromise (α : Type*) [Fintype α] :
    (nofPromise α).card = Fintype.card α ^ 3 := by
  rw [nofPromise, card_map, card_univ, Fintype.card_prod, Fintype.card_prod]
  ring

/-- On `Fin N`, `nofPromise (Fin N)` is literally `mmPromise N`. -/
theorem nofPromise_fin (N : ℕ) : nofPromise (Fin N) = mmPromise N := by rfl

/-- The embedding `(x, y, z) ↦ ((x, y), (y, z), (z, x))` sending an NOF problem `I ⊆ α³` into the
promise problem `(Ĩ, P_NOF)` (`math.tex:88`). -/
def nofLiftEmbedding (α : Type*) : (α × α × α) ↪ (α × α) × (α × α) × (α × α) where
  toFun t := ((t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1))
  inj' := by
    rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, ⟨-, rfl⟩, _⟩
    rfl

/-- Lift a 3-player NOF problem `I ⊆ α³` to the promise-NIH problem `(Ĩ, P_NOF)` over `α × α`
(`math.tex:82-89`). -/
def nofLift {α : Type*} [Fintype α] (I : Finset (α × α × α)) :
    PromiseProblem (α × α) (α × α) (α × α) where
  accept := I.map (nofLiftEmbedding α)
  promise := nofPromise α
  accept_subset := by
    intro t ht
    rw [Finset.mem_map] at ht
    obtain ⟨⟨x, y, z⟩, -, rfl⟩ := ht
    simp [nofLiftEmbedding]

@[simp] theorem mem_nofLift_accept {α : Type*} [Fintype α] {I : Finset (α × α × α)}
    {a b c : α × α} :
    (a, b, c) ∈ (nofLift I).accept ↔
      a.2 = b.1 ∧ b.2 = c.1 ∧ c.2 = a.1 ∧ (a.1, a.2, b.2) ∈ I := by
  simp only [nofLift, Finset.mem_map, nofLiftEmbedding, Prod.exists]
  constructor
  · rintro ⟨x, y, z, h, hEq⟩
    cases hEq
    exact ⟨rfl, rfl, rfl, h⟩
  · rintro ⟨h1, h2, h3, h⟩
    exact ⟨a.1, a.2, b.2, h, Prod.ext (Prod.ext rfl rfl) (Prod.ext (Prod.ext h1 rfl)
      (Prod.ext h2 h3.symm))⟩

@[simp] theorem nofLift_promise {α : Type*} [Fintype α] (I : Finset (α × α × α)) :
    (nofLift I).promise = nofPromise α := by rfl

@[simp] theorem card_nofLift_accept {α : Type*} [Fintype α] (I : Finset (α × α × α)) :
    (nofLift I).accept.card = I.card :=
  Finset.card_map _

/-- A 3-party NOF problem `I ⊆ α³` is a *permutation problem* (equivalently a Latin square on `α`)
if any two coordinates uniquely determine the third (`math.tex:18, 90`). -/
@[expose] def IsNOFPermutationProblem {α : Type*} (I : Finset (α × α × α)) : Prop :=
  (∀ x y : α, ∃! z : α, (x, y, z) ∈ I) ∧
  (∀ y z : α, ∃! x : α, (x, y, z) ∈ I) ∧
  (∀ z x : α, ∃! y : α, (x, y, z) ∈ I)

/-- An NOF problem `I ⊆ α³` is an NOF permutation problem iff its promise-NIH lift `(Ĩ, P_NOF)` is
a permutation problem over `α × α` (`math.tex:90`). -/
theorem isNOFPermutationProblem_iff_isPermutationProblem_nofLift
    {α : Type*} [Fintype α] (I : Finset (α × α × α)) :
    IsNOFPermutationProblem I ↔ IsPermutationProblem (nofLift I) := by
  classical
  constructor
  · rintro ⟨h12, h23, h31⟩
    have hcard : I.card = Fintype.card (α × α) := by
      have hbij : I.card = (Finset.univ : Finset (α × α)).card := by
        refine Finset.card_bij (fun t _ => (t.1, t.2.1)) (fun _ _ => mem_univ _) ?_ ?_
        · rintro ⟨x₁, y₁, z₁⟩ h₁ ⟨x₂, y₂, z₂⟩ h₂ heq
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          have hz := (h12 x₁ y₁).unique h₁ h₂
          rw [hz]
        · rintro ⟨x, y⟩ _
          obtain ⟨z, hz, -⟩ := h12 x y
          exact ⟨(x, y, z), hz, rfl⟩
      simpa using hbij
    refine ⟨⟨?_, ?_, ?_⟩, by simpa using hcard⟩
    · rintro ⟨a₁, b₁, c₁⟩ h₁ ⟨a₂, b₂, c₂⟩ h₂ ha
      rw [mem_nofLift_accept] at h₁ h₂
      rcases h₁ with ⟨h1a, h1b, h1c, h1I⟩
      rcases h₂ with ⟨h2a, h2b, h2c, h2I⟩
      subst ha
      have hz : b₁.2 = b₂.2 := (h12 a₁.1 a₁.2).unique h1I h2I
      ext <;> simp_all
    · rintro ⟨a₁, b₁, c₁⟩ h₁ ⟨a₂, b₂, c₂⟩ h₂ hb
      rw [mem_nofLift_accept] at h₁ h₂
      rcases h₁ with ⟨h1a, h1b, h1c, h1I⟩
      rcases h₂ with ⟨h2a, h2b, h2c, h2I⟩
      subst hb
      have hx : a₁.1 = a₂.1 := (h23 b₁.1 b₁.2).unique (h1a ▸ h1I) (h2a ▸ h2I)
      ext <;> simp_all
    · rintro ⟨a₁, b₁, c₁⟩ h₁ ⟨a₂, b₂, c₂⟩ h₂ hc
      rw [mem_nofLift_accept] at h₁ h₂
      rcases h₁ with ⟨h1a, h1b, h1c, h1I⟩
      rcases h₂ with ⟨h2a, h2b, h2c, h2I⟩
      subst hc
      have hy : a₁.2 = a₂.2 :=
        (h31 c₁.1 c₁.2).unique (h1b ▸ h1c ▸ h1I) (h2b ▸ h2c ▸ h2I)
      ext <;> simp_all
  · rintro ⟨⟨h1, h2, h3⟩, hcard⟩
    rw [card_nofLift_accept] at hcard
    have hsurj (f : (α × α × α) → α × α)
        (hinj : ∀ t₁ ∈ I, ∀ t₂ ∈ I, f t₁ = f t₂ → t₁ = t₂) :
        ∀ p : α × α, ∃! t, t ∈ I ∧ f t = p := by
      have himg : I.image f = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_image_of_injOn (fun x hx y hy h => hinj x hx y hy h), hcard]
      intro p
      have hp : p ∈ I.image f := himg ▸ mem_univ p
      obtain ⟨t, htI, htp⟩ := mem_image.mp hp
      exact ⟨t, ⟨htI, htp⟩, fun t' ⟨ht'I, ht'p⟩ => hinj t' ht'I t htI (ht'p.trans htp.symm)⟩
    have hinj12 : ∀ t₁ ∈ I, ∀ t₂ ∈ I, (t₁.1, t₁.2.1) = (t₂.1, t₂.2.1) → t₁ = t₂ := by
      rintro ⟨x₁, y₁, z₁⟩ ht₁ ⟨x₂, y₂, z₂⟩ ht₂ heq
      have h := h1 ((x₁, y₁), (y₁, z₁), (z₁, x₁)) (mem_nofLift_accept.mpr ⟨rfl, rfl, rfl, ht₁⟩)
        ((x₂, y₂), (y₂, z₂), (z₂, x₂)) (mem_nofLift_accept.mpr ⟨rfl, rfl, rfl, ht₂⟩) heq
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, ⟨-, rfl⟩, _⟩; rfl
    have hinj23 : ∀ t₁ ∈ I, ∀ t₂ ∈ I, (t₁.2.1, t₁.2.2) = (t₂.2.1, t₂.2.2) → t₁ = t₂ := by
      rintro ⟨x₁, y₁, z₁⟩ ht₁ ⟨x₂, y₂, z₂⟩ ht₂ heq
      have h := h2 ((x₁, y₁), (y₁, z₁), (z₁, x₁)) (mem_nofLift_accept.mpr ⟨rfl, rfl, rfl, ht₁⟩)
        ((x₂, y₂), (y₂, z₂), (z₂, x₂)) (mem_nofLift_accept.mpr ⟨rfl, rfl, rfl, ht₂⟩) heq
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, ⟨-, rfl⟩, _⟩; rfl
    have hinj31 : ∀ t₁ ∈ I, ∀ t₂ ∈ I, (t₁.2.2, t₁.1) = (t₂.2.2, t₂.1) → t₁ = t₂ := by
      rintro ⟨x₁, y₁, z₁⟩ ht₁ ⟨x₂, y₂, z₂⟩ ht₂ heq
      have h := h3 ((x₁, y₁), (y₁, z₁), (z₁, x₁)) (mem_nofLift_accept.mpr ⟨rfl, rfl, rfl, ht₁⟩)
        ((x₂, y₂), (y₂, z₂), (z₂, x₂)) (mem_nofLift_accept.mpr ⟨rfl, rfl, rfl, ht₂⟩) heq
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, ⟨-, rfl⟩, _⟩; rfl
    refine ⟨fun x y => ?_, fun y z => ?_, fun z x => ?_⟩
    · obtain ⟨⟨x', y', z'⟩, ⟨ht, heq⟩, huniq⟩ := hsurj (fun t => (t.1, t.2.1)) hinj12 (x, y)
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hx', hy'⟩; subst hx'; subst hy'
      exact ⟨z', ht, fun z'' hz'' => congrArg (fun t => t.2.2) (huniq (x', y', z'') ⟨hz'', rfl⟩)⟩
    · obtain ⟨⟨x', y', z'⟩, ⟨ht, heq⟩, huniq⟩ := hsurj (fun t => (t.2.1, t.2.2)) hinj23 (y, z)
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hy', hz'⟩; subst hy'; subst hz'
      exact ⟨x', ht, fun x'' hx'' => congrArg Prod.fst (huniq (x'', y', z') ⟨hx'', rfl⟩)⟩
    · obtain ⟨⟨x', y', z'⟩, ⟨ht, heq⟩, huniq⟩ := hsurj (fun t => (t.2.2, t.1)) hinj31 (z, x)
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hz', hx'⟩; subst hz'; subst hx'
      exact ⟨y', ht, fun y'' hy'' => congrArg (fun t => t.2.1) (huniq (x', y'', z') ⟨hy'', rfl⟩)⟩

/-- The `Eval_G` NOF problem for a finite additive abelian group `G`: accept `(x, y, z)` iff
`x + y + z = 0` (`math.tex:92`). -/
def evalNOF (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    Finset (G × G × G) :=
  Finset.univ.filter fun t => t.1 + t.2.1 + t.2.2 = 0

@[simp] theorem mem_evalNOF {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {x y z : G} : (x, y, z) ∈ evalNOF G ↔ x + y + z = 0 := by
  simp [evalNOF]

/-- `Eval_G` is an NOF permutation problem for every finite abelian group `G`. -/
theorem isNOFPermutationProblem_evalNOF (G : Type*) [AddCommGroup G] [Fintype G]
    [DecidableEq G] : IsNOFPermutationProblem (evalNOF G) := by
  refine ⟨fun x y => ⟨-(x + y), by simp, fun z hz => ?_⟩,
    fun y z => ⟨-(y + z), by simp [add_assoc], fun x hx => ?_⟩,
    fun z x => ⟨-(x + z), by simp [add_comm], fun y hy => ?_⟩⟩
  · dsimp only at hz; rw [mem_evalNOF] at hz; exact eq_neg_of_add_eq_zero_right hz
  · dsimp only at hx; rw [mem_evalNOF] at hx
    exact eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using hx)
  · dsimp only at hy; rw [mem_evalNOF] at hy
    exact eq_neg_of_add_eq_zero_left (by
      calc y + (x + z) = x + y + z := by abel
        _ = 0 := hy)

/-- The Kronecker product of two NOF problems preserves the NOF permutation property. -/
theorem IsNOFPermutationProblem.kronecker {α₁ α₂ : Type*}
    {I₁ : Finset (α₁ × α₁ × α₁)} {I₂ : Finset (α₂ × α₂ × α₂)}
    (h₁ : IsNOFPermutationProblem I₁) (h₂ : IsNOFPermutationProblem I₂) :
    IsNOFPermutationProblem (PromiseProblem.kroneckerFinset I₁ I₂) := by
  refine ⟨fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ => ?_, fun ⟨y₁, y₂⟩ ⟨z₁, z₂⟩ => ?_,
    fun ⟨z₁, z₂⟩ ⟨x₁, x₂⟩ => ?_⟩
  · obtain ⟨z₁, hz₁, hu₁⟩ := h₁.1 x₁ y₁
    obtain ⟨z₂, hz₂, hu₂⟩ := h₂.1 x₂ y₂
    refine ⟨(z₁, z₂), PromiseProblem.mem_kroneckerFinset.mpr ⟨hz₁, hz₂⟩, ?_⟩
    rintro ⟨w₁, w₂⟩ hw
    rw [PromiseProblem.mem_kroneckerFinset] at hw
    exact Prod.ext (hu₁ w₁ hw.1) (hu₂ w₂ hw.2)
  · obtain ⟨x₁, hx₁, hu₁⟩ := h₁.2.1 y₁ z₁
    obtain ⟨x₂, hx₂, hu₂⟩ := h₂.2.1 y₂ z₂
    refine ⟨(x₁, x₂), PromiseProblem.mem_kroneckerFinset.mpr ⟨hx₁, hx₂⟩, ?_⟩
    rintro ⟨w₁, w₂⟩ hw
    rw [PromiseProblem.mem_kroneckerFinset] at hw
    exact Prod.ext (hu₁ w₁ hw.1) (hu₂ w₂ hw.2)
  · obtain ⟨y₁, hy₁, hu₁⟩ := h₁.2.2 z₁ x₁
    obtain ⟨y₂, hy₂, hu₂⟩ := h₂.2.2 z₂ x₂
    refine ⟨(y₁, y₂), PromiseProblem.mem_kroneckerFinset.mpr ⟨hy₁, hy₂⟩, ?_⟩
    rintro ⟨w₁, w₂⟩ hw
    rw [PromiseProblem.mem_kroneckerFinset] at hw
    exact Prod.ext (hu₁ w₁ hw.1) (hu₂ w₂ hw.2)

/-- Lifting the Kronecker product of two NOF problems agrees with the Kronecker product of their
lifts up to the canonical coordinate swap `((α₁ × α₂) × (α₁ × α₂)) ≃ ((α₁ × α₁) × (α₂ × α₂))`. -/
theorem nofLift_kronecker {α₁ α₂ : Type*} [Fintype α₁] [Fintype α₂]
    (I₁ : Finset (α₁ × α₁ × α₁)) (I₂ : Finset (α₂ × α₂ × α₂)) :
    nofLift (PromiseProblem.kroneckerFinset I₁ I₂) =
      ((nofLift I₁).kronecker (nofLift I₂)).reindex
        (Equiv.prodProdProdComm α₁ α₁ α₂ α₂)
        (Equiv.prodProdProdComm α₁ α₁ α₂ α₂)
        (Equiv.prodProdProdComm α₁ α₁ α₂ α₂) := by
  ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩⟩
  · simp only [mem_nofLift_accept, PromiseProblem.mem_reindex_accept,
      PromiseProblem.kronecker_accept, PromiseProblem.mem_kroneckerFinset,
      Equiv.prodProdProdComm_symm, Equiv.prodProdProdComm_apply, Prod.ext_iff]
    tauto
  · simp only [nofLift, mem_nofPromise, PromiseProblem.mem_reindex_promise,
      PromiseProblem.kronecker_promise, PromiseProblem.mem_kroneckerFinset,
      Equiv.prodProdProdComm_symm, Equiv.prodProdProdComm_apply, Prod.ext_iff]
    tauto

end NOFAndMatrixMul

/-! ### Minimum Tensor Rank -/

section TensorRank

variable {K X Y Z : Type*} [CommSemiring K]

theorem exists_rank_tensor [Finite X] [Finite Y] (T : Tensor K X Y Z) :
    ∃ r : ℕ, Tensor.Rank r T := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  exact ⟨Fintype.card X * Fintype.card Y, Tensor.rank_of_factors_left_mid id id T⟩

/-- The minimum rank `R(T)` of an order-3 tensor `T : Tensor K X Y Z`, defined as the least `r`
such that `Cslib.Tensor.Rank r T` (`math.tex:9`). -/
noncomputable def tensorRank (T : Tensor K X Y Z) : ℕ :=
  sInf {r : ℕ | Tensor.Rank r T}

theorem tensorRank_spec [Finite X] [Finite Y] (T : Tensor K X Y Z) :
    Tensor.Rank (tensorRank T) T := by
  obtain ⟨r, hr⟩ := exists_rank_tensor T
  exact Nat.sInf_mem (s := {r : ℕ | Tensor.Rank r T}) ⟨r, hr⟩

theorem tensorRank_le_of_rank {T : Tensor K X Y Z} {r : ℕ} (h : Tensor.Rank r T) :
    tensorRank T ≤ r :=
  Nat.sInf_le h

theorem tensorRank_le_iff [Finite X] [Finite Y] {T : Tensor K X Y Z} {r : ℕ} :
    tensorRank T ≤ r ↔ Tensor.Rank r T :=
  ⟨fun h => (tensorRank_spec T).mono h, tensorRank_le_of_rank⟩

theorem tensorRank_of_isRestriction {X' Y' Z' : Type*} [Fintype X'] [Fintype Y'] [Fintype Z']
    {T : Tensor K X Y Z} {S : Tensor K X' Y' Z'} (h : Tensor.IsRestriction T S) :
    tensorRank T ≤ tensorRank S :=
  tensorRank_le_of_rank ((tensorRank_spec S).of_isRestriction h)

/-- Tensor rank is sub-additive: `R(A + B) ≤ R(A) + R(B)`. -/
theorem tensorRank_add_le [Finite X] [Finite Y] (A B : Tensor K X Y Z) :
    tensorRank (A + B) ≤ tensorRank A + tensorRank B := by
  obtain ⟨α₁, β₁, γ₁, h₁⟩ := tensorRank_spec A
  obtain ⟨α₂, β₂, γ₂, h₂⟩ := tensorRank_spec B
  refine tensorRank_le_of_rank ⟨Matrix.of fun k x => Fin.addCases (fun i => α₁ i x)
      (fun j => α₂ j x) k,
    Matrix.of fun k y => Fin.addCases (fun i => β₁ i y) (fun j => β₂ j y) k,
    Matrix.of fun z k => Fin.addCases (fun i => γ₁ z i) (fun j => γ₂ z j) k, ?_⟩
  funext x y z
  rw [Tensor.restrict_unit, Fin.sum_univ_add]
  have hA := congrFun (congrFun (congrFun h₁ x) y) z
  have hB := congrFun (congrFun (congrFun h₂ x) y) z
  rw [Tensor.restrict_unit] at hA hB
  simp only [Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, Pi.add_apply, hA, hB]

/-- Tensor rank is monotone under zeroing outs. -/
theorem tensorRank_zeroOut_le [Finite X] [Finite Y] [Finite Z] (T : Tensor K X Y Z)
    (X' : Set X) (Y' : Set Y) (Z' : Set Z) :
    tensorRank (tensorZeroOut T X' Y' Z') ≤ tensorRank T := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have := Fintype.ofFinite Z
  refine tensorRank_of_isRestriction ⟨
    Matrix.of fun x' x => if x' = x ∧ x ∈ X' then 1 else 0,
    Matrix.of fun y' y => if y' = y ∧ y ∈ Y' then 1 else 0,
    Matrix.of fun z z' => if z = z' ∧ z ∈ Z' then 1 else 0, ?_⟩
  funext x y z
  simp only [Tensor.restrict, Matrix.of_apply, tensorZeroOut]
  rw [Fintype.sum_eq_single x (fun x' hx' => by simp [hx'])]
  rw [Fintype.sum_eq_single y (fun y' hy' => by simp [hy'])]
  rw [Fintype.sum_eq_single z (fun z' hz' => by simp [Ne.symm hz'])]
  by_cases hx : x ∈ X' <;> by_cases hy : y ∈ Y' <;> by_cases hz : z ∈ Z' <;>
    simp [hx, hy, hz]

/-- Tensor rank is invariant under reindexing. -/
theorem tensorRank_reindex {X' Y' Z' : Type*} [Finite X] [Finite Y] [Finite Z]
    (eX : X ≃ X') (eY : Y ≃ Y') (eZ : Z ≃ Z') (T : Tensor K X Y Z) :
    tensorRank (Tensor.reindex eX eY eZ T) = tensorRank T := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have := Fintype.ofFinite Z
  have := Fintype.ofEquiv X eX
  have := Fintype.ofEquiv Y eY
  have := Fintype.ofEquiv Z eZ
  exact le_antisymm (tensorRank_of_isRestriction (Tensor.isRestriction_reindex eX eY eZ T))
    (tensorRank_of_isRestriction (Tensor.isRestriction_of_reindex eX eY eZ T))

end TensorRank

end Papers.arxiv_2302_11476
