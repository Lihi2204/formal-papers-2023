/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James H. Davenport, Zak P. Tonks, Ali K.
   Uncu, "A Poly-algorithmic Approach to Quantifier Elimination", arXiv:2302.06814,
   https://arxiv.org/abs/2302.06814. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06814.Defs
public import TauCeti.Geometry.RealAlgebraic.CAD.Basic
import Mathlib.FieldTheory.IsRealClosed.Real
import TauCeti.Algebra.MvPolynomial.Rename
import TauCeti.Algebra.Polynomial.RealClosed.RootsBelow
import TauCeti.Data.List.PermanencesMinusVariations
import TauCeti.Data.Set.Lattice
import TauCeti.Geometry.RealAlgebraic.Projection.Integer
import TauCeti.Geometry.RealAlgebraic.Stack.RootCount
import TauCeti.Geometry.RealAlgebraic.Stack.Semialgebraic
import TauCeti.RingTheory.Polynomial.Reductum
import TauCeti.RingTheory.Polynomial.Subresultant.CauchyIndex

/-!
# Integer-Coefficient Tarski CAD Construction

This module proves that every finite family of integer-coefficient polynomials in `n` variables
admits a cylindrical algebraic decomposition `𝒞` of `ℝⁿ` adapted to the family whose cells — and
all recursively projected base cells — are defined by quantifier-free *Tarski formulas*
(`RealFormula.IsTarski`, i.e. Boolean combinations of integer-coefficient polynomial relations,
`main.tex:189, 256-259`).

## Main results

* `Papers.arxiv_2302_06814.IsTarskiSemialgebraic`: sets defined by a quantifier-free Tarski
  formula (`RealFormula.IsTarski`).
* `Papers.arxiv_2302_06814.IsTarskiCAD`: inductive predicate asserting that every cell of a CAD
  and all of its recursively projected base cells are `IsTarskiSemialgebraic`.
* `Papers.arxiv_2302_06814.exists_isCAD_signInvariant_tarski`: every finite family of integer
  polynomials admits an adapted `TauCeti.IsCAD n 𝒞` satisfying `IsTarskiCAD n 𝒞`.
* `Papers.arxiv_2302_06814.cad_qe_tarski_formula_disjunction_tarski`: Tarski-preserving CAD
  solution formula construction (`main.tex:256-259`).
-/

public section

namespace Papers.arxiv_2302_06814

open Function Polynomial Set

/-! ### `RealFormula.IsTarski` closure lemmas -/

/-- `RealFormula.true` is a Tarski formula. -/
theorem RealFormula.isTarski_true {n : ℕ} : (RealFormula.true : RealFormula n).IsTarski :=
  RealFormula.isTarski_iff.mpr fun _ hp ↦ by simp at hp

/-- `RealFormula.false` is a Tarski formula. -/
theorem RealFormula.isTarski_false {n : ℕ} : (RealFormula.false : RealFormula n).IsTarski :=
  RealFormula.isTarski_iff.mpr fun _ hp ↦ by simp at hp

/-- An atomic formula built from an integer polynomial is a Tarski formula. -/
theorem RealFormula.isTarski_atom_int {n : ℕ} (q : MvPolynomial (Fin n) ℤ) (ρ : RelOp) :
    (RealFormula.atom (MvPolynomial.map (Int.castRingHom ℝ) q) ρ).IsTarski := by
  refine RealFormula.isTarski_iff.mpr fun p hp ↦ ?_
  simp only [polys_atom, Finset.mem_singleton] at hp
  exact ⟨q, hp.symm⟩

/-- Negation preserves `RealFormula.IsTarski`. -/
theorem RealFormula.isTarski_not {n : ℕ} {φ : RealFormula n} (hφ : φ.IsTarski) :
    (RealFormula.not φ).IsTarski :=
  RealFormula.isTarski_iff.mpr fun p hp ↦
    RealFormula.isTarski_iff.mp hφ p ((RealFormula.polys_not φ) ▸ hp)

/-- Conjunction preserves `RealFormula.IsTarski`. -/
theorem RealFormula.isTarski_and {n : ℕ} {φ ψ : RealFormula n}
    (hφ : φ.IsTarski) (hψ : ψ.IsTarski) : (RealFormula.and φ ψ).IsTarski := by
  refine RealFormula.isTarski_iff.mpr fun p hp ↦ ?_
  rcases (mem_polys_and φ ψ p).mp hp with h | h
  · exact RealFormula.isTarski_iff.mp hφ p h
  · exact RealFormula.isTarski_iff.mp hψ p h

/-- Disjunction preserves `RealFormula.IsTarski`. -/
theorem RealFormula.isTarski_or {n : ℕ} {φ ψ : RealFormula n}
    (hφ : φ.IsTarski) (hψ : ψ.IsTarski) : (RealFormula.or φ ψ).IsTarski := by
  refine RealFormula.isTarski_iff.mpr fun p hp ↦ ?_
  rcases (mem_polys_or φ ψ p).mp hp with h | h
  · exact RealFormula.isTarski_iff.mp hφ p h
  · exact RealFormula.isTarski_iff.mp hψ p h

/-- Finite disjunction `bigOr` preserves `RealFormula.IsTarski`. -/
theorem RealFormula.isTarski_bigOr {n : ℕ} {L : List (RealFormula n)}
    (hL : ∀ φ ∈ L, φ.IsTarski) : (RealFormula.bigOr L).IsTarski := by
  induction L with
  | nil => exact isTarski_false
  | cons φ rest ih =>
    exact isTarski_or (hL φ (List.mem_cons_self))
      (ih fun ψ hψ ↦ hL ψ (List.mem_cons_of_mem φ hψ))

/-- Finite conjunction `bigAnd` preserves `RealFormula.IsTarski`. -/
theorem RealFormula.isTarski_bigAnd {n : ℕ} {L : List (RealFormula n)}
    (hL : ∀ φ ∈ L, φ.IsTarski) : (RealFormula.bigAnd L).IsTarski := by
  induction L with
  | nil => exact isTarski_true
  | cons φ rest ih =>
    exact isTarski_and (hL φ (List.mem_cons_self))
      (ih fun ψ hψ ↦ hL ψ (List.mem_cons_of_mem φ hψ))

/-- Variable renaming preserves `RealFormula.IsTarski`. -/
theorem RealFormula.isTarski_rename {m n : ℕ} (f : Fin m → Fin n) {φ : RealFormula m}
    (hφ : φ.IsTarski) : (φ.rename f).IsTarski := by
  refine RealFormula.isTarski_iff.mpr fun q hq ↦ ?_
  obtain ⟨p, hp, rfl⟩ := (RealFormula.mem_polys_rename f φ q).mp hq
  obtain ⟨p₀, rfl⟩ := RealFormula.isTarski_iff.mp hφ p hp
  refine ⟨MvPolynomial.rename f p₀, ?_⟩
  simp [MvPolynomial.map_rename]

/-! ### Sets defined by quantifier-free Tarski formulas -/

/-- A subset of `ℝⁿ` is *Tarski-semialgebraic* if it is the exact solution set of a quantifier-free
Tarski formula (integer-coefficient polynomial Boolean combination). -/
def IsTarskiSemialgebraic {n : ℕ} (s : Set (Fin n → ℝ)) : Prop :=
  ∃ φ : RealFormula n, φ.IsTarski ∧ φ.solutionSet = s

private theorem isTarskiSemialgebraic_empty {n : ℕ} :
    IsTarskiSemialgebraic (∅ : Set (Fin n → ℝ)) :=
  ⟨.false, RealFormula.isTarski_false, by ext x; simp⟩

private theorem isTarskiSemialgebraic_univ {n : ℕ} :
    IsTarskiSemialgebraic (Set.univ : Set (Fin n → ℝ)) :=
  ⟨.true, RealFormula.isTarski_true, by ext x; simp⟩

private theorem isTarskiSemialgebraic_eval_eq_zero {n : ℕ} (p : MvPolynomial (Fin n) ℤ) :
    IsTarskiSemialgebraic {x : Fin n → ℝ | MvPolynomial.eval₂ (Int.castRingHom ℝ) x p = 0} := by
  refine ⟨RealFormula.atom (MvPolynomial.map (Int.castRingHom ℝ) p) .eq,
    RealFormula.isTarski_atom_int p .eq, ?_⟩
  ext x
  simp [RealFormula.mem_solutionSet, MvPolynomial.eval_map]

private theorem isTarskiSemialgebraic_eval_pos {n : ℕ} (p : MvPolynomial (Fin n) ℤ) :
    IsTarskiSemialgebraic {x : Fin n → ℝ | 0 < MvPolynomial.eval₂ (Int.castRingHom ℝ) x p} := by
  refine ⟨RealFormula.atom (MvPolynomial.map (Int.castRingHom ℝ) p) .gt,
    RealFormula.isTarski_atom_int p .gt, ?_⟩
  ext x
  simp [RealFormula.mem_solutionSet, MvPolynomial.eval_map]

private theorem IsTarskiSemialgebraic.compl {n : ℕ} {s : Set (Fin n → ℝ)}
    (hs : IsTarskiSemialgebraic s) : IsTarskiSemialgebraic sᶜ := by
  obtain ⟨φ, hφ, rfl⟩ := hs
  refine ⟨.not φ, RealFormula.isTarski_not hφ, ?_⟩
  ext x; simp

private theorem IsTarskiSemialgebraic.union {n : ℕ} {s t : Set (Fin n → ℝ)}
    (hs : IsTarskiSemialgebraic s) (ht : IsTarskiSemialgebraic t) :
    IsTarskiSemialgebraic (s ∪ t) := by
  obtain ⟨φ, hφ, rfl⟩ := hs
  obtain ⟨ψ, hψ, rfl⟩ := ht
  refine ⟨.or φ ψ, RealFormula.isTarski_or hφ hψ, ?_⟩
  ext x; simp

private theorem IsTarskiSemialgebraic.inter {n : ℕ} {s t : Set (Fin n → ℝ)}
    (hs : IsTarskiSemialgebraic s) (ht : IsTarskiSemialgebraic t) :
    IsTarskiSemialgebraic (s ∩ t) := by
  obtain ⟨φ, hφ, rfl⟩ := hs
  obtain ⟨ψ, hψ, rfl⟩ := ht
  refine ⟨.and φ ψ, RealFormula.isTarski_and hφ hψ, ?_⟩
  ext x; simp

private theorem IsTarskiSemialgebraic.biUnion {n : ℕ} {ι : Type*} {S : Set ι} (hS : S.Finite)
    {s : ι → Set (Fin n → ℝ)} (hs : ∀ i ∈ S, IsTarskiSemialgebraic (s i)) :
    IsTarskiSemialgebraic (⋃ i ∈ S, s i) := by
  classical
  have hL : ∀ i : hS.toFinset, ∃ φ : RealFormula n, φ.IsTarski ∧ φ.solutionSet = s i.1 :=
    fun i ↦ hs i.1 (hS.mem_toFinset.mp i.2)
  choose φ hφ hsol using hL
  let L : List (RealFormula n) := (Finset.univ : Finset hS.toFinset).toList.map φ
  refine ⟨RealFormula.bigOr L, RealFormula.isTarski_bigOr ?_, ?_⟩
  · intro ψ hψ
    rw [List.mem_map] at hψ
    obtain ⟨i, _, rfl⟩ := hψ
    exact hφ i
  · ext x
    simp only [RealFormula.mem_solutionSet, RealFormula.holds_bigOr_iff, List.mem_map,
      Finset.mem_toList, Finset.mem_univ, true_and, Set.mem_iUnion, exists_prop, L]
    constructor
    · rintro ⟨_, ⟨⟨i, hi⟩, rfl⟩, hx⟩
      refine ⟨i, hS.mem_toFinset.mp hi, ?_⟩
      rw [← hsol ⟨i, hi⟩, RealFormula.mem_solutionSet]
      exact hx
    · rintro ⟨i, hi, hx⟩
      refine ⟨φ ⟨i, hS.mem_toFinset.mpr hi⟩, ⟨⟨i, hS.mem_toFinset.mpr hi⟩, rfl⟩, ?_⟩
      rw [← RealFormula.mem_solutionSet, hsol ⟨i, hS.mem_toFinset.mpr hi⟩]
      exact hx

private theorem IsTarskiSemialgebraic.biInter {n : ℕ} {ι : Type*} {S : Set ι} (hS : S.Finite)
    {s : ι → Set (Fin n → ℝ)} (hs : ∀ i ∈ S, IsTarskiSemialgebraic (s i)) :
    IsTarskiSemialgebraic (⋂ i ∈ S, s i) := by
  have hcomp : (⋂ i ∈ S, s i) = (⋃ i ∈ S, (s i)ᶜ)ᶜ := by ext x; simp
  rw [hcomp]
  exact (IsTarskiSemialgebraic.biUnion hS fun i hi ↦ (hs i hi).compl).compl

private theorem IsTarskiSemialgebraic.iUnion {n : ℕ} {ι : Type*} [Finite ι]
    {s : ι → Set (Fin n → ℝ)} (hs : ∀ i, IsTarskiSemialgebraic (s i)) :
    IsTarskiSemialgebraic (⋃ i, s i) := by
  simpa using IsTarskiSemialgebraic.biUnion Set.finite_univ fun i _ ↦ hs i

private theorem IsTarskiSemialgebraic.iInter {n : ℕ} {ι : Type*} [Finite ι]
    {s : ι → Set (Fin n → ℝ)} (hs : ∀ i, IsTarskiSemialgebraic (s i)) :
    IsTarskiSemialgebraic (⋂ i, s i) := by
  simpa using IsTarskiSemialgebraic.biInter Set.finite_univ fun i _ ↦ hs i

private theorem IsTarskiSemialgebraic.preimage_tail {n : ℕ} {s : Set (Fin n → ℝ)}
    (hs : IsTarskiSemialgebraic s) :
    IsTarskiSemialgebraic {y : Fin (n + 1) → ℝ | Fin.tail y ∈ s} := by
  obtain ⟨φ, hφ, rfl⟩ := hs
  refine ⟨φ.rename Fin.succ, RealFormula.isTarski_rename Fin.succ hφ, ?_⟩
  ext y
  simp [RealFormula.mem_solutionSet, Fin.tail_def, Function.comp_def]

private theorem isTarskiSemialgebraic_eval_ne_zero {n : ℕ} (p : MvPolynomial (Fin n) ℤ) :
    IsTarskiSemialgebraic {x : Fin n → ℝ | MvPolynomial.eval₂ (Int.castRingHom ℝ) x p ≠ 0} := by
  simpa only [Set.compl_ofPred] using (isTarskiSemialgebraic_eval_eq_zero p).compl

private theorem isTarskiSemialgebraic_eval_neg {n : ℕ} (p : MvPolynomial (Fin n) ℤ) :
    IsTarskiSemialgebraic {x : Fin n → ℝ | MvPolynomial.eval₂ (Int.castRingHom ℝ) x p < 0} := by
  convert ((isTarskiSemialgebraic_eval_eq_zero p).union
    (isTarskiSemialgebraic_eval_pos p)).compl using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union, not_or, not_lt]
  rw [lt_iff_le_and_ne]
  exact and_comm

private theorem isTarskiSemialgebraic_sign_eval_eq {n : ℕ} (p : MvPolynomial (Fin n) ℤ)
    (ε : SignType) :
    IsTarskiSemialgebraic
      {x : Fin n → ℝ | SignType.sign (MvPolynomial.eval₂ (Int.castRingHom ℝ) x p) = ε} := by
  rcases ε with _ | _ | _
  · simpa only [SignType.zero_eq_zero, sign_eq_zero_iff] using isTarskiSemialgebraic_eval_eq_zero p
  · simpa only [SignType.neg_eq_neg_one, sign_eq_neg_one_iff] using
      isTarskiSemialgebraic_eval_neg p
  · simpa only [SignType.pos_eq_one, sign_eq_one_iff] using isTarskiSemialgebraic_eval_pos p

private theorem isTarskiSemialgebraic_setOf_sign_eval {n : ℕ} {ι : Type*} [Finite ι]
    (p : ι → MvPolynomial (Fin n) ℤ) (Φ : (ι → SignType) → Prop) :
    IsTarskiSemialgebraic
      {x : Fin n → ℝ |
        Φ fun i ↦ SignType.sign (MvPolynomial.eval₂ (Int.castRingHom ℝ) x (p i))} := by
  rw [TauCeti.setOf_apply_eq_biUnion_iInter
    (fun i x ↦ SignType.sign (MvPolynomial.eval₂ (Int.castRingHom ℝ) x (p i)))]
  exact .biUnion (Set.toFinite _) fun ε _ ↦ .iInter fun i ↦
    isTarskiSemialgebraic_sign_eval_eq _ _

private theorem isTarskiSemialgebraic_setOf_permanencesMinusVariations_eval {n : ℕ}
    (l : List (MvPolynomial (Fin n) ℤ)) (c : ℤ) :
    IsTarskiSemialgebraic
      {x : Fin n → ℝ |
        (l.map (MvPolynomial.eval₂ (Int.castRingHom ℝ) x)).permanencesMinusVariations = c} := by
  have h (x : Fin n → ℝ) :
      (l.map (MvPolynomial.eval₂ (Int.castRingHom ℝ) x)).permanencesMinusVariations =
        (List.ofFn fun i : Fin l.length ↦
          SignType.sign
            (MvPolynomial.eval₂ (Int.castRingHom ℝ) x l[i])).permanencesMinusVariations := by
    rw [← List.permanencesMinusVariations_map_sign, List.map_map]
    exact congrArg List.permanencesMinusVariations (List.ofFn_getElem_eq_map l _).symm
  simpa only [h] using isTarskiSemialgebraic_setOf_sign_eval (fun i : Fin l.length ↦ l[i])
    fun ε ↦ (List.ofFn ε).permanencesMinusVariations = c

private theorem isTarskiSemialgebraic_setOf_forall_coeff_eq_zero {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin n) ℤ)) (s : Set ℕ) :
    IsTarskiSemialgebraic
      {x : Fin n → ℝ | ∀ k ∈ s, MvPolynomial.eval₂ (Int.castRingHom ℝ) x (P.coeff k) = 0} := by
  have : {x : Fin n → ℝ | ∀ k ∈ s, MvPolynomial.eval₂ (Int.castRingHom ℝ) x (P.coeff k) = 0} =
      ⋂ k ∈ s ∩ P.support,
        {x | MvPolynomial.eval₂ (Int.castRingHom ℝ) x (P.coeff k) = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff, Finset.mem_coe]
    refine ⟨fun h k hk ↦ h k hk.1, fun h k hk ↦ ?_⟩
    by_cases hP : k ∈ P.support
    · exact h k ⟨hk, hP⟩
    · rw [Polynomial.notMem_support_iff.mp hP, MvPolynomial.eval₂_zero]
  rw [this]
  exact .biInter (P.support.finite_toSet.inter_of_right s) fun k _ ↦
    isTarskiSemialgebraic_eval_eq_zero _

private theorem isTarskiSemialgebraic_setOf_map_eval_eq_zero {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    IsTarskiSemialgebraic
      {x : Fin n → ℝ | P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x) = 0} := by
  simpa [AddMonoidAlgebra.ext_iff, Finsupp.ext_iff] using
    isTarskiSemialgebraic_setOf_forall_coeff_eq_zero P Set.univ

private theorem isTarskiSemialgebraic_setOf_natDegree_map_eval_le {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin n) ℤ)) (d : ℕ) :
    IsTarskiSemialgebraic
      {x : Fin n → ℝ | (P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x)).natDegree ≤ d} := by
  simpa [Polynomial.natDegree_le_iff_coeff_eq_zero, Polynomial.coeff_map] using
    isTarskiSemialgebraic_setOf_forall_coeff_eq_zero P (Set.Ioi d)

private theorem isTarskiSemialgebraic_setOf_natDegree_map_eval_eq {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin n) ℤ)) (d : ℕ) :
    IsTarskiSemialgebraic
      {x : Fin n → ℝ | (P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x)).natDegree = d} := by
  cases d with
  | zero =>
    simpa [Nat.le_zero] using isTarskiSemialgebraic_setOf_natDegree_map_eval_le P 0
  | succ d =>
    have h : {x : Fin n → ℝ |
          (P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x)).natDegree = d + 1} =
        {x | (P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x)).natDegree ≤ d + 1} ∩
          {x | (P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x)).natDegree ≤ d}ᶜ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]; omega
    rw [h]
    exact (isTarskiSemialgebraic_setOf_natDegree_map_eval_le P (d + 1)).inter
      (isTarskiSemialgebraic_setOf_natDegree_map_eval_le P d).compl

private theorem isTarskiSemialgebraic_setOf_card_roots_map_eval {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin n) ℤ)) (k : ℕ) :
    IsTarskiSemialgebraic
      {x : Fin n → ℝ |
        (P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x)).roots.toFinset.card = k} := by
  set s : ℕ → ℕ → MvPolynomial (Fin n) ℤ := fun d ↦
    Polynomial.signedPsc (P.reductum (d + 1)) (Polynomial.derivative (P.reductum (d + 1))) d (d - 1)
  have hcount (x : Fin n → ℝ) {d : ℕ}
      (hd : (P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x)).natDegree = d) :
      ((P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x)).roots.toFinset.card : ℤ) =
        (((List.range (d + 1)).reverse.map (s d)).map
          (MvPolynomial.eval₂ (Int.castRingHom ℝ) x)).permanencesMinusVariations := by
    rw [Polynomial.card_roots_toFinset_eq_permanencesMinusVariations_signedPsc,
      Polynomial.natDegree_derivative, hd]
    have hP : P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x) =
        (P.reductum (d + 1)).map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x) := by
      rw [← hd, Polynomial.map_reductum_natDegree_map_add_one]
    have hs : Polynomial.signedPsc
          ((P.reductum (d + 1)).map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x))
          ((Polynomial.derivative (P.reductum (d + 1))).map
            (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x))
          d (d - 1) =
        fun j ↦ MvPolynomial.eval₂ (Int.castRingHom ℝ) x (s d j) :=
      funext fun j ↦ Polynomial.signedPsc_map_map _ _ _ _ _ _
    rw [hP, Polynomial.derivative_map, hs, List.map_map, Function.comp_def]
  have : {x : Fin n → ℝ |
        (P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x)).roots.toFinset.card = k} =
      ⋃ d ∈ Set.Iic P.natDegree,
        {x | (P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x)).natDegree = d} ∩
        {x | (((List.range (d + 1)).reverse.map (s d)).map
          (MvPolynomial.eval₂ (Int.castRingHom ℝ) x)).permanencesMinusVariations = k} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Iic, exists_prop]
    constructor
    · intro h
      refine ⟨_, Polynomial.natDegree_map_le, rfl, ?_⟩
      rw [← hcount x rfl, h]
    · rintro ⟨d, -, hd, h⟩
      exact_mod_cast (hcount x hd).trans h
  rw [this]
  exact .biUnion (Set.finite_Iic _) fun d _ ↦
    (isTarskiSemialgebraic_setOf_natDegree_map_eval_eq P d).inter
      (isTarskiSemialgebraic_setOf_permanencesMinusVariations_eval _ _)

private theorem isTarskiSemialgebraic_setOf_card_roots_map_eval_lt {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin n) ℤ)) (T : MvPolynomial (Fin n) ℤ) (k : ℕ) :
    IsTarskiSemialgebraic
      {x : Fin n → ℝ |
        {r ∈ (P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x)).roots.toFinset |
          r < MvPolynomial.eval₂ (Int.castRingHom ℝ) x T}.card = k} := by
  classical
  set Q := P.comp (Polynomial.C T - Polynomial.X ^ 2)
  have hQ (x : Fin n → ℝ) : Q.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x) =
      (P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x)).comp
        (Polynomial.C (MvPolynomial.eval₂ (Int.castRingHom ℝ) x T) - Polynomial.X ^ 2) := by
    simp [Q, Polynomial.map_comp]
  have : {x : Fin n → ℝ |
        {r ∈ (P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x)).roots.toFinset |
          r < MvPolynomial.eval₂ (Int.castRingHom ℝ) x T}.card = k} =
      {x | P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x) = 0 ∧ k = 0} ∪
        {x | P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x) = 0}ᶜ ∩
          ({x | MvPolynomial.eval₂ (Int.castRingHom ℝ) x (P.eval T) = 0} ∩
              {x | (Q.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x)).roots.toFinset.card =
                2 * k + 1} ∪
            {x | MvPolynomial.eval₂ (Int.castRingHom ℝ) x (P.eval T) ≠ 0} ∩
              {x | (Q.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x)).roots.toFinset.card =
                2 * k}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    by_cases h0 : P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x) = 0
    · simp [h0, eq_comm]
    have hroot : (P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x)).IsRoot
          (MvPolynomial.eval₂ (Int.castRingHom ℝ) x T) ↔
        MvPolynomial.eval₂ (Int.castRingHom ℝ) x (P.eval T) = 0 := by
      rw [Polynomial.IsRoot.def]
      change (P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x)).eval
          (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x T) = 0 ↔
        (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x) (P.eval T) = 0
      rw [Polynomial.eval_map_apply]
    rw [hQ, Polynomial.card_roots_toFinset_comp_C_sub_X_sq h0]
    by_cases hr : MvPolynomial.eval₂ (Int.castRingHom ℝ) x (P.eval T) = 0
    · simp only [h0, hr, hroot.mpr hr, ↓reduceIte, false_and, false_or, not_false_eq_true,
        true_and, ne_eq, not_true_eq_false, or_false]
      omega
    · simp only [h0, hr, mt hroot.mp hr, ↓reduceIte, false_and, false_or, not_false_eq_true,
        true_and, ne_eq]
      omega
  have hZ := isTarskiSemialgebraic_setOf_map_eval_eq_zero P
  rw [this]
  refine .union ?_ (hZ.compl.inter
    (((isTarskiSemialgebraic_eval_eq_zero _).inter
        (isTarskiSemialgebraic_setOf_card_roots_map_eval Q _)).union
      ((isTarskiSemialgebraic_eval_ne_zero _).inter
        (isTarskiSemialgebraic_setOf_card_roots_map_eval Q _))))
  rcases eq_or_ne k 0 with rfl | hk
  · simpa using hZ
  · simp [hk, isTarskiSemialgebraic_empty]

private theorem isTarskiSemialgebraic_setOf_mem_biUnion_roots_map_eval {n : ℕ}
    (F : Finset (Polynomial (MvPolynomial (Fin n) ℤ))) (T : MvPolynomial (Fin n) ℤ) :
    IsTarskiSemialgebraic {x : Fin n → ℝ |
      MvPolynomial.eval₂ (Int.castRingHom ℝ) x T ∈
        F.biUnion fun P ↦
          (P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x)).roots.toFinset} := by
  classical
  have h : {x : Fin n → ℝ |
        MvPolynomial.eval₂ (Int.castRingHom ℝ) x T ∈
          F.biUnion fun P ↦
            (P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x)).roots.toFinset} =
      ⋃ P ∈ F,
        {x | P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x) ≠ 0} ∩
        {x | MvPolynomial.eval₂ (Int.castRingHom ℝ) x (P.eval T) = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_biUnion, Multiset.mem_toFinset, Polynomial.mem_roots',
      Polynomial.IsRoot.def, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
    simp only [← MvPolynomial.coe_eval₂Hom, Polynomial.eval_map_apply]
  rw [h]
  exact .biUnion F.finite_toSet fun P _ ↦
    (isTarskiSemialgebraic_setOf_map_eval_eq_zero P).compl.inter
      (isTarskiSemialgebraic_eval_eq_zero _)

private theorem isTarskiSemialgebraic_setOf_biUnion_roots_map_eval {n : ℕ}
    (F : Finset (Polynomial (MvPolynomial (Fin n) ℤ))) (φ : (Fin n → ℝ) → Finset ℝ → Prop)
    (hφ : ∀ Q : Polynomial (MvPolynomial (Fin n) ℤ),
      IsTarskiSemialgebraic
        {x | φ x (Q.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x)).roots.toFinset}) :
    IsTarskiSemialgebraic {x | φ x (F.biUnion fun P ↦
      (P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x)).roots.toFinset)} := by
  classical
  let active := fun (A : Finset (Polynomial (MvPolynomial (Fin n) ℤ))) ↦
    {x : Fin n → ℝ | ∀ P ∈ F, P ∈ A ↔ P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x) ≠ 0}
  have hactive (A : Finset (Polynomial (MvPolynomial (Fin n) ℤ))) :
      IsTarskiSemialgebraic (active A) := by
    have hP (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
        IsTarskiSemialgebraic
          {x : Fin n → ℝ | P ∈ A ↔ P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x) ≠ 0} := by
      by_cases hPA : P ∈ A
      · simpa only [hPA, true_iff, Set.compl_ofPred] using
          (isTarskiSemialgebraic_setOf_map_eval_eq_zero P).compl
      · simpa only [hPA, false_iff, not_not] using isTarskiSemialgebraic_setOf_map_eval_eq_zero P
    simpa only [active, Set.ofPred_forall, Finset.mem_coe] using
      IsTarskiSemialgebraic.biInter F.finite_toSet (fun P _ ↦ hP P)
  have hroots (A : Finset (Polynomial (MvPolynomial (Fin n) ℤ))) (hA : A ⊆ F) (x : Fin n → ℝ)
      (hx : x ∈ active A) :
      ((∏ P ∈ A, P).map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x)).roots.toFinset =
        F.biUnion fun P ↦ (P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x)).roots.toFinset := by
    have hne : ∀ P ∈ A, P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x) ≠ 0 :=
      fun P hP ↦ (hx P (hA hP)).mp hP
    rw [Polynomial.map_prod, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr hne),
      Finset.bind_toFinset, A.val_toFinset]
    ext r
    simp only [Finset.mem_biUnion, Multiset.mem_toFinset]
    constructor
    · rintro ⟨P, hP, hr⟩
      exact ⟨P, hA hP, hr⟩
    · rintro ⟨P, hP, hr⟩
      exact ⟨P, (hx P hP).mpr (Polynomial.ne_zero_of_mem_roots hr), hr⟩
  have h : {x | φ x (F.biUnion fun P ↦
        (P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x)).roots.toFinset)} =
      ⋃ A ∈ F.powerset, active A ∩
        {x | φ x ((∏ P ∈ A, P).map
          (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x)).roots.toFinset} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_powerset]
    constructor
    · intro hx
      let A := F.filter fun P ↦ P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x) ≠ 0
      have hxA : x ∈ active A := by
        intro P hP
        simp only [A, Finset.mem_filter, hP, true_and]
      exact ⟨A, Finset.filter_subset _ _, hxA,
        by rw [hroots A (Finset.filter_subset _ _) x hxA]; exact hx⟩
    · rintro ⟨A, hA, hxA, hx⟩
      rwa [hroots A hA x hxA] at hx
  rw [h]
  exact .biUnion F.powerset.finite_toSet fun A _ ↦ (hactive A).inter (hφ _)

private theorem isTarskiSemialgebraic_setOf_card_biUnion_roots_map_eval_lt {n : ℕ}
    (F : Finset (Polynomial (MvPolynomial (Fin n) ℤ))) (T : MvPolynomial (Fin n) ℤ) (k : ℕ) :
    IsTarskiSemialgebraic {x : Fin n → ℝ |
      {r ∈ F.biUnion (fun P ↦
          (P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x)).roots.toFinset) |
        r < MvPolynomial.eval₂ (Int.castRingHom ℝ) x T}.card = k} := by
  classical
  exact isTarskiSemialgebraic_setOf_biUnion_roots_map_eval F
    (fun x s ↦ (s.filter fun r ↦ r < MvPolynomial.eval₂ (Int.castRingHom ℝ) x T).card = k)
    (fun Q ↦ isTarskiSemialgebraic_setOf_card_roots_map_eval_lt Q T k)

private lemma map_eval₂Hom_rename_succ {n : ℕ} (P : Polynomial (MvPolynomial (Fin n) ℤ))
    (y : Fin (n + 1) → ℝ) :
    (P.map (MvPolynomial.rename (R := ℤ) Fin.succ).toRingHom).map
        (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) y) =
      P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) (Fin.tail y)) := by
  rw [Polynomial.map_map]
  congr 1
  ext p
  · simp
  · simp [Fin.tail_def]

private theorem isTarskiSemialgebraic_setOf_mem_biUnion_roots_card_lt {n : ℕ}
    (F : Finset (Polynomial (MvPolynomial (Fin n) ℤ))) (i : ℕ) :
    IsTarskiSemialgebraic {y : Fin (n + 1) → ℝ |
      y 0 ∈ F.biUnion (fun P ↦
        (P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) (Fin.tail y))).roots.toFinset) ∧
      {r ∈ F.biUnion (fun P ↦
        (P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) (Fin.tail y))).roots.toFinset) |
        r < y 0}.card = i} := by
  classical
  let G := F.image fun P ↦ P.map (MvPolynomial.rename (R := ℤ) Fin.succ).toRingHom
  convert (isTarskiSemialgebraic_setOf_mem_biUnion_roots_map_eval G (MvPolynomial.X 0)).inter
    (isTarskiSemialgebraic_setOf_card_biUnion_roots_map_eval_lt G (MvPolynomial.X 0) i) using 1
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, G, Finset.image_biUnion,
    map_eval₂Hom_rename_succ, MvPolynomial.eval₂_X]

private theorem isTarskiSemialgebraic_setOf_notMem_biUnion_roots_card_lt {n : ℕ}
    (F : Finset (Polynomial (MvPolynomial (Fin n) ℤ))) (j : ℕ) :
    IsTarskiSemialgebraic {y : Fin (n + 1) → ℝ |
      y 0 ∉ F.biUnion (fun P ↦
        (P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) (Fin.tail y))).roots.toFinset) ∧
      {r ∈ F.biUnion (fun P ↦
        (P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) (Fin.tail y))).roots.toFinset) |
        r < y 0}.card = j} := by
  classical
  let G := F.image fun P ↦ P.map (MvPolynomial.rename (R := ℤ) Fin.succ).toRingHom
  convert (isTarskiSemialgebraic_setOf_mem_biUnion_roots_map_eval G (MvPolynomial.X 0)).compl.inter
    (isTarskiSemialgebraic_setOf_card_biUnion_roots_map_eval_lt G (MvPolynomial.X 0) j) using 1
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, G, Finset.image_biUnion,
    map_eval₂Hom_rename_succ, MvPolynomial.eval₂_X]

/-! ### Tarski CAD existence (`main.tex:251-259`) -/

/-- A CAD `𝒞` of `ℝⁿ` is *Tarski-definable* (`IsTarskiCAD`) if every cell of `𝒞` — and,
recursively, every cell of each `Fin.tail`-projected base CAD down to `ℝ⁰` — is the solution set of
a quantifier-free Tarski formula (`RealFormula.IsTarski`). -/
inductive IsTarskiCAD : (n : ℕ) → Set (Set (Fin n → ℝ)) → Prop
  | zero : IsTarskiCAD 0 {Set.univ}
  | succ {n : ℕ} {𝒞 : Set (Set (Fin (n + 1) → ℝ))} :
      IsTarskiCAD n (Set.image Fin.tail '' 𝒞) →
      (∀ E ∈ 𝒞, IsTarskiSemialgebraic E) →
      IsTarskiCAD (n + 1) 𝒞

/-- Every cell of an `IsTarskiCAD` is `IsTarskiSemialgebraic`. -/
theorem IsTarskiCAD.isTarskiSemialgebraic {n : ℕ} {𝒞 : Set (Set (Fin n → ℝ))}
    (h : IsTarskiCAD n 𝒞) {E : Set (Fin n → ℝ)} (hE : E ∈ 𝒞) :
    IsTarskiSemialgebraic E := by
  cases h with
  | zero =>
    rw [Set.mem_singleton_iff.mp hE]
    exact isTarskiSemialgebraic_univ
  | succ _ hcells => exact hcells E hE

/-- Projecting an `IsTarskiCAD` via `Fin.tail` yields an `IsTarskiCAD` of one lower dimension. -/
theorem IsTarskiCAD.image_tail {n : ℕ} {𝒞 : Set (Set (Fin (n + 1) → ℝ))}
    (h : IsTarskiCAD (n + 1) 𝒞) : IsTarskiCAD n (Set.image Fin.tail '' 𝒞) := by
  cases h with
  | succ hbase _ => exact hbase

/-- **Existence of an adapted integer-coefficient Tarski CAD (`main.tex:251-259`)**:
Every finite family `P` of integer polynomials in `n` variables admits a CAD `𝒞` of `ℝⁿ` on whose
cells every `f ∈ P` is sign-invariant and whose cells (at all projection levels) are defined by
quantifier-free Tarski formulas. -/
theorem exists_isCAD_signInvariant_tarski :
    ∀ {n : ℕ} (P : Finset (MvPolynomial (Fin n) ℤ)),
      ∃ 𝒞 : Set (Set (Fin n → ℝ)),
        TauCeti.IsCAD n 𝒞 ∧
        IsTarskiCAD n 𝒞 ∧
        ∀ f ∈ P, ∀ E ∈ 𝒞,
          TauCeti.SignInvariant (fun x ↦ MvPolynomial.eval₂ (Int.castRingHom ℝ) x f) E
  | 0, _ =>
    ⟨{Set.univ}, .zero, .zero, fun _ _ _ _ ↦
      Subsingleton.signInvariant Set.subsingleton_of_subsingleton⟩
  | n + 1, P => by
    classical
    let Fℤ : Finset (Polynomial (MvPolynomial (Fin n) ℤ)) :=
      P.image (MvPolynomial.finSuccEquiv ℤ n)
    obtain ⟨𝒟, h𝒟, h𝒟_tarski, hproj⟩ := exists_isCAD_signInvariant_tarski P.integerProjection
    have hstack : ∀ C ∈ 𝒟, ∃ (k : ℕ) (θ : Fin k → C → ℝ),
        TauCeti.IsSemialgebraicStack C θ ∧
        ∀ E ∈ TauCeti.stackCells C θ,
          IsTarskiSemialgebraic E ∧
          ∀ f ∈ P,
            TauCeti.SignInvariant (fun y ↦ MvPolynomial.eval₂ (Int.castRingHom ℝ) y f) E := by
      intro C hC
      obtain ⟨D⟩ := TauCeti.nonempty_delineation_integerFamily_of_signInvariant_integerProjection
        (h𝒟.isConnected hC).isPreconnected fun q hq ↦ hproj q hq C hC
      refine ⟨D.count, D.root, D.isSemialgebraicStack (h𝒟.isSemialgebraic hC), fun E hE ↦ ?_⟩
      constructor
      · have hC_tarski := h𝒟_tarski.isTarskiSemialgebraic hC
        have hroots (x : C) :
            Fℤ.biUnion (fun p ↦
                (p.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x.1)).roots.toFinset) =
              Finset.univ.image (fun i ↦ D.root i x) := by
          have hD := D.biUnion_roots_toFinset_eq x
          rw [← hD]
          ext r
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Subtype.exists,
            Finset.mem_integerFamily, Multiset.mem_toFinset, Fℤ, Finset.mem_image]
          have heq (f : MvPolynomial (Fin (n + 1)) ℤ) :
              (MvPolynomial.finSuccEquiv ℝ n (f.map (Int.castRingHom ℝ))).map
                  (MvPolynomial.eval₂Hom (RingHom.id ℝ) x.1) =
                (MvPolynomial.finSuccEquiv ℤ n f).map
                  (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x.1) := by
            simp only [MvPolynomial.finSuccEquiv_map, Polynomial.map_map]
            congr 1
            ext q <;> simp
          constructor
          · rintro ⟨p, ⟨f, hf, rfl⟩, hr⟩
            refine ⟨MvPolynomial.finSuccEquiv ℝ n (f.map (Int.castRingHom ℝ)), ⟨f, hf, rfl⟩, ?_⟩
            rwa [heq f]
          · rintro ⟨g, ⟨f, hf, rfl⟩, hr⟩
            refine ⟨MvPolynomial.finSuccEquiv ℤ n f, ⟨f, hf, rfl⟩, ?_⟩
            rwa [← heq f]
        rcases TauCeti.mem_stackCells.1 hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · rw [TauCeti.image_cylinder_sectionSet_eq_setOf_mem_card_lt
            (fun x ↦ Fℤ.biUnion fun p ↦
              (p.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x)).roots.toFinset)
            hroots D.strictMono_root i]
          exact hC_tarski.preimage_tail.inter
            (isTarskiSemialgebraic_setOf_mem_biUnion_roots_card_lt Fℤ i.val)
        · rw [TauCeti.image_cylinder_sectorSet_eq_setOf_notMem_card_lt
            (fun x ↦ Fℤ.biUnion fun p ↦
              (p.map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x)).roots.toFinset)
            hroots D.strictMono_root j]
          exact hC_tarski.preimage_tail.inter
            (isTarskiSemialgebraic_setOf_notMem_biUnion_roots_card_lt Fℤ j.val)
      · intro f hf
        have hfg : MvPolynomial.finSuccEquiv ℝ n (f.map (Int.castRingHom ℝ)) ∈ P.integerFamily :=
          Finset.mem_integerFamily.mpr ⟨f, hf, rfl⟩
        have hsi := D.signInvariant_eval₂_of_mem_stackCells hfg hE
        simpa only [MvPolynomial.eval₂_map, RingHom.id_comp, RingHom.coe_coe] using hsi
    obtain ⟨𝒞, h𝒞, htail, hcells⟩ := h𝒟.exists_succ_of_forall_exists_stack
      (fun E ↦ IsTarskiSemialgebraic E ∧
        ∀ f ∈ P, TauCeti.SignInvariant (fun y ↦ MvPolynomial.eval₂ (Int.castRingHom ℝ) y f) E)
      hstack
    refine ⟨𝒞, h𝒞, .succ (htail ▸ h𝒟_tarski) fun E hE ↦ (hcells E hE).1, ?_⟩
    intro f hf E hE
    exact (hcells E hE).2 f hf

/-- Generic CAD disjunction assembly lemma (`main.tex:256-259`): given a CAD `𝒟` of `ℝⁿ⁰`, a
predicate `P` truth-invariant on every cell of `𝒟`, and a formula predicate `CellProp` closed under
`.false` and `RealFormula.bigOr` such that every cell of `𝒟` is defined by a `CellProp` formula,
constructs a list `L` of true cells and a selector `TF` such that `bigOr (L.map TF)` satisfies
`CellProp` and defines `{y | P y}`. -/
theorem cad_qe_disjunction_aux {n₀ : ℕ} {𝒟 : Set (Set (Fin n₀ → ℝ))}
    (h𝒟 : TauCeti.IsCAD n₀ 𝒟) {P : (Fin n₀ → ℝ) → Prop}
    (hP : ∀ C ∈ 𝒟, ∀ x ∈ C, ∀ y ∈ C, P x ↔ P y)
    {CellProp : RealFormula n₀ → Prop}
    (hCell : ∀ C ∈ 𝒟, ∃ Ψ : RealFormula n₀, CellProp Ψ ∧ Ψ.solutionSet = C)
    (hFalse : CellProp .false)
    (hBigOr : ∀ L : List (RealFormula n₀), (∀ φ ∈ L, CellProp φ) → CellProp (.bigOr L)) :
    ∃ (L : List (Set (Fin n₀ → ℝ))) (TF : Set (Fin n₀ → ℝ) → RealFormula n₀),
      (∀ C ∈ L, C ∈ 𝒟 ∧ ∀ y ∈ C, P y) ∧
      (∀ C ∈ 𝒟, (∀ y ∈ C, P y) → C ∈ L) ∧
      (∀ C ∈ 𝒟, CellProp (TF C) ∧ (TF C).solutionSet = C) ∧
      CellProp (RealFormula.bigOr (L.map TF)) ∧
      ∀ y : Fin n₀ → ℝ, (RealFormula.bigOr (L.map TF)).Holds y ↔ P y := by
  classical
  have hTF : ∀ C : Set (Fin n₀ → ℝ),
      ∃ Ψ : RealFormula n₀, CellProp Ψ ∧ (C ∈ 𝒟 → Ψ.solutionSet = C) := by
    intro C
    by_cases hC : C ∈ 𝒟
    · obtain ⟨Ψ, hΨp, hΨ⟩ := hCell C hC
      exact ⟨Ψ, hΨp, fun _ ↦ hΨ⟩
    · exact ⟨.false, hFalse, fun h ↦ (hC h).elim⟩
  choose TF hTF_prop hTF_spec using hTF
  let trueSet : Set (Set (Fin n₀ → ℝ)) := {C ∈ 𝒟 | ∀ y ∈ C, P y}
  have hfin : trueSet.Finite := h𝒟.finite.subset (Set.sep_subset _ _)
  let L : List (Set (Fin n₀ → ℝ)) := hfin.toFinset.toList
  refine ⟨L, TF, ?_, ?_, fun C hC ↦ ⟨hTF_prop C, hTF_spec C hC⟩, hBigOr _ ?_, ?_⟩
  · intro C hCL
    exact hfin.mem_toFinset.mp (Finset.mem_toList.mp hCL)
  · intro C hC hPC
    exact Finset.mem_toList.mpr (hfin.mem_toFinset.mpr ⟨hC, hPC⟩)
  · intro φ hφ
    rw [List.mem_map] at hφ
    obtain ⟨C, _, rfl⟩ := hφ
    exact hTF_prop C
  · intro y
    rw [RealFormula.holds_bigOr_iff]
    constructor
    · rintro ⟨Ψ, hΨ, hy⟩
      rw [List.mem_map] at hΨ
      obtain ⟨C, hCL, rfl⟩ := hΨ
      obtain ⟨hC, hPC⟩ := hfin.mem_toFinset.mp (Finset.mem_toList.mp hCL)
      have hyC : y ∈ C := by
        rw [← hTF_spec C hC]
        exact (RealFormula.mem_solutionSet _ _).mpr hy
      exact hPC y hyC
    · intro hPy
      obtain ⟨C, hC, hyC⟩ := Set.mem_sUnion.mp (h𝒟.isPartition.sUnion_eq_univ ▸ Set.mem_univ y)
      have hPC : ∀ z ∈ C, P z := fun z hz ↦ (hP C hC y hyC z hz).mp hPy
      have hCL : C ∈ L := Finset.mem_toList.mpr (hfin.mem_toFinset.mpr ⟨hC, hPC⟩)
      refine ⟨TF C, List.mem_map_of_mem hCL, ?_⟩
      rw [← RealFormula.mem_solutionSet, hTF_spec C hC]
      exact hyC

/-- **Tarski-preserving CAD solution formula construction (`main.tex:256-259`)**:
When every cell `C ∈ 𝒟` of the base CAD is defined by a quantifier-free Tarski formula
(`IsTarskiSemialgebraic C`), the cell formulas `TF(C)` and their finite disjunction
`⋁_{C ∈ 𝒟, P(C) ≡ true} TF(C)` are integer-coefficient Tarski formulas (`RealFormula.IsTarski`). -/
theorem cad_qe_tarski_formula_disjunction_tarski {n₀ : ℕ} {𝒟 : Set (Set (Fin n₀ → ℝ))}
    (h𝒟 : TauCeti.IsCAD n₀ 𝒟) (h𝒟_tarski : IsTarskiCAD n₀ 𝒟) {P : (Fin n₀ → ℝ) → Prop}
    (hP : ∀ C ∈ 𝒟, ∀ x ∈ C, ∀ y ∈ C, P x ↔ P y) :
    ∃ (L : List (Set (Fin n₀ → ℝ))) (TF : Set (Fin n₀ → ℝ) → RealFormula n₀),
      (∀ C ∈ L, C ∈ 𝒟 ∧ ∀ y ∈ C, P y) ∧
      (∀ C ∈ 𝒟, (∀ y ∈ C, P y) → C ∈ L) ∧
      (∀ C ∈ 𝒟, (TF C).IsTarski ∧ (TF C).solutionSet = C) ∧
      (RealFormula.bigOr (L.map TF)).IsTarski ∧
      ∀ y : Fin n₀ → ℝ, (RealFormula.bigOr (L.map TF)).Holds y ↔ P y :=
  cad_qe_disjunction_aux h𝒟 hP
    (fun _ hC ↦ h𝒟_tarski.isTarskiSemialgebraic hC)
    RealFormula.isTarski_false (fun _ hL ↦ RealFormula.isTarski_bigOr hL)

end Papers.arxiv_2302_06814
