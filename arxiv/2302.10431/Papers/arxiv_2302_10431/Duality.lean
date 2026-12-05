module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srinivasan Arunachalam, Joao F. Doriguello,
   Rahul Jain, "A note on the partition bound for one-way classical communication complexity",
   arXiv:2302.10431v1, https://arxiv.org/abs/2302.10431v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10431.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Linear Programming Duality for the One-Way Partition Bound

This module establishes weak duality, primal and dual attainment, and strong duality between the
primal and dual linear programs defining the one-way `ε`-partition bound in Definition 2 of
`arXiv:2302.10431` (`main.tex:194-218`), using `Matrix.exists_isGreatest_isLeast_dotProduct` from
`CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming`.

## Main results

* `dual_obj_le_primal_obj`: weak duality between any feasible dual and primal solutions.
* `exists_optimal_primal_dual`: strong duality and attainment of both primal and dual optima.
* `oneWayPartitionBound_isLeast`: the one-way partition bound is attained by a feasible primal
  solution.
* `oneWayPartitionBound_eq_dual`: strong LP duality `oneWayPartitionBound ε f =
  oneWayPartitionDual ε f`.
* `one_le_oneWayPartitionBound`: `1 ≤ oneWayPartitionBound ε f` for nonempty `X` and `Z`.
-/

public section

namespace Papers.arxiv_2302_10431

open Matrix

section Duality

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- Weak duality for the one-way partition bound linear program: every feasible dual solution has
objective at most the objective of any feasible primal solution. -/
theorem dual_obj_le_primal_obj {ε : ℝ} {f : X → Y → Option Z}
    {s : PrimalSolution X Y Z} {d : DualSolution X Y Z}
    (hs : s.IsFeasible ε f) (hd : d.IsFeasible f) :
    d.obj ε f ≤ s.obj := by
  classical
  have hs1 := hs.cover
  have hs2 := hs.marginal
  have hs3 := hs.correct
  have hs4 := hs.wSet_nonneg
  have hs5 := hs.wOut_nonneg
  have hd1 := hd.fiber_le
  have hd2 := hd.sum_lamSet_le
  have hd3 := hd.mu_nonneg
  have hstep1 :
      ∑ p : X × Y with (f p.1 p.2).isSome, (1 - ε) * d.mu p.1 p.2 ≤
        ∑ p : X × Y with (f p.1 p.2).isSome,
          (∑ A : Finset X with p.1 ∈ A,
            ∑ z : Z with f p.1 p.2 = some z, s.wOut A p.2 z) * d.mu p.1 p.2 := by
    refine Finset.sum_le_sum fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hp
    have hinner :
        (∑ A : Finset X with p.1 ∈ A, ∑ z' : Z with f p.1 p.2 = some z', s.wOut A p.2 z') =
          ∑ A : Finset X with p.1 ∈ A, s.wOut A p.2 z := by
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.sum_eq_single z]
      · intro z' hz' hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hz, Option.some.injEq] at hz'
        exact absurd hz'.symm hne
      · intro hz'
        simp [hz] at hz'
    rw [hinner]
    have hfeas : 1 - ε ≤ ∑ A : Finset X with p.1 ∈ A, s.wOut A p.2 z := by
      convert hs3 p.1 p.2 z hz
    exact mul_le_mul_of_nonneg_right hfeas (hd3 p.1 p.2)
  have hstep2 :
      (∑ p : X × Y with (f p.1 p.2).isSome,
        (∑ A : Finset X with p.1 ∈ A,
          ∑ z : Z with f p.1 p.2 = some z, s.wOut A p.2 z) * d.mu p.1 p.2) =
      ∑ A : Finset X, ∑ y : Y, ∑ z : Z,
        s.wOut A y z * (∑ x ∈ A with f x y = some z, d.mu x y) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    have hL :
        (∑ p : X × Y with (f p.1 p.2).isSome, ∑ A : Finset X with p.1 ∈ A,
          ∑ z : Z with f p.1 p.2 = some z, s.wOut A p.2 z * d.mu p.1 p.2) =
        ∑ x : X, ∑ y : Y, ∑ A : Finset X, ∑ z : Z,
          if x ∈ A ∧ f x y = some z then s.wOut A y z * d.mu x y else 0 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hsome : (f x y).isSome
      · simp only [hsome, ↓reduceIte, Finset.sum_filter]
        refine Finset.sum_congr rfl fun A _ => ?_
        by_cases hxA : x ∈ A
        · simp [hxA]
        · simp [hxA]
      · simp only [hsome, Bool.false_eq_true, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun z _ => ?_
        split_ifs with hcond
        · exfalso
          simp [hcond.2] at hsome
        · rfl
    have hR :
        (∑ A : Finset X, ∑ y : Y, ∑ z : Z,
          ∑ x ∈ A with f x y = some z, s.wOut A y z * d.mu x y) =
        ∑ A : Finset X, ∑ y : Y, ∑ z : Z, ∑ x : X,
          if x ∈ A ∧ f x y = some z then s.wOut A y z * d.mu x y else 0 := by
      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_filter]
      rw [← Finset.sum_subset (Finset.subset_univ A)]
      · refine Finset.sum_congr rfl fun x hxA => by simp [hxA]
      · intro x _ hxA
        simp [hxA]
    rw [hL, hR]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext y; arg 2; ext A; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  have hstep3 :
      (∑ A : Finset X, ∑ y : Y, ∑ z : Z,
        s.wOut A y z * (∑ x ∈ A with f x y = some z, d.mu x y)) ≤
      ∑ A : Finset X, s.wSet A * (∑ y : Y, d.lamSet A y) := by
    refine Finset.sum_le_sum fun A _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    calc ∑ z : Z, s.wOut A y z * (∑ x ∈ A with f x y = some z, d.mu x y)
        ≤ ∑ z : Z, s.wOut A y z * d.lamSet A y := by
          refine Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (by convert hd1 A y z) (hs5 A y z)
      _ = (∑ z : Z, s.wOut A y z) * d.lamSet A y := (Finset.sum_mul ..).symm
      _ = s.wSet A * d.lamSet A y := by rw [hs2 A y]
  have hstep4 :
      ∑ A : Finset X, s.wSet A * (∑ y : Y, d.lamSet A y) ≤
        s.obj + ∑ x : X, d.lamX x := by
    calc ∑ A : Finset X, s.wSet A * (∑ y : Y, d.lamSet A y)
        ≤ ∑ A : Finset X, s.wSet A * (1 + ∑ x ∈ A, d.lamX x) :=
          Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (hd2 A) (hs4 A)
      _ = (∑ A : Finset X, s.wSet A) + ∑ A : Finset X, ∑ x ∈ A, s.wSet A * d.lamX x := by
          simp_rw [mul_add, mul_one, Finset.sum_add_distrib, Finset.mul_sum]
      _ = s.obj + ∑ x : X, (∑ A : Finset X with x ∈ A, s.wSet A) * d.lamX x := by
          rw [PrimalSolution.obj_eq]
          congr 1
          have hswap :
              (∑ A : Finset X, ∑ x ∈ A, s.wSet A * d.lamX x) =
              ∑ A : Finset X, ∑ x : X, if x ∈ A then s.wSet A * d.lamX x else 0 := by
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [← Finset.sum_subset (Finset.subset_univ A)]
            · refine Finset.sum_congr rfl fun x hx => by simp [hx]
            · intro x _ hx; simp [hx]
          rw [hswap, Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul, Finset.sum_filter]
      _ = s.obj + ∑ x : X, d.lamX x := by
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          have hx1 : (∑ A : Finset X with x ∈ A, s.wSet A) = 1 := by convert hs1 x
          rw [hx1, one_mul]
  rw [DualSolution.obj_eq]
  linarith

/-! ### Matrix encoding for strong LP duality -/

private abbrev LPIdxRow (X Y Z : Type*) := (Finset X × Y × Z) ⊕ Finset X ⊕ (X × Y)
private abbrev LPIdxCol (X Y : Type*) := (X × Y) ⊕ (Finset X × Y) ⊕ X

private noncomputable def lpMatrix (f : X → Y → Option Z) :
    Matrix (LPIdxRow X Y Z) (LPIdxCol X Y) ℝ :=
  let := Classical.decEq X
  let := Classical.decEq Y
  let := Classical.decEq Z
  fun i j =>
    match i, j with
    | .inl (A, y, z), .inl (x, y') =>
        if y' = y ∧ x ∈ A ∧ f x y = some z then 1 else 0
    | .inl (A, y, _), .inr (.inl (A', y')) =>
        if A' = A ∧ y' = y then -1 else 0
    | .inl _, .inr (.inr _) => 0
    | .inr (.inl _), .inl _ => 0
    | .inr (.inl A), .inr (.inl (A', _)) =>
        if A' = A then 1 else 0
    | .inr (.inl A), .inr (.inr x) =>
        if x ∈ A then -1 else 0
    | .inr (.inr (x, y)), .inl (x', y') =>
        if x' = x ∧ y' = y then -1 else 0
    | .inr (.inr _), .inr _ => 0

private def lpRhs : LPIdxRow X Y Z → ℝ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 0

private def lpObj (ε : ℝ) (f : X → Y → Option Z) : LPIdxCol X Y → ℝ
  | .inl (x, y) => if (f x y).isSome then 1 - ε else 0
  | .inr (.inl _) => 0
  | .inr (.inr _) => -1

private def encodeDual (d : DualSolution X Y Z) : LPIdxCol X Y → ℝ
  | .inl (x, y) => d.mu x y
  | .inr (.inl (A, y)) => d.lamSet A y
  | .inr (.inr x) => d.lamX x

private def decodeDual (v : LPIdxCol X Y → ℝ) : DualSolution X Y Z where
  mu x y := v (.inl (x, y))
  lamSet A y := v (.inr (.inl (A, y)))
  lamX x := v (.inr (.inr x))

private noncomputable def encodePrimal (ε : ℝ) (f : X → Y → Option Z)
    (s : PrimalSolution X Y Z) : LPIdxRow X Y Z → ℝ :=
  let := Classical.decEq X
  fun
  | .inl (A, y, z) => s.wOut A y z
  | .inr (.inl A) => s.wSet A
  | .inr (.inr (x, y)) =>
      match f x y with
      | some z => (∑ A : Finset X with x ∈ A, s.wOut A y z) - (1 - ε)
      | none => 0

private def decodePrimal (u : LPIdxRow X Y Z → ℝ) : PrimalSolution X Y Z where
  wSet A := u (.inr (.inl A))
  wOut A y z := u (.inl (A, y, z))

omit [Fintype Z] in
private theorem lpObj_dotProduct_encodeDual (ε : ℝ) (f : X → Y → Option Z)
    (d : DualSolution X Y Z) :
    lpObj ε f ⬝ᵥ encodeDual d = d.obj ε f := by
  classical
  rw [DualSolution.obj_eq]
  simp only [dotProduct, Fintype.sum_sum_type, lpObj, encodeDual, zero_mul, Finset.sum_const_zero,
    zero_add, neg_mul, one_mul, Finset.sum_neg_distrib]
  rw [sub_eq_add_neg]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

omit [Fintype Z] in
private theorem lpMatrix_mulVec_encodeDual_le_iff [Nonempty Z] (f : X → Y → Option Z)
    (d : DualSolution X Y Z) :
    lpMatrix f *ᵥ encodeDual d ≤ lpRhs ↔ d.IsFeasible f := by
  classical
  have hrow1 (A : Finset X) (y : Y) (z : Z) :
      (lpMatrix f *ᵥ encodeDual d) (.inl (A, y, z)) =
        (∑ x ∈ A with f x y = some z, d.mu x y) - d.lamSet A y := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, lpMatrix, encodeDual, zero_mul,
      Finset.sum_const_zero, add_zero]
    rw [sub_eq_add_neg]
    congr 1
    · rw [Fintype.sum_prod_type]
      have hsub :
          (∑ x : X, ∑ y' : Y,
            (if y' = y ∧ x ∈ A ∧ f x y = some z then (1 : ℝ) else 0) * d.mu x y') =
          ∑ x : X, if x ∈ A ∧ f x y = some z then d.mu x y else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single y]
        · by_cases h : x ∈ A ∧ f x y = some z <;> simp [h]
        · intro y' _ hy'
          simp [hy']
        · intro hy; exact absurd (Finset.mem_univ y) hy
      rw [hsub, Finset.sum_filter]
      rw [← Finset.sum_subset (Finset.subset_univ A)]
      · refine Finset.sum_congr rfl fun x hx => by simp [hx]
      · intro x _ hx; simp [hx]
    · rw [Finset.sum_eq_single (A, y)]
      · simp
      · intro p _ hp
        have : ¬(p.1 = A ∧ p.2 = y) := fun h => hp (Prod.ext h.1 h.2)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ (A, y)) h
  have hrow2 (A : Finset X) :
      (lpMatrix f *ᵥ encodeDual d) (.inr (.inl A)) =
        (∑ y : Y, d.lamSet A y) - ∑ x ∈ A, d.lamX x := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, lpMatrix, encodeDual, zero_mul,
      Finset.sum_const_zero, zero_add]
    rw [sub_eq_add_neg]
    congr 1
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single A]
      · simp
      · intro A' _ hA'
        simp [hA']
      · intro h; exact absurd (Finset.mem_univ A) h
    · rw [← Finset.sum_neg_distrib, ← Finset.sum_subset (Finset.subset_univ A)]
      · refine Finset.sum_congr rfl fun x hx => by simp [hx]
      · intro x _ hx; simp [hx]
  have hrow3 (x : X) (y : Y) :
      (lpMatrix f *ᵥ encodeDual d) (.inr (.inr (x, y))) = -d.mu x y := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, lpMatrix, encodeDual, zero_mul,
      Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single (x, y)]
    · simp
    · intro p _ hp
      have : ¬(p.1 = x ∧ p.2 = y) := fun h => hp (Prod.ext h.1 h.2)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ (x, y)) h
  constructor
  · intro h
    have h1 : ∀ A y z, (∑ x ∈ A with f x y = some z, d.mu x y) ≤ d.lamSet A y := fun A y z => by
      have hi := h (.inl (A, y, z))
      rw [hrow1, lpRhs] at hi
      linarith
    have h2 : ∀ A, (∑ y : Y, d.lamSet A y) ≤ 1 + ∑ x ∈ A, d.lamX x := fun A => by
      have hi := h (.inr (.inl A))
      rw [hrow2, lpRhs] at hi
      linarith
    have h3 : ∀ x y, 0 ≤ d.mu x y := fun x y => by
      have hi := h (.inr (.inr (x, y)))
      rw [hrow3, lpRhs] at hi
      linarith
    have h4 : ∀ A y, 0 ≤ d.lamSet A y := fun A y => by
      obtain ⟨z₀⟩ := ‹Nonempty Z›
      exact (Finset.sum_nonneg fun x _ => h3 x y).trans (h1 A y z₀)
    refine ⟨?_, h2, h3, h4⟩
    intro A y z
    convert h1 A y z
  · rintro ⟨hd1, hd2, hd3, _⟩ i
    rcases i with ⟨A, y, z⟩ | A | ⟨x, y⟩
    · rw [hrow1, lpRhs]
      have h1 : (∑ x ∈ A with f x y = some z, d.mu x y) ≤ d.lamSet A y := by convert hd1 A y z
      linarith
    · rw [hrow2, lpRhs]
      linarith [hd2 A]
    · rw [hrow3, lpRhs]
      linarith [hd3 x y]

private theorem dotProduct_lpRhs (u : LPIdxRow X Y Z → ℝ) :
    u ⬝ᵥ lpRhs = (decodePrimal u).obj := by
  rw [PrimalSolution.obj_eq]
  simp only [dotProduct, Fintype.sum_sum_type, lpRhs, mul_zero, Finset.sum_const_zero, zero_add,
    add_zero, mul_one, decodePrimal]

private theorem vecMul_lpMatrix_iff [DecidableEq X] [DecidableEq Z]
    (ε : ℝ) (f : X → Y → Option Z) (u : LPIdxRow X Y Z → ℝ) :
    u ᵥ* lpMatrix f = lpObj ε f ↔
      (∀ x y, (∑ A : Finset X with x ∈ A,
          ∑ z : Z with f x y = some z, u (.inl (A, y, z))) - u (.inr (.inr (x, y))) =
          if (f x y).isSome then 1 - ε else 0) ∧
      (∀ A y, ∑ z : Z, u (.inl (A, y, z)) = u (.inr (.inl A))) ∧
      (∀ x : X, ∑ A : Finset X with x ∈ A, u (.inr (.inl A)) = 1) := by
  classical
  have hcol1 (x : X) (y : Y) :
      (u ᵥ* lpMatrix f) (.inl (x, y)) =
        (∑ A : Finset X with x ∈ A,
          ∑ z : Z with f x y = some z, u (.inl (A, y, z))) - u (.inr (.inr (x, y))) := by
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, lpMatrix, mul_zero,
      Finset.sum_const_zero, zero_add]
    rw [sub_eq_add_neg]
    congr 1
    · rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.sum_eq_single y]
      · by_cases hxA : x ∈ A
        · simp only [hxA, true_and, ↓reduceIte, Finset.sum_filter]
          refine Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
        · simp [hxA]
      · intro y' _ hy'
        refine Finset.sum_eq_zero fun z _ => ?_
        have : y ≠ y' := hy'.symm
        simp [this]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    · rw [Finset.sum_eq_single (x, y)]
      · simp
      · intro p _ hp
        have : ¬(x = p.1 ∧ y = p.2) := fun h => hp (Prod.ext h.1.symm h.2.symm)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ (x, y)) h
  have hcol2 (A : Finset X) (y : Y) :
      (u ᵥ* lpMatrix f) (.inr (.inl (A, y))) =
        -(∑ z : Z, u (.inl (A, y, z))) + u (.inr (.inl A)) := by
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, lpMatrix, mul_zero,
      Finset.sum_const_zero, add_zero]
    congr 1
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single A]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
        · simp [Finset.sum_neg_distrib]
        · intro y' _ hy'
          refine Finset.sum_eq_zero fun z _ => ?_
          have : y ≠ y' := hy'.symm
          simp [this]
        · intro hy; exact absurd (Finset.mem_univ y) hy
      · intro A' _ hA'
        refine Finset.sum_eq_zero fun p _ => ?_
        have : A ≠ A' := hA'.symm
        simp [this]
      · intro hA; exact absurd (Finset.mem_univ A) hA
    · rw [Finset.sum_eq_single A]
      · simp
      · intro A' _ hA'
        have : A ≠ A' := hA'.symm
        simp [this]
      · intro hA; exact absurd (Finset.mem_univ A) hA
  have hcol3 (x : X) :
      (u ᵥ* lpMatrix f) (.inr (.inr x)) = -(∑ A : Finset X with x ∈ A, u (.inr (.inl A))) := by
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, lpMatrix, mul_zero,
      Finset.sum_const_zero, zero_add, add_zero]
    rw [← Finset.sum_neg_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ => by split_ifs <;> simp
  constructor
  · intro h
    refine ⟨fun x y => ?_, fun A y => ?_, fun x => ?_⟩
    · have h1 := congr_fun h (.inl (x, y))
      rw [hcol1, lpObj] at h1
      exact h1
    · have h2 := congr_fun h (.inr (.inl (A, y)))
      rw [hcol2, lpObj] at h2
      linarith
    · have h3 := congr_fun h (.inr (.inr x))
      rw [hcol3, lpObj] at h3
      linarith
  · rintro ⟨h1, h2, h3⟩
    funext j
    rcases j with ⟨x, y⟩ | ⟨A, y⟩ | x
    · rw [hcol1, lpObj]; exact h1 x y
    · rw [hcol2, lpObj]; linarith [h2 A y]
    · rw [hcol3, lpObj]; linarith [h3 x]

private theorem decodePrimal_isFeasible {ε : ℝ} {f : X → Y → Option Z}
    {u : LPIdxRow X Y Z → ℝ} (hu0 : 0 ≤ u) (hu : u ᵥ* lpMatrix f = lpObj ε f) :
    (decodePrimal u).IsFeasible ε f := by
  classical
  obtain ⟨h1, h2, h3⟩ := (vecMul_lpMatrix_iff ε f u).mp hu
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    dsimp only [decodePrimal]
    convert h3 x
  · intro A y
    exact h2 A y
  · intro x y z hxyz
    have hxy := h1 x y
    have hinner :
        (∑ A : Finset X with x ∈ A, ∑ z' : Z with f x y = some z', u (.inl (A, y, z'))) =
          ∑ A : Finset X with x ∈ A, u (.inl (A, y, z)) := by
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.sum_eq_single z]
      · intro z' hz' hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hxyz, Option.some.injEq] at hz'
        exact absurd hz'.symm hne
      · intro hz'; simp [hxyz] at hz'
    rw [hinner] at hxy
    simp only [hxyz, Option.isSome_some, ↓reduceIte] at hxy
    have hslack : 0 ≤ u (.inr (.inr (x, y))) := hu0 (.inr (.inr (x, y)))
    have hle : 1 - ε ≤ ∑ A : Finset X with x ∈ A, u (.inl (A, y, z)) := by linarith
    dsimp only [decodePrimal]
    convert hle
  · intro A
    exact hu0 (.inr (.inl A))
  · intro A y z
    exact hu0 (.inl (A, y, z))

private theorem encodePrimal_valid {ε : ℝ} {f : X → Y → Option Z}
    {s : PrimalSolution X Y Z} (hs : s.IsFeasible ε f) :
    0 ≤ encodePrimal ε f s ∧ encodePrimal ε f s ᵥ* lpMatrix f = lpObj ε f ∧
      encodePrimal ε f s ⬝ᵥ lpRhs = s.obj := by
  classical
  obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := hs
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rcases i with ⟨A, y, z⟩ | A | ⟨x, y⟩
    · exact hs5 A y z
    · exact hs4 A
    · change 0 ≤ encodePrimal ε f s (.inr (.inr (x, y)))
      dsimp only [encodePrimal]
      cases hxy : f x y with
      | none => exact le_rfl
      | some z =>
        have hle : 1 - ε ≤ ∑ A : Finset X with x ∈ A, s.wOut A y z := by convert hs3 x y z hxy
        dsimp only
        linarith
  · rw [vecMul_lpMatrix_iff]
    refine ⟨fun x y => ?_, fun A y => hs2 A y, fun x => by dsimp only [encodePrimal]; convert hs1 x⟩
    dsimp only [encodePrimal]
    cases hxy : f x y with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, sub_zero]
      refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun z hz => ?_
      simp at hz
    | some z =>
      simp only [Option.isSome_some, ↓reduceIte]
      have hinner :
          (∑ A : Finset X with x ∈ A, ∑ z' : Z with some z = some z', s.wOut A y z') =
            ∑ A : Finset X with x ∈ A, s.wOut A y z := by
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.sum_eq_single z]
        · intro z' hz' hne
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.some.injEq] at hz'
          exact absurd hz'.symm hne
        · intro hz'; simp at hz'
      rw [hinner]
      have heq : (∑ A : Finset X with x ∈ A, s.wOut A y z) =
          (let := Classical.decEq X; ∑ A : Finset X with x ∈ A, s.wOut A y z) := by
        convert rfl
      rw [← heq]
      ring
  · rw [dotProduct_lpRhs]
    rfl

/-- **Strong duality and attainment** for the one-way partition bound linear program
(`main.tex:194-218`): for every `ε ≥ 0` and nonempty finite `Z`, there exist feasible primal
and dual solutions attaining the common optimal value. -/
theorem exists_optimal_primal_dual [Nonempty Z] {ε : ℝ} (hε : 0 ≤ ε)
    (f : X → Y → Option Z) :
    ∃ v : ℝ,
      IsLeast (PrimalSolution.obj '' {s : PrimalSolution X Y Z | s.IsFeasible ε f}) v ∧
      IsGreatest ((fun d : DualSolution X Y Z => d.obj ε f) '' {d | d.IsFeasible f}) v := by
  have hP : ∃ x, lpMatrix f *ᵥ x ≤ lpRhs :=
    ⟨encodeDual DualSolution.zero,
      (lpMatrix_mulVec_encodeDual_le_iff f DualSolution.zero).mpr (DualSolution.zero_isFeasible f)⟩
  obtain ⟨hu0, huM, _⟩ := encodePrimal_valid (PrimalSolution.singleton_isFeasible hε f)
  have hD : ∃ y, 0 ≤ y ∧ y ᵥ* lpMatrix f = lpObj ε f :=
    ⟨encodePrimal ε f (PrimalSolution.singleton f), hu0, huM⟩
  obtain ⟨v, hmax, hmin⟩ :=
    Matrix.exists_isGreatest_isLeast_dotProduct (lpMatrix f) lpRhs (lpObj ε f) hP hD
  refine ⟨v, ?_, ?_⟩
  · constructor
    · obtain ⟨u, ⟨hu0', huM'⟩, huv⟩ := hmin.1
      dsimp only at huv
      exact ⟨decodePrimal u, decodePrimal_isFeasible hu0' huM', by rw [← dotProduct_lpRhs, huv]⟩
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨hu0', huM', huobj⟩ := encodePrimal_valid hs
      exact huobj ▸ hmin.2 ⟨encodePrimal ε f s, ⟨hu0', huM'⟩, rfl⟩
  · constructor
    · obtain ⟨x, hx, hxv⟩ := hmax.1
      dsimp only at hxv
      have hxe : encodeDual (decodeDual (Z := Z) x) = x := by
        funext j; rcases j with ⟨_, _⟩ | ⟨_, _⟩ | _ <;> rfl
      refine ⟨decodeDual (Z := Z) x, (lpMatrix_mulVec_encodeDual_le_iff f _).mp (hxe.symm ▸ hx), ?_⟩
      dsimp only
      rw [← lpObj_dotProduct_encodeDual, hxe, hxv]
    · rintro _ ⟨d, hd, rfl⟩
      dsimp only
      rw [← lpObj_dotProduct_encodeDual]
      exact hmax.2 ⟨encodeDual d, (lpMatrix_mulVec_encodeDual_le_iff f d).mpr hd, rfl⟩

/-- **Strong LP duality** (`main.tex:194-218`): the primal and dual linear programs for the one-way
`ε`-partition bound have the same optimal value. -/
theorem oneWayPartitionBound_eq_dual [Nonempty Z] {ε : ℝ} (hε : 0 ≤ ε)
    (f : X → Y → Option Z) :
    oneWayPartitionBound ε f = oneWayPartitionDual ε f := by
  obtain ⟨v, hleast, hgreatest⟩ := exists_optimal_primal_dual hε f
  rw [oneWayPartitionBound_eq_sInf, hleast.csInf_eq, oneWayPartitionDual_eq_sSup,
    hgreatest.csSup_eq]

end Duality

section DualAttainment

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Finite Z]

/-- The dual LP supremum `oneWayPartitionDual ε f` is attained by a feasible dual solution. -/
theorem oneWayPartitionDual_isGreatest [Nonempty Z] {ε : ℝ} (hε : 0 ≤ ε)
    (f : X → Y → Option Z) :
    IsGreatest ((fun d : DualSolution X Y Z => d.obj ε f) '' {d | d.IsFeasible f})
      (oneWayPartitionDual ε f) := by
  let := Fintype.ofFinite Z
  obtain ⟨v, _, hgreatest⟩ := exists_optimal_primal_dual hε f
  rwa [oneWayPartitionDual_eq_sSup, hgreatest.csSup_eq]

end DualAttainment

section PrimalAttainment

variable {X Y Z : Type*} [Fintype X] [Finite Y] [Fintype Z]

/-- The primal LP infimum `oneWayPartitionBound ε f` is attained by a feasible primal solution. -/
theorem oneWayPartitionBound_isLeast [Nonempty Z] {ε : ℝ} (hε : 0 ≤ ε)
    (f : X → Y → Option Z) :
    IsLeast (PrimalSolution.obj '' {s : PrimalSolution X Y Z | s.IsFeasible ε f})
      (oneWayPartitionBound ε f) := by
  let := Fintype.ofFinite Y
  obtain ⟨v, hleast, _⟩ := exists_optimal_primal_dual hε f
  rwa [oneWayPartitionBound_eq_sInf, hleast.csInf_eq]

/-- For nonempty `X` and `Z` and `ε ≥ 0`, `1 ≤ oneWayPartitionBound ε f`. -/
theorem one_le_oneWayPartitionBound [Nonempty X] [Nonempty Z] {ε : ℝ} (hε : 0 ≤ ε)
    (f : X → Y → Option Z) :
    1 ≤ oneWayPartitionBound ε f := by
  obtain ⟨s, hs, hsobj⟩ := (oneWayPartitionBound_isLeast hε f).1
  rw [← hsobj]
  exact PrimalSolution.one_le_obj hs

/-- For nonempty `X` and `Z` and `ε ≥ 0`, `0 < oneWayPartitionBound ε f`. -/
theorem oneWayPartitionBound_pos [Nonempty X] [Nonempty Z] {ε : ℝ} (hε : 0 ≤ ε)
    (f : X → Y → Option Z) :
    0 < oneWayPartitionBound ε f :=
  lt_of_lt_of_le zero_lt_one (one_le_oneWayPartitionBound hε f)

/-- Every feasible primal solution upper-bounds `oneWayPartitionBound ε f`. -/
theorem oneWayPartitionBound_le_obj [Nonempty Z] {ε : ℝ} (hε : 0 ≤ ε)
    {f : X → Y → Option Z} {s : PrimalSolution X Y Z} (hs : s.IsFeasible ε f) :
    oneWayPartitionBound ε f ≤ s.obj :=
  (oneWayPartitionBound_isLeast hε f).2 ⟨s, hs, rfl⟩

end PrimalAttainment

end Papers.arxiv_2302_10431
