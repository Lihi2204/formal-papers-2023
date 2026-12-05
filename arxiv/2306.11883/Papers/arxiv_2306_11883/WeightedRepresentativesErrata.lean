module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton A. Klyachko, Mikhail S. Terekhov,
   "Invariant systems of weighted representatives", arXiv:2306.11883 (v3),
   https://arxiv.org/abs/2306.11883, DOI: https://doi.org/10.1007/s10801-025-01400-y. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2306_11883.WeightedRepresentatives
public import Papers.arxiv_2306_11883.TadpoleStructure
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith

/-!
# Counterexamples and Witnesses for Weighted Representatives (`arXiv:2306.11883v3`)

Formalizes the Section 1 / Section 4 weighted-representative counterexamples, the repaired
support-hitting student-council theorem, and the positive `cycleGraph 6` intended-domain witness
in Klyachko–Terekhov, *Invariant systems of weighted representatives* (`arXiv:2306.11883v3`,
`DOR-PR-E.TEX`):

1. **Unbounded total weight counterexample** (`not_bddAbove_weightedRep`):
   for `G = Unit`, `U = ℕ`, `W = {0, 1}`, `ℱ = {1_{≤ n} | n : ℕ}`, and `X = {0}`, all explicitly
   stated hypotheses hold while `¬ BddAbove (totalWeight '' ℱ)`.
2. **Bounded-weight `M = 3/2` disproof of `IsWeightedRepSystem ℱ Y`**
   (`counterexample_weightedRep_bounded_sum_ge_one`):
   for `G = Multiplicative (ZMod 10)` acting on `U = ZMod 10 ⊕ Unit`, `W = {0, 1/2}`, and
   `maxTotalWeight ℱ = 3/2`, a `6`-element weighted representative system `X` exists while every
   `G`-invariant weighted representative system `Y` has `|Y| ≥ 10 > 6 * (3/2)`.
3. **Student-council weighted disproof and repaired support-hitting bound** (`studentDigraphAdj`,
   `studentStarWeight`, `counterexample_studentCouncil_weighted`,
   `studentCouncil_supportHitting_repaired`):
   on the `268`-vertex directed graph `Fin 2 ⊕ ZMod 266` with `10`-vertex inward star weights
   (`maxTotalWeight ℱ = 4`), a `40`-vertex weighted council `X` exists while every
   `(Aut Γ)`-invariant weighted council `Y` contains all `266` vertices of `ZMod 266`
   (`266 > 160`); on any digraph `(V, r)`, the repaired theorem yields an `(Aut r)`-invariant
   support-hitting council `Y` of size `≤ 4 * X.ncard ≤ 160`.
4. **Positive intended-domain witness** (`witness_symmetrizeWeightedRep_cycleSix`):
   on `SimpleGraph.cycleGraph 6`, `symmetrizeWeightedRep` returns `Y = Set.univ`
   (`|Y| = 6 ≤ 3 * 2`), meeting every positive support.

## Main declarations

- `Papers.«arxiv-2306.11883».not_bddAbove_weightedRep`
- `Papers.«arxiv-2306.11883».counterexample_weightedRep_bounded_sum_ge_one`
- `Papers.«arxiv-2306.11883».studentDigraphAdj`, `Papers.«arxiv-2306.11883».studentDigraphAdj_def`
- `Papers.«arxiv-2306.11883».studentStarWeight`, `Papers.«arxiv-2306.11883».studentStarWeight_def`
- `Papers.«arxiv-2306.11883».counterexample_studentCouncil_weighted`
- `Papers.«arxiv-2306.11883».studentCouncil_supportHitting_repaired`
- `Papers.«arxiv-2306.11883».witness_symmetrizeWeightedRep_cycleSix`
-/

public section

namespace Papers.arxiv_2306_11883

open SimpleGraph
open scoped Pointwise BigOperators

/-! ### 1. Weighted-Representative Counterexamples, Repaired Bound, and Positive Witness -/

section WeightedCounterexamples

/-- **Counterexample (missing boundedness hypothesis in `DOR-PR-E.TEX` lines 180–215)**:
for `G = Unit`, `U = ℕ`, `W = {0, 1}`, `ℱ = {1_{≤ n} | n : ℕ}`, and `X = {0}`, all explicitly
stated hypotheses hold (`W` is finite, `ℱ` is `Unit`-invariant of nonnegative finite-support
functions `ℕ → W`, and `X` is a finite weighted representative system), yet
`¬ BddAbove (totalWeight '' ℱ)`, so the maximum in the stated bound fails to exist. -/
theorem not_bddAbove_weightedRep :
    let W : Set ℚ := {0, 1}
    let ℱ : Set (ℕ → ℚ) := Set.range fun n : ℕ ↦ fun u : ℕ ↦ if u ≤ n then (1 : ℚ) else 0
    let X : Set ℕ := {0}
    W.Finite ∧
      IsWeightFamilyInvariant Unit ℱ ∧
      (∀ F ∈ ℱ, (Function.support F).Finite ∧ ∀ u, 0 ≤ F u ∧ F u ∈ W) ∧
      X.Finite ∧
      IsWeightedRepSystem ℱ X ∧
      ¬ BddAbove (totalWeight '' ℱ) := by
  let W : Set ℚ := {0, 1}
  let ℱ : Set (ℕ → ℚ) := Set.range fun n : ℕ ↦ fun u : ℕ ↦ if u ≤ n then (1 : ℚ) else 0
  let X : Set ℕ := {0}
  refine ⟨Set.toFinite W, ?_, ?_, Set.finite_singleton 0, ?_, ?_⟩
  · rw [isWeightFamilyInvariant_iff]
    rintro _ F ⟨n, rfl⟩
    refine ⟨n, funext fun u ↦ rfl⟩
  · rintro _ ⟨n, rfl⟩
    refine ⟨(Set.finite_Iic n).subset fun u hu ↦ by simp_all, fun u ↦ ?_⟩
    dsimp only; split_ifs <;> simp
  · rw [isWeightedRepSystem_iff_sum (Set.finite_singleton 0)]
    rintro _ ⟨n, rfl⟩
    have htoFin : (Set.finite_singleton (0 : ℕ)).toFinset = {0} := by ext x; simp
    rw [htoFin, Finset.sum_singleton]
    simp
  · rintro ⟨B, hB⟩
    let n : ℕ := Nat.ceil B
    have hn : B < (n + 1 : ℚ) := lt_add_of_le_of_pos (Nat.le_ceil B) zero_lt_one
    let F : ℕ → ℚ := fun u ↦ if u ≤ n then 1 else 0
    have hF_mem : F ∈ ℱ := ⟨n, rfl⟩
    have hsupp : Function.support F = ((Finset.range (n + 1) : Finset ℕ) : Set ℕ) := by
      ext u; simp [F]
    have hF_fin : (Function.support F).Finite := by rw [hsupp]; exact Finset.finite_toSet _
    have htot : totalWeight F = (n + 1 : ℚ) := by
      rw [totalWeight_eq_sum hF_fin]
      have hto : hF_fin.toFinset = Finset.range (n + 1) := by
        ext u; simp [hsupp]
      rw [hto]
      have hsum : ∑ u ∈ Finset.range (n + 1), F u = ∑ _u ∈ Finset.range (n + 1), (1 : ℚ) :=
        Finset.sum_congr rfl fun u hu ↦ by
          simp [F, Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)]
      rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add,
        Nat.cast_one]
    have hle := hB ⟨F, hF_mem, rfl⟩
    linarith

/-- **Disproof of `IsWeightedRepSystem ℱ Y` for bounded weights (`M = 3/2`, `DOR-PR-E.TEX`
lines 180–215)**: for `G = Multiplicative (ZMod 10)` acting on `U = ZMod 10 ⊕ Unit`,
`W = {0, 1/2}`, `ℱ = {(1/2) · 1_{inl i, inl (i+1), inr ()} | i : ZMod 10}`
(`maxTotalWeight ℱ = 3/2`), and `X = {inl 0, inl 2, inl 4, inl 6, inl 8, inr ()}` (`|X| = 6`),
all hypotheses (including uniform boundedness) hold, yet **no** `G`-invariant `Y` satisfies
`IsWeightedRepSystem ℱ Y` and `(Y.ncard : ℚ) ≤ (X.ncard : ℚ) * maxTotalWeight ℱ` (`10 > 9`). -/
theorem counterexample_weightedRep_bounded_sum_ge_one :
    let G := Multiplicative (ZMod 10)
    let U := ZMod 10 ⊕ Unit
    let _ : MulAction G U :=
      { smul := fun g u ↦ match u with
          | .inl i => .inl (g.toAdd + i)
          | .inr () => .inr ()
        one_smul := fun u ↦ by
          cases u with | inl i => exact congrArg Sum.inl (zero_add i) | inr _ => rfl
        mul_smul := fun g h u ↦ by
          cases u with
          | inl i => exact congrArg Sum.inl (add_assoc g.toAdd h.toAdd i)
          | inr _ => rfl }
    let W : Set ℚ := {0, (1 / 2 : ℚ)}
    let ℱ : Set (U → ℚ) := Set.range fun i : ZMod 10 ↦ fun u : U ↦
      if u = .inl i ∨ u = .inl (i + 1) ∨ u = .inr () then (1 / 2 : ℚ) else 0
    let X : Set U := {.inl 0, .inl 2, .inl 4, .inl 6, .inl 8, .inr ()}
    W.Finite ∧
      IsWeightFamilyInvariant G ℱ ∧
      (∀ F ∈ ℱ, (Function.support F).Finite ∧ ∀ u, 0 ≤ F u ∧ F u ∈ W) ∧
      BddAbove (totalWeight '' ℱ) ∧
      maxTotalWeight ℱ = (3 / 2 : ℚ) ∧
      X.Finite ∧
      X.ncard = 6 ∧
      IsWeightedRepSystem ℱ X ∧
      ¬ ∃ Y : Set U, Y.Finite ∧ IsInvariantSet G Y ∧ IsWeightedRepSystem ℱ Y ∧
        (Y.ncard : ℚ) ≤ (X.ncard : ℚ) * maxTotalWeight ℱ := by
  let G := Multiplicative (ZMod 10)
  let U := ZMod 10 ⊕ Unit
  let inst : MulAction G U :=
    { smul := fun g u ↦ match u with
        | .inl i => .inl (g.toAdd + i)
        | .inr () => .inr ()
      one_smul := fun u ↦ by
        cases u with | inl i => exact congrArg Sum.inl (zero_add i) | inr _ => rfl
      mul_smul := fun g h u ↦ by
        cases u with
        | inl i => exact congrArg Sum.inl (add_assoc g.toAdd h.toAdd i)
        | inr _ => rfl }
  let W : Set ℚ := {0, (1 / 2 : ℚ)}
  let mkF : ZMod 10 → U → ℚ := fun i u ↦
    if u = .inl i ∨ u = .inl (i + 1) ∨ u = .inr () then (1 / 2 : ℚ) else 0
  let ℱ : Set (U → ℚ) := Set.range mkF
  let X : Set U := {.inl 0, .inl 2, .inl 4, .inl 6, .inl 8, .inr ()}
  have hwt_F : ∀ i : ZMod 10, totalWeight (mkF i) = (3 / 2 : ℚ) := fun i ↦ by
    have hfin : (Function.support (mkF i)).Finite := Set.toFinite _
    rw [totalWeight_eq_sum hfin]
    have hne : (i : ZMod 10) ≠ i + 1 := fun h ↦
      absurd (by simpa [add_eq_left] using h : (1 : ZMod 10) = 0) (by decide)
    have hne' : (Sum.inl i : U) ≠ .inl (i + 1) := fun h ↦ hne (Sum.inl.inj h)
    have hto : hfin.toFinset = {.inl i, .inl (i + 1), .inr ()} := by
      ext u
      simp only [Set.Finite.mem_toFinset, Function.mem_support, mkF, Finset.mem_insert,
        Finset.mem_singleton]
      split_ifs with h <;> simp [h]
    rw [hto, Finset.sum_insert (by simp [hne']), Finset.sum_insert (by simp),
      Finset.sum_singleton]
    simp [mkF]
    norm_num
  have hbdd : BddAbove (totalWeight '' ℱ) := by
    refine ⟨(3 / 2 : ℚ), ?_⟩
    rintro _ ⟨F, ⟨i, rfl⟩, rfl⟩
    rw [hwt_F i]
  have hmax : maxTotalWeight ℱ = (3 / 2 : ℚ) := by
    refine le_antisymm (maxTotalWeight_le_of_forall (by norm_num) ?_) ?_
    · rintro _ ⟨i, rfl⟩; rw [hwt_F i]
    · rw [← hwt_F 0]
      refine totalWeight_le_maxTotalWeight (Set.toFinite W) ?_ hbdd (F := mkF 0) ⟨0, rfl⟩
      rintro _ ⟨i, rfl⟩
      exact ⟨Set.toFinite _, fun u ↦ by dsimp [mkF]; split_ifs <;> norm_num [W]⟩
  have hX_finset : X = (({.inl 0, .inl 2, .inl 4, .inl 6, .inl 8, .inr ()} : Finset U) :
      Set U) := by
    ext u; simp [X]
  have hX_card : X.ncard = 6 := by rw [hX_finset, Set.ncard_coe_finset]; decide
  have hX_rep : IsWeightedRepSystem ℱ X := by
    rw [isWeightedRepSystem_iff_sum (Set.toFinite X)]
    rintro _ ⟨i, rfl⟩
    have hmem_pair :
        ∃ j : ZMod 10, (j = i ∨ j = i + 1) ∧ Sum.inl j ∈ (Set.toFinite X).toFinset := by
      fin_cases i <;> first
        | exact ⟨0, Or.inl rfl, by simp [X]⟩ | exact ⟨2, Or.inr rfl, by simp [X]⟩
        | exact ⟨2, Or.inl rfl, by simp [X]⟩ | exact ⟨4, Or.inr rfl, by simp [X]⟩
        | exact ⟨4, Or.inl rfl, by simp [X]⟩ | exact ⟨6, Or.inr rfl, by simp [X]⟩
        | exact ⟨6, Or.inl rfl, by simp [X]⟩ | exact ⟨8, Or.inr rfl, by simp [X]⟩
        | exact ⟨8, Or.inl rfl, by simp [X]⟩ | exact ⟨0, Or.inr rfl, by simp [X]⟩
    obtain ⟨j, hj, hjX⟩ := hmem_pair
    have hinrX : (Sum.inr () : U) ∈ (Set.toFinite X).toFinset := by simp [X]
    have hsub : ({.inl j, .inr ()} : Finset U) ⊆ (Set.toFinite X).toFinset :=
      Finset.insert_subset_iff.mpr ⟨hjX, Finset.singleton_subset_iff.mpr hinrX⟩
    have hle : ∑ u ∈ ({.inl j, .inr ()} : Finset U), mkF i u ≤
        ∑ u ∈ (Set.toFinite X).toFinset, mkF i u :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ by
        dsimp [mkF]; split_ifs <;> norm_num
    have hpair : ∑ u ∈ ({.inl j, .inr ()} : Finset U), mkF i u = 1 := by
      rw [Finset.sum_pair (by simp)]
      have h1 : mkF i (.inl j) = (1 / 2 : ℚ) := by
        rcases hj with rfl | rfl <;> simp [mkF]
      have h2 : mkF i (.inr ()) = (1 / 2 : ℚ) := by simp [mkF]
      rw [h1, h2]; norm_num
    linarith
  refine ⟨Set.toFinite W, ?_, ?_, hbdd, hmax, Set.toFinite X, hX_card, hX_rep, ?_⟩
  · rw [isWeightFamilyInvariant_iff]
    rintro g _ ⟨i, rfl⟩
    refine ⟨i - g.toAdd, funext fun u ↦ ?_⟩
    cases u with
    | inl j =>
      have hsmul : g • (Sum.inl j : U) = .inl (g.toAdd + j) := rfl
      dsimp only
      rw [hsmul]
      simp only [Sum.inl.injEq, reduceCtorEq, or_false]
      have hiff : (g.toAdd + j = i ∨ g.toAdd + j = i + 1) ↔
          (j = i - g.toAdd ∨ j = i - g.toAdd + 1) := by
        constructor <;> rintro (h | h)
        · exact Or.inl (by rw [← h]; ring)
        · exact Or.inr (by rw [eq_sub_of_add_eq' h]; ring)
        · exact Or.inl (by rw [h]; ring)
        · exact Or.inr (by rw [h]; ring)
      simp [hiff]
    | inr a =>
      cases a
      have hsmul : g • (Sum.inr () : U) = .inr () := rfl
      dsimp only
      rw [hsmul]
      simp
  · rintro _ ⟨i, rfl⟩
    exact ⟨Set.toFinite _, fun u ↦ by dsimp [mkF]; split_ifs <;> norm_num [W]⟩
  · rintro ⟨Y, _, hY_inv, hY_rep, hle⟩
    have hex_inl : ∃ i₀ : ZMod 10, Sum.inl i₀ ∈ Y := by
      by_contra hnone
      push Not at hnone
      have h1 := ((isWeightedRepSystem_iff_sum (Set.toFinite Y)).mp hY_rep) (mkF 0) ⟨0, rfl⟩
      have hsum_le : ∑ u ∈ (Set.toFinite Y).toFinset, mkF 0 u ≤
          ∑ u ∈ ({.inr ()} : Finset U), mkF 0 u := by
        have hzero : ∀ u ∈ (Set.toFinite Y).toFinset, u ≠ .inr () → mkF 0 u = 0 := by
          intro u hu _
          rw [Set.Finite.mem_toFinset] at hu
          cases u with
          | inl i => exact (hnone i hu).elim
          | inr a => cases a; contradiction
        rw [← Finset.sum_filter_add_sum_filter_not (Set.toFinite Y).toFinset (· = .inr ()),
          Finset.sum_eq_zero fun u hu ↦ hzero u (Finset.mem_filter.mp hu).1
            (Finset.mem_filter.mp hu).2, add_zero]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun u hu ↦ by simp [(Finset.mem_filter.mp hu).2]) fun u _ _ ↦ by
            dsimp [mkF]; split_ifs <;> norm_num
      have hval : ∑ u ∈ ({.inr ()} : Finset U), mkF 0 u = (1 / 2 : ℚ) := by simp [mkF]
      linarith
    obtain ⟨i₀, hi₀⟩ := hex_inl
    have hall : Set.range (Sum.inl : ZMod 10 → U) ⊆ Y := by
      rintro _ ⟨i, rfl⟩
      have hsmul : ((Multiplicative.ofAdd (i - i₀) : G) • (Sum.inl i₀ : U)) = .inl i := by
        change Sum.inl ((Multiplicative.ofAdd (i - i₀)).toAdd + i₀) = Sum.inl i
        simp
      rw [← hsmul]
      exact (isInvariantSet_iff_forall_mem.mp hY_inv) _ _ hi₀
    have hcard : (Set.range (Sum.inl : ZMod 10 → U)).ncard = 10 := by
      rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card, ZMod.card]
    have h10 : 10 ≤ Y.ncard := by
      calc 10 = (Set.range (Sum.inl : ZMod 10 → U)).ncard := hcard.symm
        _ ≤ Y.ncard := Set.ncard_le_ncard hall (Set.toFinite _)
    rw [hX_card, hmax] at hle
    have h10_q : (10 : ℚ) ≤ (Y.ncard : ℚ) := Nat.cast_le.mpr h10
    linarith

/-- Directed adjacency relation on `Fin 2 ⊕ ZMod 266` (`268` vertices) witnessing the failure of
the student-council weighted example (`DOR-PR-E.TEX` lines 151–178): the two fixed vertices
`inl 0, inl 1` point to every `inr z`, and each `inr z` has seven circulant in-neighbors
`inr (z + 1), ..., inr (z + 7)`. -/
def studentDigraphAdj : Fin 2 ⊕ ZMod 266 → Fin 2 ⊕ ZMod 266 → Prop
  | .inl _, .inr _ => True
  | .inr x, .inr y => 1 ≤ (x - y).val ∧ (x - y).val ≤ 7
  | _, _ => False

/-- Definitional equality for `studentDigraphAdj`. -/
theorem studentDigraphAdj_def (u v : Fin 2 ⊕ ZMod 266) :
    studentDigraphAdj u v =
      (match u, v with
        | .inl _, .inr _ => True
        | .inr x, .inr y => 1 ≤ (x - y).val ∧ (x - y).val ≤ 7
        | _, _ => False) := by
  rcases u with i | x <;> rcases v with j | y <;> rfl

/-- Weight function of a `10`-vertex inward star `(c, s)` (`1` on center `c`, `1/3` on the `9`
respecting vertices `Set.range s`). -/
noncomputable def studentStarWeight {V : Type*} (c : V) (s : Fin 9 ↪ V) (v : V) : ℚ :=
  by classical exact if v = c then 1 else if v ∈ Set.range s then (1 / 3 : ℚ) else 0

/-- Definitional equality for `studentStarWeight`. -/
theorem studentStarWeight_def {V : Type*} (c : V) (s : Fin 9 ↪ V) (v : V) :
    studentStarWeight c s v =
      (by classical exact if v = c then 1 else if v ∈ Set.range s then (1 / 3 : ℚ) else 0) := by
  rfl

/-- **Disproof of the student-council weighted example (`DOR-PR-E.TEX` lines 151–178)**:
on the `268`-vertex directed graph `(Fin 2 ⊕ ZMod 266, studentDigraphAdj)`, the family `ℱ` of
`10`-vertex inward star weights has `maxTotalWeight ℱ = 4`, admits a `40`-vertex weighted
council `X` giving weight `≥ 1` to every `10`-vertex star, yet every `(Aut Γ)`-invariant council
`Y` giving weight `≥ 1` to every `10`-vertex star contains all `266` vertices of `ZMod 266`
(`266 > 160`). -/
theorem counterexample_studentCouncil_weighted :
    let V := Fin 2 ⊕ ZMod 266
    let G := studentDigraphAdj ≃r studentDigraphAdj
    let _ : MulAction G V :=
      { smul := fun φ v ↦ φ v
        one_smul := fun _ ↦ rfl
        mul_smul := fun _ _ _ ↦ rfl }
    let W : Set ℚ := {0, (1 / 3 : ℚ), 1}
    let ℱ : Set (V → ℚ) :=
      {F : V → ℚ | ∃ (c : V) (s : Fin 9 ↪ V),
        c ∉ Set.range s ∧ (∀ i : Fin 9, studentDigraphAdj (s i) c) ∧ F = studentStarWeight c s}
    let X : Set V :=
      {.inl 0, .inl 1} ∪ Set.range fun m : Fin 38 ↦ Sum.inr ((7 * m.val : ℕ) : ZMod 266)
    W.Finite ∧
      IsWeightFamilyInvariant G ℱ ∧
      (∀ F ∈ ℱ, (Function.support F).Finite ∧ ∀ u, 0 ≤ F u ∧ F u ∈ W) ∧
      BddAbove (totalWeight '' ℱ) ∧
      maxTotalWeight ℱ = 4 ∧
      X.Finite ∧
      X.ncard = 40 ∧
      IsWeightedRepSystem ℱ X ∧
      ¬ ∃ Y : Set V, Y.Finite ∧ IsInvariantSet G Y ∧ IsWeightedRepSystem ℱ Y ∧
        (Y.ncard : ℚ) ≤ (X.ncard : ℚ) * maxTotalWeight ℱ := by
  classical
  let V := Fin 2 ⊕ ZMod 266
  let G := studentDigraphAdj ≃r studentDigraphAdj
  let inst : MulAction G V :=
    { smul := fun φ v ↦ φ v
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  let W : Set ℚ := {0, (1 / 3 : ℚ), 1}
  let ℱ : Set (V → ℚ) :=
    {F : V → ℚ | ∃ (c : V) (s : Fin 9 ↪ V),
      c ∉ Set.range s ∧ (∀ i : Fin 9, studentDigraphAdj (s i) c) ∧ F = studentStarWeight c s}
  let X : Set V :=
    {.inl 0, .inl 1} ∪ Set.range fun m : Fin 38 ↦ Sum.inr ((7 * m.val : ℕ) : ZMod 266)
  have hwt_star : ∀ (c : V) (s : Fin 9 ↪ V), c ∉ Set.range s →
      totalWeight (studentStarWeight c s) = 4 := fun c s hc ↦ by
    have hfin : (Function.support (studentStarWeight c s)).Finite := Set.toFinite _
    rw [totalWeight_eq_sum hfin]
    have hsupp : hfin.toFinset = insert c (Finset.univ.image s) := by
      ext v
      simp only [Set.Finite.mem_toFinset, Function.mem_support, studentStarWeight,
        Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      split_ifs with h1 h2
      · subst h1; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ one_ne_zero⟩
      · exact ⟨fun _ ↦ Or.inr h2, fun _ ↦ by norm_num⟩
      · exact ⟨fun h ↦ (h rfl).elim, fun h ↦ h.elim (fun heq ↦ (h1 heq).elim)
          fun hmem ↦ (h2 hmem).elim⟩
    have hc_not : c ∉ Finset.univ.image s := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact hc
    rw [hsupp, Finset.sum_insert hc_not, Finset.sum_image (fun a _ b _ h ↦ s.injective h)]
    have hsum9 : ∑ i : Fin 9, studentStarWeight c s (s i) = ∑ _i : Fin 9, (1 / 3 : ℚ) :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hne : s i ≠ c := fun h ↦ hc ⟨i, h⟩
        simp [studentStarWeight, hne]
    rw [hsum9, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hcc : studentStarWeight c s c = 1 := by simp [studentStarWeight]
    rw [hcc]; norm_num
  have hcanon_star : ∃ s₀ : Fin 9 ↪ V,
      Sum.inr (0 : ZMod 266) ∉ Set.range s₀ ∧
        ∀ i : Fin 9, studentDigraphAdj (s₀ i) (Sum.inr 0) := by
    let f : Fin 9 → V
      | 0 => .inl 0 | 1 => .inl 1 | 2 => .inr 1 | 3 => .inr 2
      | 4 => .inr 3 | 5 => .inr 4 | 6 => .inr 5 | 7 => .inr 6 | 8 => .inr 7
    have hf_inj : Function.Injective f := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
    have hf_not : Sum.inr (0 : ZMod 266) ∉ Set.range f := by
      rintro ⟨i, hi⟩
      fin_cases i <;> exact absurd hi (by decide)
    have hf_adj : ∀ i : Fin 9, studentDigraphAdj (f i) (Sum.inr 0) := fun i ↦ by
      fin_cases i <;> simp only [f, studentDigraphAdj]
      all_goals decide
    exact ⟨⟨f, hf_inj⟩, hf_not, hf_adj⟩
  have hbdd : BddAbove (totalWeight '' ℱ) := by
    refine ⟨4, ?_⟩
    rintro _ ⟨_, ⟨c, s, hc, _, rfl⟩, rfl⟩
    rw [hwt_star c s hc]
  have hℱ_wt : ∀ F ∈ ℱ, (Function.support F).Finite ∧ ∀ u, 0 ≤ F u ∧ F u ∈ W := by
    rintro _ ⟨c, s, _, _, rfl⟩
    refine ⟨Set.toFinite _, fun u ↦ ?_⟩
    simp only [studentStarWeight]
    split_ifs <;> norm_num [W]
  have hmax : maxTotalWeight ℱ = 4 := by
    obtain ⟨s₀, hs₀_not, hs₀_adj⟩ := hcanon_star
    refine le_antisymm (maxTotalWeight_le_of_forall (by norm_num) ?_) ?_
    · rintro _ ⟨c, s, hc, _, rfl⟩; rw [hwt_star c s hc]
    · rw [← hwt_star (.inr 0) s₀ hs₀_not]
      exact totalWeight_le_maxTotalWeight (Set.toFinite W) hℱ_wt hbdd
        (F := studentStarWeight (.inr 0) s₀) ⟨.inr 0, s₀, hs₀_not, hs₀_adj, rfl⟩
  have hX_card : X.ncard = 40 := by
    let A : Set V := {.inl 0, .inl 1}
    let B : Set V := Set.range fun m : Fin 38 ↦ Sum.inr ((7 * m.val : ℕ) : ZMod 266)
    have hdisj : Disjoint A B := Set.disjoint_left.mpr fun _ hA ⟨_, hB⟩ ↦ by
      rcases hA with rfl | rfl <;> simp at hB
    have hA_card : A.ncard = 2 := Set.ncard_pair (by decide : (Sum.inl 0 : V) ≠ .inl 1)
    have hB_inj : Function.Injective
        (fun m : Fin 38 ↦ (Sum.inr ((7 * m.val : ℕ) : ZMod 266) : V)) := fun a b h ↦ by
      have ha : 7 * a.val < 266 := by have := a.isLt; omega
      have hb : 7 * b.val < 266 := by have := b.isLt; omega
      have hval := congrArg ZMod.val (Sum.inr.inj h)
      rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
      exact Fin.ext (by omega)
    have hB_card : B.ncard = 38 := by
      rw [Set.ncard_range_of_injective hB_inj, Nat.card_fin]
    change (A ∪ B).ncard = 40
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hA_card, hB_card]
  have hstar_in_nb : ∀ (c : V) (s : Fin 9 ↪ V),
      (∀ i : Fin 9, studentDigraphAdj (s i) c) →
      ∃ z : ZMod 266, c = .inr z ∧
        Set.range s = ({.inl 0, .inl 1} : Set V) ∪
          Set.range fun d : Fin 7 ↦ .inr (z + ((d.val + 1 : ℕ) : ZMod 266)) := by
    intro c s hs_adj
    cases c with
    | inl _ => exact False.elim (by simpa [studentDigraphAdj] using hs_adj 0)
    | inr z =>
      let Nz : Set V := ({.inl 0, .inl 1} : Set V) ∪
        Set.range fun d : Fin 7 ↦ .inr (z + ((d.val + 1 : ℕ) : ZMod 266))
      have hsub : Set.range s ⊆ Nz := by
        rintro _ ⟨i, rfl⟩
        have hadj := hs_adj i
        cases hsi : s i with
        | inl j => fin_cases j <;> simp [Nz]
        | inr x =>
          rw [hsi] at hadj
          obtain ⟨h1, h7⟩ := hadj
          right
          refine ⟨⟨(x - z).val - 1, by omega⟩, congrArg Sum.inr ?_⟩
          have hsub_eq : (((x - z).val - 1 + 1 : ℕ) : ZMod 266) = x - z := by
            rw [show (x - z).val - 1 + 1 = (x - z).val by omega, ZMod.natCast_zmod_val]
          rw [hsub_eq, add_sub_cancel]
      have hNz_card : Nz.ncard = 9 := by
        let A : Set V := {.inl 0, .inl 1}
        let B : Set V :=
          Set.range fun d : Fin 7 ↦ .inr (z + ((d.val + 1 : ℕ) : ZMod 266))
        have hdisj : Disjoint A B := Set.disjoint_left.mpr fun _ hA ⟨_, hB⟩ ↦ by
          rcases hA with rfl | rfl <;> simp at hB
        have hB_inj : Function.Injective
            (fun d : Fin 7 ↦ (Sum.inr (z + ((d.val + 1 : ℕ) : ZMod 266)) : V)) := by
          intro d₁ d₂ h
          have hd₁ : d₁.val + 1 < 266 := by have := d₁.isLt; omega
          have hd₂ : d₂.val + 1 < 266 := by have := d₂.isLt; omega
          have hsub0 : ((d₁.val + 1 : ℕ) : ZMod 266) = ((d₂.val + 1 : ℕ) : ZMod 266) :=
            add_left_cancel (G := ZMod 266) (Sum.inr.inj h)
          have hval := congrArg ZMod.val hsub0
          rw [ZMod.val_natCast_of_lt hd₁, ZMod.val_natCast_of_lt hd₂] at hval
          exact Fin.ext (by omega)
        rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
          Set.ncard_pair (by decide : (Sum.inl 0 : V) ≠ .inl 1),
          Set.ncard_range_of_injective hB_inj, Nat.card_fin]
      have hs_card : (Set.range s).ncard = 9 := by
        rw [Set.ncard_range_of_injective s.injective, Nat.card_fin]
      exact ⟨z, rfl, Set.eq_of_subset_of_ncard_le hsub (hs_card.symm ▸ hNz_card).le
        (Set.toFinite _)⟩
  have hX_rep : IsWeightedRepSystem ℱ X := by
    rw [isWeightedRepSystem_iff_sum (Set.toFinite X)]
    rintro _ ⟨c, s, _, hs_adj, rfl⟩
    obtain ⟨z, rfl, hs_range⟩ := hstar_in_nb c s hs_adj
    have hd_ex : ∃ d : Fin 7, Sum.inr (z + ((d.val + 1 : ℕ) : ZMod 266)) ∈ X := by
      let q := z.val / 7
      let r := z.val % 7
      have hqr : 7 * q + r = z.val := Nat.div_add_mod z.val 7
      have hq38 : q < 38 := by have := z.val_lt; omega
      have hr7 : r < 7 := Nat.mod_lt z.val (by decide)
      refine ⟨⟨6 - r, by omega⟩, Or.inr ?_⟩
      by_cases hq37 : q + 1 < 38
      · refine ⟨⟨q + 1, hq37⟩, congrArg Sum.inr ?_⟩
        have hnat : 7 * (q + 1) = z.val + (6 - r + 1) := by omega
        calc ((7 * (⟨q + 1, hq37⟩ : Fin 38).val : ℕ) : ZMod 266)
            = ((z.val + (6 - r + 1) : ℕ) : ZMod 266) := by dsimp; rw [hnat]
          _ = z + (((⟨6 - r, by omega⟩ : Fin 7).val + 1 : ℕ) : ZMod 266) := by
              rw [Nat.cast_add, ZMod.natCast_zmod_val]
      · refine ⟨0, congrArg Sum.inr ?_⟩
        have h266 : z.val + (6 - r + 1) = 266 := by omega
        calc ((7 * (0 : Fin 38).val : ℕ) : ZMod 266)
            = 0 := by simp
          _ = ((z.val + (6 - r + 1) : ℕ) : ZMod 266) := by rw [h266]; decide
          _ = z + (((⟨6 - r, by omega⟩ : Fin 7).val + 1 : ℕ) : ZMod 266) := by
              rw [Nat.cast_add, ZMod.natCast_zmod_val]
    obtain ⟨d, hdX⟩ := hd_ex
    let v₃ : V := .inr (z + ((d.val + 1 : ℕ) : ZMod 266))
    have hv₃_range : v₃ ∈ Set.range s := hs_range ▸ Or.inr ⟨d, rfl⟩
    have hv₃_ne0 : v₃ ≠ .inl 0 := by simp [v₃]
    have hv₃_ne1 : v₃ ≠ .inl 1 := by simp [v₃]
    have hv₃_nec : v₃ ≠ .inr z := fun h ↦ by
      have hd : d.val + 1 < 266 := by have := d.isLt; omega
      have h0 : ((d.val + 1 : ℕ) : ZMod 266) = 0 := add_eq_left.mp (Sum.inr.inj h)
      have hval := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hd, ZMod.val_zero] at hval
      omega
    have hin0 : (Sum.inl 0 : V) ∈ (Set.toFinite X).toFinset := by simp [X]
    have hin1 : (Sum.inl 1 : V) ∈ (Set.toFinite X).toFinset := by simp [X]
    have hin3 : v₃ ∈ (Set.toFinite X).toFinset := (Set.toFinite X).mem_toFinset.mpr hdX
    have hsub : ({.inl 0, .inl 1, v₃} : Finset V) ⊆ (Set.toFinite X).toFinset :=
      Finset.insert_subset_iff.mpr ⟨hin0, Finset.insert_subset_iff.mpr ⟨hin1,
        Finset.singleton_subset_iff.mpr hin3⟩⟩
    have hle : ∑ u ∈ ({.inl 0, .inl 1, v₃} : Finset V), studentStarWeight (.inr z) s u ≤
        ∑ u ∈ (Set.toFinite X).toFinset, studentStarWeight (.inr z) s u :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ by
        simp only [studentStarWeight]; split_ifs <;> norm_num
    have h0r : (Sum.inl 0 : V) ∈ Set.range s := hs_range ▸ Or.inl (Or.inl rfl)
    have h1r : (Sum.inl 1 : V) ∈ Set.range s := hs_range ▸ Or.inl (Or.inr rfl)
    have h3 : ∑ u ∈ ({.inl 0, .inl 1, v₃} : Finset V), studentStarWeight (.inr z) s u = 1 := by
      have h01 : (Sum.inl 0 : V) ≠ .inl 1 := by decide
      rw [Finset.sum_insert (by simp [hv₃_ne0.symm, h01]),
        Finset.sum_insert (by simp [hv₃_ne1.symm]), Finset.sum_singleton]
      simp [studentStarWeight, h0r, h1r, hv₃_range, hv₃_nec]
      norm_num
    linarith
  refine ⟨Set.toFinite W, ?_, hℱ_wt, hbdd, hmax, Set.toFinite X, hX_card, hX_rep, ?_⟩
  · rw [isWeightFamilyInvariant_iff]
    rintro φ _ ⟨c, s, hc, hs_adj, rfl⟩
    refine ⟨φ.symm c, s.trans φ.symm.toEquiv.toEmbedding, ?_, fun i ↦ ?_, funext fun u ↦ ?_⟩
    · rintro ⟨i, hi⟩
      exact hc ⟨i, by simpa using congrArg φ hi⟩
    · change studentDigraphAdj (φ.symm (s i)) (φ.symm c)
      exact φ.symm.map_rel_iff.mpr (hs_adj i)
    · have himg : u ∈ Set.range (s.trans φ.symm.toEquiv.toEmbedding) ↔ φ u ∈ Set.range s := by
        simp only [Set.mem_range, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
          RelIso.coe_fn_toEquiv]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, by simpa using congrArg φ hi⟩,
          fun ⟨i, hi⟩ ↦ ⟨i, by simp [hi]⟩⟩
      change studentStarWeight c s (φ u) =
        studentStarWeight (φ.symm c) (s.trans φ.symm.toEquiv.toEmbedding) u
      have hc_eq : u = φ.symm c ↔ φ u = c := φ.eq_symm_apply
      by_cases h1 : φ u = c
      · have h1' : u = φ.symm c := hc_eq.mpr h1
        simp only [studentStarWeight, h1', φ.apply_symm_apply, ↓reduceIte]
      · have h1' : u ≠ φ.symm c := fun h ↦ h1 (hc_eq.mp h)
        by_cases h2 : φ u ∈ Set.range s
        · have h2' : u ∈ Set.range (s.trans φ.symm.toEquiv.toEmbedding) := himg.mpr h2
          simp only [studentStarWeight, h1, h1', h2, h2', ↓reduceIte]
        · have h2' : u ∉ Set.range (s.trans φ.symm.toEquiv.toEmbedding) := mt himg.mp h2
          simp only [studentStarWeight, h1, h1', h2, h2', ↓reduceIte]
  · rintro ⟨Y, _, hY_inv, hY_rep, hle⟩
    obtain ⟨s₀, hs₀_not, hs₀_adj⟩ := hcanon_star
    have hex_inr : ∃ z₀ : ZMod 266, Sum.inr z₀ ∈ Y := by
      by_contra hnone
      push Not at hnone
      have h1 := ((isWeightedRepSystem_iff_sum (Set.toFinite Y)).mp hY_rep)
        (studentStarWeight (.inr 0) s₀) ⟨.inr 0, s₀, hs₀_not, hs₀_adj, rfl⟩
      have hsum_le : ∑ u ∈ (Set.toFinite Y).toFinset, studentStarWeight (.inr 0) s₀ u ≤
          ∑ u ∈ ({.inl 0, .inl 1} : Finset V), studentStarWeight (.inr 0) s₀ u := by
        have hzero : ∀ u ∈ (Set.toFinite Y).toFinset,
            u ∉ ({.inl 0, .inl 1} : Finset V) → studentStarWeight (.inr 0) s₀ u = 0 := by
          intro u hu hnot
          rw [Set.Finite.mem_toFinset] at hu
          cases u with
          | inl j => fin_cases j <;> simp at hnot
          | inr z => exact (hnone z hu).elim
        rw [← Finset.sum_filter_add_sum_filter_not (Set.toFinite Y).toFinset
          (· ∈ ({.inl 0, .inl 1} : Finset V)),
          Finset.sum_eq_zero fun u hu ↦ hzero u (Finset.mem_filter.mp hu).1
            (Finset.mem_filter.mp hu).2, add_zero]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun u hu ↦ (Finset.mem_filter.mp hu).2) fun u _ _ ↦ by
            simp only [studentStarWeight]; split_ifs <;> norm_num
      have hval : ∑ u ∈ ({.inl 0, .inl 1} : Finset V), studentStarWeight (.inr 0) s₀ u ≤
          (2 / 3 : ℚ) := by
        rw [Finset.sum_pair (by decide)]
        have hle0 : studentStarWeight (.inr 0) s₀ (.inl 0) ≤ (1 / 3 : ℚ) := by
          simp [studentStarWeight]; split_ifs <;> norm_num
        have hle1 : studentStarWeight (.inr 0) s₀ (.inl 1) ≤ (1 / 3 : ℚ) := by
          simp [studentStarWeight]; split_ifs <;> norm_num
        linarith
      linarith
    obtain ⟨z₀, hz₀⟩ := hex_inr
    have hall : Set.range (Sum.inr : ZMod 266 → V) ⊆ Y := by
      rintro _ ⟨z, rfl⟩
      let φ : G :=
        { toEquiv := Equiv.sumCongr (Equiv.refl (Fin 2)) (Equiv.addRight (z - z₀))
          map_rel_iff' := by
            rintro (i₁ | x₁) (i₂ | x₂) <;>
              simp [studentDigraphAdj, add_sub_add_right_eq_sub] }
      have himg : φ (.inr z₀) = .inr z := by
        change Sum.inr (z₀ + (z - z₀)) = Sum.inr z
        rw [add_sub_cancel]
      rw [← himg]
      exact (isInvariantSet_iff_forall_mem.mp hY_inv) φ (.inr z₀) hz₀
    have hcard : (Set.range (Sum.inr : ZMod 266 → V)).ncard = 266 := by
      rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card, ZMod.card]
    have h266 : 266 ≤ Y.ncard := by
      calc 266 = (Set.range (Sum.inr : ZMod 266 → V)).ncard := hcard.symm
        _ ≤ Y.ncard := Set.ncard_le_ncard hall (Set.toFinite _)
    rw [hX_card, hmax] at hle
    norm_num at hle
    have h266_q : (266 : ℚ) ≤ (Y.ncard : ℚ) := Nat.cast_le.mpr h266
    linarith

/-- **Repaired student-council bound (`DOR-PR-E.TEX` lines 151–178, support-hitting)**:
for any directed relation `r : V → V → Prop` with automorphism group `G = r ≃r r` acting on
vertices by `fun φ v ↦ φ v`, let `ℱ` be the family of `10`-vertex inward star weight functions
`studentStarWeight c s` (`c ∉ Set.range s`, `∀ i, r (s i) c`). If `X : Set V` is finite with
`X.ncard ≤ 40` and gives weight `≥ 1` to every star in `ℱ` (`IsWeightedRepSystem ℱ X`), then
`symmetrizeWeightedRep` (via `symmetrizeWeightedRep_spec` with `W = {0, 1/3, 1}` and `M = 4`)
yields a finite `G`-invariant set `Y` meeting the positive support of every star in `ℱ`
(`IsSupportHittingRepSystem ℱ Y`) with `Y.ncard ≤ 4 * X.ncard` and `Y.ncard ≤ 160`. -/
theorem studentCouncil_supportHitting_repaired {V : Type*} (r : V → V → Prop) :
    let G := r ≃r r
    let _ : MulAction G V :=
      { smul := fun φ v ↦ φ v
        one_smul := fun _ ↦ rfl
        mul_smul := fun _ _ _ ↦ rfl }
    let ℱ : Set (V → ℚ) :=
      {F : V → ℚ | ∃ (c : V) (s : Fin 9 ↪ V),
        c ∉ Set.range s ∧ (∀ i : Fin 9, r (s i) c) ∧ F = studentStarWeight c s}
    ∀ {X : Set V}, X.Finite → X.ncard ≤ 40 → IsWeightedRepSystem ℱ X →
      ∃ Y : Set V, Y.Finite ∧ IsInvariantSet G Y ∧ IsSupportHittingRepSystem ℱ Y ∧
        Y.ncard ≤ 4 * X.ncard ∧ Y.ncard ≤ 160 := by
  classical
  intro G inst ℱ X hX_fin hX_card hX_rep
  let W : Set ℚ := {0, (1 / 3 : ℚ), 1}
  have hℱ_inv : IsWeightFamilyInvariant G ℱ := by
    rw [isWeightFamilyInvariant_iff]
    rintro φ _ ⟨c, s, hc, hs_adj, rfl⟩
    refine ⟨φ.symm c, s.trans φ.symm.toEquiv.toEmbedding, ?_, fun i ↦ ?_, funext fun u ↦ ?_⟩
    · rintro ⟨i, hi⟩
      exact hc ⟨i, by simpa using congrArg φ hi⟩
    · exact φ.symm.map_rel_iff.mpr (hs_adj i)
    · have himg : u ∈ Set.range (s.trans φ.symm.toEquiv.toEmbedding) ↔ φ u ∈ Set.range s := by
        simp only [Set.mem_range, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
          RelIso.coe_fn_toEquiv]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, by rw [← hi, φ.apply_symm_apply]⟩,
          fun ⟨i, hi⟩ ↦ ⟨i, by rw [hi, φ.symm_apply_apply]⟩⟩
      change studentStarWeight c s (φ u) =
        studentStarWeight (φ.symm c) (s.trans φ.symm.toEquiv.toEmbedding) u
      have hc_eq : u = φ.symm c ↔ φ u = c := φ.eq_symm_apply
      by_cases h1 : φ u = c
      · have h1' : u = φ.symm c := hc_eq.mpr h1
        simp only [studentStarWeight, h1', φ.apply_symm_apply, ↓reduceIte]
      · have h1' : u ≠ φ.symm c := fun h ↦ h1 (hc_eq.mp h)
        by_cases h2 : φ u ∈ Set.range s
        · have h2' : u ∈ Set.range (s.trans φ.symm.toEquiv.toEmbedding) := himg.mpr h2
          simp only [studentStarWeight, h1, h1', h2, h2', ↓reduceIte]
        · have h2' : u ∉ Set.range (s.trans φ.symm.toEquiv.toEmbedding) := mt himg.mp h2
          simp only [studentStarWeight, h1, h1', h2, h2', ↓reduceIte]
  have hℱ_wt : ∀ F ∈ ℱ, (Function.support F).Finite ∧ ∀ u, 0 ≤ F u ∧ F u ∈ W := by
    rintro _ ⟨c, s, _, _, rfl⟩
    have hsupp_sub : Function.support (studentStarWeight c s) ⊆ insert c (Set.range s) := by
      intro v hv
      simp only [Function.mem_support, studentStarWeight] at hv
      by_cases h1 : v = c
      · exact Or.inl h1
      · right
        by_contra h2
        simp [h1, h2] at hv
    refine ⟨((Set.finite_range s).insert c).subset hsupp_sub, fun u ↦ ?_⟩
    simp only [studentStarWeight]
    split_ifs <;> norm_num [W]
  have hM : ∀ F ∈ ℱ, totalWeight F ≤ 4 := by
    rintro _ ⟨c, s, hc, hs_adj, rfl⟩
    have hfin : (Function.support (studentStarWeight c s)).Finite :=
      (hℱ_wt _ ⟨c, s, hc, hs_adj, rfl⟩).1
    rw [totalWeight_eq_sum hfin]
    have hsupp : hfin.toFinset = insert c (Finset.univ.image s) := by
      ext v
      simp only [Set.Finite.mem_toFinset, Function.mem_support, studentStarWeight,
        Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      split_ifs with h1 h2
      · subst h1; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ one_ne_zero⟩
      · exact ⟨fun _ ↦ Or.inr h2, fun _ ↦ by norm_num⟩
      · exact ⟨fun h ↦ (h rfl).elim, fun h ↦ h.elim (fun heq ↦ (h1 heq).elim)
          fun hmem ↦ (h2 hmem).elim⟩
    have hc_not : c ∉ Finset.univ.image s := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact hc
    rw [hsupp, Finset.sum_insert hc_not, Finset.sum_image (fun a _ b _ h ↦ s.injective h)]
    have hsum9 : ∑ i : Fin 9, studentStarWeight c s (s i) = ∑ _i : Fin 9, (1 / 3 : ℚ) :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hne : s i ≠ c := fun h ↦ hc ⟨i, h⟩
        simp [studentStarWeight, hne]
    rw [hsum9, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hcc : studentStarWeight c s c = 1 := by simp [studentStarWeight]
    rw [hcc]; norm_num
  have hspec := symmetrizeWeightedRep_spec (Set.toFinite W) hℱ_inv hℱ_wt (M := 4) (by norm_num)
    hM hX_fin hX_rep
  have hcard_q : (symmetrizeWeightedRep G 4 X).ncard ≤ 4 * X.ncard := by
    have hq : ((symmetrizeWeightedRep G 4 X).ncard : ℚ) ≤ ((4 * X.ncard : ℕ) : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      linarith [hspec.2.2.2.2]
    exact Nat.cast_le.mp hq
  exact ⟨symmetrizeWeightedRep G 4 X, hspec.1, hspec.2.1, hspec.2.2.1, hcard_q, by omega⟩

/-- Positive intended-domain witness: on `SimpleGraph.cycleGraph 6` under its full automorphism
group `cycleGraph 6 ≃g cycleGraph 6`, with `W = {0, 1/2, 1}`, weight functions assigning `1` at `i`
and `1/2` at its two neighbors in `cycleGraph 6`, and `X = {0, 2, 4}` (`|X| = 3`, `M = 2`),
`symmetrizeWeightedRep` returns `Y = Set.univ` (`|Y| = 6 ≤ 3 * 2`), which meets every positive
support. -/
theorem witness_symmetrizeWeightedRep_cycleSix :
    let G := SimpleGraph.cycleGraph 6 ≃g SimpleGraph.cycleGraph 6
    let _ : MulAction G (Fin 6) := autVertexAction (SimpleGraph.cycleGraph 6)
    let W : Set ℚ := {0, (1 / 2 : ℚ), 1}
    let ℱ : Set (Fin 6 → ℚ) := Set.range fun i : Fin 6 ↦ fun u : Fin 6 ↦
      if u = i then 1 else if (SimpleGraph.cycleGraph 6).Adj i u then (1 / 2 : ℚ) else 0
    let X : Set (Fin 6) := {0, 2, 4}
    let Y := symmetrizeWeightedRep G 2 X
    W.Finite ∧
      IsWeightFamilyInvariant G ℱ ∧
      (∀ F ∈ ℱ, (Function.support F).Finite ∧ ∀ u, 0 ≤ F u ∧ F u ∈ W) ∧
      (∀ F ∈ ℱ, totalWeight F ≤ 2) ∧
      IsWeightedRepSystem ℱ X ∧
      Y.Finite ∧
      IsInvariantSet G Y ∧
      IsSupportHittingRepSystem ℱ Y ∧
      (Y.ncard : ℚ) ≤ (X.ncard : ℚ) * 2 ∧
      Y = Set.univ := by
  let G := SimpleGraph.cycleGraph 6 ≃g SimpleGraph.cycleGraph 6
  let _ : MulAction G (Fin 6) := autVertexAction (SimpleGraph.cycleGraph 6)
  let W : Set ℚ := {0, (1 / 2 : ℚ), 1}
  let mkF : Fin 6 → Fin 6 → ℚ := fun i u ↦
    if u = i then 1 else if (SimpleGraph.cycleGraph 6).Adj i u then (1 / 2 : ℚ) else 0
  let ℱ : Set (Fin 6 → ℚ) := Set.range mkF
  let X : Set (Fin 6) := {0, 2, 4}
  let Y := symmetrizeWeightedRep G 2 X
  have hℱ_inv : IsWeightFamilyInvariant G ℱ := by
    rw [isWeightFamilyInvariant_iff]
    rintro φ _ ⟨i, rfl⟩
    refine ⟨φ.symm i, funext fun u ↦ ?_⟩
    change mkF (φ.symm i) u = mkF i (φ u)
    have hadj : (SimpleGraph.cycleGraph 6).Adj (φ.symm i) u ↔
        (SimpleGraph.cycleGraph 6).Adj i (φ u) := by
      rw [← φ.map_rel_iff, φ.apply_symm_apply]
    have heq : u = φ.symm i ↔ φ u = i := φ.eq_symm_apply
    simp only [mkF, hadj, heq]
  have hℱ_wt : ∀ F ∈ ℱ, (Function.support F).Finite ∧ ∀ u, 0 ≤ F u ∧ F u ∈ W := by
    rintro _ ⟨i, rfl⟩
    refine ⟨Set.toFinite _, fun u ↦ ?_⟩
    dsimp [mkF]; split_ifs <;> norm_num [W]
  have hadj_fin6 : ∀ i u : Fin 6, (SimpleGraph.cycleGraph 6).Adj i u ↔
      (u = i + 1 ∨ i = u + 1) := fun i u ↦ by
    refine ⟨TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj, fun h ↦ ?_⟩
    rcases h with rfl | rfl
    · exact TauCeti.cycleGraph_adj_add_one (by decide) i
    · exact (TauCeti.cycleGraph_adj_add_one (by decide) u).symm
  have hmkF_sum : ∀ i : Fin 6, ∑ u : Fin 6, mkF i u = 2 := by
    intro i
    rw [Fin.sum_univ_six]
    fin_cases i <;>
      simp only [mkF, hadj_fin6, Fin.isValue, Fin.reduceAdd] <;>
      norm_num
  have hX_sum : ∀ i : Fin 6, 1 ≤ mkF i 0 + (mkF i 2 + mkF i 4) := by
    intro i
    fin_cases i <;>
      simp only [mkF, hadj_fin6, Fin.isValue, Fin.reduceAdd] <;>
      norm_num
  classical
  have hM : ∀ F ∈ ℱ, totalWeight F ≤ 2 := by
    rintro _ ⟨i, rfl⟩
    have hfin : (Function.support (mkF i)).Finite := Set.toFinite _
    rw [totalWeight_eq_sum hfin]
    have hsum_all : ∑ u ∈ hfin.toFinset, mkF i u ≤ ∑ u : Fin 6, mkF i u :=
      Finset.sum_le_univ_sum_of_nonneg fun u ↦ (hℱ_wt _ ⟨i, rfl⟩).2 u |>.1
    linarith [hmkF_sum i]
  have hX_rep : IsWeightedRepSystem ℱ X := by
    rw [isWeightedRepSystem_iff_sum (Set.toFinite X)]
    rintro _ ⟨i, rfl⟩
    have htoFin : (Set.toFinite X).toFinset = {0, 2, 4} := by ext u; simp [X]
    rw [htoFin, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    exact hX_sum i
  have hspec := symmetrizeWeightedRep_spec (Set.toFinite W) hℱ_inv hℱ_wt (M := 2) (by norm_num)
    hM (Set.toFinite X) hX_rep
  have horb_univ : ∀ y : Fin 6, MulAction.orbit G y = Set.univ := fun y ↦ by
    ext x
    simp only [MulAction.mem_orbit_iff, Set.mem_univ, iff_true]
    exact isVertexTransitive_cycleGraph 6 y x
  have hX3 : X.ncard = 3 := by
    have hfinset : X = (({0, 2, 4} : Finset (Fin 6)) : Set (Fin 6)) := by ext u; simp [X]
    rw [hfinset, Set.ncard_coe_finset]; decide
  have hY_univ : Y = Set.univ := by
    ext y
    simp only [Y, mem_symmetrizeWeightedRep_iff, horb_univ, Set.univ_inter, Set.ncard_univ,
      Nat.card_fin, Set.mem_univ, iff_true]
    refine ⟨Set.toFinite _, ?_⟩
    rw [hX3]; norm_num
  exact ⟨Set.toFinite W, hℱ_inv, hℱ_wt, hM, hX_rep, hspec.1, hspec.2.1, hspec.2.2.1,
    hspec.2.2.2.2, hY_univ⟩

end WeightedCounterexamples

end Papers.arxiv_2306_11883
