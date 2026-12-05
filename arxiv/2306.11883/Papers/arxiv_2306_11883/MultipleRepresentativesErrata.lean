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

public import Papers.arxiv_2306_11883.GraphAPI
public import Papers.arxiv_2306_11883.TadpoleStructure
public import Papers.arxiv_2306_11883.MultipleRepresentatives
public import PaperLib.Combinatorics.VertexSpan.Metric

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Counterexamples and Witnesses for Multiple Representatives (`arXiv:2306.11883v3`)

Formalizes the Section 1 / Section 3 counterexample disproofs and the positive `cycleGraph 6`
witness for multiple-representative symmetrization in Klyachko–Terekhov, *Invariant systems of
weighted representatives* (`arXiv:2306.11883v3`, `DOR-PR-E.TEX`):

1. **Boundary and `k = 2` counterexamples for `symmetrizeMultiRep`**:
   - `not_finite_symmetrizeMultiRep_zero`: boundary check showing why `symmetrizeMultiRep_spec`
     requires `0 < k` (`symmetrizeMultiRep Unit 0 1 {0} = univ` on `ℕ` is infinite, while
     `exists_symmetrizeMultiRep` handles `k = 0` via `Y = ∅`).
   - `not_isMultipleRepSystem_symmetrizeMultiRep_two`: at `k = 2`, `symmetrizeMultiRep` on
     `Multiplicative (ZMod 2)` acting on `Fin 3` yields `Y = {2}` with `|Y ∩ F| = 1 < 2`.
2. **Disproof of the `k`-multiple existence bound `k * |Y| ≤ |X| * maxCard ℱ` (`k ≥ 2`)**:
   - `counterexample_exists_symmetrizeMultiRep_k_multiple`: `G = Multiplicative (ZMod 10)` on
     `ZMod 10 ⊕ Unit`, `m = 3`, `k = 2`, `|X| = 6`, where every `G`-invariant `2`-multiple
     representative system `Y` has `|Y| ≥ 10` (`2 * 10 = 20 > 18`).
   - `counterexample_hundredCycle_two_multiple`: on `SimpleGraph.wheelGraph 198` (`199` vertices),
     `X = {none, some 0, some 99}` (`|X| = 3`) meets every `100`-cycle in `≥ 2` vertices, while
     every invariant `2`-multiple transversal contains all `198` rim vertices (`198 > 150`).
3. **Positive intended-domain witness**:
   - `witness_symmetrizeMultiRep_cycleSix`: on `cycleGraph 6`, `ℱ` = all `3`-arcs, `k = 2`, and
     `X = {0, 1, 3, 4}` (`|X| = 4`, `m = 3`), `symmetrizeMultiRep` yields `Y = Set.univ`
     (`|Y| = 6`), a `1`-multiple invariant representative system satisfying `2 * 6 ≤ 4 * 3`.

## Main declarations

- `Papers.«arxiv-2306.11883».not_finite_symmetrizeMultiRep_zero`
- `Papers.«arxiv-2306.11883».not_isMultipleRepSystem_symmetrizeMultiRep_two`
- `Papers.«arxiv-2306.11883».counterexample_exists_symmetrizeMultiRep_k_multiple`
- `Papers.«arxiv-2306.11883».counterexample_hundredCycle_two_multiple`
- `Papers.«arxiv-2306.11883».witness_symmetrizeMultiRep_cycleSix`
-/

public section

namespace Papers.arxiv_2306_11883

open SimpleGraph
open scoped Pointwise

/-! ### 1. Group-Action Boundary Check and Counterexamples -/

section MultipleCounterexamples

/-- **Boundary witness (`k = 0` explicit orbit union)**: for `G = Unit`, `U = ℕ`, `ℱ = {{0}}`,
`X = {0}`, `m = 1`, and `k = 0`, all non-positivity hypotheses hold while `symmetrizeMultiRep`
produces `Set.univ`, which is infinite (motivating `0 < k` in `symmetrizeMultiRep_spec`, while
`exists_symmetrizeMultiRep` handles `k = 0` via `Y = ∅`). -/
theorem not_finite_symmetrizeMultiRep_zero :
    IsFamilyInvariant Unit ({({0} : Set ℕ)} : Set (Set ℕ)) ∧
    (∀ F ∈ ({({0} : Set ℕ)} : Set (Set ℕ)), F.Finite ∧ F.ncard ≤ 1) ∧
    ({0} : Set ℕ).Finite ∧
    IsMultipleRepSystem 0 ({({0} : Set ℕ)} : Set (Set ℕ)) {0} ∧
    (symmetrizeMultiRep Unit 0 1 ({0} : Set ℕ)).Infinite := by
  refine ⟨?_, ?_, Set.finite_singleton 0, ?_, ?_⟩
  · rw [isFamilyInvariant_iff]; rintro _ _ rfl; ext x; simp
  · rintro _ rfl; exact ⟨Set.finite_singleton 0, by simp⟩
  · rw [isMultipleRepSystem_iff]; rintro _ rfl; exact Nat.zero_le _
  · have horb : ∀ y : ℕ, MulAction.orbit Unit y = {y} := fun y ↦ by
      ext z; simp [MulAction.mem_orbit_iff, eq_comm]
    have huniv : symmetrizeMultiRep Unit 0 1 ({0} : Set ℕ) = Set.univ := by ext y; simp [horb]
    rw [huniv]; exact Set.infinite_univ

/-- **Counterexample (`k = 2` explicit orbit union)**: for `G = Multiplicative (ZMod 2)` acting on
`Fin 3` by swapping `0 ↔ 1` and fixing `2`, `ℱ = {Set.univ}`, `X = {0, 2}`, and `m = 3`, the
explicit set `symmetrizeMultiRep G 2 3 X` equals `{2}`, which meets `Set.univ` in only `1 < 2`
element. -/
theorem not_isMultipleRepSystem_symmetrizeMultiRep_two :
    let G := Multiplicative (ZMod 2)
    let _ : MulAction G (Fin 3) :=
      { smul := fun g x ↦ if g.toAdd = 0 then x else match x with | 0 => 1 | 1 => 0 | 2 => 2
        one_smul := fun x ↦ by change (if (0 : ZMod 2) = 0 then x else _) = x; simp
        mul_smul := fun g h x ↦ by
          obtain ⟨a, rfl⟩ : ∃ a : ZMod 2, Multiplicative.ofAdd a = g := ⟨g.toAdd, rfl⟩
          obtain ⟨b, rfl⟩ : ∃ b : ZMod 2, Multiplicative.ofAdd b = h := ⟨h.toAdd, rfl⟩
          fin_cases a <;> fin_cases b <;> fin_cases x <;> decide }
    let ℱ : Set (Set (Fin 3)) := {Set.univ}
    let X : Set (Fin 3) := {0, 2}
    IsFamilyInvariant G ℱ ∧
      (∀ F ∈ ℱ, F.Finite ∧ F.ncard ≤ 3) ∧
      X.Finite ∧
      IsMultipleRepSystem 2 ℱ X ∧
      symmetrizeMultiRep G 2 3 X = ({2} : Set (Fin 3)) ∧
      ¬ IsMultipleRepSystem 2 ℱ (symmetrizeMultiRep G 2 3 X) := by
  let G := Multiplicative (ZMod 2)
  let inst : MulAction G (Fin 3) :=
    { smul := fun g x ↦ if g.toAdd = 0 then x else match x with | 0 => 1 | 1 => 0 | 2 => 2
      one_smul := fun x ↦ by change (if (0 : ZMod 2) = 0 then x else _) = x; simp
      mul_smul := fun g h x ↦ by
        obtain ⟨a, rfl⟩ : ∃ a : ZMod 2, Multiplicative.ofAdd a = g := ⟨g.toAdd, rfl⟩
        obtain ⟨b, rfl⟩ : ∃ b : ZMod 2, Multiplicative.ofAdd b = h := ⟨h.toAdd, rfl⟩
        fin_cases a <;> fin_cases b <;> fin_cases x <;> decide }
  let ℱ : Set (Set (Fin 3)) := {Set.univ}
  let X : Set (Fin 3) := {0, 2}
  have horb0 : MulAction.orbit G (0 : Fin 3) = {0, 1} := by
    ext x
    simp only [MulAction.mem_orbit_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨a, rfl⟩ : ∃ a : ZMod 2, Multiplicative.ofAdd a = g := ⟨g.toAdd, rfl⟩
      change (if a = 0 then (0 : Fin 3) else 1) = 0 ∨
        (if a = 0 then (0 : Fin 3) else 1) = 1
      fin_cases a <;> decide
    · rintro (rfl | rfl)
      · exact ⟨1, rfl⟩
      · exact ⟨Multiplicative.ofAdd 1, by change (if (1 : ZMod 2) = 0 then 0 else 1) = 1; simp⟩
  have horb1 : MulAction.orbit G (1 : Fin 3) = {0, 1} := by
    rw [← horb0, MulAction.orbit_eq_iff, horb0]
    simp
  have horb2 : MulAction.orbit G (2 : Fin 3) = {2} := by
    ext x
    simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨a, rfl⟩ : ∃ a : ZMod 2, Multiplicative.ofAdd a = g := ⟨g.toAdd, rfl⟩
      change (if a = 0 then (2 : Fin 3) else 2) = 2
      simp
    · rintro rfl; exact ⟨1, rfl⟩
  have hY : symmetrizeMultiRep G 2 3 X = ({2} : Set (Fin 3)) := by
    ext x
    have hint01 : ({0, 1} ∩ X : Set (Fin 3)) = {0} := by ext z; fin_cases z <;> simp [X]
    have hint2 : ({2} ∩ X : Set (Fin 3)) = {2} := by ext z; fin_cases z <;> simp [X]
    fin_cases x
    · simp only [mem_symmetrizeMultiRep_iff, horb0, Set.mem_singleton_iff, Fin.isValue,
        Fin.zero_eta, Fin.reduceEq, iff_false]
      intro ⟨_, hle⟩
      rw [hint01, Set.ncard_singleton, Set.ncard_pair (by decide)] at hle
      omega
    · simp only [mem_symmetrizeMultiRep_iff, horb1, Set.mem_singleton_iff, Fin.isValue,
        Fin.mk_one, Fin.reduceEq, iff_false]
      intro ⟨_, hle⟩
      rw [hint01, Set.ncard_singleton, Set.ncard_pair (by decide)] at hle
      omega
    · simp only [mem_symmetrizeMultiRep_iff, horb2, Set.mem_singleton_iff, Fin.reduceFinMk,
        iff_true]
      refine ⟨Set.toFinite _, ?_⟩
      rw [hint2, Set.ncard_singleton]
      decide
  refine ⟨?_, ?_, Set.toFinite X, ?_, hY, ?_⟩
  · rw [isFamilyInvariant_iff]
    rintro g _ rfl
    exact Set.smul_set_univ
  · rintro _ rfl
    exact ⟨Set.toFinite _, by rw [Set.ncard_univ, Nat.card_fin]⟩
  · rw [isMultipleRepSystem_iff]
    rintro _ rfl
    rw [Set.inter_univ, Set.ncard_pair (by decide)]
  · intro hbad
    have h2 := (isMultipleRepSystem_iff.mp hbad) Set.univ rfl
    rw [hY, Set.inter_univ, Set.ncard_singleton] at h2
    omega

/-- **Disproof of `DOR-PR-E.TEX` lines 110–141 (`arXiv:2306.11883v3`)**:
for `G = Multiplicative (ZMod 10)` acting on `U = ZMod 10 ⊕ Unit` by cyclic shift on `ZMod 10`
and trivially on `Unit`, `ℱ = {{inl i, inl (i + 1), inr ()} | i : ZMod 10}` (`maxCard ℱ = 3`),
`k = 2`, and `X = {inl 0, inl 2, inl 4, inl 6, inl 8, inr ()}` (`|X| = 6`), all hypotheses of
the theorem hold, yet **no** `G`-invariant `2`-multiple representative system `Y` satisfies
`2 * Y.ncard ≤ X.ncard * maxCard ℱ` (every such `Y` has `|Y| ≥ 10`, so `2 * |Y| ≥ 20 > 18`). -/
theorem counterexample_exists_symmetrizeMultiRep_k_multiple :
    let G := Multiplicative (ZMod 10)
    let U := ZMod 10 ⊕ Unit
    let _ : MulAction G U :=
      { smul := fun g u ↦ match u with
          | .inl i => .inl (g.toAdd + i)
          | .inr () => .inr ()
        one_smul := fun u ↦ by
          cases u with
          | inl i => exact congrArg Sum.inl (zero_add i)
          | inr a => rfl
        mul_smul := fun g h u ↦ by
          cases u with
          | inl i => exact congrArg Sum.inl (add_assoc g.toAdd h.toAdd i)
          | inr a => rfl }
    let ℱ : Set (Set U) :=
      Set.range fun i : ZMod 10 ↦ ({.inl i, .inl (i + 1), .inr ()} : Set U)
    let X : Set U := {.inl 0, .inl 2, .inl 4, .inl 6, .inl 8, .inr ()}
    IsFamilyInvariant G ℱ ∧
      (∀ F ∈ ℱ, F.Finite) ∧
      BddAbove (Set.ncard '' ℱ) ∧
      maxCard ℱ = 3 ∧
      X.Finite ∧
      X.ncard = 6 ∧
      IsMultipleRepSystem 2 ℱ X ∧
      ¬ ∃ Y : Set U, Y.Finite ∧ IsInvariantSet G Y ∧ IsMultipleRepSystem 2 ℱ Y ∧
        2 * Y.ncard ≤ X.ncard * maxCard ℱ := by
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
  let ℱ : Set (Set U) :=
    Set.range fun i : ZMod 10 ↦ ({.inl i, .inl (i + 1), .inr ()} : Set U)
  let X : Set U := {.inl 0, .inl 2, .inl 4, .inl 6, .inl 8, .inr ()}
  have hF_card : ∀ i : ZMod 10, ({.inl i, .inl (i + 1), .inr ()} : Set U).ncard = 3 := by
    intro i
    have h1 : (Sum.inl i : U) ∉ ({.inl (i + 1), .inr ()} : Set U) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq, or_false]
      intro h
      exact absurd (by simpa [add_eq_left] using h : (1 : ZMod 10) = 0) (by decide)
    rw [Set.ncard_insert_of_notMem h1 (Set.toFinite _),
      Set.ncard_pair (by simp : (Sum.inl (i + 1) : U) ≠ .inr ())]
  have hmax : maxCard ℱ = 3 := by
    have himg : Set.ncard '' ℱ = {3} := by
      ext n
      simp only [Set.mem_image, Set.mem_singleton_iff, ℱ, Set.mem_range]
      exact ⟨fun ⟨_, ⟨i, rfl⟩, h⟩ ↦ h ▸ hF_card i, fun h ↦ h ▸ ⟨_, ⟨0, rfl⟩, hF_card 0⟩⟩
    rw [maxCard_def, himg, csSup_singleton]
  have hX_card : X.ncard = 6 := by
    have hfinset :
        X = (({.inl 0, .inl 2, .inl 4, .inl 6, .inl 8, .inr ()} : Finset U) : Set U) := by
      ext u
      simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.coe_insert,
        Finset.coe_singleton]
    rw [hfinset, Set.ncard_coe_finset]
    decide
  have hX_rep : IsMultipleRepSystem 2 ℱ X := by
    rw [isMultipleRepSystem_iff]
    rintro _ ⟨i, rfl⟩
    have hpair : ∃ j : ZMod 10, (j = i ∨ j = i + 1) ∧ Sum.inl j ∈ X := by
      fin_cases i <;> first
        | exact ⟨0, Or.inl rfl, by simp [X]⟩ | exact ⟨2, Or.inr rfl, by simp [X]⟩
        | exact ⟨2, Or.inl rfl, by simp [X]⟩ | exact ⟨4, Or.inr rfl, by simp [X]⟩
        | exact ⟨4, Or.inl rfl, by simp [X]⟩ | exact ⟨6, Or.inr rfl, by simp [X]⟩
        | exact ⟨6, Or.inl rfl, by simp [X]⟩ | exact ⟨8, Or.inr rfl, by simp [X]⟩
        | exact ⟨8, Or.inl rfl, by simp [X]⟩ | exact ⟨0, Or.inr rfl, by simp [X]⟩
    obtain ⟨j, hj, hjX⟩ := hpair
    have hsub : ({.inl j, .inr ()} : Set U) ⊆ X ∩ {.inl i, .inl (i + 1), .inr ()} := by
      rintro u (rfl | rfl)
      · exact ⟨hjX, by rcases hj with rfl | rfl <;> simp⟩
      · exact ⟨by simp [X], by simp⟩
    exact (Set.ncard_pair (by simp : (Sum.inl j : U) ≠ .inr ()) ▸
      Set.ncard_le_ncard hsub (Set.toFinite _))
  refine ⟨?_, fun _ _ ↦ Set.toFinite _, ⟨3, ?_⟩, hmax, Set.toFinite X, hX_card, hX_rep, ?_⟩
  · rw [isFamilyInvariant_iff]
    rintro g _ ⟨i, rfl⟩
    refine ⟨g.toAdd + i, ?_⟩
    ext u
    cases u with
    | inl j =>
      simp only [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_insert_iff, Set.mem_singleton_iff,
        reduceCtorEq, or_false]
      have hsmul : g⁻¹ • (Sum.inl j : U) = .inl (g⁻¹.toAdd + j) := rfl
      rw [hsmul]
      simp only [Sum.inl.injEq, toAdd_inv]
      constructor <;> rintro (h | h)
      · exact Or.inl (by rw [h]; ring)
      · exact Or.inr (by rw [h]; ring)
      · exact Or.inl (by rw [← h]; ring)
      · exact Or.inr (by rw [add_assoc, ← h]; ring)
    | inr a =>
      simp only [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_insert_iff, Set.mem_singleton_iff,
        reduceCtorEq, false_or]
      cases a
      have hsmul : g⁻¹ • (Sum.inr () : U) = .inr () := rfl
      simp [hsmul]
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact (hF_card i).le
  · rintro ⟨Y, _, hY_inv, hY_rep, hle⟩
    have hex_inl : ∃ i₀ : ZMod 10, Sum.inl i₀ ∈ Y := by
      by_contra hnone
      push Not at hnone
      have hsub : Y ∩ {.inl 0, .inl 1, .inr ()} ⊆ ({.inr ()} : Set U) := by
        rintro u ⟨huY, huF⟩
        rcases huF with rfl | rfl | rfl
        · exact (hnone 0 huY).elim
        · exact (hnone 1 huY).elim
        · rfl
      have h2 := (isMultipleRepSystem_iff.mp hY_rep) {.inl 0, .inl 1, .inr ()} ⟨0, rfl⟩
      have h1 : (Y ∩ {.inl 0, .inl 1, .inr ()} : Set U).ncard ≤ 1 := by
        simpa [Set.ncard_singleton] using Set.ncard_le_ncard hsub (Set.toFinite _)
      omega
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
    omega

end MultipleCounterexamples

/-! ### 2. Graph-Theoretic Counterexample and Positive Witness -/

section GraphCounterexamples

private def wheelGraphRotate (n : ℕ) [NeZero n] (c : Fin n) :
    wheelGraph n ≃g wheelGraph n where
  toEquiv := Equiv.optionCongr (Equiv.addLeft c)
  map_rel_iff' {u v} := by
    cases u with
    | none => cases v <;> simp
    | some i =>
      cases v with
      | none => simp
      | some j =>
        simp only [Equiv.optionCongr_apply, Option.map_some, Equiv.coe_addLeft,
          wheelGraph_adj, cycleGraph_adj', add_sub_add_left_eq_sub]

private lemma cycleGraph_hom_surjective {a b : ℕ} (ha : 3 ≤ a)
    (f : cycleGraph a →g cycleGraph b) (hf : Function.Injective f) :
    Function.Surjective f := by
  have hclosed : ∀ u : Fin a, ∀ v : Fin b, (cycleGraph b).Adj (f u) v → v ∈ Set.range f := by
    intro u v hadj
    obtain ⟨n, rfl⟩ : ∃ n, a = n + 3 := ⟨a - 3, by omega⟩
    let i₁ : Fin (n + 3) := u + 1
    let i₂ : Fin (n + 3) := u - 1
    have hne_i : i₁ ≠ i₂ := by
      intro h
      have h2 : (2 : Fin (n + 3)) = 0 := by
        calc (2 : Fin (n + 3)) = (u + 1) - (u - 1) := by abel
          _ = 0 := sub_eq_zero.mpr h
      have hval : (2 : Fin (n + 3)).val = (0 : Fin (n + 3)).val := congrArg Fin.val h2
      simp [Nat.mod_eq_of_lt (by omega : 2 < n + 3)] at hval
    have hadj₁ : (cycleGraph (n + 3)).Adj u i₁ := TauCeti.cycleGraph_adj_add_one ha u
    have hadj₂ : (cycleGraph (n + 3)).Adj u i₂ := by
      rw [adj_comm]; simpa [i₂] using TauCeti.cycleGraph_adj_add_one ha (u - 1)
    rcases TauCeti.eq_or_eq_or_eq_of_cycleGraph_adj hadj
        (f.map_adj hadj₁) (f.map_adj hadj₂) with h | h | h
    · exact ⟨i₁, h.symm⟩
    · exact absurd (hf h) hne_i
    · exact ⟨i₂, h⟩
  intro y
  obtain ⟨w⟩ := (preconnected_cycleGraph (n := b)) (f ⟨0, by omega⟩) y
  suffices ∀ {x y : Fin b} (q : (cycleGraph b).Walk x y),
      x ∈ Set.range f → y ∈ Set.range f from this w ⟨⟨0, by omega⟩, rfl⟩
  intro x y q hx
  induction q with
  | nil => exact hx
  | @cons x z y hxz _ ih => obtain ⟨u, rfl⟩ := hx; exact ih (hclosed u z hxz)

private lemma ncard_fin198_ico_le (a b : ℕ) {S : Set (Fin 198)}
    (hsub : S ⊆ {i : Fin 198 | a ≤ i.val ∧ i.val < b}) : S.ncard ≤ b - a := by
  have himg : S ⊆ ((Finset.Ico a b).image fun k : ℕ ↦ (⟨k % 198, Nat.mod_lt _ (by decide)⟩ :
      Fin 198) : Finset (Fin 198)) := by
    intro i hi; obtain ⟨ha, hi_lt⟩ := hsub hi
    simp only [Finset.coe_image, Finset.coe_Ico, Set.mem_image, Set.mem_Ico]
    exact ⟨i.val, ⟨ha, hi_lt⟩, Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩
  have hle := Set.ncard_le_ncard himg (Set.toFinite _)
  rw [Set.ncard_coe_finset] at hle
  exact hle.trans ((Finset.card_image_le).trans (by simp))

private lemma wheelGraph_cycle100_contains_none_and_zero_or_99 (S : (wheelGraph 198).Subgraph)
    (e : S.coe ≃g cycleGraph 100) :
    none ∈ S.verts ∧ (some 0 ∈ S.verts ∨ some 99 ∈ S.verts) := by
  have hnone : none ∈ S.verts := by
    by_contra hnot
    let toCyc : ∀ x : S.verts, Fin 198 := fun x ↦ Option.getD x.1 0
    have hsome : ∀ x : S.verts, some (toCyc x) = x.1 := fun x ↦ by
      rcases hx : x.1 with _ | i
      · exact (hnot (hx ▸ x.2)).elim
      · simp [toCyc, hx]
    let f : cycleGraph 100 →g cycleGraph 198 :=
      { toFun := fun k ↦ toCyc (e.symm k)
        map_rel' := fun {a b} hab ↦ by
          have hadj : S.coe.Adj (e.symm a) (e.symm b) := (e.symm.map_rel_iff).mpr hab
          have hadjW : (wheelGraph 198).Adj (some (toCyc (e.symm a)))
              (some (toCyc (e.symm b))) := by rw [hsome, hsome]; exact S.adj_sub hadj
          exact wheelGraph_adj.mp hadjW }
    have hf_inj : Function.Injective f := fun a b hab ↦ by
      apply e.symm.injective; ext1; rw [← hsome (e.symm a), ← hsome (e.symm b)]
      exact congrArg Option.some hab
    have hle := Fintype.card_le_of_surjective f (cycleGraph_hom_surjective (by decide) f hf_inj)
    simp at hle
  refine ⟨hnone, ?_⟩
  by_contra hneither
  push Not at hneither
  obtain ⟨hnot0, hnot99⟩ := hneither
  let v₀ : Fin 100 := e ⟨none, hnone⟩
  have h1ne : v₀ + 1 ≠ v₀ := fun h ↦ absurd (by simp at h : (1 : Fin 100) = 0) (by decide)
  let x₀ : ({v₀}ᶜ : Set (Fin 100)) := ⟨v₀ + 1, h1ne⟩
  have hwalk_reach : ∀ z : ({v₀}ᶜ : Set (Fin 100)),
      ((cycleGraph 100).induce ({v₀}ᶜ : Set (Fin 100))).Reachable x₀ z := by
    have hneq_t : ∀ t (ht : t ≤ 98), (v₀ + 1 + ⟨t, by omega⟩ : Fin 100) ≠ v₀ := fun t ht h ↦ by
      rw [add_assoc] at h
      have h1 : (1 + ⟨t, by omega⟩ : Fin 100) = 0 :=
        add_left_cancel (h.trans (add_zero v₀).symm)
      have hv : ((1 + ⟨t, by omega⟩ : Fin 100)).val = 0 := congrArg Fin.val h1
      have hval : (1 + t) % 100 = 0 := by simpa [Fin.val_add] using hv
      rw [Nat.mod_eq_of_lt (by omega)] at hval
      exact Nat.succ_ne_zero t (by omega)
    have hstep : ∀ t (ht : t ≤ 98),
        ((cycleGraph 100).induce ({v₀}ᶜ : Set (Fin 100))).Reachable x₀
          ⟨v₀ + 1 + ⟨t, by omega⟩, hneq_t t ht⟩ := by
      intro t ht
      induction t with
      | zero =>
        have hx0 : (⟨v₀ + 1 + ⟨0, by omega⟩, hneq_t 0 ht⟩ : ({v₀}ᶜ : Set (Fin 100))) = x₀ := by
          ext; simp [x₀]
        rw [hx0]
      | succ t ih =>
        refine (ih (by omega)).trans (Adj.reachable ?_)
        change (cycleGraph 100).Adj (v₀ + 1 + ⟨t, by omega⟩) (v₀ + 1 + ⟨t + 1, by omega⟩)
        have heq : (v₀ + 1 + ⟨t + 1, by omega⟩ : Fin 100) = (v₀ + 1 + ⟨t, by omega⟩) + 1 := by
          ext; simp [Fin.val_add]; omega
        rw [heq]; exact TauCeti.cycleGraph_adj_add_one (by decide) _
    rintro ⟨z, hz⟩
    let d : Fin 100 := z - (v₀ + 1)
    have hd : d.val ≤ 98 := by
      by_contra hgt
      have hd_eq : d = 99 := Fin.ext (by omega)
      have hz_eq : z = v₀ := by
        calc z = (v₀ + 1) + d := (add_sub_cancel _ _).symm
          _ = v₀ + ((1 : Fin 100) + 99) := by rw [hd_eq, add_assoc]
          _ = v₀ := by rw [show (1 : Fin 100) + 99 = 0 by decide, add_zero]
      exact hz hz_eq
    have hz_eq : (⟨v₀ + 1 + ⟨d.val, by omega⟩, hneq_t d.val hd⟩ : ({v₀}ᶜ : Set (Fin 100))) =
        ⟨z, hz⟩ := by ext; simp [d]
    exact hz_eq ▸ hstep d.val hd
  let g : ({v₀}ᶜ : Set (Fin 100)) → Fin 198 := fun x ↦ Option.getD (e.symm x.1).1 0
  have hgsome : ∀ x : ({v₀}ᶜ : Set (Fin 100)), some (g x) = (e.symm x.1).1 := fun x ↦ by
    rcases hx : (e.symm x.1).1 with _ | i
    · exfalso
      exact x.2 (by simpa [v₀] using congrArg e (Subtype.ext hx : e.symm x.1 = ⟨none, hnone⟩))
    · simp [g, hx]
  have hg_inj : Function.Injective g := fun x y hxy ↦ by
    apply Subtype.ext; apply e.symm.injective; ext1; rw [← hgsome x, ← hgsome y, hxy]
  have hg_adj : ∀ {x y : ({v₀}ᶜ : Set (Fin 100))},
      ((cycleGraph 100).induce ({v₀}ᶜ : Set (Fin 100))).Adj x y →
      (cycleGraph 198).Adj (g x) (g y) := fun {x y} hxy ↦ by
    have hS : S.coe.Adj (e.symm x.1) (e.symm y.1) := (e.symm.map_rel_iff).mpr hxy
    have hadjW : (wheelGraph 198).Adj (some (g x)) (some (g y)) := by
      rw [hgsome, hgsome]; exact S.adj_sub hS
    exact wheelGraph_adj.mp hadjW
  have hg_not : ∀ x : ({v₀}ᶜ : Set (Fin 100)), g x ≠ 0 ∧ g x ≠ 99 := fun x ↦ by
    have hi : some (g x) ∈ S.verts := (hgsome x).symm ▸ (e.symm x.1).2
    exact ⟨fun h0 ↦ hnot0 (h0 ▸ hi), fun h99 ↦ hnot99 (h99 ▸ hi)⟩
  have hside_step : ∀ {a b : Fin 198}, a ≠ 0 → a ≠ 99 → b ≠ 0 → b ≠ 99 →
      (cycleGraph 198).Adj a b → (a.val < 99 ↔ b.val < 99) := by
    intro a b ha0 ha99 hb0 hb99 hab
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hab with rfl | rfl <;>
      · have := Fin.val_ne_of_ne ha0; have := Fin.val_ne_of_ne ha99
        have := Fin.val_ne_of_ne hb0; have := Fin.val_ne_of_ne hb99
        simp only [Fin.val_add, Fin.val_one] at *; omega
  have hconst_side : ∀ x : ({v₀}ᶜ : Set (Fin 100)), (g x).val < 99 ↔ (g x₀).val < 99 := fun x ↦ by
    obtain ⟨w⟩ := hwalk_reach x
    suffices ∀ {u v : ({v₀}ᶜ : Set (Fin 100))}
        (q : ((cycleGraph 100).induce ({v₀}ᶜ : Set (Fin 100))).Walk u v),
        (g v).val < 99 ↔ (g u).val < 99 from this w
    intro u v q; induction q with
    | nil => rfl
    | @cons u z v huz _ ih =>
      exact ih.trans (hside_step (hg_not u).1 (hg_not u).2 (hg_not z).1 (hg_not z).2
        (hg_adj huz)).symm
  have hcard_range : (Set.range g).ncard = 99 := by
    rw [Set.ncard_range_of_injective hg_inj, Nat.card_coe_set_eq]
    have hsum : ({v₀} : Set (Fin 100)).ncard + ({v₀}ᶜ : Set (Fin 100)).ncard = 100 := by simp
    rw [Set.ncard_singleton] at hsum; omega
  by_cases hx₀ : (g x₀).val < 99
  · have hle := ncard_fin198_ico_le 1 99 (S := Set.range g) fun _ ⟨x, hx⟩ ↦
      ⟨Nat.pos_of_ne_zero (Fin.val_ne_of_ne (hx ▸ (hg_not x).1)), hx ▸ (hconst_side x).mpr hx₀⟩
    omega
  · have hle := ncard_fin198_ico_le 100 198 (S := Set.range g) fun _ ⟨x, hx⟩ ↦ by
      subst hx
      have hge : 99 ≤ (g x).val := by
        by_contra hlt; exact hx₀ ((hconst_side x).mp (Nat.lt_of_not_ge hlt))
      have hne99 : (g x).val ≠ 99 := Fin.val_ne_of_ne (hg_not x).2
      exact ⟨by omega, (g x).isLt⟩
    omega

/-- **Disproof of `DOR-PR-E.TEX` lines 143–146 (`arXiv:2306.11883v3`, `k = 2` `100`-cycle)**:
on `Γ = wheelGraph 198` (`199` vertices), `X = {none, some 0, some 99}` (`|X| = 3`) meets every
`100`-cycle in at least `2` vertices, yet **no** `(Aut Γ)`-invariant vertex set `Y` meeting every
`100`-cycle in at least `2` vertices satisfies `Y.ncard ≤ 50 * X.ncard` (`198 > 150`). -/
theorem counterexample_hundredCycle_two_multiple :
    let Γ := wheelGraph 198
    let X : Set (Option (Fin 198)) := {none, some 0, some 99}
    X.Finite ∧
      X.ncard = 3 ∧
      (∀ S : Γ.Subgraph, Nonempty (S.coe ≃g cycleGraph 100) → 2 ≤ (X ∩ S.verts).ncard) ∧
      ¬ ∃ Y : Set (Option (Fin 198)),
        Y.Finite ∧ IsAutInvariantVertices Γ Y ∧
          (∀ S : Γ.Subgraph, Nonempty (S.coe ≃g cycleGraph 100) → 2 ≤ (Y ∩ S.verts).ncard) ∧
          Y.ncard ≤ 50 * X.ncard := by
  let Γ := wheelGraph 198
  let X : Set (Option (Fin 198)) := {none, some 0, some 99}
  have hX_card : X.ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
      Set.ncard_pair (by intro h; have := congrArg Fin.val (Option.some.inj h); omega)]
  have hX_hits : ∀ S : Γ.Subgraph, Nonempty (S.coe ≃g cycleGraph 100) →
      2 ≤ (X ∩ S.verts).ncard := fun S ⟨e⟩ ↦ by
    obtain ⟨hnone, h099⟩ := wheelGraph_cycle100_contains_none_and_zero_or_99 S e
    rcases h099 with h0 | h99
    · have hsub : ({none, some 0} : Set (Option (Fin 198))) ⊆ X ∩ S.verts := by
        rintro u (rfl | rfl) <;> exact ⟨by simp [X], ‹_›⟩
      exact (Set.ncard_pair (by simp : (none : Option (Fin 198)) ≠ some 0) ▸
        Set.ncard_le_ncard hsub (Set.toFinite _))
    · have hsub : ({none, some 99} : Set (Option (Fin 198))) ⊆ X ∩ S.verts := by
        rintro u (rfl | rfl) <;> exact ⟨by simp [X], ‹_›⟩
      exact (Set.ncard_pair (by simp : (none : Option (Fin 198)) ≠ some 99) ▸
        Set.ncard_le_ncard hsub (Set.toFinite _))
  refine ⟨Set.toFinite X, hX_card, hX_hits, ?_⟩
  rintro ⟨Y, _, hY_aut, hY_hits, hY_le⟩
  have hS₀_ex : ∃ S : Γ.Subgraph, Nonempty (S.coe ≃g cycleGraph 100) := by
    let fFun : Fin 100 → Option (Fin 198) := fun k ↦
      if k.val = 99 then none else some ⟨k.val, by omega⟩
    have hadj_succ : ∀ k : Fin 100, Γ.Adj (fFun k) (fFun (k + 1)) := fun k ↦ by
      have hk1 : (k + 1).val = (k.val + 1) % 100 := by simp [Fin.val_add]
      by_cases hk : k.val = 99
      · have h0 : (k + 1).val = 0 := by omega
        simp only [fFun, hk, ↓reduceIte, h0, show (0 : ℕ) ≠ 99 by omega]
        exact wheelGraph_adj.mpr trivial
      · by_cases hk98 : k.val = 98
        · have h99 : (k + 1).val = 99 := by omega
          simp only [fFun, hk, ↓reduceIte, h99]
          exact wheelGraph_adj.mpr trivial
        · have hne99 : (k + 1).val ≠ 99 := by omega
          have hval : (k + 1).val = k.val + 1 := by omega
          simp only [fFun, hk, ↓reduceIte, hne99, Γ, wheelGraph_adj, cycleGraph_adj']
          right
          have hsub : ((⟨(k + 1).val, by omega⟩ - ⟨k.val, by omega⟩ : Fin 198)).val = 1 := by
            rw [Fin.val_sub]; simp only [hval]; omega
          exact hsub
    let f : cycleGraph 100 →g Γ :=
      { toFun := fFun
        map_rel' := fun hab ↦ by
          rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hab with rfl | rfl
          · exact hadj_succ _
          · exact (hadj_succ _).symm }
    have hf_inj : Function.Injective f := fun a b hab ↦ by
      have hab' : fFun a = fFun b := hab
      by_cases ha : a.val = 99 <;> by_cases hb : b.val = 99
      · exact Fin.ext (ha.trans hb.symm)
      · simp [fFun, ha, hb] at hab'
      · simp [fFun, ha, hb] at hab'
      · simp only [fFun, ha, ↓reduceIte, hb, Option.some.injEq, Fin.mk.injEq] at hab'
        exact Fin.ext hab'
    let c : (cycleGraph 100).Copy Γ := ⟨f, hf_inj⟩
    exact ⟨c.toSubgraph, copy_nonempty_coe_iso_toSubgraph c⟩
  obtain ⟨S₀, hS₀⟩ := hS₀_ex
  have hex_some : ∃ i₀ : Fin 198, some i₀ ∈ Y := by
    have h2 := hY_hits S₀ hS₀
    by_contra hnone; push Not at hnone
    have hsub : Y ∩ S₀.verts ⊆ ({none} : Set (Option (Fin 198))) := by
      rintro u ⟨huY, _⟩; cases u with | none => rfl | some i => exact (hnone i huY).elim
    have h1 : (Y ∩ S₀.verts).ncard ≤ 1 := by
      simpa [Set.ncard_singleton] using Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  obtain ⟨i₀, hi₀⟩ := hex_some
  have hall_some : Set.range (Option.some : Fin 198 → Option (Fin 198)) ⊆ Y := by
    rintro _ ⟨i, rfl⟩
    let hrot := wheelGraphRotate 198 (i - i₀)
    have himg : hrot (some i₀) = some i := by
      simp only [hrot, wheelGraphRotate, RelIso.coe_fn_mk, Equiv.optionCongr_apply,
        Option.map_some, Equiv.coe_addLeft, sub_add_cancel]
    rw [← himg]
    exact (isAutInvariantVertices_iff_forall_mem.mp hY_aut) hrot (some i₀) hi₀
  have hcard : (Set.range (Option.some : Fin 198 → Option (Fin 198))).ncard = 198 := by
    rw [Set.ncard_range_of_injective (@Option.some_injective (Fin 198)), Nat.card_fin]
  have h198 : 198 ≤ Y.ncard := by
    calc 198 = (Set.range (Option.some : Fin 198 → Option (Fin 198))).ncard := hcard.symm
      _ ≤ Y.ncard := Set.ncard_le_ncard hall_some (Set.toFinite _)
  rw [hX_card] at hY_le; omega

/-- Positive intended-domain witness: on `cycleGraph 6` under its full automorphism group
(`cycleGraph 6 ≃g cycleGraph 6`), `ℱ` = all `3`-element contiguous arcs, `k = 2`, and
`X = {0, 1, 3, 4}` (`|X| = 4`, `m = 3`), `symmetrizeMultiRep` produces `Y = Set.univ` (`|Y| = 6`)
which is a `1`-multiple (in fact `3`-multiple) invariant representative system satisfying
`2 * 6 ≤ 4 * 3`. -/
theorem witness_symmetrizeMultiRep_cycleSix :
    let G := cycleGraph 6 ≃g cycleGraph 6
    let _ : MulAction G (Fin 6) := autVertexAction (cycleGraph 6)
    let ℱ : Set (Set (Fin 6)) :=
      Set.range fun i : Fin 6 ↦ ({i, i + 1, i + 2} : Set (Fin 6))
    let X : Set (Fin 6) := {0, 1, 3, 4}
    let Y := symmetrizeMultiRep G 2 3 X
    IsFamilyInvariant G ℱ ∧
      (∀ F ∈ ℱ, F.Finite ∧ F.ncard ≤ 3) ∧
      IsMultipleRepSystem 2 ℱ X ∧
      Y.Finite ∧
      IsInvariantSet G Y ∧
      IsMultipleRepSystem 1 ℱ Y ∧
      2 * Y.ncard ≤ (X ∩ Y).ncard * 3 ∧
      Y = Set.univ := by
  let G := cycleGraph 6 ≃g cycleGraph 6
  let _ : MulAction G (Fin 6) := autVertexAction (cycleGraph 6)
  let ℱ : Set (Set (Fin 6)) :=
    Set.range fun i : Fin 6 ↦ ({i, i + 1, i + 2} : Set (Fin 6))
  let X : Set (Fin 6) := {0, 1, 3, 4}
  let Y := symmetrizeMultiRep G 2 3 X
  have hℱ_inv : IsFamilyInvariant G ℱ := by
    rw [isFamilyInvariant_iff]
    rintro φ _ ⟨i, rfl⟩
    have hsmul : φ • ({i, i + 1, i + 2} : Set (Fin 6)) = {φ i, φ (i + 1), φ (i + 2)} := by
      ext x
      simp only [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_insert_iff, Set.mem_singleton_iff]
      change (φ.symm x = i ∨ φ.symm x = i + 1 ∨ φ.symm x = i + 2) ↔
        x = φ i ∨ x = φ (i + 1) ∨ x = φ (i + 2)
      rw [RelIso.symm_apply_eq, RelIso.symm_apply_eq, RelIso.symm_apply_eq]
    have hconsec : ∀ u : Fin 6, φ (u + 1) = φ u + 1 ∨ φ u = φ (u + 1) + 1 := fun u ↦
      TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj
        (φ.map_rel_iff.mpr (TauCeti.cycleGraph_adj_add_one (by decide) u))
    have hne : φ i ≠ φ (i + 2) := fun h ↦
      absurd (by simpa [add_eq_left] using (φ.injective h).symm : (2 : Fin 6) = 0) (by decide)
    have h12 : (i + 1) + 1 = i + 2 := by rw [add_assoc, show (1 : Fin 6) + 1 = 2 by decide]
    have h2 : (1 : Fin 6) + 1 = 2 := by decide
    rw [hsmul]
    rcases hconsec i with h1' | h1' <;> rcases hconsec (i + 1) with h2' | h2'
    · refine ⟨φ i, ?_⟩; rw [← h12, h2', h1', add_assoc, h2]
    · exfalso; apply hne; rw [← h12]; exact add_right_cancel (h1'.symm.trans h2')
    · exfalso; apply hne; rw [← h12]; exact h1'.trans h2'.symm
    · refine ⟨φ (i + 2), ?_⟩
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [h1', h2', h12, add_assoc, h2]; tauto
  have hm : ∀ F ∈ ℱ, F.Finite ∧ F.ncard ≤ 3 := by
    rintro _ ⟨i, rfl⟩; refine ⟨Set.toFinite _, ?_⟩
    have h1 : (i : Fin 6) ∉ ({i + 1, i + 2} : Set (Fin 6)) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (h | h)
      · exact absurd (by simpa [add_eq_left] using h.symm : (1 : Fin 6) = 0) (by decide)
      · exact absurd (by simpa [add_eq_left] using h.symm : (2 : Fin 6) = 0) (by decide)
    have h2 : (i + 1 : Fin 6) ≠ i + 2 := fun h ↦
      absurd (by simpa [add_assoc] using sub_eq_zero.mpr h : (0 : Fin 6) = 1) (by decide)
    rw [Set.ncard_insert_of_notMem h1 (Set.toFinite _), Set.ncard_pair h2]
  have hfinset : X = (({0, 1, 3, 4} : Finset (Fin 6)) : Set (Fin 6)) := by
    ext z; simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.coe_insert,
      Finset.coe_singleton]
  have hX_rep : IsMultipleRepSystem 2 ℱ X := by
    rw [isMultipleRepSystem_iff]
    rintro _ ⟨i, rfl⟩
    have hcard : 2 ≤ (({0, 1, 3, 4} : Finset (Fin 6)) ∩ {i, i + 1, i + 2}).card := by
      fin_cases i <;> decide
    have hset : ((({0, 1, 3, 4} : Finset (Fin 6)) ∩ {i, i + 1, i + 2} : Finset (Fin 6)) :
        Set (Fin 6)) = X ∩ {i, i + 1, i + 2} := by
      rw [Finset.coe_inter, ← hfinset]
      ext z; simp
    rwa [← Set.ncard_coe_finset, hset] at hcard
  have hspec := symmetrizeMultiRep_spec hℱ_inv (k := 2) (m := 3) (by decide) hm
    (Set.toFinite X) hX_rep
  have horb_univ : ∀ y : Fin 6, MulAction.orbit G y = Set.univ := fun y ↦ by
    ext x; simp only [MulAction.mem_orbit_iff, Set.mem_univ, iff_true]
    exact isVertexTransitive_cycleGraph 6 y x
  have hX4 : X.ncard = 4 := by rw [hfinset, Set.ncard_coe_finset]; decide
  have hY_univ : Y = Set.univ := by
    ext y
    simp only [Y, mem_symmetrizeMultiRep_iff, horb_univ, Set.univ_inter,
      Set.ncard_univ, Nat.card_fin, Set.mem_univ, iff_true]
    exact ⟨Set.toFinite _, by rw [hX4]⟩
  exact ⟨hℱ_inv, hm, hX_rep, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hY_univ⟩

end GraphCounterexamples

end Papers.arxiv_2306_11883
