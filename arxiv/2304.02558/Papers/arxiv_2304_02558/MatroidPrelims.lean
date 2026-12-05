module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "A Simple 1.5-Approximation
   Algorithm for a Wide Range of Max-SMTI Problems", arXiv:2304.02558,
   https://arxiv.org/abs/2304.02558. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Combinatorics.Matroid.Map
public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import PaperLib.Combinatorics.Matroid.Kernel
public import TauCeti.Data.Finset.Laminar

import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.Matroid.Minor.Restrict
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Matroid Preliminaries, Ordered Matroids, Laminar Matroids, and Iterative Fleiner Algorithm

This module formalizes Section 4.1 of Gergely Csáji, *"A Simple 1.5-Approximation Algorithm for a
Wide Range of Max-SMTI Problems"* (`arXiv:2304.02558`, `main.tex:400-432`) together with the
iterative deferred-acceptance Fleiner algorithm (`main.tex:457, 483, 571`), built on Mathlib's
`Matroid`, TauCeti's `Finset.NestedOrDisjoint`, and PaperLib's `Matroid.domSet` /
`Matroid.IsMatroidKernel`:

## Main definitions

- `IsOptimalBase`: optimal base of a totally ordered matroid `(M, lt)`, defined via
  `Matroid.domSet`.
- `IsLaminarFamily`, `laminarMatroid`, `IsLaminarMatroid`: laminar families and laminar matroids
  (`main.tex:431`).
- `matroidChoice`, `fleinerKernel`, `fleinerOracleQueries`, `fleinerRejections`: greedy ordered
  choice function and iterative deferred-acceptance Fleiner algorithm computing a matroid kernel.

## Main results

- `isOptimalBase_iff_forall_fundCircuit`: equivalence with the fundamental-circuit characterization
  that every `x ∈ M.E \ A` is the worst element of `M.fundCircuit x A` (`main.tex:415`).
- `IsOptimalBase.sum_le_of_isBase`, `IsOptimalBase.unique_max_weight_base`: unique maximum-weight
  base property for any weight vector strictly consistent with `lt` (`main.tex:415`).
- `exists_optimalBase_exchange_bijection` (**Theorem `thm:matching`**, Csáji–Király–Yokoi,
  `main.tex:417-420`): perfect matching between the optimal base `A` and any disjoint base `B`
  with `a ≻ b` and `B + a - b ∈ I`.
- `exists_optimalBase_exchange_injection`: independent-set corollary used in Claim 9.
- `ncard_biUnion_fundCircuit_ge` (**Lemma `matroidfact`**, `main.tex:423-429`): fundamental-circuit
  Hall inequality, plus `exists_hall_injection_fundCircuit_sdiff` used in Claim 7.
- `capacityMatroid_isLaminar`, `comapOn_isLaminarMatroid`: capacity matroids are laminar, and
  parallel-copy comap preserves laminar matroids (`main.tex:431, 571`).
- `fleinerKernel_isMatroidKernel`, `fleinerOracleQueries_le`, `fleinerRejections_le_card`:
  correctness of iterative Fleiner's algorithm (`Matroid.IsMatroidKernel`), quadratic
  `O(|E|^2)` independence-oracle query bound, and `O(|E|)` rejection bound.
-/

public section

namespace Papers.arxiv_2304_02558

open Set
open scoped BigOperators

/-! ### 1. Cardinality Helper and Ordered-Matroid Optimal Base (`main.tex:415`) -/

section OptimalBase

variable {α : Type*}

/-- If `I` is independent in `M` and contained in `M.closure J` for finite `J`, then
`I.ncard ≤ J.ncard`. -/
theorem ncard_le_ncard_of_indep_subset_closure {M : Matroid α} {I J : Set α}
    (hI : M.Indep I) (hJfin : J.Finite) (hIJ : I ⊆ M.closure J) :
    I.ncard ≤ J.ncard := by
  have henc : I.encard ≤ J.encard :=
    calc
      I.encard = M.eRk I := hI.eRk_eq_encard.symm
      _ ≤ M.eRk (M.closure J) := M.eRk_mono hIJ
      _ = M.eRk J := M.eRk_closure_eq J
      _ ≤ J.encard := M.eRk_le_encard J
  rw [Set.ncard_def, Set.ncard_def]
  exact ENat.toNat_le_toNat henc hJfin.encard_lt_top.ne

/-- Optimal base of an ordered matroid `(M, lt)` (`arXiv:2304.02558`, `main.tex:415`), where
`lt a b` denotes $a \succ b$: `A` is a base of `M` that dominates the entire ground set `M.E`
in `M.domSet lt A`. -/
def IsOptimalBase (M : Matroid α) (lt : α → α → Prop) (A : Set α) : Prop :=
  M.IsBase A ∧ M.E ⊆ M.domSet lt A

/-- Unfolded characterization of `IsOptimalBase`. -/
theorem isOptimalBase_iff {M : Matroid α} {lt : α → α → Prop} {A : Set α} :
    IsOptimalBase M lt A ↔ M.IsBase A ∧ M.E ⊆ M.domSet lt A :=
  Iff.rfl

/-- Fundamental-circuit characterization of the optimal base (`arXiv:2304.02558`, `main.tex:415`):
a base `A` is optimal iff for every `x ∈ M.E \ A`, `x` is the worst element of its fundamental
circuit `M.fundCircuit x A` (i.e., `lt a x` for every `a ∈ M.fundCircuit x A \ {x}`). -/
theorem isOptimalBase_iff_forall_fundCircuit {M : Matroid α} {lt : α → α → Prop} {A : Set α} :
    IsOptimalBase M lt A ↔
      M.IsBase A ∧ ∀ x ∈ M.E \ A, ∀ a ∈ M.fundCircuit x A \ {x}, lt a x := by
  constructor
  · rintro ⟨hA, hdom⟩
    refine ⟨hA, fun x ⟨hxE, hxA⟩ a ⟨haC, hax⟩ ↦ ?_⟩
    have hxcl : x ∈ M.closure {y ∈ A | lt y x} := by
      rcases (Matroid.mem_domSet_iff.mp (hdom hxE)).2 with h | h
      · exact absurd h hxA
      · exact h
    have hxA_cl : x ∈ M.closure A := by rw [hA.closure_eq]; exact hxE
    rw [M.fundCircuit_eq_sInter hxA_cl] at haC
    have ha_sInter : a ∈ ⋂₀ {J | J ⊆ A ∧ x ∈ M.closure J} :=
      (Set.mem_insert_iff.mp haC).resolve_left hax
    exact (ha_sInter {y ∈ A | lt y x} ⟨fun _ hy ↦ hy.1, hxcl⟩).2
  · rintro ⟨hA, hfc⟩
    refine ⟨hA, fun x hxE ↦ Matroid.mem_domSet_iff.mpr ⟨hxE, ?_⟩⟩
    by_cases hxA : x ∈ A
    · exact Or.inl hxA
    · right
      have hC : M.IsCircuit (M.fundCircuit x A) := hA.fundCircuit_isCircuit hxE hxA
      have hxcl : x ∈ M.closure (M.fundCircuit x A \ {x}) :=
        hC.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit x A)
      refine M.closure_mono ?_ hxcl
      rintro a ⟨haC, hax⟩
      have haA : a ∈ A := (Set.mem_insert_iff.mp (M.fundCircuit_subset_insert x A haC)).resolve_left
        hax
      exact ⟨haA, hfc x ⟨hxE, hxA⟩ a ⟨haC, hax⟩⟩

/-- Contracting any subset `S ⊆ A` of an optimal base preserves optimality of `A \ S`. -/
theorem IsOptimalBase.contract_sdiff {M : Matroid α} {lt : α → α → Prop} {A S : Set α}
    (hA : IsOptimalBase M lt A) (hSA : S ⊆ A) :
    IsOptimalBase (M.contract S) lt (A \ S) := by
  have hSind : M.Indep S := hA.1.indep.subset hSA
  have hbase : (M.contract S).IsBase (A \ S) := by
    rw [hSind.contract_isBase_iff]
    exact ⟨by rw [Set.sdiff_union_of_subset hSA]; exact hA.1, Set.disjoint_sdiff_left⟩
  refine ⟨hbase, fun x hxE ↦ Matroid.mem_domSet_iff.mpr ⟨hxE, ?_⟩⟩
  rw [Matroid.contract_ground] at hxE
  by_cases hxA : x ∈ A
  · exact Or.inl ⟨hxA, hxE.2⟩
  · right
    have hxcl : x ∈ M.closure {y ∈ A | lt y x} :=
      (Matroid.mem_domSet_iff.mp (hA.2 hxE.1)).2.resolve_left hxA
    rw [Matroid.contract_closure_eq]
    refine ⟨M.closure_mono ?_ hxcl, hxE.2⟩
    rintro y ⟨hyA, hylt⟩
    by_cases hyS : y ∈ S
    · exact Or.inr hyS
    · exact Or.inl ⟨⟨hyA, hyS⟩, hylt⟩

/-- Weight optimality of an optimal base (`arXiv:2304.02558`, `main.tex:415`): for any weight
function `w : α → ℝ` nonincreasing along `lt` on `M.E`, an optimal base `A` has weight at least
that of every finite base `B`. -/
theorem IsOptimalBase.sum_le_of_isBase {M : Matroid α} {lt : α → α → Prop}
    [IsStrictTotalOrder α lt] {A B : Finset α}
    (hA : IsOptimalBase M lt (A : Set α)) (hB : M.IsBase (B : Set α))
    (w : α → ℝ) (hw : ∀ x ∈ M.E, ∀ y ∈ M.E, lt x y → w y ≤ w x) :
    ∑ b ∈ B, w b ≤ ∑ a ∈ A, w a := by
  classical
  let S : Finset α := A ∪ B
  have hS_sub : (S : Set α) ⊆ M.E := by
    rw [Finset.coe_union]
    exact Set.union_subset hA.1.subset_ground hB.subset_ground
  have hcard : B.card = A.card := by
    have henc : (B : Set α).encard = (A : Set α).encard := hB.encard_eq_encard_of_isBase hA.1
    have hnc : (B : Set α).ncard = (A : Set α).ncard := by
      rw [Set.ncard_def, Set.ncard_def, henc]
    simpa [Set.ncard_coe_finset] using hnc
  by_cases hSne : S.Nonempty
  · let m : ℝ := (S.image w).min' (hSne.image w)
    let w' : α → ℝ := fun x ↦ w x - m
    have hw'_nonneg : ∀ x ∈ S, 0 ≤ w' x := fun x hx ↦
      sub_nonneg.mpr (Finset.min'_le (S.image w) (w x) (Finset.mem_image_of_mem w hx))
    have hw'_anti : ∀ x ∈ S, ∀ y ∈ S, lt x y → w' y ≤ w' x := fun x hx y hy hxy ↦
      sub_le_sub_right (hw x (hS_sub hx) y (hS_sub hy) hxy) m
    have hsum' : ∑ b ∈ B, w' b ≤ ∑ a ∈ A, w' a :=
      hA.1.indep.sum_le_sum_of_subset_domSet Finset.subset_union_left Finset.subset_union_right
        hB.indep (hS_sub.trans hA.2) hw'_nonneg hw'_anti
    simp only [w', Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard] at hsum'
    linarith
  · have hSemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
    have hAemp : A = ∅ := Finset.subset_empty.mp (hSemp ▸ Finset.subset_union_left)
    have hBemp : B = ∅ := Finset.subset_empty.mp (hSemp ▸ Finset.subset_union_right)
    simp [hAemp, hBemp]

/-! ### 2. Theorem `thm:matching` (Csáji–Király–Yokoi) and Exchange Injection (`main.tex:417`) -/

/-- **Theorem `thm:matching` (Csáji–Király–Yokoi, `arXiv:2304.02558`, `main.tex:417-420`)**:
Let `(M, lt)` be an ordered matroid, `A` be the optimal base, and `B` be a finite base disjoint
from `A`. Then there is a bijection `f : A ≃ B` such that `lt a (f a)` (i.e., $a \succ f(a)$)
and `M.Indep (insert a (B \ {f a}))` for every `a ∈ A`. -/
theorem exists_optimalBase_exchange_bijection
    {M : Matroid α} {lt : α → α → Prop} [IsStrictTotalOrder α lt]
    {A B : Finset α}
    (hA : IsOptimalBase M lt (A : Set α)) (hB : M.IsBase (B : Set α))
    (hdisj : Disjoint A B) :
    ∃ f : {a // a ∈ A} ≃ {b // b ∈ B},
      ∀ a : {a // a ∈ A},
        lt a.1 (f a).1 ∧ M.Indep (insert a.1 ((B : Set α) \ {(f a).1})) := by
  classical
  let t : {a // a ∈ A} → Finset {b // b ∈ B} := fun a ↦
    Finset.univ.filter fun b ↦ lt a.1 b.1 ∧ b.1 ∈ M.fundCircuit a.1 (B : Set α)
  -- Verify Hall's condition `S.card ≤ (S.biUnion t).card` for every `S : Finset {a // a ∈ A}`.
  have hHall : ∀ S : Finset {a // a ∈ A}, S.card ≤ (S.biUnion t).card := by
    intro S
    let T : Finset {b // b ∈ B} := S.biUnion t
    let S' : Set α := Subtype.val '' (S : Set {a // a ∈ A})
    let T' : Set α := Subtype.val '' (T : Set {b // b ∈ B})
    let A' : Set α := (A : Set α) \ S'
    have hS'_sub_A : S' ⊆ (A : Set α) := by rintro _ ⟨a, _, rfl⟩; exact a.2
    have hT'_sub_E : T' ⊆ M.E := by rintro _ ⟨b, _, rfl⟩; exact hB.subset_ground b.2
    have hA'_sub_E : A' ⊆ M.E := Set.sdiff_subset.trans hA.1.subset_ground
    -- Key closure claim by strong induction on `|{x ∈ A | lt x a}|`.
    have hcl_A : ∀ n : ℕ, ∀ a ∈ A, (A.filter (fun x ↦ lt x a)).card = n →
        a ∈ M.closure (T' ∪ A') := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro a haA hcard_lt
        by_cases haS : (⟨a, haA⟩ : {x // x ∈ A}) ∈ S
        · have ha_notB : a ∉ (B : Set α) := Finset.disjoint_left.mp hdisj haA
          have hC : M.IsCircuit (M.fundCircuit a (B : Set α)) :=
            hB.fundCircuit_isCircuit (hA.1.subset_ground haA) ha_notB
          have ha_clC : a ∈ M.closure (M.fundCircuit a (B : Set α) \ {a}) :=
            hC.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit a (B : Set α))
          refine M.closure_subset_closure_of_subset_closure ?_ ha_clC
          rintro b ⟨hbC, hba⟩
          have hbB : b ∈ B :=
            (Set.mem_insert_iff.mp (M.fundCircuit_subset_insert a (B : Set α) hbC)).resolve_left hba
          by_cases hab : lt a b
          · have hbT : (⟨b, hbB⟩ : {x // x ∈ B}) ∈ T :=
              Finset.mem_biUnion.mpr ⟨⟨a, haA⟩, haS, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hab, hbC⟩⟩
            exact M.subset_closure (T' ∪ A') (Set.union_subset hT'_sub_E hA'_sub_E)
              (Or.inl ⟨⟨b, hbB⟩, hbT, rfl⟩)
          · have hba_lt : lt b a :=
              (trichotomous_of lt b a).resolve_right (not_or.mpr ⟨hba, hab⟩)
            have hb_notA : b ∉ (A : Set α) := Finset.disjoint_right.mp hdisj hbB
            have hb_cl : b ∈ M.closure {x ∈ (A : Set α) | lt x b} :=
              (Matroid.mem_domSet_iff.mp (hA.2 (hB.subset_ground hbB))).2.resolve_left hb_notA
            refine M.closure_subset_closure_of_subset_closure ?_ hb_cl
            rintro x ⟨hxA, hxb⟩
            have hxa : lt x a := trans_of lt hxb hba_lt
            have hss : A.filter (fun y ↦ lt y x) ⊂ A.filter (fun y ↦ lt y a) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩
              · rcases Finset.mem_filter.mp hy with ⟨hyA, hyx⟩
                exact Finset.mem_filter.mpr ⟨hyA, trans_of lt hyx hxa⟩
              · have hx_in : x ∈ A.filter (fun y ↦ lt y a) := Finset.mem_filter.mpr ⟨hxA, hxa⟩
                rw [← heq] at hx_in
                exact irrefl_of lt x (Finset.mem_filter.mp hx_in).2
            have hlt_card : (A.filter (fun y ↦ lt y x)).card < n := by
              rw [← hcard_lt]; exact Finset.card_lt_card hss
            exact ih _ hlt_card x hxA rfl
        · have haA' : a ∈ A' := ⟨haA, fun ⟨x, hxS, hxa⟩ ↦
            haS ((Subtype.ext (a1 := x) (a2 := ⟨a, haA⟩) hxa) ▸ hxS)⟩
          exact M.subset_closure (T' ∪ A') (Set.union_subset hT'_sub_E hA'_sub_E) (Or.inr haA')
    have hA_sub_cl : (A : Set α) ⊆ M.closure (T' ∪ A') := fun a ha ↦ hcl_A _ a ha rfl
    have hT'fin : T'.Finite := T.finite_toSet.image Subtype.val
    have hA'fin : A'.Finite := A.finite_toSet.sdiff
    have hnc_le : (A : Set α).ncard ≤ (T' ∪ A').ncard :=
      ncard_le_ncard_of_indep_subset_closure hA.1.indep (hT'fin.union hA'fin) hA_sub_cl
    have hT'_nc : T'.ncard = T.card := by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
    have hS'_nc : S'.ncard = S.card := by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
    have hA'_nc : A'.ncard + S'.ncard = A.card := by
      have h := Set.ncard_sdiff_add_ncard_of_subset hS'_sub_A A.finite_toSet
      simpa [A', Set.ncard_coe_finset] using h
    have hunion_le : (T' ∪ A').ncard ≤ T'.ncard + A'.ncard :=
      Set.ncard_union_le T' A'
    rw [Set.ncard_coe_finset] at hnc_le
    change S.card ≤ T.card
    omega
  -- Apply Hall's marriage theorem and upgrade injection to bijection via equal base cardinalities.
  obtain ⟨g, hg_inj, hg_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  have hcard_eq : Fintype.card {a // a ∈ A} = Fintype.card {b // b ∈ B} := by
    simp only [Fintype.card_coe]
    have henc : (A : Set α).encard = (B : Set α).encard := hA.1.encard_eq_encard_of_isBase hB
    have hnc : (A : Set α).ncard = (B : Set α).ncard := by
      rw [Set.ncard_def, Set.ncard_def, henc]
    simpa [Set.ncard_coe_finset] using hnc
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard_eq⟩
  refine ⟨Equiv.ofBijective g hg_bij, fun a ↦ ?_⟩
  have hmem := (Finset.mem_filter.mp (hg_mem a)).2
  refine ⟨hmem.1, ?_⟩
  have ha_notB : a.1 ∉ (B : Set α) := Finset.disjoint_left.mp hdisj a.2
  have ha_clB : a.1 ∈ M.closure (B : Set α) := by
    rw [hB.closure_eq]; exact hA.1.subset_ground a.2
  have hind := (hB.indep.mem_fundCircuit_iff ha_clB ha_notB).mp hmem.2
  have hne : a.1 ≠ (g a).1 := fun h ↦ ha_notB (h ▸ (g a).2)
  have heq : insert a.1 ((B : Set α) \ {(g a).1}) = insert a.1 (B : Set α) \ {(g a).1} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨hxB, hne'⟩)
      · exact ⟨Or.inl rfl, hne⟩
      · exact ⟨Or.inr hxB, hne'⟩
    · rintro ⟨rfl | hxB, hne'⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hxB, hne'⟩
  simpa [Equiv.ofBijective_apply, heq] using hind

/-- Strict uniqueness of the maximum-weight base (`arXiv:2304.02558`, `main.tex:415`): if `w` is
strictly consistent with `lt` on `M.E` (`lt x y → w y < w x`), then the optimal base `A` has
strictly greater weight than any other finite base `B ≠ A`. -/
theorem IsOptimalBase.unique_max_weight_base
    {M : Matroid α} {lt : α → α → Prop} [IsStrictTotalOrder α lt]
    {A B : Finset α}
    (hA : IsOptimalBase M lt (A : Set α)) (hB : M.IsBase (B : Set α)) (hBA : B ≠ A)
    (w : α → ℝ) (hw : ∀ x ∈ M.E, ∀ y ∈ M.E, lt x y → w y < w x) :
    ∑ b ∈ B, w b < ∑ a ∈ A, w a := by
  classical
  let S : Finset α := A ∩ B
  have hSA : (S : Set α) ⊆ (A : Set α) := by
    rw [Finset.coe_subset]; exact Finset.inter_subset_left
  have hSB : (S : Set α) ⊆ (B : Set α) := by
    rw [Finset.coe_subset]; exact Finset.inter_subset_right
  have hSind : M.Indep (S : Set α) := hA.1.indep.subset hSA
  have hA_opt' : IsOptimalBase (M.contract (S : Set α)) lt ((A \ S : Finset α) : Set α) := by
    simpa [Finset.coe_sdiff] using hA.contract_sdiff hSA
  have hB_base' : (M.contract (S : Set α)).IsBase ((B \ S : Finset α) : Set α) := by
    rw [hSind.contract_isBase_iff, Finset.coe_sdiff]
    exact ⟨by rw [Set.sdiff_union_of_subset hSB]; exact hB, Set.disjoint_sdiff_left⟩
  have hdisj : Disjoint (A \ S) (B \ S) := Finset.disjoint_left.mpr fun x hxA hxB ↦
    (Finset.mem_sdiff.mp hxA).2 (Finset.mem_inter.mpr
      ⟨(Finset.mem_sdiff.mp hxA).1, (Finset.mem_sdiff.mp hxB).1⟩)
  obtain ⟨f, hf⟩ := exists_optimalBase_exchange_bijection hA_opt' hB_base' hdisj
  have hsum_A : ∑ a ∈ A, w a = ∑ a ∈ A \ S, w a + ∑ s ∈ S, w s := by
    rw [← Finset.sum_union Finset.sdiff_disjoint,
      Finset.sdiff_union_of_subset Finset.inter_subset_left]
  have hsum_B : ∑ b ∈ B, w b = ∑ b ∈ B \ S, w b + ∑ s ∈ S, w s := by
    rw [← Finset.sum_union Finset.sdiff_disjoint,
      Finset.sdiff_union_of_subset Finset.inter_subset_right]
  have hsum_B_eq : ∑ b ∈ B \ S, w b = ∑ a : {a // a ∈ A \ S}, w (f a).1 := by
    rw [← Finset.sum_coe_sort (B \ S) w]
    exact (Equiv.sum_comp f (fun b : {b // b ∈ B \ S} ↦ w b.1)).symm
  have hsum_A_eq : ∑ a ∈ A \ S, w a = ∑ a : {a // a ∈ A \ S}, w a.1 :=
    (Finset.sum_coe_sort (A \ S) w).symm
  have hne : (A \ S).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hAB : A ⊆ B := hemp.trans Finset.inter_subset_right
    have hcard : A.card = B.card := by
      have henc := hA.1.encard_eq_encard_of_isBase hB
      have hnc : (A : Set α).ncard = (B : Set α).ncard := by
        rw [Set.ncard_def, Set.ncard_def, henc]
      simpa [Set.ncard_coe_finset] using hnc
    exact hBA (Finset.eq_of_subset_of_card_le hAB hcard.ge).symm
  obtain ⟨a₀, ha₀⟩ := hne
  have hstrict : ∑ a : {a // a ∈ A \ S}, w (f a).1 < ∑ a : {a // a ∈ A \ S}, w a.1 := by
    refine Finset.sum_lt_sum (fun a _ ↦ ?_) ⟨⟨a₀, ha₀⟩, Finset.mem_univ _, ?_⟩
    · exact le_of_lt (hw a.1 (hA.1.subset_ground (Finset.mem_sdiff.mp a.2).1)
        (f a).1 (hB.subset_ground (Finset.mem_sdiff.mp (f a).2).1) (hf a).1)
    · exact hw a₀ (hA.1.subset_ground (Finset.mem_sdiff.mp ha₀).1)
        (f ⟨a₀, ha₀⟩).1 (hB.subset_ground (Finset.mem_sdiff.mp (f ⟨a₀, ha₀⟩).2).1)
        (hf ⟨a₀, ha₀⟩).1
  linarith

/-- Independent-set exchange injection corollary of `exists_optimalBase_exchange_bijection`
(used in Claim 9 of `arXiv:2304.02558`): given an optimal base `A` of `(M, lt)` and a disjoint
finite independent set `D`, there is an injection `ι : D → A` with `lt (ι d) d` and
`M.Indep (insert (ι d) (D \ {d}))` for all `d ∈ D`. -/
theorem exists_optimalBase_exchange_injection
    {M : Matroid α} {lt : α → α → Prop} [IsStrictTotalOrder α lt]
    {A D : Finset α}
    (hA : IsOptimalBase M lt (A : Set α)) (hD : M.Indep (D : Set α))
    (hdisj : Disjoint A D) :
    ∃ ι : {d // d ∈ D} → {a // a ∈ A},
      Function.Injective ι ∧
      ∀ d : {d // d ∈ D},
        lt (ι d).1 d.1 ∧ M.Indep (insert (ι d).1 ((D : Set α) \ {d.1})) := by
  classical
  -- Extend `D` inside `D ∪ A` to a base `B` of `M`.
  obtain ⟨B, hB_basis, hDB, hB_sub⟩ :=
    hD.exists_isBasis_subset_union_isBasis hD.subset_ground hA.1.isBasis_ground
  have hB : M.IsBase B := Matroid.isBasis_ground_iff.mp hB_basis
  let S : Finset α := A.filter (· ∈ B)
  have hSA : S ⊆ A := Finset.filter_subset _ A
  have hS_sub_A : (S : Set α) ⊆ (A : Set α) := Finset.coe_subset.mpr hSA
  have hSind : M.Indep (S : Set α) := hA.1.indep.subset hS_sub_A
  have hdisjDS : Disjoint (D : Set α) (S : Set α) :=
    Set.disjoint_of_subset_right hS_sub_A (Finset.disjoint_coe.mpr hdisj.symm)
  have hB_eq : (D : Set α) ∪ (S : Set α) = B := by
    ext x
    simp only [Set.mem_union, Finset.mem_coe, S, Finset.mem_filter]
    constructor
    · rintro (hxD | ⟨_, hxB⟩)
      · exact hDB hxD
      · exact hxB
    · intro hxB
      rcases hB_sub hxB with hxD | hxA
      · exact Or.inl hxD
      · exact Or.inr ⟨hxA, hxB⟩
  have hA_opt' : IsOptimalBase (M.contract (S : Set α)) lt ((A \ S : Finset α) : Set α) := by
    simpa [Finset.coe_sdiff] using hA.contract_sdiff hS_sub_A
  have hD_base' : (M.contract (S : Set α)).IsBase (D : Set α) := by
    rw [hSind.contract_isBase_iff]
    exact ⟨hB_eq ▸ hB, hdisjDS⟩
  have hdisj' : Disjoint (A \ S) D := Finset.disjoint_of_subset_left Finset.sdiff_subset hdisj
  obtain ⟨f, hf⟩ := exists_optimalBase_exchange_bijection hA_opt' hD_base' hdisj'
  refine ⟨fun d ↦ ⟨(f.symm d).1, (Finset.mem_sdiff.mp (f.symm d).2).1⟩, ?_, fun d ↦ ?_⟩
  · intro d₁ d₂ heq
    have hval : (f.symm d₁).1 = (f.symm d₂).1 :=
      congrArg (fun x : {a // a ∈ A} ↦ x.1) heq
    exact f.symm.injective (Subtype.ext hval)
  · have hfd := hf (f.symm d)
    rw [Equiv.apply_symm_apply] at hfd
    refine ⟨hfd.1, ?_⟩
    have hind_union : M.Indep (insert (f.symm d).1 ((D : Set α) \ {d.1}) ∪ (S : Set α)) :=
      (hSind.contract_indep_iff.mp hfd.2).2
    exact hind_union.subset Set.subset_union_left

end OptimalBase

/-! ### 3. Lemma `matroidfact` and Disjoint Hall Injection (`main.tex:423-429`) -/

section MatroidFact

variable {α : Type*}

/-- **Lemma `matroidfact` (strong `J`-subset form, `arXiv:2304.02558`, `main.tex:423-429`)**:
Let `I, J` be independent sets of `M` such that `insert e J` is dependent for every `e ∈ I`.
Then for every `I' ⊆ I`, the union of `M.fundCircuit e J ∩ J` over `e ∈ I'` has `ncard` at
least `I'.card`. -/
theorem ncard_biUnion_fundCircuit_inter_ge
    {M : Matroid α} {I J : Finset α}
    (hI : M.Indep (I : Set α)) (hJ : M.Indep (J : Set α))
    (hdep : ∀ e ∈ I, ¬ M.Indep (insert e (J : Set α)))
    {I' : Finset α} (hI'I : I' ⊆ I) :
    I'.card ≤ ((⋃ e ∈ (I' : Set α), M.fundCircuit e (J : Set α)) ∩ (J : Set α)).ncard := by
  classical
  let C : Set α := (⋃ e ∈ (I' : Set α), M.fundCircuit e (J : Set α)) ∩ (J : Set α)
  have hI'_sub : (I' : Set α) ⊆ M.closure C := by
    intro e heI'
    have heI : e ∈ I := hI'I heI'
    have heE : e ∈ M.E := hI.subset_ground heI
    have he_notJ : e ∉ (J : Set α) := fun h ↦
      hdep e heI (by rwa [Set.insert_eq_of_mem h])
    have he_clJ : e ∈ M.closure (J : Set α) := by
      by_contra hnot
      exact hdep e heI ((hJ.insert_indep_iff_of_notMem he_notJ).mpr ⟨heE, hnot⟩)
    have hcirc : M.IsCircuit (M.fundCircuit e (J : Set α)) :=
      hJ.fundCircuit_isCircuit he_clJ he_notJ
    have he_clC : e ∈ M.closure (M.fundCircuit e (J : Set α) \ {e}) :=
      hcirc.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit e (J : Set α))
    refine M.closure_mono ?_ he_clC
    rintro x ⟨hxC, hxe⟩
    have hxJ : x ∈ (J : Set α) :=
      (Set.mem_insert_iff.mp (M.fundCircuit_subset_insert e (J : Set α) hxC)).resolve_left hxe
    exact ⟨Set.mem_biUnion heI' hxC, hxJ⟩
  have hCfin : C.Finite := J.finite_toSet.subset Set.inter_subset_right
  have hnc := ncard_le_ncard_of_indep_subset_closure
    (hI.subset (Finset.coe_subset.mpr hI'I)) hCfin hI'_sub
  simpa [C, Set.ncard_coe_finset] using hnc

/-- **Lemma `matroidfact` (verbatim form, `arXiv:2304.02558`, `main.tex:423-429`)**:
Under the hypotheses of `ncard_biUnion_fundCircuit_inter_ge`, the union of the full
fundamental circuits `⋃ e ∈ I', M.fundCircuit e J` has `ncard` at least `I'.card`. -/
theorem ncard_biUnion_fundCircuit_ge
    {M : Matroid α} {I J : Finset α}
    (hI : M.Indep (I : Set α)) (hJ : M.Indep (J : Set α))
    (hdep : ∀ e ∈ I, ¬ M.Indep (insert e (J : Set α)))
    {I' : Finset α} (hI'I : I' ⊆ I) :
    I'.card ≤ (⋃ e ∈ (I' : Set α), M.fundCircuit e (J : Set α)).ncard := by
  have hU_fin : (⋃ e ∈ (I' : Set α), M.fundCircuit e (J : Set α)).Finite :=
    I'.finite_toSet.biUnion fun e _ ↦ (J.finite_toSet.insert e).subset
      (M.fundCircuit_subset_insert e (J : Set α))
  exact (ncard_biUnion_fundCircuit_inter_ge hI hJ hdep hI'I).trans
    (Set.ncard_le_ncard Set.inter_subset_left hU_fin)

/-- Disjointness-preserving Hall injection from `D = {e ∈ N \ K | ¬ M.Indep (insert e K)}`
into `K \ N` along fundamental circuits in `K` (powers Claim 7 of `arXiv:2304.02558`). -/
theorem exists_hall_injection_fundCircuit_sdiff [DecidableEq α]
    {M : Matroid α} {N K : Finset α}
    (hN : M.Indep (N : Set α)) (hK : M.Indep (K : Set α)) :
    let D : Finset α := by classical exact (N \ K).filter (fun e ↦ ¬ M.Indep (insert e (K : Set α)))
    ∃ φ : {e // e ∈ D} → {f // f ∈ K \ N},
      Function.Injective φ ∧
      ∀ e : {e // e ∈ D}, (φ e).1 ∈ M.fundCircuit e.1 (K : Set α) ∧
        M.Indep (insert e.1 ((K : Set α) \ {(φ e).1})) := by
  classical
  let D : Finset α := (N \ K).filter (fun e ↦ ¬ M.Indep (insert e (K : Set α)))
  let t : {e // e ∈ D} → Finset {f // f ∈ K \ N} := fun e ↦
    Finset.univ.filter fun f ↦ f.1 ∈ M.fundCircuit e.1 (K : Set α)
  have hHall : ∀ S : Finset {e // e ∈ D}, S.card ≤ (S.biUnion t).card := by
    intro S
    let T : Finset {f // f ∈ K \ N} := S.biUnion t
    let S_val : Finset α := S.image Subtype.val
    let T_val : Finset α := T.image Subtype.val
    let KN : Finset α := K ∩ N
    have hS_sub_NK : S_val ⊆ N \ K := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩
      exact (Finset.mem_filter.mp e.2).1
    have hS_union_sub_N : S_val ∪ KN ⊆ N :=
      Finset.union_subset (hS_sub_NK.trans Finset.sdiff_subset) Finset.inter_subset_right
    have hdisj_SKN : Disjoint S_val KN := Finset.disjoint_left.mpr fun x hxS hxKN ↦
      (Finset.mem_sdiff.mp (hS_sub_NK hxS)).2 (Finset.mem_inter.mp hxKN).1
    have hcl : ((S_val ∪ KN : Finset α) : Set α) ⊆ M.closure ((T_val ∪ KN : Finset α) : Set α) := by
      intro x hx
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxS | hxKN
      · rcases Finset.mem_image.mp hxS with ⟨e, heS, rfl⟩
        have he_notK : e.1 ∉ (K : Set α) := (Finset.mem_sdiff.mp (Finset.mem_filter.mp e.2).1).2
        have he_dep : ¬ M.Indep (insert e.1 (K : Set α)) := (Finset.mem_filter.mp e.2).2
        have heE : e.1 ∈ M.E :=
          hN.subset_ground (Finset.mem_sdiff.mp (Finset.mem_filter.mp e.2).1).1
        have he_clK : e.1 ∈ M.closure (K : Set α) := by
          by_contra hnot
          exact he_dep ((hK.insert_indep_iff_of_notMem he_notK).mpr ⟨heE, hnot⟩)
        have hcirc : M.IsCircuit (M.fundCircuit e.1 (K : Set α)) :=
          hK.fundCircuit_isCircuit he_clK he_notK
        have he_clC : e.1 ∈ M.closure (M.fundCircuit e.1 (K : Set α) \ {e.1}) :=
          hcirc.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit e.1 (K : Set α))
        refine M.closure_mono ?_ he_clC
        rintro y ⟨hyC, hye⟩
        have hyK : y ∈ K :=
          (Set.mem_insert_iff.mp (M.fundCircuit_subset_insert e.1 (K : Set α) hyC)).resolve_left hye
        by_cases hyN : y ∈ N
        · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hyK, hyN⟩))
        · have hyKN : y ∈ K \ N := Finset.mem_sdiff.mpr ⟨hyK, hyN⟩
          have hyT : (⟨y, hyKN⟩ : {f // f ∈ K \ N}) ∈ T :=
            Finset.mem_biUnion.mpr ⟨e, heS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyC⟩⟩
          exact Finset.mem_coe.mpr
            (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨y, hyKN⟩, hyT, rfl⟩))
      · have hTK_sub : ((T_val ∪ KN : Finset α) : Set α) ⊆ M.E := by
          intro y hy
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hyT | hyK
          · rcases Finset.mem_image.mp hyT with ⟨f, _, rfl⟩
            exact hK.subset_ground (Finset.mem_sdiff.mp f.2).1
          · exact hK.subset_ground (Finset.mem_inter.mp hyK).1
        exact M.subset_closure _ hTK_sub (Finset.mem_coe.mpr (Finset.mem_union_right _ hxKN))
    have hnc := ncard_le_ncard_of_indep_subset_closure
      (hN.subset (Finset.coe_subset.mpr hS_union_sub_N))
      (T_val ∪ KN).finite_toSet hcl
    simp only [Set.ncard_coe_finset] at hnc
    have h1 : (S_val ∪ KN).card = S_val.card + KN.card := Finset.card_union_of_disjoint hdisj_SKN
    have h2 : (T_val ∪ KN).card ≤ T_val.card + KN.card := Finset.card_union_le T_val KN
    have hS_eq : S_val.card = S.card :=
      Finset.card_image_of_injective S Subtype.val_injective
    have hT_eq : T_val.card = T.card :=
      Finset.card_image_of_injective T Subtype.val_injective
    change S.card ≤ T.card
    omega
  obtain ⟨φ, hφ_inj, hφ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  refine ⟨φ, hφ_inj, fun e ↦ ?_⟩
  have hfC : (φ e).1 ∈ M.fundCircuit e.1 (K : Set α) := (Finset.mem_filter.mp (hφ_mem e)).2
  have he_notK : e.1 ∉ (K : Set α) := (Finset.mem_sdiff.mp (Finset.mem_filter.mp e.2).1).2
  have he_dep : ¬ M.Indep (insert e.1 (K : Set α)) := (Finset.mem_filter.mp e.2).2
  have heE : e.1 ∈ M.E := hN.subset_ground (Finset.mem_sdiff.mp (Finset.mem_filter.mp e.2).1).1
  have he_clK : e.1 ∈ M.closure (K : Set α) := by
    by_contra hnot
    exact he_dep ((hK.insert_indep_iff_of_notMem he_notK).mpr ⟨heE, hnot⟩)
  have hind := (hK.mem_fundCircuit_iff he_clK he_notK).mp hfC
  have hne : e.1 ≠ (φ e).1 := fun h ↦ he_notK (h ▸ (Finset.mem_sdiff.mp (φ e).2).1)
  have heq : insert e.1 ((K : Set α) \ {(φ e).1}) = insert e.1 (K : Set α) \ {(φ e).1} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨hxK, hne'⟩)
      · exact ⟨Or.inl rfl, hne⟩
      · exact ⟨Or.inr hxK, hne'⟩
    · rintro ⟨rfl | hxK, hne'⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hxK, hne'⟩
  exact ⟨hfC, heq ▸ hind⟩

end MatroidFact

/-! ### 4. Laminar Matroids and Comap Preservation (`main.tex:431, 571`) -/

section LaminarMatroids

variable {α : Type*}

/-- A finite family `ℱ` of finite sets is *laminar* (`arXiv:2304.02558`, `main.tex:431`) if every
pair of distinct sets in `ℱ` is nested or disjoint (using `TauCeti.Data.Finset.Laminar`). -/
def IsLaminarFamily (ℱ : Finset (Finset α)) : Prop :=
  (ℱ : Set (Finset α)).Pairwise Finset.NestedOrDisjoint

/-- Characterization of `IsLaminarFamily`. -/
theorem isLaminarFamily_iff {ℱ : Finset (Finset α)} :
    IsLaminarFamily ℱ ↔ (ℱ : Set (Finset α)).Pairwise Finset.NestedOrDisjoint :=
  Iff.rfl

/-- Independence predicate for a laminar matroid on finite ground set `E` with laminar family `ℱ`
and quotas `q : Finset α → ℕ` (`main.tex:431`). -/
def laminarIndep [DecidableEq α] (E : Finset α) (ℱ : Finset (Finset α))
    (q : Finset α → ℕ) (I : Finset α) : Prop :=
  I ⊆ E ∧ ∀ S ∈ ℱ, (I ∩ S).card ≤ q S

/-- Augmentation axiom for laminar independence (`main.tex:431`). -/
private theorem laminarIndep_aug [DecidableEq α] {E : Finset α} {ℱ : Finset (Finset α)}
    {q : Finset α → ℕ} (hlam : IsLaminarFamily ℱ)
    {I J : Finset α} (hI : laminarIndep E ℱ q I) (hJ : laminarIndep E ℱ q J)
    (hcard : I.card < J.card) :
    ∃ x ∈ J, x ∉ I ∧ laminarIndep E ℱ q (insert x I) := by
  classical
  by_contra hno
  push Not at hno
  -- Every `x ∈ J \ I` is blocked by some tight set `S ∈ ℱ` with `(I ∩ S).card = q S` and `x ∈ S`.
  have htight : ∀ x ∈ J \ I, ∃ S ∈ ℱ, (I ∩ S).card = q S ∧ x ∈ S := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxJ, hxI⟩
    have hnot : ¬ laminarIndep E ℱ q (insert x I) := hno x hxJ hxI
    have hins_sub : insert x I ⊆ E := Finset.insert_subset (hJ.1 hxJ) hI.1
    have hfail : ∃ S ∈ ℱ, ¬ ((insert x I ∩ S).card ≤ q S) := by
      by_contra hall
      push Not at hall
      exact hnot ⟨hins_sub, hall⟩
    obtain ⟨S, hSℱ, hgt⟩ := hfail
    have hxS : x ∈ S := by
      by_contra hxnotS
      have heq : insert x I ∩ S = I ∩ S := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨hy, hyS⟩ ↦ ⟨hy.resolve_left (fun h ↦ hxnotS (h ▸ hyS)), hyS⟩,
          fun ⟨hyI, hyS⟩ ↦ ⟨Or.inr hyI, hyS⟩⟩
      rw [heq] at hgt
      exact hgt (hI.2 S hSℱ)
    have hcard_ins : (insert x I ∩ S).card = (I ∩ S).card + 1 := by
      have heq : insert x I ∩ S = insert x (I ∩ S) := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨hy, hyS⟩ ↦ hy.imp_right fun hyI ↦ ⟨hyI, hyS⟩,
          fun h ↦ h.elim (fun hyx ↦ ⟨Or.inl hyx, hyx ▸ hxS⟩) fun ⟨hyI, hyS⟩ ↦ ⟨Or.inr hyI, hyS⟩⟩
      rw [heq, Finset.card_insert_of_notMem (fun h ↦ hxI (Finset.mem_inter.mp h).1)]
    have hle := hI.2 S hSℱ
    exact ⟨S, hSℱ, by omega, hxS⟩
  -- Let `𝒯` be the tight sets meeting `J \ I`, and `ℳ` be the inclusion-maximal sets in `𝒯`.
  let 𝒯 : Finset (Finset α) := ℱ.filter fun S ↦ (I ∩ S).card = q S ∧ ((J \ I) ∩ S).Nonempty
  let ℳ : Finset (Finset α) := 𝒯.filter fun S ↦ ∀ T ∈ 𝒯, S ⊆ T → S = T
  -- Every `S ∈ 𝒯` is contained in some maximal `M ∈ ℳ`.
  have hex_max : ∀ S ∈ 𝒯, ∃ M ∈ ℳ, S ⊆ M := by
    intro S hS
    let above : Finset (Finset α) := 𝒯.filter (S ⊆ ·)
    have hne : above.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨hS, Finset.Subset.rfl⟩⟩
    obtain ⟨M, hMab, hMmax⟩ := above.exists_max_image Finset.card hne
    rcases Finset.mem_filter.mp hMab with ⟨hM𝒯, hSM⟩
    refine ⟨M, Finset.mem_filter.mpr ⟨hM𝒯, fun T hT hMT ↦ ?_⟩, hSM⟩
    have hTab : T ∈ above := Finset.mem_filter.mpr ⟨hT, hSM.trans hMT⟩
    exact Finset.eq_of_subset_of_card_le hMT (hMmax T hTab)
  -- `ℳ` covers `J \ I`.
  have hcov : J \ I ⊆ ℳ.biUnion id := by
    intro x hx
    obtain ⟨S, hSℱ, hSq, hxS⟩ := htight x hx
    have hS𝒯 : S ∈ 𝒯 := Finset.mem_filter.mpr ⟨hSℱ, hSq, ⟨x, Finset.mem_inter.mpr ⟨hx, hxS⟩⟩⟩
    obtain ⟨M, hMℳ, hSM⟩ := hex_max S hS𝒯
    exact Finset.mem_biUnion.mpr ⟨M, hMℳ, hSM hxS⟩
  -- Distinct sets in `ℳ` are pairwise disjoint by laminarity + maximality.
  have hdisj_ℳ : (ℳ : Set (Finset α)).Pairwise Disjoint := by
    intro M₁ hM₁ M₂ hM₂ hne
    have hM₁𝒯 := (Finset.mem_filter.mp hM₁).1
    have hM₂𝒯 := (Finset.mem_filter.mp hM₂).1
    have hM₁max := (Finset.mem_filter.mp hM₁).2
    have hM₂max := (Finset.mem_filter.mp hM₂).2
    have hnd := Finset.nestedOrDisjoint_def.mp
      (hlam (Finset.mem_filter.mp hM₁𝒯).1 (Finset.mem_filter.mp hM₂𝒯).1 hne)
    rcases hnd with h12 | h21 | hd
    · exact absurd (hM₁max M₂ hM₂𝒯 h12) hne
    · exact absurd (hM₂max M₁ hM₁𝒯 h21).symm hne
    · exact hd
  -- On each `M ∈ ℳ`, `((J \ I) ∩ M).card ≤ ((I \ J) ∩ M).card`.
  have hpiece : ∀ M ∈ ℳ, ((J \ I) ∩ M).card ≤ ((I \ J) ∩ M).card := by
    intro M hM
    have hM𝒯 := (Finset.mem_filter.mp hM).1
    have hMℱ := (Finset.mem_filter.mp hM𝒯).1
    have hMq : (I ∩ M).card = q M := (Finset.mem_filter.mp hM𝒯).2.1
    have hJle : (J ∩ M).card ≤ (I ∩ M).card := hMq ▸ hJ.2 M hMℱ
    have hJsplit : J ∩ M = (J \ I) ∩ M ∪ (I ∩ J) ∩ M := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
    have hIsplit : I ∩ M = (I \ J) ∩ M ∪ (I ∩ J) ∩ M := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
    have hdJ : Disjoint ((J \ I) ∩ M) ((I ∩ J) ∩ M) :=
      Finset.disjoint_left.mpr fun x h₁ h₂ ↦
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h₁).1).2
          (Finset.mem_inter.mp (Finset.mem_inter.mp h₂).1).1
    have hdI : Disjoint ((I \ J) ∩ M) ((I ∩ J) ∩ M) :=
      Finset.disjoint_left.mpr fun x h₁ h₂ ↦
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h₁).1).2
          (Finset.mem_inter.mp (Finset.mem_inter.mp h₂).1).2
    rw [hJsplit, hIsplit, Finset.card_union_of_disjoint hdJ,
      Finset.card_union_of_disjoint hdI] at hJle
    omega
  -- Sum over `ℳ` to get `(J \ I).card ≤ (I \ J).card`, contradicting `I.card < J.card`.
  have hJI_eq : J \ I = ℳ.biUnion (fun M ↦ (J \ I) ∩ M) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · intro hx
      rcases Finset.mem_biUnion.mp (hcov hx) with ⟨M, hM, hxM⟩
      exact ⟨M, hM, hx, hxM⟩
    · rintro ⟨_, _, hx, _⟩; exact hx
  have hIJ_sub : ℳ.biUnion (fun M ↦ (I \ J) ∩ M) ⊆ I \ J := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨_, _, hxIJ⟩
    exact (Finset.mem_inter.mp hxIJ).1
  have hJI_le_IJ : (J \ I).card ≤ (I \ J).card := by
    calc
      (J \ I).card = (ℳ.biUnion (fun M ↦ (J \ I) ∩ M)).card := congrArg Finset.card hJI_eq
      _ = ∑ M ∈ ℳ, ((J \ I) ∩ M).card := Finset.card_biUnion (fun M₁ h₁ M₂ h₂ hne ↦
        (hdisj_ℳ h₁ h₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right)
      _ ≤ ∑ M ∈ ℳ, ((I \ J) ∩ M).card := Finset.sum_le_sum hpiece
      _ = (ℳ.biUnion (fun M ↦ (I \ J) ∩ M)).card := (Finset.card_biUnion (fun M₁ h₁ M₂ h₂ hne ↦
        (hdisj_ℳ h₁ h₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right)).symm
      _ ≤ (I \ J).card := Finset.card_le_card hIJ_sub
  have hJcard : J.card = (J \ I).card + (I ∩ J).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h₁ h₂ ↦
      (Finset.mem_sdiff.mp h₁).2 (Finset.mem_inter.mp h₂).1)]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hIcard : I.card = (I \ J).card + (I ∩ J).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h₁ h₂ ↦
      (Finset.mem_sdiff.mp h₁).2 (Finset.mem_inter.mp h₂).2)]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  omega

/-- Helper `IndepMatroid` for `laminarMatroid`. -/
private noncomputable def laminarIndepMatroid [DecidableEq α] (E : Finset α)
    (ℱ : Finset (Finset α)) (q : Finset α → ℕ) (hlam : IsLaminarFamily ℱ) : IndepMatroid α :=
  IndepMatroid.ofFinset (E : Set α) (laminarIndep E ℱ q)
    (show laminarIndep E ℱ q ∅ from ⟨Finset.empty_subset E, fun S _ ↦ by simp⟩)
    (fun I _ hJ hIJ ↦ show laminarIndep E ℱ q I from ⟨hIJ.trans hJ.1, fun S hS ↦
      (Finset.card_le_card (Finset.inter_subset_inter_right hIJ)).trans (hJ.2 S hS)⟩)
    (fun _ _ hI hJ hlt ↦ laminarIndep_aug hlam hI hJ hlt)
    (fun _ hI ↦ Finset.coe_subset.mpr hI.1)

/-- The laminar matroid determined by finite ground set `E`, laminar family `ℱ`, and capacities
`q : Finset α → ℕ` (`arXiv:2304.02558`, `main.tex:431`). -/
noncomputable def laminarMatroid [DecidableEq α] (E : Finset α) (ℱ : Finset (Finset α))
    (q : Finset α → ℕ) (hlam : IsLaminarFamily ℱ) : Matroid α :=
  (laminarIndepMatroid E ℱ q hlam).matroid

/-- Ground set of `laminarMatroid`. -/
@[simp]
theorem laminarMatroid_ground [DecidableEq α] (E : Finset α) (ℱ : Finset (Finset α))
    (q : Finset α → ℕ) (hlam : IsLaminarFamily ℱ) :
    (laminarMatroid E ℱ q hlam).E = (E : Set α) := by
  dsimp only [laminarMatroid, laminarIndepMatroid]
  rw [IndepMatroid.matroid_E, IndepMatroid.ofFinset_E]

/-- Finset independence characterization of `laminarMatroid`. -/
theorem laminarMatroid_indep_finset_iff [DecidableEq α] (E : Finset α) (ℱ : Finset (Finset α))
    (q : Finset α → ℕ) (hlam : IsLaminarFamily ℱ) (I : Finset α) :
    (laminarMatroid E ℱ q hlam).Indep (I : Set α) ↔ I ⊆ E ∧ ∀ S ∈ ℱ, (I ∩ S).card ≤ q S := by
  dsimp only [laminarMatroid, laminarIndepMatroid]
  rw [IndepMatroid.matroid_Indep, IndepMatroid.ofFinset_indep]
  rfl

/-- Set independence characterization of `laminarMatroid`. -/
theorem laminarMatroid_indep_iff [DecidableEq α] (E : Finset α) (ℱ : Finset (Finset α))
    (q : Finset α → ℕ) (hlam : IsLaminarFamily ℱ) (I : Set α) :
    (laminarMatroid E ℱ q hlam).Indep I ↔
      ∃ I_fin : Finset α, (I_fin : Set α) = I ∧ I_fin ⊆ E ∧ ∀ S ∈ ℱ, (I_fin ∩ S).card ≤ q S := by
  classical
  constructor
  · intro hI
    have hIE : I ⊆ (E : Set α) := by
      have := hI.subset_ground; rwa [laminarMatroid_ground] at this
    have hIfin : I.Finite := E.finite_toSet.subset hIE
    refine ⟨hIfin.toFinset, hIfin.coe_toFinset, ?_⟩
    exact (laminarMatroid_indep_finset_iff E ℱ q hlam hIfin.toFinset).mp
      (by rwa [hIfin.coe_toFinset])
  · rintro ⟨I_fin, rfl, hsub, hcap⟩
    exact (laminarMatroid_indep_finset_iff E ℱ q hlam I_fin).mpr ⟨hsub, hcap⟩

/-- A matroid `M` is a *laminar matroid* (`arXiv:2304.02558`, `main.tex:431`) if it equals
`laminarMatroid E ℱ q hlam` for some finite ground set `E`, laminar family `ℱ`, and quotas `q`. -/
def IsLaminarMatroid [DecidableEq α] (M : Matroid α) : Prop :=
  ∃ (E : Finset α) (ℱ : Finset (Finset α)) (q : Finset α → ℕ) (hlam : IsLaminarFamily ℱ),
    M = laminarMatroid E ℱ q hlam

/-- Every `laminarMatroid` satisfies `IsLaminarMatroid`. -/
theorem laminarMatroid_isLaminar [DecidableEq α] (E : Finset α) (ℱ : Finset (Finset α))
    (q : Finset α → ℕ) (hlam : IsLaminarFamily ℱ) :
    IsLaminarMatroid (laminarMatroid E ℱ q hlam) :=
  ⟨E, ℱ, q, hlam, rfl⟩

/-- A simple vertex-capacity constraint `|I| ≤ cap` on finite ground set `E` defines a laminar
matroid with `ℱ = {E}` and `q_E = cap` (`arXiv:2304.02558`, `main.tex:431`). -/
theorem capacityMatroid_isLaminar [DecidableEq α] (E : Finset α) (cap : ℕ) :
    let hlam : IsLaminarFamily ({E} : Finset (Finset α)) := by
      intro S hS T hT hne
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hS hT
      exact absurd (hS.trans hT.symm) hne
    IsLaminarMatroid (laminarMatroid E {E} (fun _ ↦ cap) hlam) ∧
      ∀ I : Finset α,
        (laminarMatroid E {E} (fun _ ↦ cap) hlam).Indep (I : Set α) ↔ I ⊆ E ∧ I.card ≤ cap := by
  intro hlam
  refine ⟨⟨E, {E}, fun _ ↦ cap, hlam, rfl⟩, fun I ↦ ?_⟩
  rw [laminarMatroid_indep_finset_iff]
  simp only [Finset.mem_singleton, forall_eq]
  exact and_congr_right fun hIE ↦ by rw [Finset.inter_eq_left.mpr hIE]

/-- Pulling back a laminar matroid along any parallel-copy projection `f : α → β` via
`Matroid.comapOn` preserves the laminar-matroid class (`arXiv:2304.02558`, `main.tex:571`). -/
theorem comapOn_isLaminarMatroid {β : Type*} [DecidableEq α] [DecidableEq β]
    {M : Matroid β} (hM : IsLaminarMatroid M) (E' : Finset α) (f : α → β)
    (hf : ∀ x ∈ E', f x ∈ M.E) :
    IsLaminarMatroid (M.comapOn (E' : Set α) f) := by
  classical
  rcases hM with ⟨E, ℱ, q, hlam, rfl⟩
  have hfE : ∀ x ∈ E', f x ∈ E := fun x hx ↦ by
    have := hf x hx; rwa [laminarMatroid_ground] at this
  let liftS : Finset β → Finset α := fun S ↦ E'.filter (fun x ↦ f x ∈ S)
  let fiber : β → Finset α := fun b ↦ E'.filter (fun x ↦ f x = b)
  let ℱ' : Finset (Finset α) := ℱ.image liftS ∪ E.image fiber
  let caps : Finset α → Finset ℕ := fun T ↦
    (ℱ.filter (fun S ↦ liftS S = T)).image q ∪ (if ∃ b ∈ E, fiber b = T then {1} else ∅)
  let q' : Finset α → ℕ := fun T ↦
    if h : (caps T).Nonempty then (caps T).min' h else 0
  have hlam' : IsLaminarFamily ℱ' := by
    intro T₁ hT₁ T₂ hT₂ hne
    rcases Finset.mem_union.mp hT₁ with h1 | h1 <;> rcases Finset.mem_union.mp hT₂ with h2 | h2
    · rcases Finset.mem_image.mp h1 with ⟨S₁, hS₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨S₂, hS₂, rfl⟩
      have hSne : S₁ ≠ S₂ := fun h ↦ hne (congrArg liftS h)
      rcases Finset.nestedOrDisjoint_def.mp (hlam hS₁ hS₂ hSne) with hsub | hsup | hd
      · exact Finset.NestedOrDisjoint.of_subset fun x hx ↦
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hsub (Finset.mem_filter.mp hx).2⟩
      · exact Finset.NestedOrDisjoint.of_superset fun x hx ↦
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hsup (Finset.mem_filter.mp hx).2⟩
      · exact Finset.NestedOrDisjoint.of_disjoint (Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
          Finset.disjoint_left.mp hd (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2)
    · rcases Finset.mem_image.mp h1 with ⟨S, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨b, _, rfl⟩
      by_cases hbS : b ∈ S
      · exact Finset.NestedOrDisjoint.of_superset fun x hx ↦
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2 ▸ hbS⟩
      · exact Finset.NestedOrDisjoint.of_disjoint (Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
          hbS ((Finset.mem_filter.mp hx₂).2 ▸ (Finset.mem_filter.mp hx₁).2))
    · rcases Finset.mem_image.mp h1 with ⟨b, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨S, _, rfl⟩
      by_cases hbS : b ∈ S
      · exact Finset.NestedOrDisjoint.of_subset fun x hx ↦
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2 ▸ hbS⟩
      · exact Finset.NestedOrDisjoint.of_disjoint (Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
          hbS ((Finset.mem_filter.mp hx₁).2 ▸ (Finset.mem_filter.mp hx₂).2))
    · rcases Finset.mem_image.mp h1 with ⟨b₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨b₂, _, rfl⟩
      have hbne : b₁ ≠ b₂ := fun h ↦ hne (congrArg fiber h)
      exact Finset.NestedOrDisjoint.of_disjoint (Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
        hbne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2))
  refine ⟨E', ℱ', q', hlam', ?_⟩
  refine Matroid.ext_indep
    (by rw [Matroid.comapOn_ground_eq, laminarMatroid_ground]) (fun I hIE ↦ ?_)
  rw [Matroid.comapOn_ground_eq] at hIE
  have hIfin : I.Finite := E'.finite_toSet.subset hIE
  let I' : Finset α := hIfin.toFinset
  have hI'coe : (I' : Set α) = I := hIfin.coe_toFinset
  have hI'sub : I' ⊆ E' := Finset.coe_subset.mp (hI'coe.symm ▸ hIE)
  rw [← hI'coe, Matroid.comapOn_indep_iff, laminarMatroid_indep_finset_iff]
  have himg_coe : f '' (I' : Set α) = ((I'.image f : Finset β) : Set β) := by
    rw [Finset.coe_image]
  rw [himg_coe, laminarMatroid_indep_finset_iff]
  have hsubE : I'.image f ⊆ E := fun b hb ↦ by
    rcases Finset.mem_image.mp hb with ⟨x, hx, rfl⟩
    exact hfE x (hI'sub hx)
  have hinj_iff : Set.InjOn f (I' : Set α) ↔ ∀ b ∈ E, (I' ∩ fiber b).card ≤ 1 := by
    constructor
    · intro hinj b _
      refine Finset.card_le_one.mpr fun x hx y hy ↦ hinj
        (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1
        ((Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2.trans
          (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2.symm)
    · intro hfib x hx y hy hxy
      have hfx : f x ∈ E := hfE x (hI'sub hx)
      have hx' : x ∈ I' ∩ fiber (f x) :=
        Finset.mem_inter.mpr ⟨hx, Finset.mem_filter.mpr ⟨hI'sub hx, rfl⟩⟩
      have hy' : y ∈ I' ∩ fiber (f x) :=
        Finset.mem_inter.mpr ⟨hy, Finset.mem_filter.mpr ⟨hI'sub hy, hxy.symm⟩⟩
      exact Finset.card_le_one.mp (hfib (f x) hfx) x hx' y hy'
  have hcard_lift : Set.InjOn f (I' : Set α) → ∀ S ∈ ℱ,
      (I'.image f ∩ S).card = (I' ∩ liftS S).card := by
    intro hinj S _
    have heq : I'.image f ∩ S = (I' ∩ liftS S).image f := by
      ext b
      simp only [Finset.mem_inter, Finset.mem_image, liftS, Finset.mem_filter]
      constructor
      · rintro ⟨⟨x, hxI', rfl⟩, hfxS⟩
        exact ⟨x, ⟨hxI', hI'sub hxI', hfxS⟩, rfl⟩
      · rintro ⟨x, ⟨hxI', _, hfxS⟩, rfl⟩
        exact ⟨⟨x, hxI', rfl⟩, hfxS⟩
    rw [heq, Finset.card_image_of_injOn
      (hinj.mono (Finset.coe_subset.mpr Finset.inter_subset_left))]
  have hcap_le_iff : ∀ T ∈ ℱ', (I' ∩ T).card ≤ q' T ↔ ∀ c ∈ caps T, (I' ∩ T).card ≤ c := by
    intro T hT
    have hne : (caps T).Nonempty := by
      rcases Finset.mem_union.mp hT with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨S, hS, rfl⟩
        exact ⟨q S, Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨S, Finset.mem_filter.mpr ⟨hS, rfl⟩, rfl⟩)⟩
      · rcases Finset.mem_image.mp h2 with ⟨b, hb, rfl⟩
        exact ⟨1, Finset.mem_union_right _ (by simp [show ∃ b' ∈ E, fiber b' = fiber b from
          ⟨b, hb, rfl⟩])⟩
    simp only [q', hne, ↓reduceDIte]
    exact ⟨fun h c hc ↦ h.trans (Finset.min'_le _ c hc),
      fun h ↦ h _ (Finset.min'_mem _ hne)⟩
  constructor
  · rintro ⟨⟨_, hcap⟩, hinj, _⟩
    refine ⟨hI'sub, fun T hT ↦ (hcap_le_iff T hT).mpr fun c hc ↦ ?_⟩
    rcases Finset.mem_union.mp hc with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨S, hSf, rfl⟩
      rcases Finset.mem_filter.mp hSf with ⟨hSℱ, rfl⟩
      rw [← hcard_lift hinj S hSℱ]
      exact hcap S hSℱ
    · split_ifs at h2 with hex
      · rcases hex with ⟨b, hbE, rfl⟩
        rw [Finset.mem_singleton.mp h2]
        exact hinj_iff.mp hinj b hbE
      · exact (Finset.notMem_empty _ h2).elim
  · rintro ⟨_, hcap'⟩
    have hinj : Set.InjOn f (I' : Set α) := hinj_iff.mpr fun b hbE ↦ by
      have hT : fiber b ∈ ℱ' := Finset.mem_union_right _ (Finset.mem_image_of_mem fiber hbE)
      have hc : 1 ∈ caps (fiber b) := Finset.mem_union_right _
        (by simp [show ∃ b' ∈ E, fiber b' = fiber b from ⟨b, hbE, rfl⟩])
      exact (hcap_le_iff _ hT).mp (hcap' _ hT) 1 hc
    refine ⟨⟨hsubE, fun S hSℱ ↦ ?_⟩, hinj, Finset.coe_subset.mpr hI'sub⟩
    rw [hcard_lift hinj S hSℱ]
    have hT : liftS S ∈ ℱ' := Finset.mem_union_left _ (Finset.mem_image_of_mem liftS hSℱ)
    have hc : q S ∈ caps (liftS S) := Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨hSℱ, rfl⟩, rfl⟩)
    exact (hcap_le_iff _ hT).mp (hcap' _ hT) (q S) hc

end LaminarMatroids

/-! ### 5. Greedy Choice and Iterative Fleiner Algorithm (`main.tex:457, 571`) -/

section FleinerAlgorithm

variable {α : Type*}

/-- Greedy ordered matroid choice function `matroidChoice M lt S`: processes `S` in increasing
`lt`-order (worst element `S.max'` tested last against the recursive selection of `S.erase m`),
performing exactly `S.card` independence-oracle queries. -/
noncomputable def matroidChoice (M : Matroid α) (lt : α → α → Prop) [IsStrictTotalOrder α lt]
    (S : Finset α) : Finset α := by
  classical
  let L : LinearOrder α := linearOrderOfSTO lt
  exact if hne : S.Nonempty then
    let m : α := @Finset.max' α L S hne
    let acc : Finset α := matroidChoice M lt (S.erase m)
    if M.Indep (insert m (acc : Set α)) then insert m acc else acc
  else ∅
termination_by S.card
decreasing_by
  classical
  exact Finset.card_erase_lt_of_mem (@Finset.max'_mem α (linearOrderOfSTO lt) S hne)

/-- Fundamental properties of `matroidChoice M lt S`: subset, independence, closure equivalence,
and exact membership characterization `x ∈ matroidChoice M lt S ↔ x ∉ M.closure {y ∈ S | lt y x}`
for all `x ∈ S`. -/
private theorem matroidChoice_spec (M : Matroid α) (lt : α → α → Prop) [IsStrictTotalOrder α lt] :
    ∀ n : ℕ, ∀ S : Finset α, S.card = n → (S : Set α) ⊆ M.E →
      matroidChoice M lt S ⊆ S ∧
      M.Indep (matroidChoice M lt S : Set α) ∧
      (S : Set α) ⊆ M.closure (matroidChoice M lt S : Set α) ∧
      ∀ x ∈ S, x ∈ matroidChoice M lt S ↔ x ∉ M.closure {y ∈ (S : Set α) | lt y x} := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hcard _
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    rw [matroidChoice]
    simp only [Finset.not_nonempty_empty, ↓reduceDIte, Finset.coe_empty]
    exact ⟨Finset.Subset.rfl, M.empty_indep, Set.empty_subset _,
      fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | succ k ih =>
    intro S hcard hSE
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let L : LinearOrder α := linearOrderOfSTO lt
    let m : α := @Finset.max' α L S hne
    have hmS : m ∈ S := @Finset.max'_mem α L S hne
    let S' : Finset α := S.erase m
    have hcard' : S'.card = k := by
      rw [Finset.card_erase_of_mem hmS, hcard]; omega
    have hS'E : (S' : Set α) ⊆ M.E := (Finset.coe_subset.mpr (Finset.erase_subset m S)).trans hSE
    obtain ⟨hacc_sub, hacc_ind, hS'_cl, hacc_mem⟩ := ih S' hcard' hS'E
    have hlt_S' : ∀ y ∈ S', lt y m := fun y hy ↦ by
      have hle : @LE.le α L.toLE y m := @Finset.le_max' α L S y (Finset.mem_of_mem_erase hy)
      exact hle.resolve_left (Finset.ne_of_mem_erase hy)
    have hpref_m : {y ∈ (S : Set α) | lt y m} = (S' : Set α) := by
      ext y
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, S', Finset.mem_erase]
      exact ⟨fun ⟨hyS, hlt⟩ ↦ ⟨fun h ↦ irrefl_of lt y (h ▸ hlt), hyS⟩,
        fun ⟨hne', hyS⟩ ↦ ⟨hyS, hlt_S' y (Finset.mem_erase.mpr ⟨hne', hyS⟩)⟩⟩
    have hcl_eq : M.closure (matroidChoice M lt S' : Set α) = M.closure (S' : Set α) :=
      Set.Subset.antisymm (M.closure_mono (Finset.coe_subset.mpr hacc_sub))
        (M.closure_subset_closure_of_subset_closure hS'_cl)
    have hm_not_acc : m ∉ matroidChoice M lt S' := fun h ↦
      (Finset.notMem_erase m S) (hacc_sub h)
    have hstep : matroidChoice M lt S =
        if M.Indep (insert m (matroidChoice M lt S' : Set α)) then
          insert m (matroidChoice M lt S')
        else matroidChoice M lt S' := by
      conv_lhs => rw [matroidChoice]
      simp only [hne, ↓reduceDIte]
      rfl
    rw [hstep]
    have hpref_ne : ∀ x ∈ S', {y ∈ (S : Set α) | lt y x} = {y ∈ (S' : Set α) | lt y x} := by
      intro x hx
      ext y
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, S', Finset.mem_erase]
      refine ⟨fun ⟨hyS, hyx⟩ ↦ ⟨⟨fun hym ↦ ?_, hyS⟩, hyx⟩, fun ⟨⟨_, hyS⟩, hyx⟩ ↦ ⟨hyS, hyx⟩⟩
      exact asymm_of lt (hlt_S' x hx) (hym ▸ hyx)
    split_ifs with hind
    · refine ⟨Finset.insert_subset hmS (hacc_sub.trans (Finset.erase_subset m S)), ?_, ?_, ?_⟩
      · simpa [Finset.coe_insert] using hind
      · intro x hxS
        by_cases hxm : x = m
        · subst hxm
          exact M.subset_closure _ (by simpa [Finset.coe_insert] using hind.subset_ground)
            (Finset.mem_coe.mpr (Finset.mem_insert_self m _))
        · exact M.closure_mono (Finset.coe_subset.mpr (Finset.subset_insert m _))
            (hS'_cl (Finset.mem_erase.mpr ⟨hxm, hxS⟩))
      · intro x hxS
        by_cases hxm : x = m
        · subst hxm
          rw [hpref_m, ← hcl_eq]
          simp only [Finset.mem_insert_self, true_iff]
          exact ((hacc_ind.insert_indep_iff_of_notMem hm_not_acc).mp hind).2
        · have hxS' : x ∈ S' := Finset.mem_erase.mpr ⟨hxm, hxS⟩
          rw [hpref_ne x hxS']
          simp only [Finset.mem_insert, hxm, false_or]
          exact hacc_mem x hxS'
    · have hm_cl : m ∈ M.closure (matroidChoice M lt S' : Set α) := by
        by_contra hnot
        exact hind ((hacc_ind.insert_indep_iff_of_notMem hm_not_acc).mpr ⟨hSE hmS, hnot⟩)
      refine ⟨hacc_sub.trans (Finset.erase_subset m S), hacc_ind, ?_, ?_⟩
      · intro x hxS
        by_cases hxm : x = m
        · exact hxm ▸ hm_cl
        · exact hS'_cl (Finset.mem_erase.mpr ⟨hxm, hxS⟩)
      · intro x hxS
        by_cases hxm : x = m
        · subst hxm
          rw [hpref_m, ← hcl_eq]
          exact ⟨fun h ↦ absurd h hm_not_acc, fun h ↦ absurd hm_cl h⟩
        · have hxS' : x ∈ S' := Finset.mem_erase.mpr ⟨hxm, hxS⟩
          rw [hpref_ne x hxS']
          exact hacc_mem x hxS'

/-- `matroidChoice M lt S` is a subset of `S`. -/
theorem matroidChoice_subset {M : Matroid α} {lt : α → α → Prop} [IsStrictTotalOrder α lt]
    {S : Finset α} (hSE : (S : Set α) ⊆ M.E) :
    matroidChoice M lt S ⊆ S :=
  (matroidChoice_spec M lt S.card S rfl hSE).1

/-- `matroidChoice M lt S` is independent in `M`. -/
theorem matroidChoice_indep {M : Matroid α} {lt : α → α → Prop} [IsStrictTotalOrder α lt]
    {S : Finset α} (hSE : (S : Set α) ⊆ M.E) :
    M.Indep (matroidChoice M lt S : Set α) :=
  (matroidChoice_spec M lt S.card S rfl hSE).2.1

/-- Membership characterization of `matroidChoice M lt S`. -/
theorem mem_matroidChoice_iff {M : Matroid α} {lt : α → α → Prop} [IsStrictTotalOrder α lt]
    {S : Finset α} (hSE : (S : Set α) ⊆ M.E) {x : α} (hxS : x ∈ S) :
    x ∈ matroidChoice M lt S ↔ x ∉ M.closure {y ∈ (S : Set α) | lt y x} :=
  (matroidChoice_spec M lt S.card S rfl hSE).2.2.2 x hxS

/-- Every element of `S` is dominated by `matroidChoice M lt S` in `(M, lt)`. -/
theorem subset_domSet_matroidChoice {M : Matroid α} {lt : α → α → Prop} [IsStrictTotalOrder α lt]
    {S : Finset α} (hSE : (S : Set α) ⊆ M.E) :
    (S : Set α) ⊆ M.domSet lt (matroidChoice M lt S : Set α) := by
  classical
  have hpref_cl : ∀ n : ℕ, ∀ x ∈ S, (S.filter (fun y ↦ lt y x)).card = n →
      x ∈ M.closure {c ∈ (matroidChoice M lt S : Set α) | lt c x ∨ c = x} := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hxS hcard
      by_cases hxC : x ∈ matroidChoice M lt S
      · refine M.subset_closure {c ∈ (matroidChoice M lt S : Set α) | lt c x ∨ c = x}
          (fun c hc ↦ hSE (matroidChoice_subset hSE hc.1)) ⟨hxC, Or.inr rfl⟩
      · have hxcl : x ∈ M.closure {y ∈ (S : Set α) | lt y x} :=
          not_not.mp ((mem_matroidChoice_iff hSE hxS).not.mp hxC)
        refine M.closure_subset_closure_of_subset_closure ?_ hxcl
        rintro y ⟨hyS, hyx⟩
        have hss : S.filter (fun z ↦ lt z y) ⊂ S.filter (fun z ↦ lt z x) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun z hz ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hz).1, trans_of lt (Finset.mem_filter.mp hz).2 hyx⟩,
            fun heq ↦ ?_⟩
          have hy_in : y ∈ S.filter (fun z ↦ lt z x) := Finset.mem_filter.mpr ⟨hyS, hyx⟩
          rw [← heq] at hy_in
          exact irrefl_of lt y (Finset.mem_filter.mp hy_in).2
        have hycl := ih _ (hcard ▸ Finset.card_lt_card hss) y hyS rfl
        refine M.closure_mono ?_ hycl
        rintro c ⟨hcC, hcy⟩
        refine ⟨hcC, Or.inl ?_⟩
        rcases hcy with hlt | rfl
        · exact trans_of lt hlt hyx
        · exact hyx
  intro x hxS
  refine Matroid.mem_domSet_iff.mpr ⟨hSE hxS, ?_⟩
  by_cases hxC : x ∈ matroidChoice M lt S
  · exact Or.inl hxC
  · right
    have hxcl : x ∈ M.closure {y ∈ (S : Set α) | lt y x} :=
      not_not.mp ((mem_matroidChoice_iff hSE hxS).not.mp hxC)
    refine M.closure_subset_closure_of_subset_closure ?_ hxcl
    rintro y ⟨hyS, hyx⟩
    refine M.closure_mono ?_ (hpref_cl _ y hyS rfl)
    rintro c ⟨hcC, hcy⟩
    refine ⟨hcC, ?_⟩
    rcases hcy with hlt | rfl
    · exact trans_of lt hlt hyx
    · exact hyx

/-- Substitutability of `matroidChoice`: shrinking the available set never drops a still-available
selected element. -/
theorem matroidChoice_subst {M : Matroid α} {lt : α → α → Prop} [IsStrictTotalOrder α lt]
    {A B : Finset α} (hAB : A ⊆ B) (hBE : (B : Set α) ⊆ M.E) {x : α}
    (hxA : x ∈ A) (hxCB : x ∈ matroidChoice M lt B) :
    x ∈ matroidChoice M lt A := by
  have hAE : (A : Set α) ⊆ M.E := (Finset.coe_subset.mpr hAB).trans hBE
  rw [mem_matroidChoice_iff hAE hxA]
  intro hcl
  refine (mem_matroidChoice_iff hBE (hAB hxA)).mp hxCB (M.closure_mono ?_ hcl)
  rintro y ⟨hyA, hyx⟩
  exact ⟨hAB hyA, hyx⟩

/-- Iterative deferred-acceptance Fleiner loop returning `(kernel, finalRejected, oracleQueries)`.
In each round, `M₁` proposes `A = matroidChoice M₁ lt₁ (E \ R)` (`|E \ R|` oracle queries),
`M₂` retains `B = matroidChoice M₂ lt₂ A` (`|A|` oracle queries), and rejected elements `A \ B`
are permanently added to `R`. -/
noncomputable def fleinerLoop [DecidableEq α]
    (M₁ M₂ : Matroid α) (lt₁ lt₂ : α → α → Prop)
    [IsStrictTotalOrder α lt₁] [IsStrictTotalOrder α lt₂]
    (E : Finset α) : ℕ → Finset α → Finset α × Finset α × ℕ
  | 0, R =>
    let A := matroidChoice M₁ lt₁ (E \ R)
    let B := matroidChoice M₂ lt₂ A
    (B, R ∪ (A \ B), (E \ R).card + A.card)
  | fuel + 1, R =>
    let A := matroidChoice M₁ lt₁ (E \ R)
    let B := matroidChoice M₂ lt₂ A
    let rej := A \ B
    let q := (E \ R).card + A.card
    if rej = ∅ then (B, R, q)
    else
      let res := fleinerLoop M₁ M₂ lt₁ lt₂ E fuel (R ∪ rej)
      (res.1, res.2.1, q + res.2.2)

/-- Output kernel of the iterative deferred-acceptance Fleiner algorithm on `(M₁, lt₁)` and
`(M₂, lt₂)` over finite common ground set `E`. -/
noncomputable def fleinerKernel [DecidableEq α]
    (M₁ M₂ : Matroid α) (lt₁ lt₂ : α → α → Prop)
    [IsStrictTotalOrder α lt₁] [IsStrictTotalOrder α lt₂]
    (E : Finset α) : Finset α :=
  (fleinerLoop M₁ M₂ lt₁ lt₂ E E.card ∅).1

/-- Total number of independence-oracle queries executed by `fleinerKernel`. -/
noncomputable def fleinerOracleQueries [DecidableEq α]
    (M₁ M₂ : Matroid α) (lt₁ lt₂ : α → α → Prop)
    [IsStrictTotalOrder α lt₁] [IsStrictTotalOrder α lt₂]
    (E : Finset α) : ℕ :=
  (fleinerLoop M₁ M₂ lt₁ lt₂ E E.card ∅).2.2

/-- Total number of permanently rejected elements during `fleinerKernel` (`≤ |E|`). -/
noncomputable def fleinerRejections [DecidableEq α]
    (M₁ M₂ : Matroid α) (lt₁ lt₂ : α → α → Prop)
    [IsStrictTotalOrder α lt₁] [IsStrictTotalOrder α lt₂]
    (E : Finset α) : ℕ :=
  (fleinerLoop M₁ M₂ lt₁ lt₂ E E.card ∅).2.1.card

/-- Helper: dominance by `B` in `(M₂, lt₂)` transfers forward whenever `B ⊆ A'` and
`B' = matroidChoice M₂ lt₂ A'`. -/
private lemma domSet_transfer {M : Matroid α} {lt : α → α → Prop} [IsStrictTotalOrder α lt]
    {A' B : Finset α} (hA'E : (A' : Set α) ⊆ M.E) (hBA' : B ⊆ A')
    {x : α} (hx : x ∈ M.domSet lt (B : Set α)) :
    x ∈ M.domSet lt (matroidChoice M lt A' : Set α) := by
  let B' := matroidChoice M lt A'
  have hA'dom : (A' : Set α) ⊆ M.domSet lt (B' : Set α) := subset_domSet_matroidChoice hA'E
  rcases Matroid.mem_domSet_iff.mp hx with ⟨hxE, hxB | hxcl⟩
  · exact hA'dom (hBA' hxB)
  · refine Matroid.mem_domSet_iff.mpr ⟨hxE, Or.inr ?_⟩
    refine M.closure_subset_closure_of_subset_closure ?_ hxcl
    rintro y ⟨hyB, hyx⟩
    rcases (Matroid.mem_domSet_iff.mp (hA'dom (hBA' hyB))).2 with hyB' | hycl
    · exact M.subset_closure {c ∈ (B' : Set α) | lt c x}
        (fun c hc ↦ hA'E (matroidChoice_subset hA'E hc.1)) ⟨hyB', hyx⟩
    · refine M.closure_mono ?_ hycl
      rintro c ⟨hcB', hcy⟩
      exact ⟨hcB', trans_of lt hcy hyx⟩

/-- Inductive invariant for `fleinerLoop`. -/
private theorem fleinerLoop_spec [DecidableEq α]
    {M₁ M₂ : Matroid α} {lt₁ lt₂ : α → α → Prop}
    [IsStrictTotalOrder α lt₁] [IsStrictTotalOrder α lt₂]
    {E : Finset α} (hE₁ : M₁.E = (E : Set α)) (hE₂ : M₂.E = (E : Set α)) :
    ∀ (fuel : ℕ) (R : Finset α),
      R ⊆ E → E.card - R.card ≤ fuel →
      (R : Set α) ⊆ M₂.domSet lt₂ (matroidChoice M₂ lt₂ (matroidChoice M₁ lt₁ (E \ R)) : Set α) →
      let res := fleinerLoop M₁ M₂ lt₁ lt₂ E fuel R
      Matroid.IsMatroidKernel M₁ M₂ lt₁ lt₂ (res.1 : Set α) ∧
        res.2.1 ⊆ E ∧
        res.2.2 ≤ 2 * E.card * (E.card - R.card + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro R hRE hfuel hRdom
    have hRcard : R.card = E.card := by
      have := Finset.card_le_card hRE; omega
    have hReq : R = E := Finset.eq_of_subset_of_card_le hRE hRcard.ge
    subst hReq
    simp only [fleinerLoop, Finset.sdiff_self, Nat.sub_self, zero_add, mul_one] at hRdom ⊢
    have hA_emp : matroidChoice M₁ lt₁ (∅ : Finset α) = ∅ :=
      Finset.subset_empty.mp (matroidChoice_subset (by simp))
    have hB_emp : matroidChoice M₂ lt₂ (∅ : Finset α) = ∅ :=
      Finset.subset_empty.mp (matroidChoice_subset (by simp))
    rw [hA_emp, hB_emp] at hRdom ⊢
    refine ⟨?_, by simp, by simp⟩
    rw [Matroid.isMatroidKernel_iff]
    refine ⟨hE₁.trans hE₂.symm, by simp, by simp, Set.Subset.antisymm ?_ ?_⟩
    · exact Set.union_subset (M₁.domSet_subset_ground lt₁ _)
        ((M₂.domSet_subset_ground lt₂ _).trans_eq (hE₂.trans hE₁.symm))
    · rw [hE₁]; exact hRdom.trans Set.subset_union_right
  | succ fuel ih =>
    intro R hRE hfuel hRdom
    let A := matroidChoice M₁ lt₁ (E \ R)
    let B := matroidChoice M₂ lt₂ A
    let rej := A \ B
    have hER_E₁ : ((E \ R : Finset α) : Set α) ⊆ M₁.E := by
      rw [hE₁, Finset.coe_subset]; exact Finset.sdiff_subset
    have hA_sub : A ⊆ E \ R := matroidChoice_subset hER_E₁
    have hA_E₂ : (A : Set α) ⊆ M₂.E := by
      rw [hE₂, Finset.coe_subset]; exact hA_sub.trans Finset.sdiff_subset
    have hB_sub : B ⊆ A := matroidChoice_subset hA_E₂
    have hA_ind : M₁.Indep (A : Set α) := matroidChoice_indep hER_E₁
    have hB_ind : M₂.Indep (B : Set α) := matroidChoice_indep hA_E₂
    have hq_le : (E \ R).card + A.card ≤ 2 * E.card := by
      have h1 : (E \ R).card ≤ E.card := Finset.card_le_card Finset.sdiff_subset
      have h2 : A.card ≤ E.card := Finset.card_le_card (hA_sub.trans Finset.sdiff_subset)
      omega
    simp only [fleinerLoop]
    change let res := if rej = ∅ then (B, R, (E \ R).card + A.card) else
      let res := fleinerLoop M₁ M₂ lt₁ lt₂ E fuel (R ∪ rej)
      (res.1, res.2.1, (E \ R).card + A.card + res.2.2)
      Matroid.IsMatroidKernel M₁ M₂ lt₁ lt₂ (res.1 : Set α) ∧
        res.2.1 ⊆ E ∧ res.2.2 ≤ 2 * E.card * (E.card - R.card + 1)
    split_ifs with hrej
    · have hAB : A = B := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hrej) hB_sub
      refine ⟨?_, hRE, ?_⟩
      · rw [Matroid.isMatroidKernel_iff]
        refine ⟨hE₁.trans hE₂.symm, hAB ▸ hA_ind, hB_ind, Set.Subset.antisymm ?_ ?_⟩
        · exact Set.union_subset (M₁.domSet_subset_ground lt₁ _)
            ((M₂.domSet_subset_ground lt₂ _).trans_eq (hE₂.trans hE₁.symm))
        · intro x hx
          rw [hE₁] at hx
          by_cases hxR : x ∈ R
          · exact Or.inr (hRdom hxR)
          · exact Or.inl (hAB ▸ subset_domSet_matroidChoice hER_E₁
              (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hx, hxR⟩)))
      · have hpos : 1 ≤ E.card - R.card + 1 := Nat.le_add_left 1 _
        calc
          (E \ R).card + A.card ≤ 2 * E.card := hq_le
          _ = 2 * E.card * 1 := (mul_one _).symm
          _ ≤ 2 * E.card * (E.card - R.card + 1) := Nat.mul_le_mul_left _ hpos
    · have hrej_ne : rej.Nonempty := Finset.nonempty_iff_ne_empty.mpr hrej
      have hdisj_R : Disjoint R rej := Finset.disjoint_left.mpr fun x hxR hxrej ↦
        (Finset.mem_sdiff.mp (hA_sub (Finset.mem_sdiff.mp hxrej).1)).2 hxR
      let R' := R ∪ rej
      have hR'E : R' ⊆ E := Finset.union_subset hRE
        (Finset.sdiff_subset.trans (hA_sub.trans Finset.sdiff_subset))
      have hR'_gt : R.card < R'.card := by
        rw [Finset.card_union_of_disjoint hdisj_R]
        have := hrej_ne.card_pos; omega
      have hR'_le : R'.card ≤ E.card := Finset.card_le_card hR'E
      have hfuel' : E.card - R'.card ≤ fuel := by omega
      -- By substitutability of `M₁`, `B ⊆ A' = matroidChoice M₁ lt₁ (E \ R')`.
      let A' := matroidChoice M₁ lt₁ (E \ R')
      have hER'_sub : E \ R' ⊆ E \ R :=
        Finset.sdiff_subset_sdiff Finset.Subset.rfl Finset.subset_union_left
      have hB_sub_A' : B ⊆ A' := fun b hbB ↦ by
        have hbA : b ∈ A := hB_sub hbB
        have hbER : b ∈ E \ R := hA_sub hbA
        have hbNotRej : b ∉ rej := fun h ↦ (Finset.mem_sdiff.mp h).2 hbB
        have hbER' : b ∈ E \ R' := Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp hbER).1,
            fun h ↦ (Finset.mem_union.mp h).elim (Finset.mem_sdiff.mp hbER).2 hbNotRej⟩
        exact matroidChoice_subst hER'_sub hER_E₁ hbER' hbA
      have hA'_E₂ : (A' : Set α) ⊆ M₂.E := by
        rw [hE₂, Finset.coe_subset]
        exact (matroidChoice_subset ((Finset.coe_subset.mpr hER'_sub).trans hER_E₁)).trans
          Finset.sdiff_subset
      have hR'dom : (R' : Set α) ⊆ M₂.domSet lt₂ (matroidChoice M₂ lt₂ A' : Set α) := by
        intro x hx
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxR | hxrej
        · exact domSet_transfer hA'_E₂ hB_sub_A' (hRdom hxR)
        · exact domSet_transfer hA'_E₂ hB_sub_A'
            (subset_domSet_matroidChoice hA_E₂ (Finset.mem_coe.mpr (Finset.mem_sdiff.mp hxrej).1))
      obtain ⟨hker, hRsub, hq'⟩ := ih R' hR'E hfuel' hR'dom
      refine ⟨hker, hRsub, ?_⟩
      have hsub_le : E.card - R'.card + 1 ≤ E.card - R.card := by omega
      calc
        (E \ R).card + A.card + (fleinerLoop M₁ M₂ lt₁ lt₂ E fuel R').2.2
            ≤ 2 * E.card + 2 * E.card * (E.card - R'.card + 1) := Nat.add_le_add hq_le hq'
        _ = 2 * E.card * ((E.card - R'.card + 1) + 1) := by
          rw [Nat.add_comm (2 * E.card), ← Nat.mul_add_one (2 * E.card) (E.card - R'.card + 1)]
        _ ≤ 2 * E.card * (E.card - R.card + 1) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right hsub_le 1)

/-- Correctness of the iterative Fleiner algorithm: `fleinerKernel` returns a matroid kernel
(`Matroid.IsMatroidKernel M₁ M₂ lt₁ lt₂`, matching `main.tex:457, 463`). -/
theorem fleinerKernel_isMatroidKernel [DecidableEq α]
    {M₁ M₂ : Matroid α} {lt₁ lt₂ : α → α → Prop}
    [IsStrictTotalOrder α lt₁] [IsStrictTotalOrder α lt₂]
    {E : Finset α} (hE₁ : M₁.E = (E : Set α)) (hE₂ : M₂.E = (E : Set α)) :
    Matroid.IsMatroidKernel M₁ M₂ lt₁ lt₂ (fleinerKernel M₁ M₂ lt₁ lt₂ E : Set α) :=
  (fleinerLoop_spec hE₁ hE₂ E.card ∅ (Finset.empty_subset E) (by simp) (by simp)).1

/-- Quadratic oracle-query bound for Fleiner's algorithm (`main.tex:457, 483, 571`):
at most `2 * |E| * (|E| + 1)` independence-oracle queries. -/
theorem fleinerOracleQueries_le [DecidableEq α]
    {M₁ M₂ : Matroid α} {lt₁ lt₂ : α → α → Prop}
    [IsStrictTotalOrder α lt₁] [IsStrictTotalOrder α lt₂]
    {E : Finset α} (hE₁ : M₁.E = (E : Set α)) (hE₂ : M₂.E = (E : Set α)) :
    fleinerOracleQueries M₁ M₂ lt₁ lt₂ E ≤ 2 * E.card * (E.card + 1) := by
  simpa [fleinerOracleQueries] using
    (fleinerLoop_spec hE₁ hE₂ E.card ∅ (Finset.empty_subset E) (by simp) (by simp)).2.2

/-- Linear rejection-count bound for Fleiner's algorithm (`main.tex:483, 571`):
at most `|E|` total permanent rejections (yielding `O(|E|)` runtime for laminar matroids). -/
theorem fleinerRejections_le_card [DecidableEq α]
    {M₁ M₂ : Matroid α} {lt₁ lt₂ : α → α → Prop}
    [IsStrictTotalOrder α lt₁] [IsStrictTotalOrder α lt₂]
    {E : Finset α} (hE₁ : M₁.E = (E : Set α)) (hE₂ : M₂.E = (E : Set α)) :
    fleinerRejections M₁ M₂ lt₁ lt₂ E ≤ E.card :=
  Finset.card_le_card
    (fleinerLoop_spec hE₁ hE₂ E.card ∅ (Finset.empty_subset E) (by simp) (by simp)).2.1

end FleinerAlgorithm

end Papers.arxiv_2304_02558

end
