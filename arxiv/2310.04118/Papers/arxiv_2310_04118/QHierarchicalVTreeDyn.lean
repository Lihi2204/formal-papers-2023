module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Muñoz, Cristian Riveros, Stijn
   Vansummeren, "Enumeration and updates for conjunctive linear algebra queries through
   expressibility", arXiv:2310.04118, https://arxiv.org/abs/2310.04118, DOI:
   https://doi.org/10.46298/lmcs-22(1:1)2025. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04118.QHierarchicalVTree

import Mathlib.Tactic.Linarith

/-!
# Incremental Bottom-Up Semantics on Q-Hierarchical V-Trees

This module defines the bottom-up semiring weights (`atomProd`, `boundVal`, `boundChildSum`,
`localW`), activity predicates (`isActiveIdx`, `isActiveRoot`, `activeCount`, `activeWeight`),
finite-support and zero-initialization invariants, ancestor-path locality under single-atom-entry
updates (`singleAtomUpdate`), multiset transitions for `SumMaintainable` (`boundMultiset`), and
the exact decomposition of `Database.applyUpdate` into `≤ Q.atoms.length` single-atom updates.
-/

namespace Papers.arxiv_2310_04118

public section

namespace QHVTree

variable {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
variable {Q : CQ arity C Voc} (T : QHVTree Q)

/-- Product of all atoms owned by node `u` evaluated at `κ`. -/
@[expose] public noncomputable def atomProd {K : Type*} [CommSemiring K]
    (A : T.VTreeState K) (u : Option (Fin T.vars.length))
    (κ : Fin (T.anc u).length → ℕ+) : K :=
  ((T.atomsAt u).attach.map fun ⟨a_idx, ha⟩ =>
    A a_idx (fun r => κ (Fin.cast (by rw [T.owner_of_mem_atomsAt ha]) r))).prod

public theorem atomProd_eq_zero_of_zero {K : Type*} [CommSemiring K]
    {u : Option (Fin T.vars.length)} (hne : T.atomsAt u ≠ [])
    (κ : Fin (T.anc u).length → ℕ+) :
    T.atomProd (0 : T.VTreeState K) u κ = 0 := by
  rcases List.exists_mem_of_ne_nil _ hne with ⟨a_idx, ha⟩
  apply List.prod_eq_zero
  exact List.mem_map.mpr ⟨⟨a_idx, ha⟩, List.mem_attach _ _, rfl⟩

/-- Bottom-up value `boundVal` at node `some i` given atom-indexed state `A : T.VTreeState K`.
Defined by well-founded recursion on `T.vars.length - i.val`. -/
@[expose] public noncomputable def boundVal {K : Type*} [CommSemiring K]
    (A : T.VTreeState K) (i : Fin T.vars.length) (κ : Fin (T.anc (some i)).length → ℕ+) : K :=
  T.atomProd A (some i) κ *
    ((T.boundChildren (some i)).attach.map fun ⟨c, hc⟩ =>
      have _hlt : T.vars.length - c.val < T.vars.length - i.val := by
        have := T.child_gt rfl (List.mem_filter.mp hc).1; omega
      ∑ᶠ x : ℕ+, boundVal A c (T.childTuple c (T.parent_of_mem_boundChildren hc) κ x)).prod
termination_by T.vars.length - i.val

/-- Sum of `boundVal` over the variable at bound child `c` with `T.parent c = u`. -/
@[expose] public noncomputable def boundChildSum {K : Type*} [CommSemiring K]
    (A : T.VTreeState K) {u : Option (Fin T.vars.length)} (c : Fin T.vars.length)
    (hp : T.parent c = u) (pκ : Fin (T.anc u).length → ℕ+) : K :=
  ∑ᶠ x : ℕ+, T.boundVal A c (T.childTuple c hp pκ x)

/-- Local weight `localW A u κ` at any node `u` (product of owned atoms and bound-child sums). -/
@[expose] public noncomputable def localW {K : Type*} [CommSemiring K]
    (A : T.VTreeState K) (u : Option (Fin T.vars.length))
    (κ : Fin (T.anc u).length → ℕ+) : K :=
  T.atomProd A u κ *
    ((T.boundChildren u).attach.map fun ⟨c, hc⟩ =>
      T.boundChildSum A c (T.parent_of_mem_boundChildren hc) κ).prod

public theorem boundVal_eq_localW {K : Type*} [CommSemiring K]
    (A : T.VTreeState K) (i : Fin T.vars.length) (κ : Fin (T.anc (some i)).length → ℕ+) :
    T.boundVal A i κ = T.localW A (some i) κ := by
  rw [boundVal, localW]; rfl

/-- Finite support of `boundVal A i` for every bound node `i`. -/
public theorem boundVal_finite_support {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical) (A : T.VTreeState K)
    (i : Fin T.vars.length) (hb : T.isFreeNode (some i) = false) :
    ∃ S : Finset (Fin (T.anc (some i)).length → ℕ+),
      ∀ κ, T.boundVal A i κ ≠ 0 → κ ∈ S := by
  classical
  rcases T.nonempty_atomsAt_or_children hno hqh (some i) with hat | hch
  · rcases List.exists_mem_of_ne_nil _ hat with ⟨a_idx, ha⟩
    have ho : T.owner a_idx = some i := T.owner_of_mem_atomsAt ha
    refine ⟨(A a_idx).support.image fun t r => t (Fin.cast (by rw [ho]) r), fun κ hne => ?_⟩
    rw [T.boundVal_eq_localW, localW] at hne
    have hap : T.atomProd A (some i) κ ≠ 0 := left_ne_zero_of_mul hne
    have haval : A a_idx (fun r => κ (Fin.cast (by rw [ho]) r)) ≠ 0 := by
      intro h0
      apply hap
      apply List.prod_eq_zero
      exact List.mem_map.mpr ⟨⟨a_idx, ha⟩, List.mem_attach _ _, h0⟩
    refine Finset.mem_image.mpr ⟨fun r => κ (Fin.cast (by rw [ho]) r),
      Finsupp.mem_support_iff.mpr haval, funext fun r => rfl⟩
  · have hfc_nil : T.freeChildren (some i) = [] := T.freeChildren_of_bound hqh hb
    rcases List.exists_mem_of_ne_nil _ hch with ⟨c, hc⟩
    have hcb : T.isFreeNode (some c) = false := by
      cases hcf : T.isFreeNode (some c) with
      | false => rfl
      | true =>
        have : c ∈ T.freeChildren (some i) := List.mem_filter.mpr ⟨hc, hcf⟩
        rw [hfc_nil] at this; exact absurd this List.not_mem_nil
    have hbc : c ∈ T.boundChildren (some i) := List.mem_filter.mpr ⟨hc, by simp [hcb]⟩
    have _hlt : T.vars.length - c.val < T.vars.length - i.val := by
      have := T.child_gt rfl hc; omega
    rcases boundVal_finite_support hno hqh A c hcb with ⟨Sc, hSc⟩
    have hp : T.parent c = some i := T.parent_of_mem_children hc
    refine ⟨Sc.image fun t r => T.parentTuple c t (Fin.cast (by rw [hp]) r), fun κ hne => ?_⟩
    rw [T.boundVal_eq_localW, localW] at hne
    have hprod_ne : ((T.boundChildren (some i)).attach.map fun ⟨c', hc'⟩ =>
        T.boundChildSum A c' (T.parent_of_mem_boundChildren hc') κ).prod ≠ 0 :=
      right_ne_zero_of_mul hne
    have hsum_ne : T.boundChildSum A c hp κ ≠ 0 := by
      intro h0
      apply hprod_ne
      apply List.prod_eq_zero
      exact List.mem_map.mpr ⟨⟨c, hbc⟩, List.mem_attach _ _, h0⟩
    have hex : ∃ x : ℕ+, T.boundVal A c (T.childTuple c hp κ x) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hsum_ne (finsum_eq_zero_of_forall_eq_zero hall)
    rcases hex with ⟨x, hx⟩
    refine Finset.mem_image.mpr ⟨T.childTuple c hp κ x, hSc _ hx, ?_⟩
    funext r
    rw [T.parentTuple_childTuple c hp κ x]
    rfl
termination_by T.vars.length - i.val

public theorem boundVal_zero {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (i : Fin T.vars.length) (hb : T.isFreeNode (some i) = false)
    (κ : Fin (T.anc (some i)).length → ℕ+) :
    T.boundVal (0 : T.VTreeState K) i κ = 0 := by
  rcases T.nonempty_atomsAt_or_children hno hqh (some i) with hat | hch
  · rw [T.boundVal_eq_localW, localW, T.atomProd_eq_zero_of_zero hat, zero_mul]
  · have hfc_nil : T.freeChildren (some i) = [] := T.freeChildren_of_bound hqh hb
    rcases List.exists_mem_of_ne_nil _ hch with ⟨c, hc⟩
    have hcb : T.isFreeNode (some c) = false := by
      cases hcf : T.isFreeNode (some c) with
      | false => rfl
      | true =>
        have : c ∈ T.freeChildren (some i) := List.mem_filter.mpr ⟨hc, hcf⟩
        rw [hfc_nil] at this; exact absurd this List.not_mem_nil
    have hbc : c ∈ T.boundChildren (some i) := List.mem_filter.mpr ⟨hc, by simp [hcb]⟩
    have _hlt : T.vars.length - c.val < T.vars.length - i.val := by
      have := T.child_gt rfl hc; omega
    have hsum0 : T.boundChildSum (0 : T.VTreeState K) c (T.parent_of_mem_children hc) κ = 0 :=
      finsum_eq_zero_of_forall_eq_zero fun x => boundVal_zero hno hqh c hcb _
    rw [T.boundVal_eq_localW, localW]
    have hprod0 : ((T.boundChildren (some i)).attach.map fun ⟨c', hc'⟩ =>
        T.boundChildSum (0 : T.VTreeState K) c'
          (T.parent_of_mem_boundChildren hc') κ).prod = 0 := by
      apply List.prod_eq_zero
      exact List.mem_map.mpr ⟨⟨c, hbc⟩, List.mem_attach _ _, hsum0⟩
    rw [hprod0, mul_zero]
termination_by T.vars.length - i.val

public theorem boundChildSum_zero {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    {u : Option (Fin T.vars.length)} (c : Fin T.vars.length)
    (hc : c ∈ T.boundChildren u) (pκ : Fin (T.anc u).length → ℕ+) :
    T.boundChildSum (0 : T.VTreeState K) c (T.parent_of_mem_boundChildren hc) pκ = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun _ =>
    T.boundVal_zero hno hqh c (T.isBound_of_mem_boundChildren hc) _

/-- Bottom-up activity predicate at a variable node `some i`: `localW ≠ 0` and every free child
has an active extension. -/
@[expose] public def isActiveIdx {K : Type*} [CommSemiring K]
    (A : T.VTreeState K) (i : Fin T.vars.length) (κ : Fin (T.anc (some i)).length → ℕ+) : Prop :=
  T.localW A (some i) κ ≠ 0 ∧
    ∀ c (hc : c ∈ T.freeChildren (some i)),
      have _hlt : T.vars.length - c.val < T.vars.length - i.val := by
        have := T.child_gt rfl (List.mem_filter.mp hc).1; omega
      ∃ x : ℕ+, isActiveIdx A c (T.childTuple c (T.parent_of_mem_freeChildren hc) κ x)
termination_by T.vars.length - i.val

/-- Activity predicate at the root `none`. -/
@[expose] public def isActiveRoot {K : Type*} [CommSemiring K] (A : T.VTreeState K) : Prop :=
  T.localW A none Fin.elim0 ≠ 0 ∧
    ∀ c (hc : c ∈ T.freeChildren none),
      ∃ x : ℕ+, T.isActiveIdx A c (T.childTuple c (T.parent_of_mem_freeChildren hc) Fin.elim0 x)

/-- Unified activity predicate at any node `u`. -/
@[expose] public def isActive {K : Type*} [CommSemiring K]
    (A : T.VTreeState K) (u : Option (Fin T.vars.length))
    (κ : Fin (T.anc u).length → ℕ+) : Prop :=
  match u with
  | none => T.isActiveRoot A
  | some i => T.isActiveIdx A i κ

public theorem isActiveIdx_iff {K : Type*} [CommSemiring K]
    (A : T.VTreeState K) (i : Fin T.vars.length) (κ : Fin (T.anc (some i)).length → ℕ+) :
    T.isActiveIdx A i κ ↔
      T.localW A (some i) κ ≠ 0 ∧
        ∀ c (hc : c ∈ T.freeChildren (some i)),
          ∃ x : ℕ+, T.isActiveIdx A c (T.childTuple c (T.parent_of_mem_freeChildren hc) κ x) := by
  rw [isActiveIdx]

/-- Finite support of `isActiveIdx A i` for every variable node `i`. -/
public theorem isActiveIdx_finite_support {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical) (A : T.VTreeState K)
    (i : Fin T.vars.length) :
    ∃ S : Finset (Fin (T.anc (some i)).length → ℕ+),
      ∀ κ, T.isActiveIdx A i κ → κ ∈ S := by
  classical
  rcases T.nonempty_atomsAt_or_children hno hqh (some i) with hat | hch
  · rcases List.exists_mem_of_ne_nil _ hat with ⟨a_idx, ha⟩
    have ho : T.owner a_idx = some i := T.owner_of_mem_atomsAt ha
    refine ⟨(A a_idx).support.image fun t r => t (Fin.cast (by rw [ho]) r), fun κ hact => ?_⟩
    have hlw : T.localW A (some i) κ ≠ 0 := ((T.isActiveIdx_iff A i κ).mp hact).1
    have hap : T.atomProd A (some i) κ ≠ 0 := left_ne_zero_of_mul hlw
    have haval : A a_idx (fun r => κ (Fin.cast (by rw [ho]) r)) ≠ 0 := by
      intro h0; apply hap; apply List.prod_eq_zero
      exact List.mem_map.mpr ⟨⟨a_idx, ha⟩, List.mem_attach _ _, h0⟩
    exact Finset.mem_image.mpr ⟨fun r => κ (Fin.cast (by rw [ho]) r),
      Finsupp.mem_support_iff.mpr haval, funext fun _ => rfl⟩
  · rcases List.exists_mem_of_ne_nil _ hch with ⟨c, hc⟩
    have hp : T.parent c = some i := T.parent_of_mem_children hc
    cases hcf : T.isFreeNode (some c) with
    | false =>
      have hbc : c ∈ T.boundChildren (some i) := List.mem_filter.mpr ⟨hc, by simp [hcf]⟩
      rcases T.boundVal_finite_support hno hqh A c hcf with ⟨Sc, hSc⟩
      refine ⟨Sc.image fun t r => T.parentTuple c t (Fin.cast (by rw [hp]) r), fun κ hact => ?_⟩
      have hlw : T.localW A (some i) κ ≠ 0 := ((T.isActiveIdx_iff A i κ).mp hact).1
      have hprod_ne := right_ne_zero_of_mul hlw
      have hsum_ne : T.boundChildSum A c hp κ ≠ 0 := by
        intro h0; apply hprod_ne; apply List.prod_eq_zero
        exact List.mem_map.mpr ⟨⟨c, hbc⟩, List.mem_attach _ _, h0⟩
      have hex : ∃ x : ℕ+, T.boundVal A c (T.childTuple c hp κ x) ≠ 0 := by
        by_contra hall; push Not at hall
        exact hsum_ne (finsum_eq_zero_of_forall_eq_zero hall)
      rcases hex with ⟨x, hx⟩
      refine Finset.mem_image.mpr ⟨T.childTuple c hp κ x, hSc _ hx, funext fun r => ?_⟩
      rw [T.parentTuple_childTuple c hp κ x]; rfl
    | true =>
      have hfc : c ∈ T.freeChildren (some i) := List.mem_filter.mpr ⟨hc, hcf⟩
      have hlt : T.vars.length - c.val < T.vars.length - i.val := by
        have := T.child_gt rfl hc; omega
      rcases isActiveIdx_finite_support hno hqh A c with ⟨Sc, hSc⟩
      refine ⟨Sc.image fun t r => T.parentTuple c t (Fin.cast (by rw [hp]) r), fun κ hact => ?_⟩
      rcases ((T.isActiveIdx_iff A i κ).mp hact).2 c hfc with ⟨x, hx⟩
      refine Finset.mem_image.mpr ⟨T.childTuple c hp κ x, hSc _ hx, funext fun r => ?_⟩
      rw [T.parentTuple_childTuple c hp κ x]; rfl
termination_by T.vars.length - i.val

public theorem isActiveIdx_zero {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (i : Fin T.vars.length) (κ : Fin (T.anc (some i)).length → ℕ+) :
    ¬ T.isActiveIdx (0 : T.VTreeState K) i κ := by
  intro hact
  rcases T.nonempty_atomsAt_or_children hno hqh (some i) with hat | hch
  · have hlw := ((T.isActiveIdx_iff 0 i κ).mp hact).1
    rw [localW, T.atomProd_eq_zero_of_zero hat, zero_mul] at hlw
    exact hlw rfl
  · rcases List.exists_mem_of_ne_nil _ hch with ⟨c, hc⟩
    cases hcf : T.isFreeNode (some c) with
    | false =>
      have hbc : c ∈ T.boundChildren (some i) := List.mem_filter.mpr ⟨hc, by simp [hcf]⟩
      have hlw := ((T.isActiveIdx_iff 0 i κ).mp hact).1
      rw [localW] at hlw
      have hprod0 : ((T.boundChildren (some i)).attach.map fun ⟨c', hc'⟩ =>
          T.boundChildSum (0 : T.VTreeState K) c'
            (T.parent_of_mem_boundChildren hc') κ).prod = 0 := by
        apply List.prod_eq_zero
        exact List.mem_map.mpr ⟨⟨c, hbc⟩, List.mem_attach _ _,
          T.boundChildSum_zero hno hqh c hbc κ⟩
      rw [hprod0, mul_zero] at hlw; exact hlw rfl
    | true =>
      have hfc : c ∈ T.freeChildren (some i) := List.mem_filter.mpr ⟨hc, hcf⟩
      have hlt : T.vars.length - c.val < T.vars.length - i.val := by
        have := T.child_gt rfl hc; omega
      rcases ((T.isActiveIdx_iff 0 i κ).mp hact).2 c hfc with ⟨x, hx⟩
      exact isActiveIdx_zero hno hqh c _ hx
termination_by T.vars.length - i.val

public theorem isActiveRoot_zero {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical) :
    ¬ T.isActiveRoot (0 : T.VTreeState K) := by
  intro hact
  rcases T.nonempty_atomsAt_or_children hno hqh none with hat | hch
  · have hlw : T.localW (0 : T.VTreeState K) none Fin.elim0 ≠ 0 := hact.1
    dsimp only [localW] at hlw
    have hap0 : T.atomProd (0 : T.VTreeState K) none Fin.elim0 = 0 :=
      T.atomProd_eq_zero_of_zero hat _
    rw [hap0, zero_mul] at hlw
    exact hlw rfl
  · rcases List.exists_mem_of_ne_nil _ hch with ⟨c, hc⟩
    cases hcf : T.isFreeNode (some c) with
    | false =>
      have hbc : c ∈ T.boundChildren none := List.mem_filter.mpr ⟨hc, by simp [hcf]⟩
      have hlw : T.localW (0 : T.VTreeState K) none Fin.elim0 ≠ 0 := hact.1
      dsimp only [localW] at hlw
      have hprod0 : ((T.boundChildren none).attach.map fun ⟨c', hc'⟩ =>
          T.boundChildSum (0 : T.VTreeState K) c'
            (T.parent_of_mem_boundChildren hc') Fin.elim0).prod = 0 := by
        apply List.prod_eq_zero
        exact List.mem_map.mpr ⟨⟨c, hbc⟩, List.mem_attach _ _,
          T.boundChildSum_zero hno hqh c hbc Fin.elim0⟩
      rw [hprod0, mul_zero] at hlw; exact hlw rfl
    | true =>
      have hfc : c ∈ T.freeChildren none := List.mem_filter.mpr ⟨hc, hcf⟩
      rcases hact.2 c hfc with ⟨x, hx⟩
      exact T.isActiveIdx_zero hno hqh c _ hx

/-- Number of active child extensions `x : ℕ+` of `pκ` at free child `c` with `T.parent c = u`. -/
@[expose] public noncomputable def activeCount {K : Type*} [CommSemiring K]
    (A : T.VTreeState K) {u : Option (Fin T.vars.length)} (c : Fin T.vars.length)
    (hp : T.parent c = u) (pκ : Fin (T.anc u).length → ℕ+) : ℕ :=
  Set.ncard { x : ℕ+ | T.isActiveIdx A c (T.childTuple c hp pκ x) }

public theorem activeCount_set_finite {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical) (A : T.VTreeState K)
    {u : Option (Fin T.vars.length)} (c : Fin T.vars.length)
    (hp : T.parent c = u) (pκ : Fin (T.anc u).length → ℕ+) :
    { x : ℕ+ | T.isActiveIdx A c (T.childTuple c hp pκ x) }.Finite := by
  classical
  rcases T.isActiveIdx_finite_support hno hqh A c with ⟨Sc, hSc⟩
  refine (Sc.image (T.selfVal c)).finite_toSet.subset fun x hx => ?_
  rw [Finset.mem_coe, Finset.mem_image]
  exact ⟨T.childTuple c hp pκ x, hSc _ hx, T.selfVal_childTuple c hp pκ x⟩

public theorem activeCount_pos_iff {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical) (A : T.VTreeState K)
    {u : Option (Fin T.vars.length)} (c : Fin T.vars.length)
    (hp : T.parent c = u) (pκ : Fin (T.anc u).length → ℕ+) :
    0 < T.activeCount A c hp pκ ↔ ∃ x : ℕ+, T.isActiveIdx A c (T.childTuple c hp pκ x) := by
  rw [activeCount, Set.ncard_pos (T.activeCount_set_finite hno hqh A c hp pκ)]
  rfl

public theorem activeCount_zero {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    {u : Option (Fin T.vars.length)} (c : Fin T.vars.length)
    (hp : T.parent c = u) (pκ : Fin (T.anc u).length → ℕ+) :
    T.activeCount (0 : T.VTreeState K) c hp pκ = 0 := by
  rw [activeCount]
  have hemp : { x : ℕ+ | T.isActiveIdx (0 : T.VTreeState K) c (T.childTuple c hp pκ x) } = ∅ := by
    ext x; simp [T.isActiveIdx_zero hno hqh]
  rw [hemp, Set.ncard_empty]

/-- Active table weight at node `u`: `localW A u κ` if `isActive A u κ`, else `0`. -/
@[expose] public noncomputable def activeWeight {K : Type*} [CommSemiring K]
    (A : T.VTreeState K) (u : Option (Fin T.vars.length))
    (κ : Fin (T.anc u).length → ℕ+) : K :=
  @ite _ (T.isActive A u κ) (Classical.propDecidable _) (T.localW A u κ) 0

public theorem activeWeight_ne_zero_iff {K : Type*} [CommSemiring K]
    (A : T.VTreeState K) (u : Option (Fin T.vars.length))
    (κ : Fin (T.anc u).length → ℕ+) :
    T.activeWeight A u κ ≠ 0 ↔ T.isActive A u κ := by
  classical
  dsimp only [activeWeight]
  split_ifs with h
  · constructor
    · intro _; exact h
    · intro _
      cases u with
      | none =>
        have hκ : κ = Fin.elim0 := funext fun r => nomatch r
        rw [hκ]; exact h.1
      | some i => exact ((T.isActiveIdx_iff A i κ).mp h).1
  · simp [h]

public theorem activeWeight_zero {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (u : Option (Fin T.vars.length)) (κ : Fin (T.anc u).length → ℕ+) :
    T.activeWeight (0 : T.VTreeState K) u κ = 0 := by
  classical
  dsimp only [activeWeight]
  cases u with
  | none => simp [isActive, T.isActiveRoot_zero hno hqh]
  | some i => simp [isActive, T.isActiveIdx_zero hno hqh]

/-! ### Single-Atom-Entry Updates and Ancestor-Path Locality -/

/-- Update a single entry `(a₀, κ₀)` of an atom-indexed state `A` to value `v`. -/
@[expose] public noncomputable def singleAtomUpdate {K : Type*} [Zero K]
    (A : T.VTreeState K) (a₀ : Fin Q.atoms.length)
    (κ₀ : Fin (T.anc (T.owner a₀)).length → ℕ+) (v : K) : T.VTreeState K :=
  let _ : DecidableEq K := Classical.decEq K
  Function.update A a₀ (Finsupp.update (A a₀) κ₀ v)

/-- Predicate stating that `(u, κ)` lies on the affected ancestor path of `(T.owner a₀, κ₀)`. -/
@[expose] public def onPath (u : Option (Fin T.vars.length))
    (κ : Fin (T.anc u).length → ℕ+)
    (a₀ : Fin Q.atoms.length) (κ₀ : Fin (T.anc (T.owner a₀)).length → ℕ+) : Prop :=
  ∃ h : T.isAnc u (T.owner a₀), κ = T.restrictTuple h κ₀

public theorem atomProd_singleAtomUpdate_of_not_onPath {K : Type*} [CommSemiring K]
    (A : T.VTreeState K) (a₀ : Fin Q.atoms.length)
    (κ₀ : Fin (T.anc (T.owner a₀)).length → ℕ+) (v : K)
    (u : Option (Fin T.vars.length)) (κ : Fin (T.anc u).length → ℕ+)
    (hnot : ¬ T.onPath u κ a₀ κ₀) :
    T.atomProd (T.singleAtomUpdate A a₀ κ₀ v) u κ = T.atomProd A u κ := by
  classical
  dsimp only [atomProd]
  congr 1
  refine List.map_congr_left fun ⟨a_idx, ha⟩ _ => ?_
  dsimp only [singleAtomUpdate]
  by_cases hae : a_idx = a₀
  · subst hae
    rw [Function.update_self]
    have ho : T.owner a_idx = u := T.owner_of_mem_atomsAt ha
    have hne : (fun r => κ (Fin.cast (by rw [ho]) r)) ≠ κ₀ := by
      intro heq
      apply hnot
      have hanc : T.isAnc u (T.owner a_idx) := by rw [ho]; exact T.isAnc_refl u
      refine ⟨hanc, funext fun r => ?_⟩
      exact congrFun heq ⟨r.val, by rw [ho]; exact r.isLt⟩
    simp only [Finsupp.update_apply, hne, ↓reduceIte]
  · rw [Function.update_of_ne hae]

public theorem onPath_of_child {u : Option (Fin T.vars.length)} {c : Fin T.vars.length}
    (hp : T.parent c = u) {pκ : Fin (T.anc u).length → ℕ+} {x : ℕ+}
    {a₀ : Fin Q.atoms.length} {κ₀ : Fin (T.anc (T.owner a₀)).length → ℕ+}
    (h : T.onPath (some c) (T.childTuple c hp pκ x) a₀ κ₀) :
    T.onPath u pκ a₀ κ₀ := by
  rcases h with ⟨hanc_c, hκ_c⟩
  have hanc_u : T.isAnc u (T.owner a₀) := by
    rw [← hp]; exact T.isAnc_trans (T.isAnc_of_isAnc_parent (T.isAnc_refl _)) hanc_c
  refine ⟨hanc_u, funext fun r => ?_⟩
  have hr_len : r.val < (T.anc (T.parent c)).length := by rw [hp]; exact r.isLt
  have h1 := congrFun hκ_c ⟨r.val, lt_of_lt_of_le hr_len
    (T.isAnc_prefix (T.isAnc_of_isAnc_parent (T.isAnc_refl (T.parent c)))).length_le⟩
  simp only [childTuple_eq, snocTuple_apply, restrictTuple_apply] at h1
  simp only [hr_len, ↓reduceDIte] at h1
  exact h1

public theorem boundVal_singleAtomUpdate_of_not_onPath {K : Type*} [CommSemiring K]
    (A : T.VTreeState K) (a₀ : Fin Q.atoms.length)
    (κ₀ : Fin (T.anc (T.owner a₀)).length → ℕ+) (v : K)
    (i : Fin T.vars.length) (κ : Fin (T.anc (some i)).length → ℕ+)
    (hnot : ¬ T.onPath (some i) κ a₀ κ₀) :
    T.boundVal (T.singleAtomUpdate A a₀ κ₀ v) i κ = T.boundVal A i κ := by
  rw [T.boundVal_eq_localW, T.boundVal_eq_localW, localW, localW]
  rw [T.atomProd_singleAtomUpdate_of_not_onPath A a₀ κ₀ v (some i) κ hnot]
  congr 2
  refine List.map_congr_left fun ⟨c, hc⟩ _ => ?_
  have hlt : T.vars.length - c.val < T.vars.length - i.val := by
    have := T.child_gt rfl (List.mem_filter.mp hc).1; omega
  refine finsum_congr fun x => boundVal_singleAtomUpdate_of_not_onPath A a₀ κ₀ v c _ ?_
  intro hc_on
  exact hnot (T.onPath_of_child (T.parent_of_mem_boundChildren hc) hc_on)
termination_by T.vars.length - i.val

public theorem boundChildSum_singleAtomUpdate_of_not_onPath {K : Type*} [CommSemiring K]
    (A : T.VTreeState K) (a₀ : Fin Q.atoms.length)
    (κ₀ : Fin (T.anc (T.owner a₀)).length → ℕ+) (v : K)
    {u : Option (Fin T.vars.length)} (c : Fin T.vars.length) (hp : T.parent c = u)
    (pκ : Fin (T.anc u).length → ℕ+) (hnot : ¬ T.onPath u pκ a₀ κ₀) :
    T.boundChildSum (T.singleAtomUpdate A a₀ κ₀ v) c hp pκ = T.boundChildSum A c hp pκ :=
  finsum_congr fun _ =>
    T.boundVal_singleAtomUpdate_of_not_onPath A a₀ κ₀ v c _ fun h => hnot (T.onPath_of_child hp h)

public theorem localW_singleAtomUpdate_of_not_onPath {K : Type*} [CommSemiring K]
    (A : T.VTreeState K) (a₀ : Fin Q.atoms.length)
    (κ₀ : Fin (T.anc (T.owner a₀)).length → ℕ+) (v : K)
    (u : Option (Fin T.vars.length)) (κ : Fin (T.anc u).length → ℕ+)
    (hnot : ¬ T.onPath u κ a₀ κ₀) :
    T.localW (T.singleAtomUpdate A a₀ κ₀ v) u κ = T.localW A u κ := by
  dsimp only [localW]
  rw [T.atomProd_singleAtomUpdate_of_not_onPath A a₀ κ₀ v u κ hnot]
  congr 2
  refine List.map_congr_left fun ⟨c, hc⟩ _ =>
    T.boundChildSum_singleAtomUpdate_of_not_onPath A a₀ κ₀ v c
      (T.parent_of_mem_boundChildren hc) κ hnot

public theorem isActiveIdx_singleAtomUpdate_of_not_onPath {K : Type*} [CommSemiring K]
    (A : T.VTreeState K) (a₀ : Fin Q.atoms.length)
    (κ₀ : Fin (T.anc (T.owner a₀)).length → ℕ+) (v : K)
    (i : Fin T.vars.length) (κ : Fin (T.anc (some i)).length → ℕ+)
    (hnot : ¬ T.onPath (some i) κ a₀ κ₀) :
    T.isActiveIdx (T.singleAtomUpdate A a₀ κ₀ v) i κ ↔ T.isActiveIdx A i κ := by
  rw [T.isActiveIdx_iff, T.isActiveIdx_iff]
  rw [T.localW_singleAtomUpdate_of_not_onPath A a₀ κ₀ v (some i) κ hnot]
  refine and_congr Iff.rfl (forall₂_congr fun c hc => exists_congr fun x => ?_)
  have hlt : T.vars.length - c.val < T.vars.length - i.val := by
    have := T.child_gt rfl (List.mem_filter.mp hc).1; omega
  exact isActiveIdx_singleAtomUpdate_of_not_onPath A a₀ κ₀ v c _ fun h =>
    hnot (T.onPath_of_child (T.parent_of_mem_freeChildren hc) h)
termination_by T.vars.length - i.val

public theorem activeCount_singleAtomUpdate_of_not_onPath {K : Type*} [CommSemiring K]
    (A : T.VTreeState K) (a₀ : Fin Q.atoms.length)
    (κ₀ : Fin (T.anc (T.owner a₀)).length → ℕ+) (v : K)
    {u : Option (Fin T.vars.length)} (c : Fin T.vars.length) (hp : T.parent c = u)
    (pκ : Fin (T.anc u).length → ℕ+) (hnot : ¬ T.onPath u pκ a₀ κ₀) :
    T.activeCount (T.singleAtomUpdate A a₀ κ₀ v) c hp pκ = T.activeCount A c hp pκ := by
  dsimp only [activeCount]
  congr 1; ext x; simp only [Set.mem_ofPred_eq]
  exact T.isActiveIdx_singleAtomUpdate_of_not_onPath A a₀ κ₀ v c _ fun h =>
    hnot (T.onPath_of_child hp h)

/-- When `c` is a child of `u` that is NOT an ancestor of `T.owner a₀`, neither `boundChildSum`
nor `activeCount` at `c` changes under `singleAtomUpdate A a₀ κ₀ v` (even when `(u, pκ)` is on
the path). -/
public theorem not_onPath_of_not_isAnc {u : Option (Fin T.vars.length)}
    (κ : Fin (T.anc u).length → ℕ+) {a₀ : Fin Q.atoms.length}
    {κ₀ : Fin (T.anc (T.owner a₀)).length → ℕ+} (hnot : ¬ T.isAnc u (T.owner a₀)) :
    ¬ T.onPath u κ a₀ κ₀ := fun ⟨h, _⟩ => hnot h

/-- For a child `c` with `T.parent c = u` lying on `T.anc (T.owner a₀)`, `activeCount` at `(c, pκ)`
changes by at most ±1 determined solely by the activity flip at
`x₀ = selfVal c (restrictTuple κ₀)`. -/
public theorem activeCount_singleAtomUpdate_at_child {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (A : T.VTreeState K) (a₀ : Fin Q.atoms.length)
    (κ₀ : Fin (T.anc (T.owner a₀)).length → ℕ+) (v : K)
    {u : Option (Fin T.vars.length)} (c : Fin T.vars.length) (hp : T.parent c = u)
    (hc_anc : T.isAnc (some c) (T.owner a₀))
    (pκ : Fin (T.anc u).length → ℕ+) :
    let A' := T.singleAtomUpdate A a₀ κ₀ v
    let κc := T.restrictTuple hc_anc κ₀
    let hu_anc : T.isAnc u (T.owner a₀) := by
      rw [← hp]; exact T.isAnc_trans (T.isAnc_of_isAnc_parent (T.isAnc_refl _)) hc_anc
    pκ = T.restrictTuple hu_anc κ₀ →
    T.activeCount A' c hp pκ + @ite _ (T.isActiveIdx A c κc) (Classical.propDecidable _) 1 0 =
      T.activeCount A c hp pκ + @ite _ (T.isActiveIdx A' c κc) (Classical.propDecidable _) 1 0 := by
  classical
  intro A' κc hu_anc hpκ
  let x₀ := T.selfVal c κc
  let S : Set ℕ+ := { x : ℕ+ | T.isActiveIdx A c (T.childTuple c hp pκ x) }
  let S' : Set ℕ+ := { x : ℕ+ | T.isActiveIdx A' c (T.childTuple c hp pκ x) }
  have hS_fin : S.Finite := T.activeCount_set_finite hno hqh A c hp pκ
  have hS'_fin : S'.Finite := T.activeCount_set_finite hno hqh A' c hp pκ
  have hchild_eq : T.childTuple c hp pκ x₀ = κc := by
    rw [hpκ]
    have hp_eq : (fun r => T.restrictTuple hu_anc κ₀ (Fin.cast (by rw [hp]) r)) =
        T.parentTuple c κc := by
      funext r; rfl
    simp only [childTuple_eq]; rw [hp_eq]
    exact T.snocTuple_parentTuple_selfVal c κc
  have hagree : ∀ x ≠ x₀, x ∈ S' ↔ x ∈ S := by
    intro x hx
    simp only [S, S', Set.mem_ofPred_eq]
    refine T.isActiveIdx_singleAtomUpdate_of_not_onPath A a₀ κ₀ v c _ ?_
    rintro ⟨h', heq⟩
    have hself := congrArg (T.selfVal c) heq
    rw [T.selfVal_childTuple c hp pκ x] at hself
    exact hx hself
  have hS0 : S \ {x₀} = S' \ {x₀} := by
    ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    exact and_congr_left fun hx => (hagree x hx).symm
  have hcard : ∀ (E : Set ℕ+), E.Finite →
      Set.ncard E = Set.ncard (E \ {x₀}) + (if x₀ ∈ E then 1 else 0) := by
    intro E hE
    by_cases hm : x₀ ∈ E
    · simp only [hm, ↓reduceIte]
      have hnm : x₀ ∉ E \ {x₀} := fun h => h.2 rfl
      rw [← Set.ncard_insert_of_notMem hnm hE.sdiff]
      congr 1; ext y; by_cases hy : y = x₀ <;> simp [hy, hm]
    · simp only [hm, ↓reduceIte, Nat.add_zero]
      congr 1; ext y; by_cases hy : y = x₀ <;> simp [hy, hm]
  have h1 := hcard S hS_fin
  have h2 := hcard S' hS'_fin
  have hxS : x₀ ∈ S ↔ T.isActiveIdx A c κc := by simp [S, hchild_eq]
  have hxS' : x₀ ∈ S' ↔ T.isActiveIdx A' c κc := by simp [S', hchild_eq]
  change Set.ncard S' + (if T.isActiveIdx A c κc then 1 else 0) =
    Set.ncard S + (if T.isActiveIdx A' c κc then 1 else 0)
  rw [h1, h2, ← hS0, ← hxS, ← hxS']
  omega

/-! ### Multiset Representation for `SumMaintainable` at Bound Nodes -/

/-- The finite multiset of nonzero `boundVal A c (snocTuple c pκ x)` values for a bound node `c`
and parent key `pκ`. Its `.sum` equals `boundChildSum A c rfl pκ`. -/
@[expose] public noncomputable def boundMultiset {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (A : T.VTreeState K) (c : Fin T.vars.length) (hb : T.isFreeNode (some c) = false)
    (pκ : Fin (T.anc (T.parent c)).length → ℕ+) : Multiset K :=
  let S := Classical.choose (T.boundVal_finite_support hno hqh A c hb)
  (@Finset.filter _ (fun x => T.boundVal A c (T.snocTuple c pκ x) ≠ 0)
    (fun x => @instDecidableNot _ (Classical.decEq K (T.boundVal A c (T.snocTuple c pκ x)) 0))
    (S.image (T.selfVal c))).val.map
    fun x => T.boundVal A c (T.snocTuple c pκ x)

public theorem boundMultiset_eq_of_finset {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (A : T.VTreeState K) (c : Fin T.vars.length) (hb : T.isFreeNode (some c) = false)
    (pκ : Fin (T.anc (T.parent c)).length → ℕ+) (F : Finset ℕ+)
    (hF : ∀ x, T.boundVal A c (T.snocTuple c pκ x) ≠ 0 → x ∈ F) :
    T.boundMultiset hno hqh A c hb pκ =
      (@Finset.filter _ (fun x => T.boundVal A c (T.snocTuple c pκ x) ≠ 0)
        (fun x => @instDecidableNot _ (Classical.decEq K (T.boundVal A c (T.snocTuple c pκ x)) 0))
        F).val.map
        fun x => T.boundVal A c (T.snocTuple c pκ x) := by
  classical
  dsimp only [boundMultiset]
  congr 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨_, hne⟩; exact ⟨hF x hne, hne⟩
  · rintro ⟨_, hne⟩
    have hS := Classical.choose_spec (T.boundVal_finite_support hno hqh A c hb)
    exact ⟨⟨T.snocTuple c pκ x, hS _ hne, T.selfVal_snocTuple c pκ x⟩, hne⟩

public theorem boundMultiset_sum {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (A : T.VTreeState K) (c : Fin T.vars.length) (hb : T.isFreeNode (some c) = false)
    (pκ : Fin (T.anc (T.parent c)).length → ℕ+) :
    (T.boundMultiset hno hqh A c hb pκ).sum = T.boundChildSum A c rfl pκ := by
  classical
  dsimp only [boundMultiset, boundChildSum]
  let S := Classical.choose (T.boundVal_finite_support hno hqh A c hb)
  have hS := Classical.choose_spec (T.boundVal_finite_support hno hqh A c hb)
  let F := (S.image (T.selfVal c)).filter fun x => T.boundVal A c (T.snocTuple c pκ x) ≠ 0
  have hsupp : Function.support (fun x => T.boundVal A c (T.childTuple c rfl pκ x)) ⊆ F := by
    intro x hx
    rw [Function.mem_support] at hx
    have hch : T.childTuple c rfl pκ x = T.snocTuple c pκ x := rfl
    rw [hch] at hx
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨T.snocTuple c pκ x, hS _ hx, T.selfVal_snocTuple c pκ x⟩, hx⟩)
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  rfl

public theorem boundMultiset_zero {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (c : Fin T.vars.length) (hb : T.isFreeNode (some c) = false)
    (pκ : Fin (T.anc (T.parent c)).length → ℕ+) :
    T.boundMultiset hno hqh (0 : T.VTreeState K) c hb pκ = 0 := by
  rw [T.boundMultiset_eq_of_finset hno hqh 0 c hb pκ ∅
    (fun x hx => absurd (T.boundVal_zero hno hqh c hb _) hx)]
  simp

public theorem boundMultiset_singleAtomUpdate_of_not_onPath {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (A : T.VTreeState K) (a₀ : Fin Q.atoms.length)
    (κ₀ : Fin (T.anc (T.owner a₀)).length → ℕ+) (v : K)
    (c : Fin T.vars.length) (hb : T.isFreeNode (some c) = false)
    (pκ : Fin (T.anc (T.parent c)).length → ℕ+)
    (hnot : ¬ T.onPath (T.parent c) pκ a₀ κ₀) :
    T.boundMultiset hno hqh (T.singleAtomUpdate A a₀ κ₀ v) c hb pκ =
      T.boundMultiset hno hqh A c hb pκ := by
  classical
  have heq : ∀ x, T.boundVal (T.singleAtomUpdate A a₀ κ₀ v) c (T.snocTuple c pκ x) =
      T.boundVal A c (T.snocTuple c pκ x) := fun x =>
    T.boundVal_singleAtomUpdate_of_not_onPath A a₀ κ₀ v c _ fun h =>
      hnot (T.onPath_of_child rfl h)
  rcases T.boundVal_finite_support hno hqh A c hb with ⟨S, hS⟩
  let F := S.image (T.selfVal c)
  have hFA : ∀ x, T.boundVal A c (T.snocTuple c pκ x) ≠ 0 → x ∈ F := fun x hx =>
    Finset.mem_image.mpr ⟨T.snocTuple c pκ x, hS _ hx, T.selfVal_snocTuple c pκ x⟩
  have hFA' : ∀ x, T.boundVal (T.singleAtomUpdate A a₀ κ₀ v) c (T.snocTuple c pκ x) ≠ 0 → x ∈ F :=
    fun x hx => hFA x (by rwa [← heq x])
  rw [T.boundMultiset_eq_of_finset hno hqh _ c hb pκ F hFA',
    T.boundMultiset_eq_of_finset hno hqh A c hb pκ F hFA]
  simp only [heq]

/-- Exact delete-old / insert-new transition of `boundMultiset` at an affected bound node `c`. -/
public theorem boundMultiset_singleAtomUpdate_at {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (A : T.VTreeState K) (a₀ : Fin Q.atoms.length)
    (κ₀ : Fin (T.anc (T.owner a₀)).length → ℕ+) (v : K)
    (c : Fin T.vars.length) (hb : T.isFreeNode (some c) = false)
    (hc_anc : T.isAnc (some c) (T.owner a₀)) :
    let A' := T.singleAtomUpdate A a₀ κ₀ v
    let κc := T.restrictTuple hc_anc κ₀
    let pκ := T.parentTuple c κc
    let oldV := T.boundVal A c κc
    let newV := T.boundVal A' c κc
    ∃ m₀ : Multiset K,
      T.boundMultiset hno hqh A c hb pκ =
        @ite _ (oldV ≠ 0) (@instDecidableNot _ (Classical.decEq K oldV 0)) (oldV ::ₘ m₀) m₀ ∧
      T.boundMultiset hno hqh A' c hb pκ =
        @ite _ (newV ≠ 0) (@instDecidableNot _ (Classical.decEq K newV 0)) (newV ::ₘ m₀) m₀ := by
  classical
  intro A' κc pκ oldV newV
  let x₀ := T.selfVal c κc
  rcases T.boundVal_finite_support hno hqh A c hb with ⟨SA, hSA⟩
  rcases T.boundVal_finite_support hno hqh A' c hb with ⟨SA', hSA'⟩
  let F : Finset ℕ+ := insert x₀ (SA.image (T.selfVal c) ∪ SA'.image (T.selfVal c))
  have hFA : ∀ x, T.boundVal A c (T.snocTuple c pκ x) ≠ 0 → x ∈ F := fun x hx =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨_, hSA _ hx, T.selfVal_snocTuple c pκ x⟩))
  have hFA' : ∀ x, T.boundVal A' c (T.snocTuple c pκ x) ≠ 0 → x ∈ F := fun x hx =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨_, hSA' _ hx, T.selfVal_snocTuple c pκ x⟩))
  have hsnoc_x0 : T.snocTuple c pκ x₀ = κc := T.snocTuple_parentTuple_selfVal c κc
  have hagree : ∀ x ≠ x₀, T.boundVal A' c (T.snocTuple c pκ x) =
      T.boundVal A c (T.snocTuple c pκ x) := fun x hx =>
    T.boundVal_singleAtomUpdate_of_not_onPath A a₀ κ₀ v c _ fun ⟨_, heq⟩ => by
      have hself := congrArg (T.selfVal c) heq
      rw [T.selfVal_snocTuple] at hself
      exact hx hself
  let F0 : Finset ℕ+ := F.erase x₀
  let m₀ : Multiset K :=
    (F0.filter fun x => T.boundVal A c (T.snocTuple c pκ x) ≠ 0).val.map
      fun x => T.boundVal A c (T.snocTuple c pκ x)
  have hx0_F : x₀ ∈ F := Finset.mem_insert_self ..
  have hdecomp : ∀ (f : ℕ+ → K),
      (F.filter fun x => f x ≠ 0).val.map f =
        if f x₀ ≠ 0 then f x₀ ::ₘ (F0.filter fun x => f x ≠ 0).val.map f
        else (F0.filter fun x => f x ≠ 0).val.map f := by
    intro f
    have hF_eq : F = insert x₀ F0 := (Finset.insert_erase hx0_F).symm
    have hx0_not : x₀ ∉ F0 := Finset.notMem_erase x₀ F
    rw [hF_eq, Finset.filter_insert]
    split_ifs with hne
    · rw [Finset.insert_val_of_notMem (by simp [hx0_not]), Multiset.map_cons]
    · rfl
  refine ⟨m₀, ?_, ?_⟩
  · rw [T.boundMultiset_eq_of_finset hno hqh A c hb pκ F hFA, hdecomp]
    simp only [hsnoc_x0]; rfl
  · rw [T.boundMultiset_eq_of_finset hno hqh A' c hb pκ F hFA', hdecomp]
    have hm₀' : (F0.filter fun x => T.boundVal A' c (T.snocTuple c pκ x) ≠ 0).val.map
        (fun x => T.boundVal A' c (T.snocTuple c pκ x)) = m₀ := by
      have hfilt : (F0.filter fun x => T.boundVal A' c (T.snocTuple c pκ x) ≠ 0) =
          (F0.filter fun x => T.boundVal A c (T.snocTuple c pκ x) ≠ 0) := by
        ext x; simp only [Finset.mem_filter]
        exact and_congr_right fun hx => by rw [hagree x (Finset.ne_of_mem_erase hx)]
      rw [hfilt]
      exact Multiset.map_congr rfl fun x hx =>
        hagree x (Finset.ne_of_mem_erase (Finset.mem_filter.mp hx).1)
    rw [hm₀']; simp only [hsnoc_x0]; rfl

/-! ### Decomposing a Database Update into `≤ Q.atoms.length` Single-Atom Updates -/

/-- Helper computing the effect of `u` on a relational atom `Q.atoms[a_idx] = .rel r args`. -/
@[expose] public noncomputable def atomUpdateEffectRel {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    {a_idx : Fin Q.atoms.length}
    (val : (Fin (T.anc (T.owner a_idx)).length → ℕ+) →₀ K) (u : Database.Update K Voc)
    {r : R} {args : Fin (arity r) → Var}
    (ha : Q.atoms[a_idx] = .rel r args) :
    Option ((Fin (T.anc (T.owner a_idx)).length → ℕ+) × K) :=
  let pos := T.atomArgPos hno hqh a_idx ha
  match u with
  | .insert r₀ _ t₀ k =>
    if hr : r = r₀ then
      let t : Fin (arity r) → ℕ+ := hr ▸ t₀
      @ite _ (TupleMatchesVars t args) (Classical.propDecidable _)
        (let κ₀ : Fin (T.anc (T.owner a_idx)).length → ℕ+ := fun idx =>
          @dite _ (∃ j : Fin (arity r), pos j = idx) (Classical.propDecidable _)
            (fun h => t (Classical.choose h)) (fun _ => 1)
        some (κ₀, val κ₀ + k))
        none
    else none
  | .delete r₀ _ t₀ =>
    if hr : r = r₀ then
      let t : Fin (arity r) → ℕ+ := hr ▸ t₀
      @ite _ (TupleMatchesVars t args) (Classical.propDecidable _)
        (let κ₀ : Fin (T.anc (T.owner a_idx)).length → ℕ+ := fun idx =>
          @dite _ (∃ j : Fin (arity r), pos j = idx) (Classical.propDecidable _)
            (fun h => t (Classical.choose h)) (fun _ => 1)
        some (κ₀, 0))
        none
    else none

/-- Effect of a `Database.Update K Voc` on a single body atom `a_idx`: either `none` (unaffected)
or `some (κ₀, newVal)` giving the single affected key and its new weight. -/
@[expose] public noncomputable def atomUpdateEffect {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (A : T.VTreeState K) (u : Database.Update K Voc) (a_idx : Fin Q.atoms.length) :
    Option ((Fin (T.anc (T.owner a_idx)).length → ℕ+) × K) :=
  match ha : Q.atoms[a_idx] with
  | .le _ _ => none
  | .rel _ _ => T.atomUpdateEffectRel hno hqh (A a_idx) u ha

public theorem atomUpdateEffect_eq_rel {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (A : T.VTreeState K) (u : Database.Update K Voc)
    {a_idx : Fin Q.atoms.length} {r : R} {args : Fin (arity r) → Var}
    (ha : Q.atoms[a_idx] = .rel r args) :
    T.atomUpdateEffect hno hqh A u a_idx = T.atomUpdateEffectRel hno hqh (A a_idx) u ha := by
  dsimp only [atomUpdateEffect]; split
  · rename_i hle; rw [ha] at hle; cases hle
  · rename_i r' args' hrel
    have hEq : CQAtom.rel r args = CQAtom.rel r' args' := ha.symm.trans hrel
    cases hEq; rfl

/-- Sequential application of `atomUpdateEffect` across a list of atom indices. -/
@[expose] public noncomputable def applyAtomUpdates {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (A : T.VTreeState K) (u : Database.Update K Voc) :
    List (Fin Q.atoms.length) → T.VTreeState K
  | [] => A
  | a_idx :: rest =>
    let A1 := match T.atomUpdateEffect hno hqh A u a_idx with
      | none => A
      | some (κ₀, newV) => T.singleAtomUpdate A a_idx κ₀ newV
    applyAtomUpdates hno hqh A1 u rest

/-- Exact decomposition theorem: `stateOfDb (db.applyUpdate u)` equals applying
`applyAtomUpdates` over `List.finRange Q.atoms.length` to `stateOfDb db`. -/
public theorem stateOfDb_applyUpdate {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (db : Database K Voc) (u : Database.Update K Voc) :
    T.stateOfDb hno hqh (db.applyUpdate u) =
      T.applyAtomUpdates hno hqh (T.stateOfDb hno hqh db) u (List.finRange Q.atoms.length) := by
  classical
  have hsingle : ∀ (a_idx : Fin Q.atoms.length),
      T.stateOfDb hno hqh (db.applyUpdate u) a_idx =
        match T.atomUpdateEffect hno hqh (T.stateOfDb hno hqh db) u a_idx with
        | none => T.stateOfDb hno hqh db a_idx
        | some (κ₀, newV) => Finsupp.update (T.stateOfDb hno hqh db a_idx) κ₀ newV := by
    intro a_idx
    have hpos_surj : ∀ {r args} (ha : Q.atoms[a_idx] = .rel r args)
        (idx : Fin (T.anc (T.owner a_idx)).length),
        ∃ j : Fin (arity r), T.atomArgPos hno hqh a_idx ha j = idx := by
      intro r args ha idx
      have hv : T.vars[(T.anc (T.owner a_idx))[idx]] ∈ (Q.atoms[a_idx]).vars := by
        rw [T.atom_vars_eq_anc hno hqh a_idx, List.mem_toFinset, List.mem_map]
        exact ⟨(T.anc (T.owner a_idx))[idx], List.getElem_mem idx.isLt, rfl⟩
      rw [ha] at hv
      rcases Finset.mem_image.mp hv with ⟨j, _, hj⟩
      refine ⟨j, Fin.ext ?_⟩
      have h1 := T.atomArgPos_spec hno hqh a_idx ha j
      have hvar : T.vars[(T.anc (T.owner a_idx))[T.atomArgPos hno hqh a_idx ha j]] =
          T.vars[(T.anc (T.owner a_idx))[idx]] := h1.trans hj
      have hnod := (List.Nodup.getElem_inj_iff T.vars_nodup).mp hvar
      exact (List.Nodup.getElem_inj_iff (T.anc_nodup _)).mp (Fin.ext hnod)
    have hpos_eq : ∀ {r args} (ha : Q.atoms[a_idx] = .rel r args) (j₁ j₂ : Fin (arity r)),
        T.atomArgPos hno hqh a_idx ha j₁ = T.atomArgPos hno hqh a_idx ha j₂ ↔
          args j₁ = args j₂ := by
      intro r args ha j₁ j₂
      constructor
      · intro h
        rw [← T.atomArgPos_spec hno hqh a_idx ha j₁, ← T.atomArgPos_spec hno hqh a_idx ha j₂]
        exact congrArg (fun idx => T.vars[(T.anc (T.owner a_idx))[idx]]) h
      · intro h
        have h1 := T.atomArgPos_spec hno hqh a_idx ha j₁
        have h2 := T.atomArgPos_spec hno hqh a_idx ha j₂
        have hnod := (List.Nodup.getElem_inj_iff T.vars_nodup).mp ((h1.trans h).trans h2.symm)
        exact Fin.ext ((List.Nodup.getElem_inj_iff (T.anc_nodup _)).mp (Fin.ext hnod))
    cases ha : Q.atoms[a_idx] with
    | le _ _ =>
      have h : (Q.atoms[a_idx]).isRel = true := hno _ (List.getElem_mem a_idx.isLt)
      rw [ha] at h; simp [CQAtom.isRel_eq] at h
    | rel r args =>
      let pos := T.atomArgPos hno hqh a_idx ha
      have hupd_core : ∀ (r₀ : R) (t₀ : Fin (arity r₀) → ℕ+) (valFn : K → K),
          (∀ κ, (T.stateOfDb hno hqh (db.applyUpdate u) a_idx) κ =
            if hr : r = r₀ then
              if (fun j => κ (pos j)) = (hr ▸ t₀) then
                valFn (T.stateOfDb hno hqh db a_idx κ)
              else T.stateOfDb hno hqh db a_idx κ
            else T.stateOfDb hno hqh db a_idx κ) →
          T.stateOfDb hno hqh (db.applyUpdate u) a_idx =
            (if hr : r = r₀ then
              if TupleMatchesVars (hr ▸ t₀) args then
                let κ₀ : Fin (T.anc (T.owner a_idx)).length → ℕ+ := fun idx =>
                  if h : ∃ j : Fin (arity r), pos j = idx then (hr ▸ t₀) (Classical.choose h) else 1
                Finsupp.update (T.stateOfDb hno hqh db a_idx) κ₀
                  (valFn (T.stateOfDb hno hqh db a_idx κ₀))
              else T.stateOfDb hno hqh db a_idx
            else T.stateOfDb hno hqh db a_idx) := by
        intro r₀ t₀ valFn hpt
        by_cases hr : r = r₀
        · subst hr
          simp only [↓reduceDIte]
          by_cases hmatch : TupleMatchesVars t₀ args
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hmatch)]
            let κ₀ : Fin (T.anc (T.owner a_idx)).length → ℕ+ := fun idx =>
              if h : ∃ j : Fin (arity r), pos j = idx then t₀ (Classical.choose h) else 1
            have hκ₀_spec : (fun j => κ₀ (pos j)) = t₀ := by
              funext j
              have hex : ∃ j' : Fin (arity r), pos j' = pos j := ⟨j, rfl⟩
              simp only [κ₀, hex, ↓reduceDIte]
              exact hmatch _ j ((hpos_eq ha _ j).mp (Classical.choose_spec hex))
            have hiff : ∀ κ, (fun j => κ (pos j)) = t₀ ↔ κ = κ₀ := fun κ => by
              constructor
              · intro heq; funext idx
                rcases hpos_surj ha idx with ⟨j, hj⟩
                have h1 := congrFun heq j
                have h2 := congrFun hκ₀_spec j
                change κ (pos j) = t₀ j at h1
                change κ₀ (pos j) = t₀ j at h2
                rw [show pos j = idx from hj] at h1 h2
                exact h1.trans h2.symm
              · rintro rfl; exact hκ₀_spec
            ext κ
            rw [hpt κ]
            simp only [↓reduceDIte]
            change (if (fun j => κ (pos j)) = t₀ then _ else _) =
              Finsupp.update (T.stateOfDb hno hqh db a_idx) κ₀
                (valFn (T.stateOfDb hno hqh db a_idx κ₀)) κ
            rw [Finsupp.update_apply]
            by_cases hκ : κ = κ₀
            · subst hκ; simp [hκ₀_spec]
            · have hne : (fun j => κ (pos j)) ≠ t₀ := fun h => hκ ((hiff κ).mp h)
              simp [hκ, hne]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hmatch)]
            ext κ
            rw [hpt κ]
            simp only [↓reduceDIte]
            have hne : (fun j => κ (pos j)) ≠ t₀ := by
              intro heq; apply hmatch
              intro j₁ j₂ hargs
              rw [← congrFun heq j₁, ← congrFun heq j₂]
              exact congrArg κ ((hpos_eq ha j₁ j₂).mpr hargs)
            change (if (fun j => κ (pos j)) = t₀ then _ else _) = _
            simp [hne]
        · simp only [hr, ↓reduceDIte]
          ext κ; rw [hpt κ]; simp only [hr, ↓reduceDIte]
      have hr_mem : r ∈ Voc.rels := by
        have hwf := Q.atoms_overVoc _ (List.getElem_mem a_idx.isLt)
        change CQAtom.OverVoc Voc Q.atoms[a_idx] at hwf
        rw [ha] at hwf; exact hwf
      have hstate_val : ∀ (db' : Database K Voc) κ,
          T.stateOfDb hno hqh db' a_idx κ = db'.relVal r hr_mem (fun j => κ (pos j)) := by
        intro db' κ; exact T.stateOfDb_rel_apply hno hqh db' a_idx ha hr_mem κ
      rw [T.atomUpdateEffect_eq_rel hno hqh _ u ha]
      cases u with
      | insert r₀ hr₀ t₀ k =>
        have hres := hupd_core r₀ t₀ (· + k) (fun κ => by
          rw [hstate_val (db.applyUpdate _) κ, hstate_val db κ]
          simp only [Database.applyUpdate_eq]
          by_cases hr : r = r₀
          · subst hr
            simp only [↓reduceDIte, Finsupp.add_apply, Finsupp.single_apply]
            by_cases heq : (fun j => κ (pos j)) = t₀
            · simp only [heq, ↓reduceIte]
            · have heq' : t₀ ≠ (fun j => κ (pos j)) := fun h => heq h.symm
              simp only [heq, heq', ↓reduceIte, add_zero]
          · simp only [hr, ↓reduceDIte])
        rw [hres]; dsimp only [atomUpdateEffectRel]
        by_cases hr : r = r₀
        · subst hr
          simp only [↓reduceDIte]
          by_cases htm : TupleMatchesVars t₀ args
          · simp only [ite_eq_left htm]; ext κ; simp only [Finsupp.update_apply]; rfl
          · simp only [ite_eq_right htm]
        · simp only [hr, ↓reduceDIte]
      | delete r₀ hr₀ t₀ =>
        have hres := hupd_core r₀ t₀ (fun _ => 0) (fun κ => by
          rw [hstate_val (db.applyUpdate _) κ, hstate_val db κ]
          simp only [Database.applyUpdate_eq]
          by_cases hr : r = r₀
          · subst hr
            simp only [↓reduceDIte, Finsupp.erase_apply]
          · simp only [hr, ↓reduceDIte])
        rw [hres]; dsimp only [atomUpdateEffectRel]
        by_cases hr : r = r₀
        · subst hr
          simp only [↓reduceDIte]
          by_cases htm : TupleMatchesVars t₀ args
          · simp only [ite_eq_left htm]; ext κ; simp only [Finsupp.update_apply]; rfl
          · simp only [ite_eq_right htm]
        · simp only [hr, ↓reduceDIte]
  -- Show `applyAtomUpdates` over any nodup list updates exactly the atoms in that list
  have hfold : ∀ (l : List (Fin Q.atoms.length)), l.Nodup →
      ∀ (A : T.VTreeState K) (a_idx : Fin Q.atoms.length),
      (∀ a ∈ l, A a = T.stateOfDb hno hqh db a) →
      T.applyAtomUpdates hno hqh A u l a_idx =
        if a_idx ∈ l then T.stateOfDb hno hqh (db.applyUpdate u) a_idx else A a_idx := by
    intro l
    induction l with
    | nil => intro _ A a_idx _; rfl
    | cons a rest ih =>
      intro hnd A a_idx hA
      rw [List.nodup_cons] at hnd
      dsimp only [applyAtomUpdates]
      have ha_eq : A a = T.stateOfDb hno hqh db a := hA a List.mem_cons_self
      let A1 := match T.atomUpdateEffect hno hqh A u a with
        | none => A
        | some (κ₀, newV) => T.singleAtomUpdate A a κ₀ newV
      have hA1_ne : ∀ b ≠ a, A1 b = A b := fun b hba => by
        dsimp only [A1]
        cases T.atomUpdateEffect hno hqh A u a with
        | none => rfl
        | some p => exact Function.update_of_ne hba _ _
      have hA1_a : A1 a = T.stateOfDb hno hqh (db.applyUpdate u) a := by
        have heff : T.atomUpdateEffect hno hqh A u a =
            T.atomUpdateEffect hno hqh (T.stateOfDb hno hqh db) u a := by
          cases ha : Q.atoms[a] with
          | le _ _ =>
            have h : (Q.atoms[a]).isRel = true := hno _ (List.getElem_mem a.isLt)
            rw [ha] at h; simp [CQAtom.isRel_eq] at h
          | rel r args =>
            rw [T.atomUpdateEffect_eq_rel hno hqh A u ha,
              T.atomUpdateEffect_eq_rel hno hqh (T.stateOfDb hno hqh db) u ha, ha_eq]
        dsimp only [A1]; rw [heff, hsingle a]
        cases T.atomUpdateEffect hno hqh (T.stateOfDb hno hqh db) u a with
        | none => exact ha_eq
        | some p => simp [singleAtomUpdate, ha_eq]
      rw [ih hnd.2 A1 a_idx (fun b hb => by
        rw [hA1_ne b (fun h => hnd.1 (h ▸ hb))]; exact hA b (List.mem_cons_of_mem a hb))]
      by_cases hmem : a_idx ∈ rest
      · have hmem' : a_idx ∈ a :: rest := List.mem_cons_of_mem a hmem
        simp [hmem, hmem']
      · by_cases hae : a_idx = a
        · subst hae; simp [hmem, hA1_a]
        · simp [hmem, hae, hA1_ne a_idx hae]
  funext a_idx
  rw [hfold (List.finRange Q.atoms.length) (List.nodup_finRange _) _ a_idx (fun _ _ => rfl)]
  simp [List.mem_finRange]

public theorem atomProd_eq {K : Type*} [CommSemiring K] (A : T.VTreeState K)
    (u : Option (Fin T.vars.length)) (κ : Fin (T.anc u).length → ℕ+) :
    T.atomProd A u κ =
      ((T.atomsAt u).attach.map fun ⟨a_idx, ha⟩ =>
        A a_idx (fun r => κ (Fin.cast (by rw [T.owner_of_mem_atomsAt ha]) r))).prod := rfl
public theorem boundChildSum_eq {K : Type*} [CommSemiring K] (A : T.VTreeState K)
    {u : Option (Fin T.vars.length)} (c : Fin T.vars.length) (hp : T.parent c = u)
    (pκ : Fin (T.anc u).length → ℕ+) :
    T.boundChildSum A c hp pκ = ∑ᶠ x : ℕ+, T.boundVal A c (T.childTuple c hp pκ x) := rfl
public theorem localW_eq {K : Type*} [CommSemiring K] (A : T.VTreeState K)
    (u : Option (Fin T.vars.length)) (κ : Fin (T.anc u).length → ℕ+) :
    T.localW A u κ = T.atomProd A u κ *
      ((T.boundChildren u).attach.map fun ⟨c, hc⟩ =>
        T.boundChildSum A c (T.parent_of_mem_boundChildren hc) κ).prod := rfl
public theorem isActive_none {K : Type*} [CommSemiring K] (A : T.VTreeState K)
    (κ : Fin (T.anc none).length → ℕ+) : T.isActive A none κ = T.isActiveRoot A := rfl
public theorem isActive_some {K : Type*} [CommSemiring K] (A : T.VTreeState K)
    (i : Fin T.vars.length) (κ : Fin (T.anc (some i)).length → ℕ+) :
    T.isActive A (some i) κ = T.isActiveIdx A i κ := rfl
public theorem activeCount_eq {K : Type*} [CommSemiring K] (A : T.VTreeState K)
    {u : Option (Fin T.vars.length)} (c : Fin T.vars.length) (hp : T.parent c = u)
    (pκ : Fin (T.anc u).length → ℕ+) :
    T.activeCount A c hp pκ = Set.ncard { x : ℕ+ | T.isActiveIdx A c (T.childTuple c hp pκ x) } :=
  rfl
public theorem activeWeight_eq {K : Type*} [CommSemiring K] (A : T.VTreeState K)
    (u : Option (Fin T.vars.length)) (κ : Fin (T.anc u).length → ℕ+) :
    T.activeWeight A u κ =
      @ite _ (T.isActive A u κ) (Classical.propDecidable _) (T.localW A u κ) 0 := rfl
public theorem singleAtomUpdate_eq {K : Type*} [Zero K] (A : T.VTreeState K)
    (a₀ : Fin Q.atoms.length) (κ₀ : Fin (T.anc (T.owner a₀)).length → ℕ+) (v : K) :
    T.singleAtomUpdate A a₀ κ₀ v =
      let _ : DecidableEq K := Classical.decEq K
      Function.update A a₀ (Finsupp.update (A a₀) κ₀ v) := rfl
public theorem atomUpdateEffectRel_insert {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical) {a_idx : Fin Q.atoms.length}
    (val : (Fin (T.anc (T.owner a_idx)).length → ℕ+) →₀ K)
    {r₀ : R} (hr₀ : r₀ ∈ Voc.rels) (t₀ : Fin (arity r₀) → ℕ+) (k : K)
    {r : R} {args : Fin (arity r) → Var} (ha : Q.atoms[a_idx] = .rel r args) :
    T.atomUpdateEffectRel hno hqh val (.insert r₀ hr₀ t₀ k) ha =
      let pos := T.atomArgPos hno hqh a_idx ha
      if hr : r = r₀ then
        let t : Fin (arity r) → ℕ+ := hr ▸ t₀
        @ite _ (TupleMatchesVars t args) (Classical.propDecidable _)
          (let κ₀ : Fin (T.anc (T.owner a_idx)).length → ℕ+ := fun idx =>
            @dite _ (∃ j : Fin (arity r), pos j = idx) (Classical.propDecidable _)
              (fun h => t (Classical.choose h)) (fun _ => 1)
          some (κ₀, val κ₀ + k))
          none
      else none := rfl
public theorem atomUpdateEffectRel_delete {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical) {a_idx : Fin Q.atoms.length}
    (val : (Fin (T.anc (T.owner a_idx)).length → ℕ+) →₀ K)
    {r₀ : R} (hr₀ : r₀ ∈ Voc.rels) (t₀ : Fin (arity r₀) → ℕ+)
    {r : R} {args : Fin (arity r) → Var} (ha : Q.atoms[a_idx] = .rel r args) :
    T.atomUpdateEffectRel hno hqh val (.delete r₀ hr₀ t₀) ha =
      let pos := T.atomArgPos hno hqh a_idx ha
      if hr : r = r₀ then
        let t : Fin (arity r) → ℕ+ := hr ▸ t₀
        @ite _ (TupleMatchesVars t args) (Classical.propDecidable _)
          (let κ₀ : Fin (T.anc (T.owner a_idx)).length → ℕ+ := fun idx =>
            @dite _ (∃ j : Fin (arity r), pos j = idx) (Classical.propDecidable _)
              (fun h => t (Classical.choose h)) (fun _ => 1)
          some (κ₀, 0))
          none
      else none := rfl

end QHVTree

end

end Papers.arxiv_2310_04118
