module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Yolcu and Marijn J. H. Heule,
   "Exponential Separations Using Guarded Extension Variables", lipics-itcs-2023-101, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.101. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_101.Resolution
import Mathlib.Tactic.Linarith

/-!
# Extended Resolution and Scoped Proof Normalization

Extended resolution proofs (Definitions 18–20), soundness, and the WLOG normalization showing
that any extended resolution proof can be normalized without increasing size so that extension
clauses reference only formula variables and previously introduced extension variables (Section 5
of Yolcu and Heule, *Exponential Separations Using Guarded Extension Variables*, LIPIcs ITCS 2023).

## Main definitions

* `ExtStep`, `extCNF`, `extVars`, `IsExtensionSeq`, `IsExtension`: extension clauses and
  sequences (Definitions 18–19).
* `ERProof`, `sizeER`: extended resolution proofs and minimum proof size in `ENat` (Definition 20).
* `IsScopedExtensionSeq`: extension sequences whose clauses reference only `Γ.vars` and earlier
  extension variables.

## Main results

* `ERProof.not_satisfiable`: soundness of extended resolution.
* `exists_scoped_erProof_le`, `exists_min_scoped_erProof`: WLOG normalization of minimum-size
  extended resolution proofs.
-/

public section

namespace Papers.lipics_itcs_2023_101

open Cslib.Logic.PL

/-- A single extension step defining fresh variable `x ↔ p ∧ q` (Definition 18). -/
structure ExtStep (V : Type*) where
  /-- The fresh extension variable. -/
  x : V
  /-- The first literal `p`. -/
  p : Literal V
  /-- The second literal `q`. -/
  q : Literal V
  /-- `x` does not occur in `p`. -/
  x_ne_p : x ≠ p.1
  /-- `x` does not occur in `q`. -/
  x_ne_q : x ≠ q.1
  /-- `p` and `q` are not complementary (so `x ∨ p̄ ∨ q̄` is nontautological). -/
  p_ne_neg_q : p ≠ litNeg q

/-- The first extension clause `x̄ ∨ p`. -/
def ExtStep.clause1 {V : Type*} [DecidableEq V] (s : ExtStep V) : Clause V :=
  Clause.pair (s.x, false) s.p (fun h => s.x_ne_p (congrArg Prod.fst h))

/-- The second extension clause `x̄ ∨ q`. -/
def ExtStep.clause2 {V : Type*} [DecidableEq V] (s : ExtStep V) : Clause V :=
  Clause.pair (s.x, false) s.q (fun h => s.x_ne_q (congrArg Prod.fst h))

/-- The third extension clause `x ∨ p̄ ∨ q̄`. -/
def ExtStep.clause3 {V : Type*} [DecidableEq V] (s : ExtStep V) : Clause V :=
  ⟨{(s.x, true), litNeg s.p, litNeg s.q}, by
    rintro ⟨m, hm, hnm⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm hnm
    rcases hm with rfl | rfl | rfl <;> rcases hnm with h | h | h
    · exact litNeg_ne_self _ h
    · exact s.x_ne_p (congrArg Prod.fst h)
    · exact s.x_ne_q (congrArg Prod.fst h)
    · exact s.x_ne_p (congrArg Prod.fst h).symm
    · exact litNeg_ne_self _ h
    · exact s.p_ne_neg_q (by simpa [litNeg_litNeg] using h)
    · exact s.x_ne_q (congrArg Prod.fst h).symm
    · exact s.p_ne_neg_q (litNeg_eq_iff.1 (by simpa [litNeg_litNeg] using h.symm))
    · exact litNeg_ne_self _ h⟩

@[simp] theorem ExtStep.lits_clause1 {V : Type*} [DecidableEq V] (s : ExtStep V) :
    s.clause1.lits = {(s.x, false), s.p} := by
  simp [ExtStep.clause1]

@[simp] theorem ExtStep.lits_clause2 {V : Type*} [DecidableEq V] (s : ExtStep V) :
    s.clause2.lits = {(s.x, false), s.q} := by
  simp [ExtStep.clause2]

@[simp] theorem ExtStep.lits_clause3 {V : Type*} [DecidableEq V] (s : ExtStep V) :
    s.clause3.lits = {(s.x, true), litNeg s.p, litNeg s.q} := by
  simp [ExtStep.clause3]

/-- The set of extension clauses `{ x̄ ∨ p, x̄ ∨ q, x ∨ p̄ ∨ q̄ }` (Definition 18). -/
def ExtStep.clauses {V : Type*} [DecidableEq V] (s : ExtStep V) : CNF V :=
  {s.clause1, s.clause2, s.clause3}

theorem ExtStep.clauses_eq {V : Type*} [DecidableEq V] (s : ExtStep V) :
    s.clauses = {s.clause1, s.clause2, s.clause3} := by
  simp [ExtStep.clauses]

theorem ExtStep.mem_clauses {V : Type*} [DecidableEq V] {s : ExtStep V} {C : Clause V} :
    C ∈ s.clauses ↔ C = s.clause1 ∨ C = s.clause2 ∨ C = s.clause3 := by
  simp [ExtStep.clauses]

theorem ExtStep.card_clauses_le {V : Type*} [DecidableEq V] (s : ExtStep V) :
    s.clauses.card ≤ 3 := by
  unfold ExtStep.clauses
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (by simp)))

theorem ExtStep.vars_clauses {V : Type*} [DecidableEq V] (s : ExtStep V) :
    s.clauses.vars = {s.x, s.p.1, s.q.1} := by
  ext v
  simp only [ExtStep.clauses, CNF.mem_vars, Finset.mem_insert, Finset.mem_singleton,
    Clause.mem_vars]
  constructor
  · rintro ⟨_, rfl | rfl | rfl, b, hb⟩
    · simp only [ExtStep.lits_clause1, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with h | h
      · exact Or.inl (congrArg Prod.fst h)
      · exact Or.inr (Or.inl (congrArg Prod.fst h))
    · simp only [ExtStep.lits_clause2, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with h | h
      · exact Or.inl (congrArg Prod.fst h)
      · exact Or.inr (Or.inr (congrArg Prod.fst h))
    · simp only [ExtStep.lits_clause3, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with h | h | h
      · exact Or.inl (congrArg Prod.fst h)
      · exact Or.inr (Or.inl (by simpa using congrArg Prod.fst h))
      · exact Or.inr (Or.inr (by simpa using congrArg Prod.fst h))
  · rintro (rfl | rfl | rfl)
    · exact ⟨s.clause1, Or.inl rfl, false, by simp⟩
    · exact ⟨s.clause1, Or.inl rfl, s.p.2, by simp⟩
    · exact ⟨s.clause2, Or.inr (Or.inl rfl), s.q.2, by simp⟩

/-- The union of all extension clause sets in a sequence `seq`. -/
def extCNF {V : Type*} [DecidableEq V] : List (ExtStep V) → CNF V
  | [] => ∅
  | s :: rest => s.clauses ∪ extCNF rest

@[simp] theorem extCNF_nil {V : Type*} [DecidableEq V] :
    extCNF ([] : List (ExtStep V)) = ∅ := by
  simp [extCNF]

@[simp] theorem extCNF_cons {V : Type*} [DecidableEq V] (s : ExtStep V) (rest : List (ExtStep V)) :
    extCNF (s :: rest) = s.clauses ∪ extCNF rest := by
  simp [extCNF]

theorem extCNF_append {V : Type*} [DecidableEq V] (seq₁ seq₂ : List (ExtStep V)) :
    extCNF (seq₁ ++ seq₂) = extCNF seq₁ ∪ extCNF seq₂ := by
  induction seq₁ with
  | nil => simp
  | cons s rest ih => simp [ih, Finset.union_assoc]

/-- The finite set of extension variables introduced by `seq`. -/
def extVars {V : Type*} [DecidableEq V] (seq : List (ExtStep V)) : Finset V :=
  (seq.map ExtStep.x).toFinset

theorem extVars_eq {V : Type*} [DecidableEq V] (seq : List (ExtStep V)) :
    extVars seq = (seq.map ExtStep.x).toFinset := by
  simp [extVars]

@[simp] theorem extVars_nil {V : Type*} [DecidableEq V] :
    extVars ([] : List (ExtStep V)) = ∅ := by
  simp [extVars]

@[simp] theorem extVars_cons {V : Type*} [DecidableEq V] (s : ExtStep V) (rest : List (ExtStep V)) :
    extVars (s :: rest) = insert s.x (extVars rest) := by
  simp [extVars]

theorem mem_extVars {V : Type*} [DecidableEq V] {seq : List (ExtStep V)} {v : V} :
    v ∈ extVars seq ↔ ∃ s ∈ seq, s.x = v := by
  simp [extVars]

/-- Valid sequence of extension steps for `Γ` (Definition 19). -/
inductive IsExtensionSeq {V : Type*} [DecidableEq V] : CNF V → List (ExtStep V) → Prop
  | nil (Γ : CNF V) : IsExtensionSeq Γ []
  | cons {Γ : CNF V} {s : ExtStep V} {rest : List (ExtStep V)}
      (hfresh : s.x ∉ Γ.vars) (hrest : IsExtensionSeq (Γ ∪ s.clauses) rest) :
      IsExtensionSeq Γ (s :: rest)

/-- `Λ` is an extension for `Γ` (Definition 19). -/
def IsExtension {V : Type*} [DecidableEq V] (Γ Λ : CNF V) : Prop :=
  ∃ seq : List (ExtStep V), IsExtensionSeq Γ seq ∧ Λ = extCNF seq

theorem isExtension_iff {V : Type*} [DecidableEq V] {Γ Λ : CNF V} :
    IsExtension Γ Λ ↔ ∃ seq : List (ExtStep V), IsExtensionSeq Γ seq ∧ Λ = extCNF seq := Iff.rfl

/-- An extended resolution proof of `Γ` of size `N` (Definition 20). -/
def ERProof {V : Type*} [DecidableEq V] (Γ : CNF V) (N : ℕ) : Prop :=
  ∃ Λ m, IsExtension Γ Λ ∧ ResProof (Γ ∪ Λ) m ∧ Λ.card + m = N

theorem erProof_iff {V : Type*} [DecidableEq V] {Γ : CNF V} {N : ℕ} :
    ERProof Γ N ↔ ∃ Λ m, IsExtension Γ Λ ∧ ResProof (Γ ∪ Λ) m ∧ Λ.card + m = N := Iff.rfl

/-- Minimum size `size_ER(Γ)` of an extended resolution proof of `Γ` in `ENat` (Section 2.3). -/
noncomputable def sizeER {V : Type*} [DecidableEq V] (Γ : CNF V) : ENat :=
  ⨅ (N : ℕ) (_ : ERProof Γ N), (N : ENat)

theorem sizeER_le_of_erProof {V : Type*} [DecidableEq V] {Γ : CNF V} {N : ℕ}
    (h : ERProof Γ N) : sizeER Γ ≤ N :=
  iInf₂_le N h

theorem IsExtensionSeq.append {V : Type*} [DecidableEq V] {Γ : CNF V}
    {seq₁ seq₂ : List (ExtStep V)}
    (h1 : IsExtensionSeq Γ seq₁) (h2 : IsExtensionSeq (Γ ∪ extCNF seq₁) seq₂) :
    IsExtensionSeq Γ (seq₁ ++ seq₂) := by
  induction h1 with
  | nil => simpa using h2
  | @cons Γ s rest hfresh _ ih =>
    refine .cons hfresh (ih ?_)
    simpa [Finset.union_assoc] using h2

theorem IsExtensionSeq.disjoint_vars {V : Type*} [DecidableEq V] {Γ : CNF V}
    {seq : List (ExtStep V)} (h : IsExtensionSeq Γ seq) :
    Disjoint (extVars seq) Γ.vars := by
  induction h with
  | nil => simp [extVars]
  | @cons Γ s rest hfresh _ ih =>
    rw [extVars, List.map_cons, List.toFinset_cons, Finset.disjoint_insert_left]
    exact ⟨hfresh, Finset.disjoint_of_subset_right (CNF.vars_mono Finset.subset_union_left) ih⟩

theorem IsExtensionSeq.nodup_vars {V : Type*} [DecidableEq V] {Γ : CNF V}
    {seq : List (ExtStep V)} (h : IsExtensionSeq Γ seq) :
    (seq.map ExtStep.x).Nodup := by
  induction h with
  | nil => simp
  | @cons Γ s rest _ hrest ih =>
    refine List.nodup_cons.2 ⟨?_, ih⟩
    intro hmem
    have h1 : s.x ∈ extVars rest := List.mem_toFinset.2 hmem
    have h2 : s.x ∈ (Γ ∪ s.clauses).vars := by
      rw [CNF.vars_union, s.vars_clauses]
      exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    exact Finset.disjoint_left.1 hrest.disjoint_vars h1 h2

/-- Adding a single extension step preserves satisfiability. -/
theorem equisatisfiable_extStep {V : Type*} [DecidableEq V] {Γ : CNF V} {s : ExtStep V}
    (hfresh : s.x ∉ Γ.vars) : CNF.Equisatisfiable Γ (Γ ∪ s.clauses) := by
  rw [CNF.equisatisfiable_iff]
  constructor
  · intro hsat
    obtain ⟨σ, hσ⟩ := CNF.satisfiable_iff.1 hsat
    rw [totalSatisfiesCNF_iff] at hσ
    let val : Bool := (σ s.p.1 == s.p.2) && (σ s.q.1 == s.q.2)
    let σ' : V → Bool := Function.update σ s.x val
    refine CNF.satisfiable_iff.2 ⟨σ', totalSatisfiesCNF_iff.2 fun C hC => ?_⟩
    rw [totalSatisfiesClause_iff]
    rcases Finset.mem_union.1 hC with hC | hC
    · obtain ⟨⟨v, b⟩, hl, hs⟩ := totalSatisfiesClause_iff.1 (hσ C hC)
      have hv : v ≠ s.x := fun he => hfresh (he ▸ CNF.mem_vars.2 ⟨C, hC, Clause.mem_vars.2 ⟨b, hl⟩⟩)
      exact ⟨(v, b), hl, by simpa [σ', Function.update_of_ne hv] using hs⟩
    · have hp' : σ' s.p.1 = σ s.p.1 := Function.update_of_ne s.x_ne_p.symm _ _
      have hq' : σ' s.q.1 = σ s.q.1 := Function.update_of_ne s.x_ne_q.symm _ _
      have hx' : σ' s.x = val := Function.update_self s.x val σ
      simp only [ExtStep.clauses, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl | rfl
      · by_cases hp : σ s.p.1 = s.p.2
        · exact ⟨s.p, by simp, by simp [hp', hp]⟩
        · exact ⟨(s.x, false), by simp, by simp [hx', val, hp]⟩
      · by_cases hq : σ s.q.1 = s.q.2
        · exact ⟨s.q, by simp, by simp [hq', hq]⟩
        · exact ⟨(s.x, false), by simp, by simp [hx', val, hq]⟩
      · by_cases hp : σ s.p.1 = s.p.2
        · by_cases hq : σ s.q.1 = s.q.2
          · exact ⟨(s.x, true), by simp, by simp [hx', val, hp, hq]⟩
          · refine ⟨litNeg s.q, by simp, ?_⟩
            simp only [litNeg_fst, litNeg_snd, hq']
            cases h1 : σ s.q.1 <;> cases h2 : s.q.2 <;> simp [h1, h2] at hq ⊢
        · refine ⟨litNeg s.p, by simp, ?_⟩
          simp only [litNeg_fst, litNeg_snd, hp']
          cases h1 : σ s.p.1 <;> cases h2 : s.p.2 <;> simp [h1, h2] at hp ⊢
  · exact CNF.satisfiable_mono Finset.subset_union_left

theorem IsExtensionSeq.equisatisfiable {V : Type*} [DecidableEq V] {Γ : CNF V}
    {seq : List (ExtStep V)} (h : IsExtensionSeq Γ seq) :
    CNF.Equisatisfiable Γ (Γ ∪ extCNF seq) := by
  induction h with
  | nil => simp [CNF.equisatisfiable_iff]
  | @cons Γ s rest hfresh _ ih =>
    rw [CNF.equisatisfiable_iff]
    calc CNF.Satisfiable Γ ↔ CNF.Satisfiable (Γ ∪ s.clauses) :=
            CNF.equisatisfiable_iff.1 (equisatisfiable_extStep hfresh)
      _ ↔ CNF.Satisfiable ((Γ ∪ s.clauses) ∪ extCNF rest) := CNF.equisatisfiable_iff.1 ih
      _ ↔ CNF.Satisfiable (Γ ∪ (s.clauses ∪ extCNF rest)) := by rw [Finset.union_assoc]

/-- Soundness of extended resolution. -/
theorem ERProof.not_satisfiable {V : Type*} [DecidableEq V] {Γ : CNF V} {N : ℕ}
    (h : ERProof Γ N) : ¬ CNF.Satisfiable Γ := by
  obtain ⟨Λ, m, ⟨seq, hseq, rfl⟩, hres, -⟩ := h
  intro hsat
  exact hres.not_satisfiable ((CNF.equisatisfiable_iff.1 hseq.equisatisfiable).1 hsat)

theorem sizeER_eq_top_of_satisfiable {V : Type*} [DecidableEq V] {Γ : CNF V}
    (h : CNF.Satisfiable Γ) : sizeER Γ = ⊤ := by
  simp only [sizeER, iInf_eq_top]
  intro N hN
  exact absurd h hN.not_satisfiable

theorem sizeER_le_sizeRes {V : Type*} [DecidableEq V] (Γ : CNF V) : sizeER Γ ≤ sizeRes Γ := by
  by_cases htop : sizeRes Γ = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨N, hNeq, hN⟩ := exists_resProof_of_sizeRes_lt_top (lt_top_iff_ne_top.2 htop)
    rw [← hNeq]
    exact sizeER_le_of_erProof ⟨∅, N, ⟨[], .nil Γ, rfl⟩, by simpa using hN, by simp⟩

/-- Well-scoped extension sequence: each step `s` only references literals over `Γ.vars`
and previously introduced extension variables (Section 5, WLOG assumption). -/
inductive IsScopedExtensionSeq {V : Type*} [DecidableEq V] : CNF V → List (ExtStep V) → Prop
  | nil (Γ : CNF V) : IsScopedExtensionSeq Γ []
  | cons {Γ : CNF V} {s : ExtStep V} {rest : List (ExtStep V)}
      (hfresh : s.x ∉ Γ.vars) (hp : s.p.1 ∈ Γ.vars) (hq : s.q.1 ∈ Γ.vars)
      (hrest : IsScopedExtensionSeq (Γ ∪ s.clauses) rest) :
      IsScopedExtensionSeq Γ (s :: rest)

theorem IsScopedExtensionSeq.toIsExtensionSeq {V : Type*} [DecidableEq V] {Γ : CNF V}
    {seq : List (ExtStep V)} (h : IsScopedExtensionSeq Γ seq) : IsExtensionSeq Γ seq := by
  induction h with
  | nil => exact .nil _
  | cons hf _ _ _ ih => exact .cons hf ih

theorem IsScopedExtensionSeq.vars_eq {V : Type*} [DecidableEq V] {Γ : CNF V}
    {seq : List (ExtStep V)} (h : IsScopedExtensionSeq Γ seq) :
    (Γ ∪ extCNF seq).vars = Γ.vars ∪ extVars seq := by
  induction h with
  | nil => simp [extVars]
  | @cons Γ s rest _ hp hq _ ih =>
    rw [extCNF_cons, ← Finset.union_assoc, ih, CNF.vars_union, s.vars_clauses]
    ext v
    simp only [extVars, List.map_cons, List.toFinset_cons, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ((hΓ | rfl | rfl | rfl) | hr)
      · exact Or.inl hΓ
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hp
      · exact Or.inl hq
      · exact Or.inr (Or.inr hr)
    · rintro (hΓ | rfl | hr)
      · exact Or.inl (Or.inl hΓ)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr hr

/-- Helper: `IsExtensionSeq` is antimonotone in the variable set of the base CNF. -/
private theorem isExtensionSeq_of_vars_subset {V : Type*} [DecidableEq V] {A B : CNF V}
    {seq : List (ExtStep V)} (hsub : B.vars ⊆ A.vars) (h : IsExtensionSeq A seq) :
    IsExtensionSeq B seq := by
  induction h generalizing B with
  | nil => exact .nil B
  | @cons Δ t tl htf _ iht =>
    refine .cons (fun h => htf (hsub h)) (iht ?_)
    rw [CNF.vars_union, CNF.vars_union]
    exact Finset.union_subset_union hsub Finset.Subset.rfl

/-- Helper: `s.clauses` is disjoint from `extCNF rest` whenever
`IsExtensionSeq (Γ ∪ s.clauses) rest`. -/
theorem disjoint_extStep_clauses_extCNF {V : Type*} [DecidableEq V] {Γ : CNF V}
    {s : ExtStep V} {rest : List (ExtStep V)} (hrest : IsExtensionSeq (Γ ∪ s.clauses) rest) :
    Disjoint s.clauses (extCNF rest) := by
  refine Finset.disjoint_left.2 fun C hC hCr => ?_
  have hC_vars : C.vars ⊆ (Γ ∪ s.clauses).vars := fun v hv =>
    CNF.mem_vars.2 ⟨C, Finset.mem_union_right _ hC, hv⟩
  revert hCr hC_vars
  generalize Γ ∪ s.clauses = A at hrest
  induction hrest with
  | nil => simp
  | @cons Δ t tl htf _ iht =>
    intro hmem hC_vars
    rcases Finset.mem_union.1 hmem with ht | htl
    · have htx : t.x ∈ C.vars := by
        simp only [ExtStep.clauses, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact Clause.mem_vars.2 ⟨false, by simp⟩
        · exact Clause.mem_vars.2 ⟨false, by simp⟩
        · exact Clause.mem_vars.2 ⟨true, by simp⟩
      exact htf (hC_vars htx)
    · exact iht htl (hC_vars.trans (CNF.vars_mono Finset.subset_union_left))

/-- Helper: if `α'` satisfies `s.q` and leaves `s.x`, `s.p.1` unassigned, restricting `s.clauses`
yields `s'.clauses` for the duplicate-literal step `s' = ⟨s.x, s.p, s.p, ...⟩`. -/
private theorem restrict_extStep_of_sat_right {V : Type*} [DecidableEq V] {s : ExtStep V}
    {α' : PartialAssign V} (hx : α' s.x = none) (hp : α' s.p.1 = none)
    (hq : α'.SatisfiesLit s.q) :
    let s' : ExtStep V := ⟨s.x, s.p, s.p, s.x_ne_p, s.x_ne_p, (litNeg_ne_self _).symm⟩
    CNF.restrict α' s.clauses = s'.clauses ∧ s'.clauses.card ≤ s.clauses.card := by
  intro s'
  have h1_ns : ¬ α'.SatisfiesClause s.clause1 := by
    rw [PartialAssign.satisfiesClause_iff]
    rintro ⟨l, hl, hs⟩
    rw [PartialAssign.satisfiesLit_iff] at hs
    simp only [ExtStep.lits_clause1, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> simp [hx, hp] at hs
  have h1_eq : s.clause1.restrict α' = s'.clause1 := by
    ext l
    simp only [Clause.lits_restrict, LitSet.mem_restrict, ExtStep.lits_clause1, Finset.mem_insert,
      Finset.mem_singleton, s']
    constructor
    · exact And.left
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by rw [PartialAssign.falsifiesLit_iff]; simp [hx]⟩
      · exact ⟨Or.inr rfl, by rw [PartialAssign.falsifiesLit_iff]; simp [hp]⟩
  have h2_sat : α'.SatisfiesClause s.clause2 :=
    PartialAssign.satisfiesClause_iff.2 ⟨s.q, by simp, hq⟩
  have h3_ns : ¬ α'.SatisfiesClause s.clause3 := by
    rw [PartialAssign.satisfiesClause_iff]
    rintro ⟨l, hl, hs⟩
    rw [PartialAssign.satisfiesLit_iff] at hs
    simp only [ExtStep.lits_clause3, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · simp [hx] at hs
    · simp [hp] at hs
    · simp only [litNeg_fst, litNeg_snd] at hs
      rw [PartialAssign.satisfiesLit_iff.1 hq] at hs
      simp only [Option.some.injEq] at hs
      cases hq2 : s.q.2 <;> simp [hq2] at hs
  have h3_eq : s.clause3.restrict α' = s'.clause3 := by
    ext l
    simp only [Clause.lits_restrict, LitSet.mem_restrict, ExtStep.lits_clause3, Finset.mem_insert,
      Finset.mem_singleton, s']
    constructor
    · rintro ⟨rfl | rfl | rfl, hnf⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd (PartialAssign.falsifiesLit_litNeg.2 hq) hnf
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, by rw [PartialAssign.falsifiesLit_iff]; simp [hx]⟩
      · exact ⟨Or.inr (Or.inl rfl), by rw [PartialAssign.falsifiesLit_iff]; simp [hp]⟩
      · exact ⟨Or.inr (Or.inl rfl), by rw [PartialAssign.falsifiesLit_iff]; simp [hp]⟩
  have hs'_eq : s'.clauses = {s'.clause1, s'.clause3} := by
    ext C
    simp [ExtStep.clauses, ExtStep.clause1, ExtStep.clause2, s']
  constructor
  · ext C
    rw [hs'_eq]
    simp only [CNF.mem_restrict, ExtStep.clauses, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨D, rfl | rfl | rfl, hns, rfl⟩
      · exact Or.inl h1_eq
      · exact absurd h2_sat hns
      · exact Or.inr h3_eq
    · rintro (rfl | rfl)
      · exact ⟨s.clause1, Or.inl rfl, h1_ns, h1_eq⟩
      · exact ⟨s.clause3, Or.inr (Or.inr rfl), h3_ns, h3_eq⟩
  · have hne13 : s.clause1 ≠ s.clause3 := fun h => by
      have hm : (s.x, true) ∈ s.clause1.lits := h ▸ by simp
      simp only [ExtStep.lits_clause1, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Bool.true_eq_false, and_false, false_or] at hm
      exact s.x_ne_p (congrArg Prod.fst hm)
    rw [hs'_eq]
    have hcard_le : ({s'.clause1, s'.clause3} : CNF V).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    have hsub : ({s.clause1, s.clause3} : CNF V) ⊆ s.clauses := by
      intro C hC
      simp only [ExtStep.clauses, Finset.mem_insert, Finset.mem_singleton] at hC ⊢
      rcases hC with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
    have h2 : 2 ≤ s.clauses.card := by
      simpa [Finset.card_pair hne13] using Finset.card_le_card hsub
    exact hcard_le.trans h2

/-- Symmetric version when `α'` satisfies `s.p` and leaves `s.x`, `s.q.1` unassigned. -/
private theorem restrict_extStep_of_sat_left {V : Type*} [DecidableEq V] {s : ExtStep V}
    {α' : PartialAssign V} (hx : α' s.x = none) (hq : α' s.q.1 = none)
    (hp : α'.SatisfiesLit s.p) :
    let s' : ExtStep V := ⟨s.x, s.q, s.q, s.x_ne_q, s.x_ne_q, (litNeg_ne_self _).symm⟩
    CNF.restrict α' s.clauses = s'.clauses ∧ s'.clauses.card ≤ s.clauses.card := by
  let sSwap : ExtStep V :=
    ⟨s.x, s.q, s.p, s.x_ne_q, s.x_ne_p, fun h => s.p_ne_neg_q (litNeg_eq_iff.1 h.symm)⟩
  have hclauses : sSwap.clauses = s.clauses := by
    ext C
    simp only [ExtStep.clauses, Finset.mem_insert, Finset.mem_singleton]
    have h1 : sSwap.clause1 = s.clause2 := rfl
    have h2 : sSwap.clause2 = s.clause1 := rfl
    have h3 : sSwap.clause3 = s.clause3 := by
      ext l; simp [sSwap]; tauto
    rw [h1, h2, h3]; tauto
  have h := restrict_extStep_of_sat_right (s := sSwap) hx hq hp
  simpa [hclauses, sSwap] using h

/-- Helper: when `α'` sets `s.x` to `false` and falsifies `s.p` or `s.q`, `s.clauses|_α' = ∅`. -/
private theorem restrict_extStep_eq_empty_of_false {V : Type*} [DecidableEq V] {s : ExtStep V}
    {α' : PartialAssign V} (hx : α' s.x = some false)
    (hf : α'.FalsifiesLit s.p ∨ α'.FalsifiesLit s.q) : CNF.restrict α' s.clauses = ∅ := by
  ext C
  simp only [CNF.mem_restrict, ExtStep.clauses, Finset.mem_insert, Finset.mem_singleton,
    Finset.notMem_empty, iff_false, not_exists, not_and]
  rintro D (rfl | rfl | rfl) hns _
  · exact hns (PartialAssign.satisfiesClause_iff.2
      ⟨(s.x, false), by simp, PartialAssign.satisfiesLit_iff.2 hx⟩)
  · exact hns (PartialAssign.satisfiesClause_iff.2
      ⟨(s.x, false), by simp, PartialAssign.satisfiesLit_iff.2 hx⟩)
  · rcases hf with hfp | hfq
    · exact hns (PartialAssign.satisfiesClause_iff.2
        ⟨litNeg s.p, by simp, PartialAssign.satisfiesLit_litNeg.2 hfp⟩)
    · exact hns (PartialAssign.satisfiesClause_iff.2
        ⟨litNeg s.q, by simp, PartialAssign.satisfiesLit_litNeg.2 hfq⟩)

/-- Helper: when `α'` sets `s.x` to `true` and satisfies both `s.p` and `s.q`,
`s.clauses|_α' = ∅`. -/
private theorem restrict_extStep_eq_empty_of_true {V : Type*} [DecidableEq V] {s : ExtStep V}
    {α' : PartialAssign V} (hx : α' s.x = some true)
    (hp : α'.SatisfiesLit s.p) (hq : α'.SatisfiesLit s.q) : CNF.restrict α' s.clauses = ∅ := by
  ext C
  simp only [CNF.mem_restrict, ExtStep.clauses, Finset.mem_insert, Finset.mem_singleton,
    Finset.notMem_empty, iff_false, not_exists, not_and]
  rintro D (rfl | rfl | rfl) hns _
  · exact hns (PartialAssign.satisfiesClause_iff.2 ⟨s.p, by simp, hp⟩)
  · exact hns (PartialAssign.satisfiesClause_iff.2 ⟨s.q, by simp, hq⟩)
  · exact hns (PartialAssign.satisfiesClause_iff.2
      ⟨(s.x, true), by simp, PartialAssign.satisfiesLit_iff.2 hx⟩)

/-- Propagate a partial assignment `α` through an extension sequence to obtain a scoped sequence. -/
private theorem normalize_extensionSeq {V : Type*} [DecidableEq V] :
    ∀ (seq : List (ExtStep V)) (Γ : CNF V) (α : PartialAssign V),
      IsExtensionSeq Γ seq →
      (∀ v ∈ Γ.vars, α v = none) →
      (∀ v ∈ extVars seq, α v = none) →
      (∀ v, v ∉ Γ.vars → v ∉ extVars seq → α v ≠ none) →
      ∃ (seq' : List (ExtStep V)) (α' : PartialAssign V),
        IsScopedExtensionSeq Γ seq' ∧
        α'.Extends α ∧
        (∀ v ∈ Γ.vars, α' v = none) ∧
        CNF.restrict α' (Γ ∪ extCNF seq) = Γ ∪ extCNF seq' ∧
        (extCNF seq').card ≤ (extCNF seq).card := by
  intro seq
  induction seq with
  | nil =>
    intro Γ α _ hΓ _ _
    refine ⟨[], α, .nil Γ, α.extends_refl, hΓ, ?_, le_rfl⟩
    simpa using CNF.restrict_eq_self_of_eq_none hΓ
  | cons s rest ih =>
    intro Γ α hseq hΓ hvars hall
    cases hseq with
    | cons hfresh hrest =>
      have hsx_none : α s.x = none := hvars s.x (by simp [extVars])
      have hrest_vars : ∀ v ∈ extVars rest, α v = none := fun v hv =>
        hvars v (by
          simp only [extVars, List.map_cons, List.toFinset_cons, Finset.mem_insert]
          exact Or.inr hv)
      have hsx_not_rest : s.x ∉ extVars rest := fun h =>
        Finset.disjoint_left.1 hrest.disjoint_vars h (by
          rw [CNF.vars_union, s.vars_clauses]
          exact Finset.mem_union_right _ (Finset.mem_insert_self _ _))
      have hp_not_rest : s.p.1 ∉ extVars rest := fun h =>
        Finset.disjoint_left.1 hrest.disjoint_vars h (by
          rw [CNF.vars_union, s.vars_clauses]
          exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      have hq_not_rest : s.q.1 ∉ extVars rest := fun h =>
        Finset.disjoint_left.1 hrest.disjoint_vars h (by
          rw [CNF.vars_union, s.vars_clauses]
          exact Finset.mem_union_right _
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
      have hcard_split : (s.clauses ∪ extCNF rest).card = s.clauses.card + (extCNF rest).card :=
        Finset.card_union_of_disjoint (disjoint_extStep_clauses_extCNF hrest)
      have dropStep : ∀ (b : Bool),
          (∀ α' : PartialAssign V, α'.Extends (Function.update α s.x (some b)) →
            CNF.restrict α' s.clauses = ∅) →
          ∃ (seq' : List (ExtStep V)) (α' : PartialAssign V),
            IsScopedExtensionSeq Γ seq' ∧ α'.Extends α ∧ (∀ v ∈ Γ.vars, α' v = none) ∧
            CNF.restrict α' (Γ ∪ extCNF (s :: rest)) = Γ ∪ extCNF seq' ∧
            (extCNF seq').card ≤ (extCNF (s :: rest)).card := by
        intro b hdrop
        let α₁ : PartialAssign V := Function.update α s.x (some b)
        have hα₁_ext : α₁.Extends α :=
          PartialAssign.extends_iff.2 fun v c hv => by
            have hne : v ≠ s.x := fun he => by rw [he, hsx_none] at hv; simp at hv
            simp [α₁, Function.update_of_ne hne, hv]
        have hΓ₁ : ∀ v ∈ Γ.vars, α₁ v = none := fun v hv => by
          have hne : v ≠ s.x := fun he => hfresh (he ▸ hv)
          simp [α₁, Function.update_of_ne hne, hΓ v hv]
        have hrv₁ : ∀ v ∈ extVars rest, α₁ v = none := fun v hv => by
          have hne : v ≠ s.x := fun he => hsx_not_rest (he ▸ hv)
          simp [α₁, Function.update_of_ne hne, hrest_vars v hv]
        have hall₁ : ∀ v, v ∉ Γ.vars → v ∉ extVars rest → α₁ v ≠ none := by
          intro v hv1 hv2
          by_cases hvx : v = s.x
          · subst hvx; simp [α₁]
          · simp only [α₁, Function.update_of_ne hvx]
            exact hall v hv1 (by
              simp only [extVars, List.map_cons, List.toFinset_cons, Finset.mem_insert, not_or]
              exact ⟨hvx, hv2⟩)
        have hrest_Γ : IsExtensionSeq Γ rest :=
          isExtensionSeq_of_vars_subset (CNF.vars_mono Finset.subset_union_left) hrest
        obtain ⟨seq', α', hsc, hα'_ext, hΓ'α, hres, hcard'⟩ :=
          ih Γ α₁ hrest_Γ hΓ₁ hrv₁ hall₁
        refine ⟨seq', α', hsc, PartialAssign.extends_trans hα'_ext hα₁_ext, hΓ'α, ?_, ?_⟩
        · rw [extCNF_cons, CNF.restrict_union, CNF.restrict_union, hdrop α' hα'_ext,
            Finset.empty_union, ← CNF.restrict_union, hres]
        · rw [extCNF_cons, hcard_split]; omega
      cases hαp : α s.p.1 with
      | none =>
        have hp_in_Γ : s.p.1 ∈ Γ.vars := by
          by_contra hpno
          exact hall s.p.1 hpno (by
            simp only [extVars, List.map_cons, List.toFinset_cons, Finset.mem_insert, not_or]
            exact ⟨s.x_ne_p.symm, hp_not_rest⟩) hαp
        cases hαq : α s.q.1 with
        | none =>
          have hq_in_Γ : s.q.1 ∈ Γ.vars := by
            by_contra hqno
            exact hall s.q.1 hqno (by
              simp only [extVars, List.map_cons, List.toFinset_cons, Finset.mem_insert, not_or]
              exact ⟨s.x_ne_q.symm, hq_not_rest⟩) hαq
          have hΓ' : ∀ v ∈ (Γ ∪ s.clauses).vars, α v = none := by
            intro v hv
            rw [CNF.vars_union, s.vars_clauses] at hv
            rcases Finset.mem_union.1 hv with h1 | h2
            · exact hΓ v h1
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
              rcases h2 with rfl | rfl | rfl
              exacts [hsx_none, hαp, hαq]
          have hall' : ∀ v, v ∉ (Γ ∪ s.clauses).vars → v ∉ extVars rest → α v ≠ none := by
            intro v hv1 hv2
            refine hall v (fun h => hv1 (CNF.vars_mono Finset.subset_union_left h)) ?_
            simp only [extVars, List.map_cons, List.toFinset_cons, Finset.mem_insert, not_or]
            refine ⟨fun he => hv1 ?_, hv2⟩
            rw [CNF.vars_union, s.vars_clauses, he]
            exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
          obtain ⟨rest', α', hsc, hα'_ext, hΓ'α, hres, hcard'⟩ :=
            ih (Γ ∪ s.clauses) α hrest hΓ' hrest_vars hall'
          refine ⟨s :: rest', α', .cons hfresh hp_in_Γ hq_in_Γ hsc, hα'_ext,
            fun v hv => hΓ'α v (CNF.vars_mono Finset.subset_union_left hv), ?_, ?_⟩
          · rw [extCNF_cons, ← Finset.union_assoc, hres, extCNF_cons, Finset.union_assoc]
          · rw [extCNF_cons, extCNF_cons, hcard_split]
            exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left hcard' _)
        | some bq =>
          by_cases hbq : bq = s.q.2
          · let s' : ExtStep V := ⟨s.x, s.p, s.p, s.x_ne_p, s.x_ne_p, (litNeg_ne_self _).symm⟩
            have hsub_v : (Γ ∪ s'.clauses).vars ⊆ (Γ ∪ s.clauses).vars := by
              rw [CNF.vars_union, CNF.vars_union, s'.vars_clauses, s.vars_clauses]
              intro v hv
              rcases Finset.mem_union.1 hv with h | h
              · exact Finset.mem_union_left _ h
              · simp only [Finset.mem_insert, Finset.mem_singleton] at h
                rcases h with rfl | rfl | rfl
                · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
                · exact Finset.mem_union_right _
                    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                · exact Finset.mem_union_right _
                    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            have hrest' : IsExtensionSeq (Γ ∪ s'.clauses) rest :=
              isExtensionSeq_of_vars_subset hsub_v hrest
            have hΓ' : ∀ v ∈ (Γ ∪ s'.clauses).vars, α v = none := by
              intro v hv
              rw [CNF.vars_union, s'.vars_clauses] at hv
              rcases Finset.mem_union.1 hv with h1 | h2
              · exact hΓ v h1
              · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
                rcases h2 with rfl | rfl | rfl
                exacts [hsx_none, hαp, hαp]
            have hall' : ∀ v, v ∉ (Γ ∪ s'.clauses).vars → v ∉ extVars rest → α v ≠ none := by
              intro v hv1 hv2
              refine hall v (fun h => hv1 (CNF.vars_mono Finset.subset_union_left h)) ?_
              simp only [extVars, List.map_cons, List.toFinset_cons, Finset.mem_insert, not_or]
              refine ⟨fun he => hv1 ?_, hv2⟩
              rw [CNF.vars_union, s'.vars_clauses, he]
              exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
            obtain ⟨rest', α', hsc, hα'_ext, hΓ'α, hres, hcard'⟩ :=
              ih (Γ ∪ s'.clauses) α hrest' hΓ' hrest_vars hall'
            have hα'x : α' s.x = none := hΓ'α s.x (by
              rw [CNF.vars_union, s'.vars_clauses]
              exact Finset.mem_union_right _ (Finset.mem_insert_self _ _))
            have hα'p : α' s.p.1 = none :=
              hΓ'α s.p.1 (CNF.vars_mono Finset.subset_union_left hp_in_Γ)
            have hα'q : α'.SatisfiesLit s.q :=
              PartialAssign.satisfiesLit_iff.2 (PartialAssign.extends_iff.1 hα'_ext s.q.1 s.q.2
                (hbq ▸ hαq))
            obtain ⟨hsres, hscard⟩ := restrict_extStep_of_sat_right hα'x hα'p hα'q
            refine ⟨s' :: rest', α', .cons hfresh hp_in_Γ hp_in_Γ hsc, hα'_ext,
              fun v hv => hΓ'α v (CNF.vars_mono Finset.subset_union_left hv), ?_, ?_⟩
            · have hs'_eq : CNF.restrict α' s'.clauses = s'.clauses :=
                CNF.restrict_eq_self_of_eq_none fun v hv =>
                  hΓ'α v (CNF.vars_mono Finset.subset_union_right hv)
              rw [extCNF_cons, CNF.restrict_union, CNF.restrict_union, hsres, ← hs'_eq,
                ← CNF.restrict_union, ← CNF.restrict_union, ← Finset.union_assoc, hres,
                extCNF_cons, Finset.union_assoc]
            · rw [extCNF_cons, extCNF_cons, hcard_split]
              exact (Finset.card_union_le _ _).trans (Nat.add_le_add hscard hcard')
          · have hnbq : bq = !s.q.2 := by
              cases bq <;> cases hq2 : s.q.2 <;> simp [hq2] at hbq ⊢
            exact dropStep false fun α' hα' =>
              restrict_extStep_eq_empty_of_false
                (PartialAssign.extends_iff.1 hα' s.x false (by simp))
                (Or.inr (PartialAssign.falsifiesLit_iff.2
                  (PartialAssign.extends_iff.1 hα' s.q.1 (!s.q.2) (by
                    rw [Function.update_of_ne s.x_ne_q.symm, hαq, hnbq]))))
      | some bp =>
        by_cases hbp : bp = s.p.2
        · cases hαq : α s.q.1 with
          | none =>
            have hq_in_Γ : s.q.1 ∈ Γ.vars := by
              by_contra hqno
              exact hall s.q.1 hqno (by
                simp only [extVars, List.map_cons, List.toFinset_cons, Finset.mem_insert, not_or]
                exact ⟨s.x_ne_q.symm, hq_not_rest⟩) hαq
            let s' : ExtStep V := ⟨s.x, s.q, s.q, s.x_ne_q, s.x_ne_q, (litNeg_ne_self _).symm⟩
            have hsub_v : (Γ ∪ s'.clauses).vars ⊆ (Γ ∪ s.clauses).vars := by
              rw [CNF.vars_union, CNF.vars_union, s'.vars_clauses, s.vars_clauses]
              intro v hv
              rcases Finset.mem_union.1 hv with h | h
              · exact Finset.mem_union_left _ h
              · simp only [Finset.mem_insert, Finset.mem_singleton] at h
                rcases h with rfl | rfl | rfl
                · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
                · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
                · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            have hrest' : IsExtensionSeq (Γ ∪ s'.clauses) rest :=
              isExtensionSeq_of_vars_subset hsub_v hrest
            have hΓ' : ∀ v ∈ (Γ ∪ s'.clauses).vars, α v = none := by
              intro v hv
              rw [CNF.vars_union, s'.vars_clauses] at hv
              rcases Finset.mem_union.1 hv with h1 | h2
              · exact hΓ v h1
              · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
                rcases h2 with rfl | rfl | rfl
                exacts [hsx_none, hαq, hαq]
            have hall' : ∀ v, v ∉ (Γ ∪ s'.clauses).vars → v ∉ extVars rest → α v ≠ none := by
              intro v hv1 hv2
              refine hall v (fun h => hv1 (CNF.vars_mono Finset.subset_union_left h)) ?_
              simp only [extVars, List.map_cons, List.toFinset_cons, Finset.mem_insert, not_or]
              refine ⟨fun he => hv1 ?_, hv2⟩
              rw [CNF.vars_union, s'.vars_clauses, he]
              exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
            obtain ⟨rest', α', hsc, hα'_ext, hΓ'α, hres, hcard'⟩ :=
              ih (Γ ∪ s'.clauses) α hrest' hΓ' hrest_vars hall'
            have hα'x : α' s.x = none := hΓ'α s.x (by
              rw [CNF.vars_union, s'.vars_clauses]
              exact Finset.mem_union_right _ (Finset.mem_insert_self _ _))
            have hα'q : α' s.q.1 = none :=
              hΓ'α s.q.1 (CNF.vars_mono Finset.subset_union_left hq_in_Γ)
            have hα'p : α'.SatisfiesLit s.p :=
              PartialAssign.satisfiesLit_iff.2 (PartialAssign.extends_iff.1 hα'_ext s.p.1 s.p.2
                (hbp ▸ hαp))
            obtain ⟨hsres, hscard⟩ := restrict_extStep_of_sat_left hα'x hα'q hα'p
            refine ⟨s' :: rest', α', .cons hfresh hq_in_Γ hq_in_Γ hsc, hα'_ext,
              fun v hv => hΓ'α v (CNF.vars_mono Finset.subset_union_left hv), ?_, ?_⟩
            · have hs'_eq : CNF.restrict α' s'.clauses = s'.clauses :=
                CNF.restrict_eq_self_of_eq_none fun v hv =>
                  hΓ'α v (CNF.vars_mono Finset.subset_union_right hv)
              rw [extCNF_cons, CNF.restrict_union, CNF.restrict_union, hsres, ← hs'_eq,
                ← CNF.restrict_union, ← CNF.restrict_union, ← Finset.union_assoc, hres,
                extCNF_cons, Finset.union_assoc]
            · rw [extCNF_cons, extCNF_cons, hcard_split]
              exact (Finset.card_union_le _ _).trans (Nat.add_le_add hscard hcard')
          | some bq =>
            by_cases hbq : bq = s.q.2
            · exact dropStep true fun α' hα' =>
                restrict_extStep_eq_empty_of_true
                  (PartialAssign.extends_iff.1 hα' s.x true (by simp))
                  (PartialAssign.satisfiesLit_iff.2
                    (PartialAssign.extends_iff.1 hα' s.p.1 s.p.2
                      (by rw [Function.update_of_ne s.x_ne_p.symm, hαp, hbp])))
                  (PartialAssign.satisfiesLit_iff.2
                    (PartialAssign.extends_iff.1 hα' s.q.1 s.q.2
                      (by rw [Function.update_of_ne s.x_ne_q.symm, hαq, hbq])))
            · have hnbq : bq = !s.q.2 := by
                cases bq <;> cases hq2 : s.q.2 <;> simp [hq2] at hbq ⊢
              exact dropStep false fun α' hα' =>
                restrict_extStep_eq_empty_of_false
                  (PartialAssign.extends_iff.1 hα' s.x false (by simp))
                  (Or.inr (PartialAssign.falsifiesLit_iff.2
                    (PartialAssign.extends_iff.1 hα' s.q.1 (!s.q.2) (by
                      rw [Function.update_of_ne s.x_ne_q.symm, hαq, hnbq]))))
        · have hnbp : bp = !s.p.2 := by
            cases bp <;> cases hp2 : s.p.2 <;> simp [hp2] at hbp ⊢
          exact dropStep false fun α' hα' =>
            restrict_extStep_eq_empty_of_false
              (PartialAssign.extends_iff.1 hα' s.x false (by simp))
              (Or.inl (PartialAssign.falsifiesLit_iff.2
                (PartialAssign.extends_iff.1 hα' s.p.1 (!s.p.2) (by
                  rw [Function.update_of_ne s.x_ne_p.symm, hαp, hnbp]))))

/-- **WLOG normalization for ER proofs** (Section 5): Every extended resolution proof of `Γ` of size
`N` can be normalized to a scoped extended resolution proof of size `≤ N` whose extension clauses
only mention variables of `Γ` and earlier extension variables. -/
theorem exists_scoped_erProof_le {V : Type*} [DecidableEq V] {Γ : CNF V} {N : ℕ}
    (h : ERProof Γ N) :
    ∃ (seq : List (ExtStep V)) (m : ℕ),
      IsScopedExtensionSeq Γ seq ∧
      ResProof (Γ ∪ extCNF seq) m ∧
      (extCNF seq).card + m ≤ N := by
  obtain ⟨Λ, m, ⟨seq, hseq, rfl⟩, hres, rfl⟩ := h
  let α : PartialAssign V := fun v =>
    if v ∈ Γ.vars ∨ v ∈ extVars seq then none else some false
  obtain ⟨seq', α', hsc, -, -, hEq, hcard⟩ :=
    normalize_extensionSeq seq Γ α hseq
      (fun v hv => by dsimp only [α]; exact ite_eq_left (Or.inl hv))
      (fun v hv => by dsimp only [α]; exact ite_eq_left (Or.inr hv))
      (fun v h1 h2 => by dsimp only [α]; rw [ite_eq_right (not_or.2 ⟨h1, h2⟩)]; simp)
  obtain ⟨Δ, hΔ, hempty⟩ := resProof_iff.1 hres
  obtain ⟨m', hm', hder'⟩ := hΔ.restrict α'
  rw [hEq] at hder'
  have hempty' : Clause.empty ∈ CNF.restrict α' Δ :=
    CNF.mem_restrict.2 ⟨Clause.empty, hempty, PartialAssign.not_satisfiesClause_empty α',
      Clause.restrict_empty α'⟩
  exact ⟨seq', m', hsc, resProof_iff.2 ⟨CNF.restrict α' Δ, hder', hempty'⟩,
    Nat.add_le_add hcard hm'⟩

/-- Every unsatisfiable CNF `Γ` admits a minimum-size scoped extended resolution proof. -/
theorem exists_min_scoped_erProof {V : Type*} [DecidableEq V] {Γ : CNF V}
    (h : sizeER Γ < ⊤) :
    ∃ (seq : List (ExtStep V)) (m : ℕ),
      IsScopedExtensionSeq Γ seq ∧
      ResProof (Γ ∪ extCNF seq) m ∧
      (((extCNF seq).card + m : ℕ) : ENat) = sizeER Γ := by
  classical
  have hex : ∃ N : ℕ, ERProof Γ N := by
    by_contra hno
    push Not at hno
    have htop : sizeER Γ = ⊤ := by simp [sizeER, hno]
    exact h.ne htop
  let N := Nat.find hex
  have hN : ERProof Γ N := Nat.find_spec hex
  have hNeq : (N : ENat) = sizeER Γ :=
    le_antisymm (le_iInf₂ fun M hM => Nat.cast_le.2 (Nat.find_min' hex hM))
      (sizeER_le_of_erProof hN)
  obtain ⟨seq, m, hsc, hres, hle⟩ := exists_scoped_erProof_le hN
  have her : ERProof Γ ((extCNF seq).card + m) :=
    ⟨extCNF seq, m, ⟨seq, hsc.toIsExtensionSeq, rfl⟩, hres, rfl⟩
  have hge : N ≤ (extCNF seq).card + m := Nat.find_min' hex her
  have heq : (extCNF seq).card + m = N := le_antisymm hle hge
  exact ⟨seq, m, hsc, hres, by rw [heq, hNeq]⟩

end Papers.lipics_itcs_2023_101
