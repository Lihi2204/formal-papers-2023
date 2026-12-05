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

public import Papers.lipics_itcs_2023_101.InferenceRules
import Mathlib.Tactic.Linarith

/-!
# Kernels, Generalized Extended Resolution (`GER` / `GER⁻`), and Effective Simulation

Formalization of blocked clause sets, maximal blocked sequences, kernels, blocked extensions,
generalized extended resolution (Definitions 27–30; Lemmas 26, 31, 32, 33), and effective
simulation of `ER` by `BC⁻` (Lemma 3) from Yolcu and Heule, *Exponential Separations Using Guarded
Extension Variables*, LIPIcs ITCS 2023.

## Main definitions

* `allLitsOver`, `clausesOver`, `blockedSetOn`, `blockedSet`, `blockedIn`, `blockedSetMinus`:
  blocked clause sets `B_V(Γ)`, `B(Γ)`, `B^in(Γ)`, `B⁻(Γ)`.
* `IsBlockedRemovalSeq`, `IsMaxBlockedSeq`, `kernel`: maximal blocked sequences and confluence
  of `ker(Γ)` (Definitions 27–28).
* `IsBlockedExtension`, `GERProof`, `GERProofNoNewVars`, `sizeGER`, `sizeGERMinus`:
  blocked extensions and `GER` / `GER⁻` (Definitions 29–30).
* `IsBlockedAddSeq`, `lemma3Gadget`: blocked addition sequences and the gadget CNF of Lemma 3.

## Main results

* `lemma26_blockedSet_anti`: antimonotonicity of blocked clause sets (Lemma 26).
* `IsMaxBlockedSeq.sdiff_eq`, `kernel_eq_of_isMaxBlockedSeq`: confluence of `ker(Γ)`.
* `lemma31_isBlockedExtension_iff`, `lemma31_isBlockedExtension_of_ordering`,
  `lemma31_isBlockedExtension_iff_of_disjoint`, `lemma31_forward_counterexample`:
  characterization of blocked extensions and counterexample when `Λ ∩ ker(Γ) ≠ ∅` (Lemma 31).
* `lemma32_sizeGERMinus_eq`, `lemma33_sizeRes_le_sizeBCMinus`: Lemmas 32 and 33.
* `lemma3_bcMinus_of_erProof`: effective simulation of `ER` by `BC⁻` (Lemma 3).
-/

public section

namespace Papers.lipics_itcs_2023_101

open Cslib.Logic.PL

/-! ### Blocked Clause Sets, Kernels, Blocked Extensions, and GER / GER⁻ -/

/-- The set of all literals over a finite variable set `S`. -/
def allLitsOver {V : Type*} (S : Finset V) : LitSet V :=
  S ×ˢ ({false, true} : Finset Bool)

/-- The finite set of all nontautological clauses whose variables lie in `S`. -/
def clausesOver {V : Type*} [DecidableEq V] (S : Finset V) : CNF V :=
  (allLitsOver S).powerset.biUnion fun L =>
    if h : ¬ IsTautological L then {⟨L, h⟩} else ∅

theorem mem_clausesOver {V : Type*} [DecidableEq V] {S : Finset V} {C : Clause V} :
    C ∈ clausesOver S ↔ C.vars ⊆ S := by
  simp only [clausesOver, Finset.mem_biUnion, Finset.mem_powerset]
  constructor
  · rintro ⟨L, hLsub, hC⟩
    by_cases hnt : ¬ IsTautological L
    · rw [dite_eq_left hnt, Finset.mem_singleton] at hC
      intro v hv
      obtain ⟨b, hb⟩ := Clause.mem_vars.1 hv
      rw [hC] at hb
      exact (Finset.mem_product.1 (hLsub hb)).1
    · rw [dite_eq_right hnt] at hC
      simp at hC
  · intro hv
    refine ⟨C.lits, fun l hl => Finset.mem_product.2
      ⟨hv (Clause.mem_vars.2 ⟨l.2, hl⟩), by cases l.2 <;> simp⟩, ?_⟩
    rw [dite_eq_left C.nontaut, Finset.mem_singleton]

/-- `B_U(Γ)`: clauses blocked for some literal of a variable in `U` with respect to `Γ`. -/
def blockedSetOn {V : Type*} [DecidableEq V] (U : Set V) (Γ : CNF V) : Set (Clause V) :=
  {C | ∃ p, p.1 ∈ U ∧ IsBlockedFor Γ p C}

/-- `B(Γ)`: all clauses blocked with respect to `Γ`. -/
def blockedSet {V : Type*} [DecidableEq V] (Γ : CNF V) : Set (Clause V) :=
  {C | IsBlocked Γ C}

/-- `B^in(Γ) = B(Γ) ∩ Γ`: clauses in `Γ` that are blocked with respect to `Γ`. -/
noncomputable def blockedIn {V : Type*} [DecidableEq V] (Γ : CNF V) : CNF V := by
  classical exact Γ.filter (IsBlocked Γ)

theorem mem_blockedIn {V : Type*} [DecidableEq V] {Γ : CNF V} {C : Clause V} :
    C ∈ blockedIn Γ ↔ C ∈ Γ ∧ IsBlocked Γ C := by
  classical simp [blockedIn]

/-- `B⁻(Γ) = {C ∈ B(Γ) | var(C) ⊆ var(Γ)}`. -/
noncomputable def blockedSetMinus {V : Type*} [DecidableEq V] (Γ : CNF V) : CNF V := by
  classical exact (clausesOver Γ.vars).filter (IsBlocked Γ)

theorem mem_blockedSetMinus {V : Type*} [DecidableEq V] {Γ : CNF V} {C : Clause V} :
    C ∈ blockedSetMinus Γ ↔ IsBlocked Γ C ∧ C.vars ⊆ Γ.vars := by
  classical simp [blockedSetMinus, mem_clausesOver, and_comm]

theorem vars_blockedSetMinus_subset {V : Type*} [DecidableEq V] (Γ : CNF V) :
    (blockedSetMinus Γ).vars ⊆ Γ.vars := by
  intro v hv
  obtain ⟨C, hC, hvC⟩ := CNF.mem_vars.1 hv
  exact (mem_blockedSetMinus.1 hC).2 hvC

/-- **Lemma 26**: For `Γ ⊆ Δ`, `B(Δ) ⊆ B(Γ)`. -/
theorem lemma26_blockedSet_anti {V : Type*} [DecidableEq V] {Γ Δ : CNF V} (h : Γ ⊆ Δ) :
    blockedSet Δ ⊆ blockedSet Γ :=
  fun _ hC => hC.anti h

/-- Sequence of blocked clause removals from `Γ` (iteratively erasing clauses blocked w.r.t. the
remaining formula). -/
inductive IsBlockedRemovalSeq {V : Type*} [DecidableEq V] : CNF V → List (Clause V) → Prop
  | nil (Γ : CNF V) : IsBlockedRemovalSeq Γ []
  | cons {Γ : CNF V} {C : Clause V} {rest : List (Clause V)}
      (hmem : C ∈ Γ) (hblk : IsBlocked Γ C) (hrest : IsBlockedRemovalSeq (Γ.erase C) rest) :
      IsBlockedRemovalSeq Γ (C :: rest)

theorem IsBlockedRemovalSeq.nodup {V : Type*} [DecidableEq V] {Γ : CNF V} {seq : List (Clause V)}
    (h : IsBlockedRemovalSeq Γ seq) : seq.Nodup := by
  induction h with
  | nil => simp
  | @cons Γ C rest _ _ hrest ih =>
    refine List.nodup_cons.2 ⟨fun hmem => ?_, ih⟩
    have hsub : ∀ {Δ : CNF V} {s}, IsBlockedRemovalSeq Δ s → ∀ D ∈ s, D ∈ Δ := by
      intro Δ s hs
      induction hs with
      | nil => intro _ hd; simp at hd
      | cons hm _ _ ihr =>
        intro D hd
        rcases List.mem_cons.1 hd with rfl | hd
        · exact hm
        · exact (Finset.mem_erase.1 (ihr D hd)).2
    exact (Finset.mem_erase.1 (hsub hrest C hmem)).1 rfl

theorem IsBlockedRemovalSeq.subset {V : Type*} [DecidableEq V] {Γ : CNF V} {seq : List (Clause V)}
    (h : IsBlockedRemovalSeq Γ seq) : seq.toFinset ⊆ Γ := by
  induction h with
  | nil => exact Finset.empty_subset _
  | cons hmem _ _ ih =>
    rw [List.toFinset_cons]
    exact Finset.insert_subset hmem (ih.trans (Finset.erase_subset _ _))

theorem IsBlockedRemovalSeq.equisatisfiable {V : Type*} [DecidableEq V] {Γ : CNF V}
    {seq : List (Clause V)} (h : IsBlockedRemovalSeq Γ seq) :
    CNF.Equisatisfiable (Γ \ seq.toFinset) Γ := by
  induction h with
  | nil => simp [CNF.equisatisfiable_iff]
  | @cons Γ C rest _ hblk _ ih =>
    rw [CNF.equisatisfiable_iff]
    have hEq : Γ \ (C :: rest).toFinset = (Γ.erase C) \ rest.toFinset := by
      ext D; simp [and_assoc, and_left_comm]
    rw [hEq]
    exact (CNF.equisatisfiable_iff.1 ih).trans
      (CNF.equisatisfiable_iff.1 (CNF.redundant_iff.1 hblk.redundant).1)

/-- Core confluence invariant (Kullmann, Lemma 6.1): any subset `Θ ⊆ Γ` with `B^in(Θ) = ∅` survives
every blocked clause removal sequence from `Γ`. -/
theorem IsBlockedRemovalSeq.preserves_noBlockedIn {V : Type*} [DecidableEq V] {Γ Θ : CNF V}
    {seq : List (Clause V)} (h : IsBlockedRemovalSeq Γ seq) (hsub : Θ ⊆ Γ)
    (hno : blockedIn Θ = ∅) : Θ ⊆ Γ \ seq.toFinset := by
  induction h with
  | nil => simpa using hsub
  | @cons Γ C rest _ hblk _ ih =>
    have hCnot : C ∉ Θ := by
      intro hCΘ
      have hblkΘ : IsBlocked Θ C := hblk.anti hsub
      have hmem : C ∈ blockedIn Θ := mem_blockedIn.2 ⟨hCΘ, hblkΘ⟩
      rw [hno] at hmem
      exact Finset.notMem_empty C hmem
    have hsub' : Θ ⊆ Γ.erase C := fun D hD =>
      Finset.mem_erase.2 ⟨fun he => hCnot (he ▸ hD), hsub hD⟩
    have hEq : (Γ.erase C) \ rest.toFinset = Γ \ (C :: rest).toFinset := by
      ext D; simp [and_assoc, and_left_comm]
    rw [← hEq]
    exact ih hsub'

/-- Maximal blocked sequence for `Γ` (Definition 27). -/
def IsMaxBlockedSeq {V : Type*} [DecidableEq V] (Γ : CNF V) (seq : List (Clause V)) : Prop :=
  IsBlockedRemovalSeq Γ seq ∧ blockedIn (Γ \ seq.toFinset) = ∅

theorem exists_maxBlockedSeq {V : Type*} [DecidableEq V] (Γ : CNF V) :
    ∃ seq, IsMaxBlockedSeq Γ seq := by
  induction hcard : Γ.card using Nat.strong_induction_on generalizing Γ with
  | ind n ih =>
    by_cases hbi : blockedIn Γ = ∅
    · exact ⟨[], .nil Γ, by simpa using hbi⟩
    · obtain ⟨C, hC⟩ := Finset.nonempty_iff_ne_empty.2 hbi
      obtain ⟨hCmem, hCblk⟩ := mem_blockedIn.1 hC
      have hlt : (Γ.erase C).card < n := hcard ▸ Finset.card_erase_lt_of_mem hCmem
      obtain ⟨rest, hrest, hempty⟩ := ih (Γ.erase C).card hlt (Γ.erase C) rfl
      refine ⟨C :: rest, .cons hCmem hCblk hrest, ?_⟩
      have hEq : Γ \ (C :: rest).toFinset = (Γ.erase C) \ rest.toFinset := by
        ext D; simp [and_assoc, and_left_comm]
      rwa [hEq]

/-- Confluence of maximal blocked sequences (Kullmann [22, Lemma 6.1]): any two maximal blocked
sequences for `Γ` leave the exact same remaining formula. -/
theorem IsMaxBlockedSeq.sdiff_eq {V : Type*} [DecidableEq V] {Γ : CNF V}
    {seq₁ seq₂ : List (Clause V)} (h1 : IsMaxBlockedSeq Γ seq₁) (h2 : IsMaxBlockedSeq Γ seq₂) :
    Γ \ seq₁.toFinset = Γ \ seq₂.toFinset :=
  Finset.Subset.antisymm
    (h2.1.preserves_noBlockedIn Finset.sdiff_subset h1.2)
    (h1.1.preserves_noBlockedIn Finset.sdiff_subset h2.2)

/-- The kernel `ker(Γ)` of a CNF `Γ` (Definition 28). -/
noncomputable def kernel {V : Type*} [DecidableEq V] (Γ : CNF V) : CNF V :=
  Γ \ (exists_maxBlockedSeq Γ).choose.toFinset

theorem kernel_eq_of_isMaxBlockedSeq {V : Type*} [DecidableEq V] {Γ : CNF V}
    {seq : List (Clause V)} (h : IsMaxBlockedSeq Γ seq) : kernel Γ = Γ \ seq.toFinset :=
  (exists_maxBlockedSeq Γ).choose_spec.sdiff_eq h

theorem kernel_subset {V : Type*} [DecidableEq V] (Γ : CNF V) : kernel Γ ⊆ Γ :=
  Finset.sdiff_subset

theorem blockedIn_kernel {V : Type*} [DecidableEq V] (Γ : CNF V) : blockedIn (kernel Γ) = ∅ :=
  (exists_maxBlockedSeq Γ).choose_spec.2

theorem subset_kernel_of_blockedIn_eq_empty {V : Type*} [DecidableEq V] {Γ Θ : CNF V}
    (hsub : Θ ⊆ Γ) (hno : blockedIn Θ = ∅) : Θ ⊆ kernel Γ :=
  (exists_maxBlockedSeq Γ).choose_spec.1.preserves_noBlockedIn hsub hno

theorem kernel_mono {V : Type*} [DecidableEq V] {Γ Δ : CNF V} (h : Γ ⊆ Δ) :
    kernel Γ ⊆ kernel Δ :=
  subset_kernel_of_blockedIn_eq_empty ((kernel_subset Γ).trans h) (blockedIn_kernel Γ)

theorem kernel_eq_self_iff {V : Type*} [DecidableEq V] {Γ : CNF V} :
    kernel Γ = Γ ↔ blockedIn Γ = ∅ := by
  constructor
  · intro h; rw [← h]; exact blockedIn_kernel Γ
  · intro h; exact Finset.Subset.antisymm (kernel_subset Γ)
      (subset_kernel_of_blockedIn_eq_empty Finset.Subset.rfl h)

theorem kernel_equisatisfiable {V : Type*} [DecidableEq V] (Γ : CNF V) :
    CNF.Equisatisfiable (kernel Γ) Γ :=
  (exists_maxBlockedSeq Γ).choose_spec.1.equisatisfiable

/-- `Λ` is a blocked extension for `Γ` if `ker(Γ ∪ Λ) = ker(Γ)` (Definition 29). -/
def IsBlockedExtension {V : Type*} [DecidableEq V] (Γ Λ : CNF V) : Prop :=
  kernel (Γ ∪ Λ) = kernel Γ

theorem isBlockedExtension_iff {V : Type*} [DecidableEq V] {Γ Λ : CNF V} :
    IsBlockedExtension Γ Λ ↔ kernel (Γ ∪ Λ) = kernel Γ := Iff.rfl

theorem IsBlockedExtension.equisatisfiable {V : Type*} [DecidableEq V] {Γ Λ : CNF V}
    (h : IsBlockedExtension Γ Λ) : CNF.Equisatisfiable Γ (Γ ∪ Λ) := by
  rw [CNF.equisatisfiable_iff]
  calc CNF.Satisfiable Γ ↔ CNF.Satisfiable (kernel Γ) :=
          (CNF.equisatisfiable_iff.1 (kernel_equisatisfiable Γ)).symm
    _ ↔ CNF.Satisfiable (kernel (Γ ∪ Λ)) := by rw [h]
    _ ↔ CNF.Satisfiable (Γ ∪ Λ) := CNF.equisatisfiable_iff.1 (kernel_equisatisfiable (Γ ∪ Λ))

/-- A generalized extended resolution (GER) proof of `Γ` of size `N` (Definition 30). -/
def GERProof {V : Type*} [DecidableEq V] (Γ : CNF V) (N : ℕ) : Prop :=
  ∃ Λ m, IsBlockedExtension Γ Λ ∧ ResProof (Γ ∪ Λ) m ∧ Λ.card + m = N

/-- A `GER⁻` proof (GER without new variables in the blocked extension) of `Γ` of size `N`. -/
def GERProofNoNewVars {V : Type*} [DecidableEq V] (Γ : CNF V) (N : ℕ) : Prop :=
  ∃ Λ m, IsBlockedExtension Γ Λ ∧ Λ.vars ⊆ Γ.vars ∧ ResProof (Γ ∪ Λ) m ∧ Λ.card + m = N

theorem gerProofNoNewVars_iff {V : Type*} [DecidableEq V] {Γ : CNF V} {N : ℕ} :
    GERProofNoNewVars Γ N ↔
      ∃ Λ m, IsBlockedExtension Γ Λ ∧ Λ.vars ⊆ Γ.vars ∧ ResProof (Γ ∪ Λ) m ∧ Λ.card + m = N :=
  Iff.rfl

theorem GERProof.not_satisfiable {V : Type*} [DecidableEq V] {Γ : CNF V} {N : ℕ}
    (h : GERProof Γ N) : ¬ CNF.Satisfiable Γ := by
  obtain ⟨Λ, m, hbe, hres, -⟩ := h
  intro hsat
  exact hres.not_satisfiable ((CNF.equisatisfiable_iff.1 hbe.equisatisfiable).1 hsat)

theorem GERProofNoNewVars.not_satisfiable {V : Type*} [DecidableEq V] {Γ : CNF V} {N : ℕ}
    (h : GERProofNoNewVars Γ N) : ¬ CNF.Satisfiable Γ :=
  let ⟨Λ, m, hbe, _, hres, hN⟩ := h
  GERProof.not_satisfiable ⟨Λ, m, hbe, hres, hN⟩

/-- Minimum `GER` proof size `size_GER(Γ)` in `ENat`. -/
noncomputable def sizeGER {V : Type*} [DecidableEq V] (Γ : CNF V) : ENat :=
  ⨅ (N : ℕ) (_ : GERProof Γ N), (N : ENat)

/-- Minimum `GER⁻` proof size `size_{GER⁻}(Γ)` in `ENat`. -/
noncomputable def sizeGERMinus {V : Type*} [DecidableEq V] (Γ : CNF V) : ENat :=
  ⨅ (N : ℕ) (_ : GERProofNoNewVars Γ N), (N : ENat)

theorem sizeGERMinus_le_of_proof {V : Type*} [DecidableEq V] {Γ : CNF V} {N : ℕ}
    (h : GERProofNoNewVars Γ N) : sizeGERMinus Γ ≤ N :=
  iInf₂_le N h

theorem le_sizeGERMinus_of_forall {V : Type*} [DecidableEq V] {Γ : CNF V} {B : ENat}
    (h : ∀ N, GERProofNoNewVars Γ N → B ≤ (N : ENat)) : B ≤ sizeGERMinus Γ :=
  le_iInf₂ h

theorem exists_gerProofNoNewVars_of_lt_top {V : Type*} [DecidableEq V] {Γ : CNF V}
    (h : sizeGERMinus Γ < ⊤) :
    ∃ N : ℕ, (N : ENat) = sizeGERMinus Γ ∧ GERProofNoNewVars Γ N := by
  classical
  have hex : ∃ N : ℕ, GERProofNoNewVars Γ N := by
    by_contra hno
    push Not at hno
    exact h.ne (by simp [sizeGERMinus, hno])
  let N := Nat.find hex
  have hN : GERProofNoNewVars Γ N := Nat.find_spec hex
  refine ⟨N, le_antisymm ?_ (sizeGERMinus_le_of_proof hN), hN⟩
  exact le_iInf₂ fun M hM => Nat.cast_le.2 (Nat.find_min' hex hM)

/-! ### Lemma 31: Characterization of Blocked Extensions -/

/-- Sequence of blocked clause additions starting from `Γ'`. -/
inductive IsBlockedAddSeq {V : Type*} [DecidableEq V] : CNF V → List (Clause V) → Prop
  | nil (Γ' : CNF V) : IsBlockedAddSeq Γ' []
  | cons {Γ' : CNF V} {C : Clause V} {rest : List (Clause V)}
      (hblk : IsBlocked Γ' C) (hrest : IsBlockedAddSeq (insert C Γ') rest) :
      IsBlockedAddSeq Γ' (C :: rest)

theorem IsBlockedAddSeq.append {V : Type*} [DecidableEq V] {Γ' : CNF V}
    {s₁ s₂ : List (Clause V)} (h1 : IsBlockedAddSeq Γ' s₁)
    (h2 : IsBlockedAddSeq (Γ' ∪ s₁.toFinset) s₂) :
    IsBlockedAddSeq Γ' (s₁ ++ s₂) := by
  induction h1 with
  | nil => simpa using h2
  | @cons Γ' C rest hblk _ ih =>
    refine .cons hblk (ih ?_)
    have hEq : insert C Γ' ∪ rest.toFinset = Γ' ∪ (C :: rest).toFinset := by
      ext D; simp
    rwa [hEq]

/-- Reversing a blocked removal sequence gives a blocked addition sequence. -/
theorem IsBlockedRemovalSeq.reverse_addSeq {V : Type*} [DecidableEq V] {Δ : CNF V}
    {seq : List (Clause V)} (h : IsBlockedRemovalSeq Δ seq) :
    IsBlockedAddSeq (Δ \ seq.toFinset) seq.reverse := by
  induction h with
  | nil => simpa using IsBlockedAddSeq.nil _
  | @cons Δ C rest hmem hblk hrest ih =>
    rw [List.reverse_cons]
    have hEq : Δ \ (C :: rest).toFinset = (Δ.erase C) \ rest.toFinset := by
      ext D; simp [and_assoc, and_left_comm]
    rw [hEq]
    refine ih.append (.cons ?_ (.nil _))
    have hrec : (Δ.erase C \ rest.toFinset) ∪ rest.reverse.toFinset = Δ.erase C := by
      have hsub : rest.toFinset ⊆ Δ.erase C := hrest.subset
      ext D
      simp only [Finset.mem_union, Finset.mem_sdiff, List.toFinset_reverse]
      by_cases hD : D ∈ rest.toFinset
      · simp [hD, hsub hD]
      · simp [hD]
    rw [hrec]
    exact hblk.anti (Finset.erase_subset C Δ)

/-- Any blocked addition sequence from `Γ'` preserves subsets with empty `blockedIn`. -/
theorem IsBlockedAddSeq.subset_base_of_blockedIn_eq_empty {V : Type*} [DecidableEq V]
    {Γ' Θ : CNF V} {seq : List (Clause V)} (h : IsBlockedAddSeq Γ' seq)
    (hsub : Θ ⊆ Γ' ∪ seq.toFinset) (hno : blockedIn Θ = ∅) : Θ ⊆ Γ' := by
  induction h with
  | nil => simpa using hsub
  | @cons Γ' C rest hblk _ ih =>
    have hEq : insert C Γ' ∪ rest.toFinset = Γ' ∪ (C :: rest).toFinset := by
      ext D; simp
    have hsub1 : Θ ⊆ insert C Γ' := ih (hEq.symm ▸ hsub)
    intro D hD
    rcases Finset.mem_insert.1 (hsub1 hD) with rfl | hD'
    · exfalso
      have hblk_ins : IsBlocked (insert D Γ') D := isBlocked_insert_self_iff.2 hblk
      have hblkΘ : IsBlocked Θ D := hblk_ins.anti hsub1
      have hmem : D ∈ blockedIn Θ := mem_blockedIn.2 ⟨hD, hblkΘ⟩
      rw [hno] at hmem
      exact Finset.notMem_empty D hmem
    · exact hD'

/-- **Lemma 31** (sharp characterization of blocked extensions): `Λ` is a blocked extension for
`Γ` iff there exist `Γ' ⊆ Γ` and an ordering `seq` of `(Γ ∪ Λ) \ Γ'` that is a blocked addition
sequence starting from `Γ'`. -/
theorem lemma31_isBlockedExtension_iff {V : Type*} [DecidableEq V] {Γ Λ : CNF V} :
    IsBlockedExtension Γ Λ ↔
      ∃ Γ' ⊆ Γ, ∃ seq : List (Clause V),
        seq.Nodup ∧ seq.toFinset = (Γ ∪ Λ) \ Γ' ∧ IsBlockedAddSeq Γ' seq := by
  constructor
  · intro hbe
    refine ⟨kernel Γ, kernel_subset Γ, ?_⟩
    obtain ⟨seq, hseq⟩ := exists_maxBlockedSeq (Γ ∪ Λ)
    have hk : kernel (Γ ∪ Λ) = (Γ ∪ Λ) \ seq.toFinset := kernel_eq_of_isMaxBlockedSeq hseq
    rw [isBlockedExtension_iff] at hbe
    have hrem : (Γ ∪ Λ) \ seq.toFinset = kernel Γ := hk.symm.trans hbe
    refine ⟨seq.reverse, List.nodup_reverse.2 hseq.1.nodup, ?_, ?_⟩
    · rw [List.toFinset_reverse, ← hrem]
      have hsub := hseq.1.subset
      ext C
      simp only [Finset.mem_sdiff, not_and, not_not]
      constructor
      · intro hC; exact ⟨hsub hC, fun _ => hC⟩
      · rintro ⟨h1, h2⟩; exact h2 h1
    · simpa [hrem] using hseq.1.reverse_addSeq
  · rintro ⟨Γ', hΓ'sub, seq, -, hset, hadd⟩
    rw [isBlockedExtension_iff]
    refine Finset.Subset.antisymm ?_ (kernel_mono Finset.subset_union_left)
    have hUnion : Γ' ∪ seq.toFinset = Γ ∪ Λ := by
      rw [hset]
      exact Finset.union_sdiff_of_subset (hΓ'sub.trans Finset.subset_union_left)
    have hksub : kernel (Γ ∪ Λ) ⊆ Γ' :=
      hadd.subset_base_of_blockedIn_eq_empty (hUnion ▸ kernel_subset (Γ ∪ Λ))
        (blockedIn_kernel (Γ ∪ Λ))
    exact subset_kernel_of_blockedIn_eq_empty (hksub.trans hΓ'sub) (blockedIn_kernel (Γ ∪ Λ))

/-- Unconditional `(⇐)` direction of **Lemma 31** (matching the exact paper phrasing with
`Λ ∪ (Γ \ Γ')`). -/
theorem lemma31_isBlockedExtension_of_ordering {V : Type*} [DecidableEq V] {Γ Λ Γ' : CNF V}
    (hΓ'sub : Γ' ⊆ Γ) {seq : List (Clause V)} (hset : seq.toFinset = Λ ∪ (Γ \ Γ'))
    (hadd : IsBlockedAddSeq Γ' seq) : IsBlockedExtension Γ Λ := by
  rw [isBlockedExtension_iff]
  refine Finset.Subset.antisymm ?_ (kernel_mono Finset.subset_union_left)
  have hUnion : Γ' ∪ seq.toFinset = Γ ∪ Λ := by
    rw [hset]
    ext C
    simp only [Finset.mem_union, Finset.mem_sdiff]
    by_cases hC : C ∈ Γ'
    · simp [hC, hΓ'sub hC]
    · simp [hC, or_comm]
  have hksub : kernel (Γ ∪ Λ) ⊆ Γ' :=
    hadd.subset_base_of_blockedIn_eq_empty (hUnion ▸ kernel_subset (Γ ∪ Λ))
      (blockedIn_kernel (Γ ∪ Λ))
  exact subset_kernel_of_blockedIn_eq_empty (hksub.trans hΓ'sub) (blockedIn_kernel (Γ ∪ Λ))

/-- Exact literal **Lemma 31** under `Disjoint Λ Γ`. -/
theorem lemma31_isBlockedExtension_iff_of_disjoint {V : Type*} [DecidableEq V] {Γ Λ : CNF V}
    (hdisj : Disjoint Λ Γ) :
    IsBlockedExtension Γ Λ ↔
      ∃ Γ' ⊆ Γ, ∃ seq : List (Clause V),
        seq.Nodup ∧ seq.toFinset = Λ ∪ (Γ \ Γ') ∧ IsBlockedAddSeq Γ' seq := by
  rw [lemma31_isBlockedExtension_iff]
  refine exists_congr fun Γ' => and_congr_right fun hΓ' => ?_
  have hEq : (Γ ∪ Λ) \ Γ' = Λ ∪ (Γ \ Γ') := by
    ext C
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h2, hnot⟩
      · exact Or.inr ⟨h1, hnot⟩
      · exact Or.inl h2
    · rintro (hΛ | ⟨hΓ, hnot⟩)
      · exact ⟨Or.inr hΛ, fun h => Finset.disjoint_left.1 hdisj hΛ (hΓ' h)⟩
      · exact ⟨Or.inl hΓ, hnot⟩
  rw [hEq]

/-- Counterexample to the literal `(⇒)` direction of Lemma 31 when `Λ ∩ ker(Γ) ≠ ∅`:
for `Γ = {{x}, {x̄}}` and `Λ = {{x}}`, `ker(Γ ∪ Λ) = ker(Γ)` holds trivially, yet no
`Γ' ⊆ Γ` admits a blocked addition ordering of `Λ ∪ (Γ \ Γ')`. -/
theorem lemma31_forward_counterexample :
    ∃ (Γ Λ : CNF ℕ),
      IsBlockedExtension Γ Λ ∧
      ¬ ∃ Γ' ⊆ Γ, ∃ seq : List (Clause ℕ),
        seq.Nodup ∧ seq.toFinset = Λ ∪ (Γ \ Γ') ∧ IsBlockedAddSeq Γ' seq := by
  let cx : Clause ℕ := Clause.unit (0, true)
  let cnx : Clause ℕ := Clause.unit (0, false)
  let Γ : CNF ℕ := {cx, cnx}
  let Λ : CNF ℕ := {cx}
  have hne : cx ≠ cnx := fun h => by
    have : (0, true) ∈ cnx.lits := h ▸ by simp [cx]
    simp [cnx] at this
  have hnot_blk_x : ∀ Θ : CNF ℕ, cnx ∈ Θ → ¬ IsBlocked Θ cx := by
    intro Θ hcnx hblk_all
    obtain ⟨p, hpf⟩ := isBlocked_iff.1 hblk_all
    obtain ⟨hp, hblk⟩ := isBlockedFor_iff.1 hpf
    simp only [cx, Clause.lits_unit, Finset.mem_singleton] at hp
    subst hp
    obtain ⟨m, hm1, -⟩ := hblk cnx hcnx (by simp [cnx])
    simp [cx, cnx] at hm1
  have hnot_blk_nx : ∀ Θ : CNF ℕ, cx ∈ Θ → ¬ IsBlocked Θ cnx := by
    intro Θ hcx hblk_all
    obtain ⟨p, hpf⟩ := isBlocked_iff.1 hblk_all
    obtain ⟨hp, hblk⟩ := isBlockedFor_iff.1 hpf
    simp only [cnx, Clause.lits_unit, Finset.mem_singleton] at hp
    subst hp
    obtain ⟨m, hm1, -⟩ := hblk cx hcx (by simp [cx])
    simp [cx, cnx] at hm1
  refine ⟨Γ, Λ, ?_, ?_⟩
  · rw [isBlockedExtension_iff]
    have hEq : Γ ∪ Λ = Γ := Finset.union_eq_left.2 (by simp [Γ, Λ])
    rw [hEq]
  · rintro ⟨Γ', hΓ', seq, -, hset, hadd⟩
    have hcx_in : cx ∈ seq.toFinset := by rw [hset]; simp [Λ]
    have hno_both : ∀ s (A : CNF ℕ), IsBlockedAddSeq A s →
        cx ∈ A ∪ s.toFinset → cnx ∈ A ∪ s.toFinset →
        (cx ∈ A ∧ cnx ∈ A) := by
      intro s A hs
      induction hs with
      | nil =>
        intro h1 h2
        exact ⟨by simpa using h1, by simpa using h2⟩
      | @cons A C rest hblk _ ih =>
        intro h1 h2
        have hEq : insert C A ∪ rest.toFinset = A ∪ (C :: rest).toFinset := by
          ext D; simp
        obtain ⟨hc1, hc2⟩ := ih (hEq.symm ▸ h1) (hEq.symm ▸ h2)
        rcases Finset.mem_insert.1 hc1 with rfl | hA1
        · rcases Finset.mem_insert.1 hc2 with he | hA2
          · exact absurd he hne.symm
          · exact absurd hblk (hnot_blk_x A hA2)
        · rcases Finset.mem_insert.1 hc2 with rfl | hA2
          · exact absurd hblk (hnot_blk_nx A hA1)
          · exact ⟨hA1, hA2⟩
    have hUnion : Γ' ∪ seq.toFinset = Γ := by
      rw [hset]
      ext D
      simp only [Finset.mem_union, Finset.mem_sdiff, Λ, Γ, Finset.mem_insert, Finset.mem_singleton]
      by_cases hD : D ∈ Γ'
      · have := hΓ' hD
        simp only [Γ, Finset.mem_insert, Finset.mem_singleton] at this
        simp [hD, this]
      · simp [hD]
    obtain ⟨_, hcnxA⟩ := hno_both seq Γ' hadd (by rw [hUnion]; simp [Γ])
      (by rw [hUnion]; simp [Γ])
    have hstep_fail : ∀ s (A : CNF ℕ), IsBlockedAddSeq A s → cnx ∈ A → cx ∉ s := by
      intro s A hs
      induction hs with
      | nil => intro _ hc; simp at hc
      | @cons A C rest hblk _ ih =>
        intro hcnx hc
        rcases List.mem_cons.1 hc with rfl | hrest
        · exact hnot_blk_x A hcnx hblk
        · exact ih (Finset.mem_insert_of_mem hcnx) hrest
    exact hstep_fail seq Γ' hadd hcnxA (List.mem_toFinset.1 hcx_in)

/-! ### Lemmas 32 and 33 -/

/-- Helper: convert a `BC⁻` derivation into a blocked addition sequence plus a resolution
derivation with combined cost bounded by the original derivation length. -/
private theorem split_bcMinus_deriv {V : Type*} [DecidableEq V] {Γ Δ : CNF V} {N : ℕ}
    (h : RedDerivNoNewVars .bc Γ Δ N) :
    ∃ (seq : List (Clause V)) (m : ℕ),
      IsBlockedAddSeq Γ seq ∧
      seq.toFinset ⊆ Δ ∧
      CNF.vars seq.toFinset ⊆ Γ.vars ∧
      ResDeriv (Γ ∪ seq.toFinset) Δ m ∧
      seq.length + m ≤ N := by
  induction h with
  | refl =>
    exact ⟨[], 1, .nil Γ, Finset.empty_subset _, by simp, by simpa using ResDeriv.refl, by simp⟩
  | @step Θ n C hprev hstep hCvars ih =>
    obtain ⟨seq, m, hadd, hseq_sub, hvars, hres, hlen⟩ := ih
    rcases redStep_iff.1 hstep with hr | hb
    · exact ⟨seq, m + 1, hadd, hseq_sub.trans (Finset.subset_insert C Θ), hvars,
        hres.step hr, by omega⟩
    · have hΓseq_sub : Γ ∪ seq.toFinset ⊆ Θ := Finset.union_subset hprev.subset hseq_sub
      have hblk' : IsBlocked (Γ ∪ seq.toFinset) C := (isRed_bc_iff.1 hb).anti hΓseq_sub
      have hfinEq : (seq ++ [C]).toFinset = seq.toFinset ∪ {C} := by
        ext D; simp
      refine ⟨seq ++ [C], m, hadd.append (.cons hblk' (.nil _)), ?_, ?_, ?_, by simp; omega⟩
      · rw [hfinEq]
        exact Finset.union_subset (hseq_sub.trans (Finset.subset_insert C Θ))
          (Finset.singleton_subset_iff.2 (Finset.mem_insert_self C Θ))
      · rw [hfinEq, CNF.vars_union, CNF.vars_singleton]
        exact Finset.union_subset hvars hCvars
      · have hEq1 : Γ ∪ (seq ++ [C]).toFinset = (Γ ∪ seq.toFinset) ∪ {C} := by
          ext D; simp
        have hEq2 : insert C Θ = Θ ∪ {C} := by
          ext D; simp
        rw [hEq1, hEq2]
        exact hres.mono_union {C}

/-- `GER⁻` simulates `BC⁻` without size increase on every formula. -/
theorem sizeGERMinus_le_sizeBCMinus {V : Type*} [DecidableEq V] (Γ : CNF V) :
    sizeGERMinus Γ ≤ sizeBCMinus Γ := by
  refine le_sizeRedMinus_of_forall fun N hN => ?_
  obtain ⟨Δ, hΔ, hempty⟩ := redProofNoNewVars_iff.1 hN
  obtain ⟨seq, m, hadd, -, hvars, hres, hlen⟩ := split_bcMinus_deriv hΔ
  have hbe : IsBlockedExtension Γ seq.toFinset :=
    lemma31_isBlockedExtension_of_ordering Finset.Subset.rfl (by simp) hadd
  have hger : GERProofNoNewVars Γ (seq.toFinset.card + m) :=
    ⟨seq.toFinset, m, hbe, hvars, resProof_iff.2 ⟨Δ, hres, hempty⟩, rfl⟩
  have hcard : seq.toFinset.card + m ≤ N :=
    (Nat.add_le_add_right (List.toFinset_card_le seq) m).trans hlen
  exact (sizeGERMinus_le_of_proof hger).trans (Nat.cast_le.2 hcard)

/-- Execute a blocked addition sequence inside `BC⁻`. -/
theorem IsBlockedAddSeq.toRedDerivNoNewVars {V : Type*} [DecidableEq V] {Γ : CNF V}
    {seq : List (Clause V)} (h : IsBlockedAddSeq Γ seq) (hvars : CNF.vars seq.toFinset ⊆ Γ.vars) :
    RedDerivNoNewVars .bc Γ (Γ ∪ seq.toFinset) (seq.length + 1) := by
  induction h with
  | nil => simpa using RedDerivNoNewVars.refl
  | @cons Γ C rest hblk _ ih =>
    have hCvars : C.vars ⊆ Γ.vars := by
      rw [List.toFinset_cons, CNF.vars_insert] at hvars
      exact (Finset.union_subset_iff.1 hvars).1
    have hrvars : CNF.vars rest.toFinset ⊆ (insert C Γ).vars := by
      rw [List.toFinset_cons, CNF.vars_insert] at hvars
      rw [CNF.vars_insert]
      exact (Finset.union_subset_iff.1 hvars).2.trans Finset.subset_union_right
    have h1 : RedDerivNoNewVars .bc Γ (insert C Γ) 2 :=
      RedDerivNoNewVars.refl.step (redStep_iff.2 (Or.inr (isRed_bc_iff.2 hblk))) hCvars
    have h2 : RedDerivNoNewVars .bc (insert C Γ) (insert C Γ ∪ rest.toFinset) (rest.length + 1) :=
      ih hrvars
    have hEq : insert C Γ ∪ rest.toFinset = Γ ∪ (C :: rest).toFinset := by
      ext D; simp
    have hlen : 2 + (rest.length + 1) - 1 = (C :: rest).length + 1 := by simp; omega
    simpa [hEq, hlen] using h1.trans h2

/-- **Lemma 32**: For every CNF `Γ` with `ker(Γ) = Γ`, `size_{GER⁻}(Γ) = size_{BC⁻}(Γ)`. -/
theorem lemma32_sizeGERMinus_eq {V : Type*} [DecidableEq V] {Γ : CNF V} (hker : kernel Γ = Γ) :
    sizeGERMinus Γ = sizeBCMinus Γ := by
  refine le_antisymm (sizeGERMinus_le_sizeBCMinus Γ) ?_
  refine le_iInf₂ fun N ⟨Λ, m, hbe, hΛvars, hres, hN⟩ => ?_
  rw [isBlockedExtension_iff, hker] at hbe
  obtain ⟨seq, hseq⟩ := exists_maxBlockedSeq (Γ ∪ Λ)
  have hk : (Γ ∪ Λ) \ seq.toFinset = Γ := (kernel_eq_of_isMaxBlockedSeq hseq).symm.trans hbe
  have hadd : IsBlockedAddSeq Γ seq.reverse := hk ▸ hseq.1.reverse_addSeq
  have hseq_sub_Λ : seq.toFinset ⊆ Λ := by
    intro C hC
    have h1 : C ∈ Γ ∪ Λ := hseq.1.subset hC
    have hnotΓ : C ∉ Γ := by
      rw [← hk, Finset.mem_sdiff]
      exact fun h => h.2 hC
    rcases Finset.mem_union.1 h1 with hΓ | hΛ
    · exact absurd hΓ hnotΓ
    · exact hΛ
  have hUnion : Γ ∪ seq.reverse.toFinset = Γ ∪ Λ := by
    rw [List.toFinset_reverse]
    refine Finset.Subset.antisymm (Finset.union_subset Finset.subset_union_left
      (hseq_sub_Λ.trans Finset.subset_union_right)) ?_
    intro C hC
    by_cases hCs : C ∈ seq.toFinset
    · exact Finset.mem_union_right _ hCs
    · exact Finset.mem_union_left _ (hk ▸ Finset.mem_sdiff.2 ⟨hC, hCs⟩)
  have hseq_vars : CNF.vars seq.reverse.toFinset ⊆ Γ.vars := by
    rw [List.toFinset_reverse]
    exact (CNF.vars_mono hseq_sub_Λ).trans hΛvars
  have hbc1 : RedDerivNoNewVars .bc Γ (Γ ∪ Λ) (seq.reverse.length + 1) :=
    hUnion ▸ hadd.toRedDerivNoNewVars hseq_vars
  obtain ⟨Θ, m', hm'le, hΘ, hempty⟩ := exists_weakeningFree_resProof hres
  have hbc2 : RedDerivNoNewVars .bc (Γ ∪ Λ) Θ m' := hΘ.toRedDerivNoNewVars .bc
  have hbc := hbc1.trans hbc2
  have hlen : seq.reverse.length + 1 + m' - 1 ≤ N := by
    have hnodup := hseq.1.nodup
    have hcard : seq.reverse.length = seq.toFinset.card := by
      rw [List.length_reverse, List.toFinset_card_of_nodup hnodup]
    have hleΛ : seq.toFinset.card ≤ Λ.card := Finset.card_le_card hseq_sub_Λ
    have hmpos := hΘ.pos
    omega
  exact (sizeRedMinus_le_of_proof (redProofNoNewVars_iff.2 ⟨Θ, hbc, hempty⟩)).trans
    (Nat.cast_le.2 hlen)

/-- **Lemma 33**: For every CNF `Γ`, `size_Res(Γ ∪ B⁻(Γ)) ≤ size_{BC⁻}(Γ)`. -/
theorem lemma33_sizeRes_le_sizeBCMinus {V : Type*} [DecidableEq V] (Γ : CNF V) :
    sizeRes (Γ ∪ blockedSetMinus Γ) ≤ sizeBCMinus Γ := by
  refine le_sizeRedMinus_of_forall fun N hN => ?_
  obtain ⟨Δ, hΔ, hempty⟩ := redProofNoNewVars_iff.1 hN
  have hres : ∀ {Θ n}, RedDerivNoNewVars .bc Γ Θ n →
      ∃ n' ≤ n, ResDeriv (Γ ∪ blockedSetMinus Γ) (Θ ∪ blockedSetMinus Γ) n' := by
    intro Θ n hd
    induction hd with
    | refl => exact ⟨1, le_rfl, .refl⟩
    | @step Ψ k C hprev hstep hCvars ih =>
      obtain ⟨k', hk'le, hder⟩ := ih
      rcases redStep_iff.1 hstep with hr | hb
      · refine ⟨k' + 1, Nat.succ_le_succ hk'le, ?_⟩
        rw [Finset.insert_union]
        exact hder.step (hr.mono Finset.subset_union_left)
      · have hCmem : C ∈ blockedSetMinus Γ :=
          mem_blockedSetMinus.2 ⟨(isRed_bc_iff.1 hb).anti hprev.subset, hCvars⟩
        have hEq : insert C Ψ ∪ blockedSetMinus Γ = Ψ ∪ blockedSetMinus Γ := by
          ext D
          simp only [Finset.mem_union, Finset.mem_insert]
          constructor
          · rintro ((rfl | h) | h)
            · exact Or.inr hCmem
            · exact Or.inl h
            · exact Or.inr h
          · rintro (h | h)
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
        rw [hEq]
        exact ⟨k', hk'le.trans (Nat.le_succ k), hder⟩
  obtain ⟨N', hN'le, hder⟩ := hres hΔ
  exact (sizeRes_le_of_resProof
    (resProof_iff.2 ⟨Δ ∪ blockedSetMinus Γ, hder, Finset.mem_union_left _ hempty⟩)).trans
    (Nat.cast_le.2 hN'le)

/-! ### Relabeling Helpers and Lemma 3 (Buss–Thapen [4, Lemma 2.2]) -/

/-- Relabel an extension step along an injection `f`. -/
def ExtStep.relabel {V W : Type*} (f : V → W) (hf : Function.Injective f) (s : ExtStep V) :
    ExtStep W where
  x := f s.x
  p := Prod.map f id s.p
  q := Prod.map f id s.q
  x_ne_p := fun h => s.x_ne_p (hf h)
  x_ne_q := fun h => s.x_ne_q (hf h)
  p_ne_neg_q := fun h => s.p_ne_neg_q (by
    rcases hp : s.p with ⟨v₁, b₁⟩
    rcases hq : s.q with ⟨v₂, b₂⟩
    rw [hp, hq] at h
    simp only [Prod.map_apply, id_eq, litNeg_mk, Prod.mk.injEq] at h ⊢
    exact ⟨hf h.1, h.2⟩)

theorem ExtStep.clauses_relabel {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V → W) (hf : Function.Injective f) (s : ExtStep V) :
    (s.relabel f hf).clauses = CNF.relabel f hf s.clauses := by
  have hc1 : (s.relabel f hf).clause1 = s.clause1.relabel f hf := by
    ext l; simp [ExtStep.relabel]
  have hc2 : (s.relabel f hf).clause2 = s.clause2.relabel f hf := by
    ext l; simp [ExtStep.relabel]
  have hc3 : (s.relabel f hf).clause3 = s.clause3.relabel f hf := by
    ext l
    simp only [ExtStep.lits_clause3, Clause.lits_relabel, Finset.image_insert,
      Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton, ExtStep.relabel]
    have hneg : ∀ m : Literal V, litNeg (Prod.map f id m) = Prod.map f id (litNeg m) := by
      rintro ⟨v, b⟩; rfl
    simp [hneg]
  ext C
  rw [ExtStep.mem_clauses, CNF.mem_relabel]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨s.clause1, ExtStep.mem_clauses.2 (Or.inl rfl), hc1.symm⟩
    · exact ⟨s.clause2, ExtStep.mem_clauses.2 (Or.inr (Or.inl rfl)), hc2.symm⟩
    · exact ⟨s.clause3, ExtStep.mem_clauses.2 (Or.inr (Or.inr rfl)), hc3.symm⟩
  · rintro ⟨D, hD, rfl⟩
    rcases ExtStep.mem_clauses.1 hD with rfl | rfl | rfl
    · exact Or.inl hc1.symm
    · exact Or.inr (Or.inl hc2.symm)
    · exact Or.inr (Or.inr hc3.symm)

theorem extCNF_map_relabel {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V → W) (hf : Function.Injective f) (seq : List (ExtStep V)) :
    extCNF (seq.map (ExtStep.relabel f hf)) = CNF.relabel f hf (extCNF seq) := by
  induction seq with
  | nil => simp
  | cons s rest ih =>
    simp only [List.map_cons, extCNF_cons, ExtStep.clauses_relabel, ih, CNF.relabel_union]

theorem CNF.vars_relabel {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V → W) (hf : Function.Injective f) (Γ : CNF V) :
    (CNF.relabel f hf Γ).vars = Γ.vars.image f := by
  ext w
  simp only [CNF.mem_vars, CNF.mem_relabel, Finset.mem_image, Clause.mem_vars]
  constructor
  · rintro ⟨_, ⟨C, hC, rfl⟩, b, hb⟩
    rw [Clause.lits_relabel, Finset.mem_image] at hb
    obtain ⟨⟨u, b'⟩, hu, hEq⟩ := hb
    simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at hEq
    exact ⟨u, ⟨C, hC, b', hu⟩, hEq.1⟩
  · rintro ⟨u, ⟨C, hC, b, hu⟩, rfl⟩
    exact ⟨C.relabel f hf, ⟨C, hC, rfl⟩, b,
      by rw [Clause.lits_relabel]; exact Finset.mem_image.2 ⟨(u, b), hu, rfl⟩⟩

theorem IsScopedExtensionSeq.relabel {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V → W) (hf : Function.Injective f) {Γ : CNF V} {seq : List (ExtStep V)}
    (h : IsScopedExtensionSeq Γ seq) :
    IsScopedExtensionSeq (CNF.relabel f hf Γ) (seq.map (ExtStep.relabel f hf)) := by
  induction h with
  | nil => exact .nil _
  | @cons Γ s rest hfresh hp hq _ ih =>
    refine .cons ?_ ?_ ?_ ?_
    · rw [CNF.vars_relabel, Finset.mem_image]
      rintro ⟨v, hv, hEq⟩
      exact hfresh (hf hEq ▸ hv)
    · rw [CNF.vars_relabel]
      exact Finset.mem_image_of_mem f hp
    · rw [CNF.vars_relabel]
      exact Finset.mem_image_of_mem f hq
    · have hEq : CNF.relabel f hf (Γ ∪ s.clauses) =
          CNF.relabel f hf Γ ∪ (s.relabel f hf).clauses := by
        rw [CNF.relabel_union, ExtStep.clauses_relabel]
      rwa [← hEq]

theorem ResDerivNoWeak.relabel {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V → W) (hf : Function.Injective f) {Γ Δ : CNF V} {N : ℕ}
    (h : ResDerivNoWeak Γ Δ N) :
    ResDerivNoWeak (CNF.relabel f hf Γ) (CNF.relabel f hf Δ) N := by
  induction h with
  | refl => exact .refl
  | @step Θ n C _ hstep ih =>
    rw [CNF.relabel_insert]
    refine ih.step (resStepNoWeak_iff.2 ?_)
    obtain ⟨D, hD, E, hE, v, hres⟩ := resStepNoWeak_iff.1 hstep
    obtain ⟨hpD, hnpE, hC⟩ := isResolvent_iff.1 hres
    refine ⟨D.relabel f hf, CNF.mem_relabel.2 ⟨D, hD, rfl⟩,
      E.relabel f hf, CNF.mem_relabel.2 ⟨E, hE, rfl⟩, f v, isResolvent_iff.2 ⟨?_, ?_, ?_⟩⟩
    · rw [Clause.lits_relabel]; exact Finset.mem_image.2 ⟨(v, true), hpD, rfl⟩
    · rw [Clause.lits_relabel]; exact Finset.mem_image.2 ⟨(v, false), hnpE, rfl⟩
    · ext ⟨w, b⟩
      simp only [Clause.lits_relabel, hC, Finset.image_union, Finset.mem_union,
        Finset.mem_image, Finset.mem_erase, Prod.exists, Prod.map_apply, id_eq, Prod.mk.injEq]
      constructor
      · rintro (⟨u, b', ⟨hne, hu⟩, rfl, rfl⟩ | ⟨u, b', ⟨hne, hu⟩, rfl, rfl⟩)
        · exact Or.inl ⟨fun he => hne (Prod.ext (hf (congrArg Prod.fst he))
            (congrArg (@Prod.snd W Bool) he)), ⟨u, b', hu, rfl, rfl⟩⟩
        · exact Or.inr ⟨fun he => hne (Prod.ext (hf (congrArg Prod.fst he))
            (congrArg (@Prod.snd W Bool) he)), ⟨u, b', hu, rfl, rfl⟩⟩
      · rintro (⟨hne, u, b', hu, rfl, rfl⟩ | ⟨hne, u, b', hu, rfl, rfl⟩)
        · exact Or.inl ⟨u, b', ⟨fun he => hne (by simpa using congrArg (Prod.map f id) he), hu⟩,
            rfl, rfl⟩
        · exact Or.inr ⟨u, b', ⟨fun he => hne (by simpa using congrArg (Prod.map f id) he), hu⟩,
            rfl, rfl⟩

/-- Cardinality of `extCNF seq` is at least `2 * seq.length` for any valid extension sequence. -/
theorem two_mul_length_le_card_extCNF {V : Type*} [DecidableEq V] {Γ : CNF V}
    {seq : List (ExtStep V)} (h : IsExtensionSeq Γ seq) :
    2 * seq.length ≤ (extCNF seq).card := by
  induction h with
  | nil => simp
  | @cons Γ s rest _ hrest ih =>
    rw [extCNF_cons, Finset.card_union_of_disjoint (disjoint_extStep_clauses_extCNF hrest),
      List.length_cons]
    have hne13 : s.clause1 ≠ s.clause3 := fun h => by
      have hm : (s.x, true) ∈ s.clause1.lits := h ▸ by simp
      simp only [ExtStep.lits_clause1, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Bool.true_eq_false, and_false, false_or] at hm
      exact s.x_ne_p (congrArg Prod.fst hm)
    have hsub : ({s.clause1, s.clause3} : CNF V) ⊆ s.clauses := by
      intro C hC
      rw [ExtStep.mem_clauses]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
    have h2 : 2 ≤ s.clauses.card := by
      simpa [Finset.card_pair hne13] using Finset.card_le_card hsub
    omega

/-- Given an extension sequence `seq` for `Γ` and a fresh finite set `Xvars` with
`seq.length ≤ Xvars.card` and `Disjoint Xvars Γ.vars`, there exists an injection `f : V → V`
fixing `Γ.vars` pointwise and mapping `extVars seq` into `Xvars`. -/
theorem exists_relabel_extVars {V : Type*} [DecidableEq V] {Γ : CNF V}
    {seq : List (ExtStep V)} (hseq : IsExtensionSeq Γ seq)
    {Xvars : Finset V} (hdisj : Disjoint Xvars Γ.vars) (hcard : seq.length ≤ Xvars.card) :
    ∃ (f : V → V) (hf : Function.Injective f),
      (∀ v ∈ Γ.vars, f v = v) ∧
      extVars (seq.map (ExtStep.relabel f hf)) ⊆ Xvars := by
  classical
  have hle : (extVars seq).card ≤ Xvars.card := by
    rw [extVars_eq, List.toFinset_card_of_nodup hseq.nodup_vars, List.length_map]
    exact hcard
  obtain ⟨S, hSX, hScard⟩ := Finset.exists_subset_card_eq hle
  have hdiff_eq : (extVars seq \ S).card = (S \ extVars seq).card := by
    have h1 := Finset.card_sdiff_add_card_inter (extVars seq) S
    have h2 := Finset.card_sdiff_add_card_inter S (extVars seq)
    rw [Finset.inter_comm] at h2
    omega
  let e : ↥(extVars seq \ S) ≃ ↥(S \ extVars seq) := Finset.equivOfCardEq hdiff_eq
  let swap : V → V := fun v =>
    if h1 : v ∈ extVars seq \ S then (e ⟨v, h1⟩).1
    else if h2 : v ∈ S \ extVars seq then (e.symm ⟨v, h2⟩).1
    else v
  have hswap_invol : Function.Involutive swap := by
    intro v
    dsimp only [swap]
    by_cases h1 : v ∈ extVars seq \ S
    · rw [dite_eq_left h1]
      have he : (e ⟨v, h1⟩).1 ∈ S \ extVars seq := (e ⟨v, h1⟩).2
      have hnot1 : (e ⟨v, h1⟩).1 ∉ extVars seq \ S := fun h =>
        (Finset.mem_sdiff.1 h).2 (Finset.mem_sdiff.1 he).1
      rw [dite_eq_right hnot1, dite_eq_left he]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨v, h1⟩)
    · rw [dite_eq_right h1]
      by_cases h2 : v ∈ S \ extVars seq
      · rw [dite_eq_left h2]
        have he : (e.symm ⟨v, h2⟩).1 ∈ extVars seq \ S := (e.symm ⟨v, h2⟩).2
        rw [dite_eq_left he]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨v, h2⟩)
      · rw [dite_eq_right h2, dite_eq_right h1, dite_eq_right h2]
  have hfix : ∀ v ∈ Γ.vars, swap v = v := by
    intro v hv
    have hnot1 : v ∉ extVars seq \ S := fun h =>
      Finset.disjoint_left.1 hseq.disjoint_vars (Finset.mem_sdiff.1 h).1 hv
    have hnot2 : v ∉ S \ extVars seq := fun h =>
      Finset.disjoint_left.1 hdisj (hSX (Finset.mem_sdiff.1 h).1) hv
    dsimp only [swap]
    rw [dite_eq_right hnot1, dite_eq_right hnot2]
  refine ⟨swap, hswap_invol.injective, hfix, ?_⟩
  intro w hw
  obtain ⟨t, ht, rfl⟩ := mem_extVars.1 hw
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
  have hsx : s.x ∈ extVars seq := mem_extVars.2 ⟨s, hs, rfl⟩
  change swap s.x ∈ Xvars
  dsimp only [swap]
  by_cases h1 : s.x ∈ extVars seq \ S
  · rw [dite_eq_left h1]
    exact hSX (Finset.mem_sdiff.1 (e ⟨s.x, h1⟩).2).1
  · rw [dite_eq_right h1]
    have hsxS : s.x ∈ S := by
      by_contra hnot
      exact h1 (Finset.mem_sdiff.2 ⟨hsx, hnot⟩)
    have hnot2 : s.x ∉ S \ extVars seq := fun h => (Finset.mem_sdiff.1 h).2 hsx
    rw [dite_eq_right hnot2]
    exact hSX hsxS

theorem CNF.relabel_eq_self_of_fix {V : Type*} [DecidableEq V] {f : V → V}
    (hf : Function.Injective f) {Γ : CNF V} (hfix : ∀ v ∈ Γ.vars, f v = v) :
    CNF.relabel f hf Γ = Γ := by
  ext C
  rw [CNF.mem_relabel]
  constructor
  · rintro ⟨D, hD, rfl⟩
    have hEq : D.relabel f hf = D := by
      ext ⟨v, b⟩
      simp only [Clause.lits_relabel, Finset.mem_image, Prod.exists, Prod.map_apply, id_eq,
        Prod.mk.injEq]
      constructor
      · rintro ⟨u, b', hu, rfl, rfl⟩
        rwa [hfix u (CNF.mem_vars.2 ⟨D, hD, Clause.mem_vars.2 ⟨b', hu⟩⟩)]
      · intro hv
        exact ⟨v, b, hv, hfix v (CNF.mem_vars.2 ⟨D, hD, Clause.mem_vars.2 ⟨b, hv⟩⟩), rfl⟩
    rwa [hEq]
  · intro hC
    refine ⟨C, hC, ?_⟩
    ext ⟨v, b⟩
    simp only [Clause.lits_relabel, Finset.mem_image, Prod.exists, Prod.map_apply, id_eq,
      Prod.mk.injEq]
    constructor
    · rintro ⟨u, b', hu, rfl, rfl⟩
      rwa [hfix u (CNF.mem_vars.2 ⟨C, hC, Clause.mem_vars.2 ⟨b', hu⟩⟩)]
    · intro hv
      exact ⟨v, b, hv, hfix v (CNF.mem_vars.2 ⟨C, hC, Clause.mem_vars.2 ⟨b, hv⟩⟩), rfl⟩

/-- The gadget CNF `X = { y ∨ x₁ ∨ ... ∨ x_k, y }` from Lemma 3 (Buss–Thapen [4, Lemma 2.2]). -/
def lemma3Gadget {V : Type*} [DecidableEq V] (y : V) (xs : Finset V) : CNF V :=
  let bigClause : Clause V :=
    ⟨insert (y, true) (xs.image (·, true)), by
      rintro ⟨⟨v, b⟩, h1, h2⟩
      simp only [Finset.mem_insert, Finset.mem_image, litNeg_mk, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
        rcases h2 with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> simp at h⟩
  {bigClause, Clause.unit (y, true)}

/-- **Lemma 3** (Buss–Thapen [4, Lemma 2.2]): If `Γ` has an extended resolution proof of size `m`,
and `y` and `xs` (`|xs| ≥ m`, `y ∉ xs`) are disjoint from `var(Γ)`, then `Γ ∪ X` admits a `BC⁻`
proof of size at most `4 * m`. -/
theorem lemma3_bcMinus_of_erProof {V : Type*} [DecidableEq V] {Γ : CNF V} {m : ℕ}
    (her : ERProof Γ m) {y : V} {xs : Finset V}
    (hyΓ : y ∉ Γ.vars) (hyxs : y ∉ xs) (hdisj : Disjoint xs Γ.vars) (hcard : m ≤ xs.card) :
    sizeBCMinus (Γ ∪ lemma3Gadget y xs) ≤ (4 * m : ℕ) := by
  obtain ⟨seq0, r0, hsc0, hres0, hle0⟩ := exists_scoped_erProof_le her
  have hlen0 : seq0.length ≤ xs.card := by
    have := two_mul_length_le_card_extCNF hsc0.toIsExtensionSeq
    omega
  obtain ⟨f, hf, hfix, hext_sub⟩ := exists_relabel_extVars hsc0.toIsExtensionSeq hdisj hlen0
  let seq := seq0.map (ExtStep.relabel f hf)
  have hsc : IsScopedExtensionSeq Γ seq := by
    simpa [CNF.relabel_eq_self_of_fix hf hfix] using hsc0.relabel f hf
  obtain ⟨Θ0, r, hrle, hΘ0, hempty0⟩ := exists_weakeningFree_resProof hres0
  have hΘ : ResDerivNoWeak (Γ ∪ extCNF seq) (CNF.relabel f hf Θ0) r := by
    have hEq : CNF.relabel f hf (Γ ∪ extCNF seq0) = Γ ∪ extCNF seq := by
      rw [CNF.relabel_union, CNF.relabel_eq_self_of_fix hf hfix, ← extCNF_map_relabel]
    simpa [hEq] using hΘ0.relabel f hf
  have hempty : Clause.empty ∈ CNF.relabel f hf Θ0 := by
    refine CNF.mem_relabel.2 ⟨Clause.empty, hempty0, ?_⟩
    ext l; simp
  let X := lemma3Gadget y xs
  let bigC : Clause V :=
    ⟨insert (y, true) (xs.image (·, true)), by
      rintro ⟨⟨v, b⟩, h1, h2⟩
      simp only [Finset.mem_insert, Finset.mem_image, litNeg_mk, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
        rcases h2 with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> simp at h⟩
  have hXeq : X = {bigC, Clause.unit (y, true)} := rfl
  have hXvars : X.vars = insert y xs := by
    ext v
    simp only [hXeq, CNF.mem_vars, Finset.mem_insert, Finset.mem_singleton, Clause.mem_vars]
    constructor
    · rintro ⟨_, rfl | rfl, b, h⟩
      · simp only [bigC, Finset.mem_insert, Finset.mem_image, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩ | ⟨u, hu, rfl, _⟩
        · exact Or.inl rfl
        · exact Or.inr hu
      · simp only [Clause.lits_unit, Finset.mem_singleton, Prod.mk.injEq] at h
        exact Or.inl h.1
    · rintro (rfl | hv)
      · exact ⟨Clause.unit (v, true), Or.inr rfl, true, by simp⟩
      · exact ⟨bigC, Or.inl rfl, true, by simp [bigC, hv]⟩
  have hStepSim : ∀ (slist : List (ExtStep V)) (Ψ Extra : CNF V),
      IsScopedExtensionSeq Ψ slist →
      y ∉ Ψ.vars →
      extVars slist ⊆ xs →
      Disjoint (extVars slist) Extra.vars →
      Extra.vars ⊆ (Ψ ∪ X).vars →
      ∃ (Δ' : CNF V),
        RedDerivNoNewVars .bc (Ψ ∪ Extra ∪ X) Δ' (5 * slist.length + 1) ∧
        Ψ ∪ extCNF slist ⊆ Δ' := by
    intro slist
    induction slist with
    | nil =>
      intro Ψ Extra _ _ _ _ _
      exact ⟨Ψ ∪ Extra ∪ X, RedDerivNoNewVars.refl, by simp⟩
    | @cons s rest ih =>
      intro Ψ Extra hsc_s hyΨ hext_xs hdisj_ex hExtra_vars
      cases hsc_s with
      | cons hfresh hp hq hrest =>
        have hsx_xs : s.x ∈ xs := hext_xs (by simp)
        have hy_ne_x : y ≠ s.x := fun he => hyxs (he ▸ hsx_xs)
        have hy_ne_p : y ≠ s.p.1 := fun he => hyΨ (he ▸ hp)
        have hy_ne_q : y ≠ s.q.1 := fun he => hyΨ (he ▸ hq)
        have hsx_not_ex : s.x ∉ Extra.vars :=
          Finset.disjoint_left.1 hdisj_ex (by simp)
        have hny_not_c1 : litNeg (y, false) ∉ s.clause1.lits := by
          simp only [litNeg_mk, Bool.not_false, ExtStep.lits_clause1, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq, Bool.true_eq_false, and_false, false_or]
          intro h; exact hy_ne_p (congrArg Prod.fst h)
        have hny_not_c2 : litNeg (y, false) ∉ s.clause2.lits := by
          simp only [litNeg_mk, Bool.not_false, ExtStep.lits_clause2, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq, Bool.true_eq_false, and_false, false_or]
          intro h; exact hy_ne_q (congrArg Prod.fst h)
        let g1 : Clause V := s.clause1.cons (y, false) hny_not_c1
        let g2 : Clause V := s.clause2.cons (y, false) hny_not_c2
        let Base := Ψ ∪ Extra ∪ X
        have hBase_vars : ∀ C : Clause V, C.vars ⊆ {y, s.x, s.p.1, s.q.1} → C.vars ⊆ Base.vars := by
          intro C hC v hv
          rw [CNF.vars_union, CNF.vars_union, hXvars]
          have := hC hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl | rfl
          · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
          · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hsx_xs)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hq)
        have hg1_blk : IsBlocked Base g1 := by
          refine isBlocked_iff.2
            ⟨(s.x, false), isBlockedFor_iff.2 ⟨by simp [g1], fun D hD hnp => ?_⟩⟩
          simp only [Base, Finset.mem_union] at hD
          rcases hD with (hDΨ | hDEx) | hDX
          · exact absurd (CNF.mem_vars.2 ⟨D, hDΨ, Clause.mem_vars.2 ⟨true, hnp⟩⟩) hfresh
          · exact absurd (CNF.mem_vars.2 ⟨D, hDEx, Clause.mem_vars.2 ⟨true, hnp⟩⟩) hsx_not_ex
          · simp only [hXeq, Finset.mem_insert, Finset.mem_singleton] at hDX
            rcases hDX with rfl | rfl
            · refine ⟨(y, true), ?_, ?_⟩
              · exact Finset.mem_union_right _ (Finset.mem_erase.2
                  ⟨fun h => hy_ne_x (congrArg Prod.fst h), by simp [bigC]⟩)
              · exact Finset.mem_union_left _ (Finset.mem_erase.2
                  ⟨fun h => hy_ne_x (congrArg Prod.fst h), by simp [g1]⟩)
            · simp only [litNeg_mk, Bool.not_false, Clause.lits_unit, Finset.mem_singleton,
                Prod.mk.injEq] at hnp
              exact absurd hnp.1.symm hy_ne_x
        have hg1_vars : g1.vars ⊆ Base.vars := hBase_vars g1 fun v hv => by
          obtain ⟨b, hb⟩ := Clause.mem_vars.1 hv
          simp only [g1, Clause.lits_cons, ExtStep.lits_clause1, Finset.mem_insert,
            Finset.mem_singleton] at hb
          rcases hb with h | h | h
          · simp [show v = y from congrArg Prod.fst h]
          · simp [show v = s.x from congrArg Prod.fst h]
          · simp [show v = s.p.1 from congrArg Prod.fst h]
        let Δ1 := insert g1 Base
        have hc1_res : ResStep Δ1 s.clause1 := resStep_iff.2 <| Or.inl
          ⟨Clause.unit (y, true), Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (by simp [hXeq])), g1, Finset.mem_insert_self _ _, y,
            isResolvent_iff.2 ⟨by simp, by simp [g1], by
              ext l
              simp only [Clause.lits_unit, Finset.erase_singleton, Finset.empty_union, g1,
                Clause.lits_cons, Finset.mem_erase, Finset.mem_insert]
              constructor
              · intro hl
                refine ⟨fun h => ?_, Or.inr hl⟩
                rw [h] at hl
                simp only [ExtStep.lits_clause1, Finset.mem_insert, Finset.mem_singleton] at hl
                rcases hl with he | he
                · exact hy_ne_x (congrArg Prod.fst he)
                · exact hy_ne_p (congrArg Prod.fst he)
              · rintro ⟨hne, rfl | hl⟩
                · exact absurd rfl hne
                · exact hl⟩⟩
        have hc1_vars : s.clause1.vars ⊆ Base.vars := hBase_vars s.clause1 fun v hv => by
          obtain ⟨b, hb⟩ := Clause.mem_vars.1 hv
          simp only [ExtStep.lits_clause1, Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with h | h
          · simp [show v = s.x from congrArg Prod.fst h]
          · simp [show v = s.p.1 from congrArg Prod.fst h]
        let Δ2 := insert s.clause1 Δ1
        have hg2_blk : IsBlocked Δ2 g2 := by
          refine isBlocked_iff.2
            ⟨(s.x, false), isBlockedFor_iff.2 ⟨by simp [g2], fun D hD hnp => ?_⟩⟩
          simp only [Δ2, Δ1, Base, Finset.mem_insert, Finset.mem_union] at hD
          rcases hD with rfl | rfl | (hDΨ | hDEx) | hDX
          · simp only [litNeg_mk, Bool.not_false, ExtStep.lits_clause1, Finset.mem_insert,
              Finset.mem_singleton, Prod.mk.injEq, Bool.true_eq_false, and_false, false_or] at hnp
            exact absurd (congrArg Prod.fst hnp) s.x_ne_p
          · simp only [litNeg_mk, Bool.not_false, g1, Clause.lits_cons, ExtStep.lits_clause1,
              Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Bool.true_eq_false,
              and_false, false_or] at hnp
            exact absurd (congrArg Prod.fst hnp) s.x_ne_p
          · exact absurd (CNF.mem_vars.2 ⟨D, hDΨ, Clause.mem_vars.2 ⟨true, hnp⟩⟩) hfresh
          · exact absurd (CNF.mem_vars.2 ⟨D, hDEx, Clause.mem_vars.2 ⟨true, hnp⟩⟩) hsx_not_ex
          · simp only [hXeq, Finset.mem_insert, Finset.mem_singleton] at hDX
            rcases hDX with rfl | rfl
            · refine ⟨(y, true), ?_, ?_⟩
              · exact Finset.mem_union_right _ (Finset.mem_erase.2
                  ⟨fun h => hy_ne_x (congrArg Prod.fst h), by simp [bigC]⟩)
              · exact Finset.mem_union_left _ (Finset.mem_erase.2
                  ⟨fun h => hy_ne_x (congrArg Prod.fst h), by simp [g2]⟩)
            · simp only [litNeg_mk, Bool.not_false, Clause.lits_unit, Finset.mem_singleton,
                Prod.mk.injEq] at hnp
              exact absurd hnp.1.symm hy_ne_x
        have hg2_vars : g2.vars ⊆ Base.vars := hBase_vars g2 fun v hv => by
          obtain ⟨b, hb⟩ := Clause.mem_vars.1 hv
          simp only [g2, Clause.lits_cons, ExtStep.lits_clause2, Finset.mem_insert,
            Finset.mem_singleton] at hb
          rcases hb with h | h | h
          · simp [show v = y from congrArg Prod.fst h]
          · simp [show v = s.x from congrArg Prod.fst h]
          · simp [show v = s.q.1 from congrArg Prod.fst h]
        let Δ3 := insert g2 Δ2
        have hc2_res : ResStep Δ3 s.clause2 := resStep_iff.2 <| Or.inl
          ⟨Clause.unit (y, true), Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_union_right _ (by simp [hXeq])))),
            g2, Finset.mem_insert_self _ _, y,
            isResolvent_iff.2 ⟨by simp, by simp [g2], by
              ext l
              simp only [Clause.lits_unit, Finset.erase_singleton, Finset.empty_union, g2,
                Clause.lits_cons, Finset.mem_erase, Finset.mem_insert]
              constructor
              · intro hl
                refine ⟨fun h => ?_, Or.inr hl⟩
                rw [h] at hl
                simp only [ExtStep.lits_clause2, Finset.mem_insert, Finset.mem_singleton] at hl
                rcases hl with he | he
                · exact hy_ne_x (congrArg Prod.fst he)
                · exact hy_ne_q (congrArg Prod.fst he)
              · rintro ⟨hne, rfl | hl⟩
                · exact absurd rfl hne
                · exact hl⟩⟩
        have hc2_vars : s.clause2.vars ⊆ Base.vars := hBase_vars s.clause2 fun v hv => by
          obtain ⟨b, hb⟩ := Clause.mem_vars.1 hv
          simp only [ExtStep.lits_clause2, Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with h | h
          · simp [show v = s.x from congrArg Prod.fst h]
          · simp [show v = s.q.1 from congrArg Prod.fst h]
        let Δ4 := insert s.clause2 Δ3
        have hc3_blk : IsBlocked Δ4 s.clause3 := by
          refine isBlocked_iff.2 ⟨(s.x, true), isBlockedFor_iff.2 ⟨by simp, fun D hD hnp => ?_⟩⟩
          simp only [Δ4, Δ3, Δ2, Δ1, Base, Finset.mem_insert, Finset.mem_union] at hD
          rcases hD with rfl | rfl | rfl | rfl | (hDΨ | hDEx) | hDX
          · refine ⟨s.q, Finset.mem_union_right _ (Finset.mem_erase.2
                ⟨fun h => s.x_ne_q (congrArg Prod.fst h).symm, by simp⟩),
              Finset.mem_union_left _ (Finset.mem_erase.2
                ⟨fun h => s.x_ne_q (by simpa using (congrArg Prod.fst h).symm), by simp⟩)⟩
          · refine ⟨s.q, Finset.mem_union_right _ (Finset.mem_erase.2
                ⟨fun h => s.x_ne_q (congrArg Prod.fst h).symm, by simp [g2]⟩),
              Finset.mem_union_left _ (Finset.mem_erase.2
                ⟨fun h => s.x_ne_q (by simpa using (congrArg Prod.fst h).symm), by simp⟩)⟩
          · refine ⟨s.p, Finset.mem_union_right _ (Finset.mem_erase.2
                ⟨fun h => s.x_ne_p (congrArg Prod.fst h).symm, by simp⟩),
              Finset.mem_union_left _ (Finset.mem_erase.2
                ⟨fun h => s.x_ne_p (by simpa using (congrArg Prod.fst h).symm), by simp⟩)⟩
          · refine ⟨s.p, Finset.mem_union_right _ (Finset.mem_erase.2
                ⟨fun h => s.x_ne_p (congrArg Prod.fst h).symm, by simp [g1]⟩),
              Finset.mem_union_left _ (Finset.mem_erase.2
                ⟨fun h => s.x_ne_p (by simpa using (congrArg Prod.fst h).symm), by simp⟩)⟩
          · exact absurd (CNF.mem_vars.2 ⟨D, hDΨ, Clause.mem_vars.2 ⟨false, hnp⟩⟩) hfresh
          · exact absurd (CNF.mem_vars.2 ⟨D, hDEx, Clause.mem_vars.2 ⟨false, hnp⟩⟩) hsx_not_ex
          · simp only [hXeq, Finset.mem_insert, Finset.mem_singleton] at hDX
            rcases hDX with rfl | rfl
            · simp only [litNeg_mk, Bool.not_true, bigC, Finset.mem_insert, Finset.mem_image,
                Prod.mk.injEq, Bool.false_eq_true, and_false, false_or] at hnp
              rcases hnp with ⟨_, _, _, hc⟩
              exact Bool.noConfusion hc
            · simp only [litNeg_mk, Bool.not_true, Clause.lits_unit, Finset.mem_singleton,
                Prod.mk.injEq, Bool.false_eq_true, and_false] at hnp
        have hc3_vars : s.clause3.vars ⊆ Base.vars := hBase_vars s.clause3 fun v hv => by
          obtain ⟨b, hb⟩ := Clause.mem_vars.1 hv
          simp only [ExtStep.lits_clause3, Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with h | h | h
          · simp [show v = s.x from congrArg Prod.fst h]
          · simp [show v = s.p.1 by simpa using congrArg Prod.fst h]
          · simp [show v = s.q.1 by simpa using congrArg Prod.fst h]
        let Δ5 := insert s.clause3 Δ4
        have h5 : RedDerivNoNewVars .bc Base Δ5 6 :=
          ((((RedDerivNoNewVars.refl.step (redStep_iff.2 (Or.inr (isRed_bc_iff.2 hg1_blk)))
              hg1_vars).step
            (redStep_iff.2 (Or.inl hc1_res)) hc1_vars).step
            (redStep_iff.2 (Or.inr (isRed_bc_iff.2 hg2_blk))) hg2_vars).step
            (redStep_iff.2 (Or.inl hc2_res)) hc2_vars).step
            (redStep_iff.2 (Or.inr (isRed_bc_iff.2 hc3_blk))) hc3_vars
        let Extra' := insert g1 (insert g2 Extra)
        have hΔ5_eq : Δ5 = (Ψ ∪ s.clauses) ∪ Extra' ∪ X := by
          ext D
          simp only [Δ5, Δ4, Δ3, Δ2, Δ1, Base, Extra', ExtStep.clauses_eq,
            Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl | rfl | (hΨ | hE) | hX)
            · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
            · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
            · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
            · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inl (Or.inl (Or.inl hΨ))
            · exact Or.inl (Or.inr (Or.inr (Or.inr hE)))
            · exact Or.inr hX
          · rintro (((hΨ | (rfl | rfl | rfl)) | (rfl | rfl | hE)) | hX)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl hΨ))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr hE))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hX)))))
        have hyΨ' : y ∉ (Ψ ∪ s.clauses).vars := by
          rw [CNF.vars_union, s.vars_clauses, Finset.mem_union, Finset.mem_insert,
            Finset.mem_insert, Finset.mem_singleton]
          rintro (h | rfl | rfl | rfl)
          · exact hyΨ h
          · exact hy_ne_x rfl
          · exact hy_ne_p rfl
          · exact hy_ne_q rfl
        have hrest_xs : extVars rest ⊆ xs := fun v hv => hext_xs (by simp [hv])
        have hdisj_rest_Ex' : Disjoint (extVars rest) Extra'.vars := by
          refine Finset.disjoint_left.2 fun v hv hvEx => ?_
          have hv_not_sc : v ∉ (Ψ ∪ s.clauses).vars :=
            Finset.disjoint_left.1 hrest.toIsExtensionSeq.disjoint_vars hv
          simp only [Extra', CNF.vars_insert, Finset.mem_union] at hvEx
          rcases hvEx with hv1 | hv2 | hvE
          · obtain ⟨b, hb⟩ := Clause.mem_vars.1 hv1
            simp only [g1, Clause.lits_cons, ExtStep.lits_clause1, Finset.mem_insert,
              Finset.mem_singleton] at hb
            rcases hb with h | h | h
            · exact hyxs ((show v = y from congrArg Prod.fst h) ▸ hrest_xs hv)
            · exact hv_not_sc (by
                rw [CNF.vars_union, s.vars_clauses, show v = s.x from congrArg Prod.fst h]
                exact Finset.mem_union_right _ (Finset.mem_insert_self _ _))
            · exact hv_not_sc (by
                rw [CNF.vars_union, show v = s.p.1 from congrArg Prod.fst h]
                exact Finset.mem_union_left _ hp)
          · obtain ⟨b, hb⟩ := Clause.mem_vars.1 hv2
            simp only [g2, Clause.lits_cons, ExtStep.lits_clause2, Finset.mem_insert,
              Finset.mem_singleton] at hb
            rcases hb with h | h | h
            · exact hyxs ((show v = y from congrArg Prod.fst h) ▸ hrest_xs hv)
            · exact hv_not_sc (by
                rw [CNF.vars_union, s.vars_clauses, show v = s.x from congrArg Prod.fst h]
                exact Finset.mem_union_right _ (Finset.mem_insert_self _ _))
            · exact hv_not_sc (by
                rw [CNF.vars_union, show v = s.q.1 from congrArg Prod.fst h]
                exact Finset.mem_union_left _ hq)
          · exact Finset.disjoint_left.1 hdisj_ex (by simp [hv]) hvE
        have hEx'_vars : Extra'.vars ⊆ ((Ψ ∪ s.clauses) ∪ X).vars := by
          intro v hv
          have hsubB : Base.vars ⊆ ((Ψ ∪ s.clauses) ∪ X).vars := by
            intro u hu
            simp only [Base, CNF.vars_union, Finset.mem_union] at hu ⊢
            rcases hu with (h1 | h2) | h3
            · exact Or.inl (Or.inl h1)
            · have := hExtra_vars h2
              rw [CNF.vars_union, Finset.mem_union] at this
              rcases this with ha | hb
              · exact Or.inl (Or.inl ha)
              · exact Or.inr hb
            · exact Or.inr h3
          simp only [Extra', CNF.vars_insert, Finset.mem_union] at hv
          rcases hv with h1 | h2 | h3
          · exact hsubB (hg1_vars h1)
          · exact hsubB (hg2_vars h2)
          · exact hsubB (by
              simp only [Base, CNF.vars_union, Finset.mem_union]
              exact Or.inl (Or.inr h3))
        obtain ⟨Δ', hder', hsub'⟩ := ih (Ψ ∪ s.clauses) Extra' hrest hyΨ' hrest_xs hdisj_rest_Ex'
          hEx'_vars
        rw [← hΔ5_eq] at hder'
        have hcomb := h5.trans hder'
        have hlen_eq : 6 + (5 * rest.length + 1) - 1 = 5 * (s :: rest).length + 1 := by
          simp; omega
        rw [hlen_eq] at hcomb
        refine ⟨Δ', hcomb, ?_⟩
        simpa [extCNF_cons, Finset.union_assoc] using hsub'
  obtain ⟨Δ', hbc1, hsub'⟩ := hStepSim seq Γ ∅ hsc hyΓ hext_sub (by simp) (by simp)
  simp only [Finset.union_empty] at hbc1
  have hres_mono : ResDerivNoWeak Δ' (CNF.relabel f hf Θ0 ∪ Δ') r := by
    have h1 := hΘ.mono_union Δ'
    rwa [Finset.union_eq_right.2 hsub'] at h1
  have hbc2 : RedDerivNoNewVars .bc Δ' (CNF.relabel f hf Θ0 ∪ Δ') r :=
    hres_mono.toRedDerivNoNewVars .bc
  have hbc := hbc1.trans hbc2
  have hbound : 5 * seq.length + 1 + r - 1 ≤ 4 * m := by
    have h1 : 2 * seq0.length ≤ (extCNF seq0).card :=
      two_mul_length_le_card_extCNF hsc0.toIsExtensionSeq
    have h2 : seq.length = seq0.length := List.length_map _
    have hrpos := hΘ.pos
    omega
  exact (sizeRedMinus_le_of_proof
    (redProofNoNewVars_iff.2 ⟨CNF.relabel f hf Θ0 ∪ Δ', hbc, Finset.mem_union_left _ hempty⟩)).trans
    (Nat.cast_le.2 hbound)

end Papers.lipics_itcs_2023_101
