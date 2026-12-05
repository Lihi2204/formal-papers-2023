module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan F. F. da Silva, Rafael C. S.
   Schouery, "Solving Cutting Stock Problems via an Extended Ryan-Foster Branching Scheme and
   Fast Column Generation", arXiv:2308.03595, https://arxiv.org/abs/2308.03595. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03595.Defs
public import Mathlib.Logic.Relation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sigma

/-!
# Conflict Propagation for the Extended Ryan-Foster Branching Scheme
Section 3 (`sec::conflicts`) & Appendix A (`app::propagation`) of `article.tex`
(`arXiv:2308.03595`).
## Main declarations
- `OriginalItem`, `superWeight`, `IsActivePartition`, `demandOfSize`, `IsBaseFeasible`,
  `SolutionEquiv`, `solutionEquiv_equivalence`, `solutionEquiv_feasible`, `solutionEquiv_obj`.
- `groupedBranchLeft`, `groupedBranchRight`, `BBNodeState`, `AncPath`, `BBTree`,
  `DfsLeftFirstInvariant`, `claim_left_new_superitem_conflicts`,
  `claim_left_existing_superitem_conflicts`, `claim_right_same_size_conflicts`,
  `conflict_propagation_soundness`, `witness_conflict_propagation`.
## Source correspondence
- `article.tex:126, 166, 223, 838-845`: `OriginalItem`, `superWeight`, `IsActivePartition`,
  `demandOfSize`, `BBNodeState`, `branchLeft`, `branchRight`.
- `article.tex:227-229` (`definition::equivalance`): `SolutionSwapStep`, `SolutionEquiv`.
- `article.tex:231-233` (`definition::scheme`): `groupedBranchLeft`, `groupedBranchRight`.
- `article.tex:851-877` (Claims 1–3) & `235-237, 879` (`lemma::propagation`).
## Formalization notes: None.
-/

public section
namespace Papers.arxiv_2308_03595
open Finset

/-! ### 1. Superitems, Original Item Tokens, and Active Partitions -/

section Superitems
section Orig
variable {ι : Type*} (inst : CspInstance ι)
/-- Original item tokens `(i, r)` (`0 ≤ r < inst.demand i`) for CSP instance `inst`. -/
@[expose] def OriginalItem : Type _ := Σ i : ι, Fin (inst.demand i)
/-- Scoped decidable equality on `OriginalItem inst`. -/
scoped instance instDecidableEqOriginalItem [DecidableEq ι] : DecidableEq (OriginalItem inst) :=
  inferInstanceAs (DecidableEq (Σ _ : ι, Fin _))
/-- Scoped `Fintype` instance on `OriginalItem inst`. -/
scoped instance instFintypeOriginalItem [Fintype ι] : Fintype (OriginalItem inst) :=
  inferInstanceAs (Fintype (Σ _ : ι, Fin _))
/-- Size of an original item token `t` under `inst`. -/
def originalItemSize (t : OriginalItem inst) : ℕ := inst.size t.1
lemma originalItemSize_def : originalItemSize inst = fun t ↦ inst.size t.1 := by rfl
@[simp] lemma originalItemSize_apply (t) : originalItemSize inst t = inst.size t.1 := by rfl
end Orig

variable {τ : Type*}
/-- Total weight `w_S = ∑_{x ∈ S} w_x` of a superitem or subset `S : Finset τ`. -/
def superWeight (w : τ → ℕ) (S : Finset τ) : ℕ := ∑ x ∈ S, w x
lemma superWeight_def (w : τ → ℕ) (S : Finset τ) : superWeight w S = ∑ x ∈ S, w x := by rfl
@[simp] lemma superWeight_singleton (w : τ → ℕ) (x : τ) : superWeight w {x} = w x := by
  simp [superWeight_def]
lemma superWeight_le_of_subset (w : τ → ℕ) {A B : Finset τ} (h : A ⊆ B) :
    superWeight w A ≤ superWeight w B := sum_le_sum_of_subset h
lemma superWeight_pos {w : τ → ℕ} (hw : ∀ x, 0 < w x) {S : Finset τ} (hS : S.Nonempty) :
    0 < superWeight w S := let ⟨x, hx⟩ := hS
  (hw x).trans_le (by simpa using superWeight_le_of_subset w (singleton_subset_iff.mpr hx))
lemma superWeight_union_disjoint [DecidableEq τ] (w : τ → ℕ) {A B : Finset τ}
    (hd : Disjoint A B) : superWeight w (A ∪ B) = superWeight w A + superWeight w B := by
  simp [superWeight_def, sum_union hd]
lemma superWeight_sdiff_add [DecidableEq τ] (w : τ → ℕ) {A B : Finset τ} (hAB : A ⊆ B) :
    superWeight w (B \ A) + superWeight w A = superWeight w B := by
  simpa [superWeight_def] using sum_sdiff hAB
/-- Size-grouped demand `d_s`: number of active superitems of weight `s`. -/
def demandOfSize (w : τ → ℕ) (active : Finset (Finset τ)) (s : ℕ) : ℕ :=
  (active.filter fun S ↦ superWeight w S = s).card
lemma demandOfSize_def (w : τ → ℕ) (active : Finset (Finset τ)) (s : ℕ) :
    demandOfSize w active s = (active.filter fun S ↦ superWeight w S = s).card := by rfl

section Partition
variable [Fintype τ] [DecidableEq τ]
/-- Active superitems `active` partition `Finset.univ` into nonempty disjoint subsets. -/
def IsActivePartition (active : Finset (Finset τ)) : Prop :=
  (∀ S ∈ active, S.Nonempty) ∧ (∀ A ∈ active, ∀ B ∈ active, A ≠ B → Disjoint A B) ∧
    active.biUnion id = Finset.univ
@[simp] lemma isActivePartition_iff {act : Finset (Finset τ)} : IsActivePartition act ↔
    ((∀ S ∈ act, S.Nonempty) ∧ (∀ A ∈ act, ∀ B ∈ act, A ≠ B → Disjoint A B) ∧
      act.biUnion id = Finset.univ) := Iff.rfl
lemma IsActivePartition.root :
    IsActivePartition (Finset.univ.image (fun t : τ ↦ ({t} : Finset τ))) :=
  ⟨fun _ h ↦ let ⟨t, _, ht⟩ := mem_image.mp h; ht ▸ singleton_nonempty t, fun _ hA _ hB hn ↦
    let ⟨_, _, ea⟩ := mem_image.mp hA; let ⟨_, _, eb⟩ := mem_image.mp hB
    ea ▸ eb ▸ disjoint_singleton.mpr fun h ↦ hn (ea ▸ eb ▸ congrArg _ h), by ext; simp⟩
lemma IsActivePartition.merge {act : Finset (Finset τ)} (hp : IsActivePartition act)
    {i j : Finset τ} (hi : i ∈ act) (hj : j ∈ act) :
    IsActivePartition (insert (i ∪ j) ((act.erase i).erase j)) := by
  rcases hp with ⟨hne, hdisj, huniv⟩; refine ⟨fun S h ↦ ?_, fun A hA B hB hAB ↦ ?_, ?_⟩
  · simp only [mem_insert, mem_erase] at h
    rcases h with rfl | ⟨_, _, hS⟩; exacts [(hne i hi).inl, hne S hS]
  · simp only [mem_insert, mem_erase] at hA hB
    rcases hA with rfl | ⟨hAj, hAi, hAm⟩ <;> rcases hB with rfl | ⟨hBj, hBi, hBm⟩
    exacts [(hAB rfl).elim,
      disjoint_union_left.mpr ⟨hdisj i hi _ hBm hBi.symm, hdisj j hj _ hBm hBj.symm⟩,
      disjoint_union_right.mpr ⟨hdisj _ hAm i hi hAi, hdisj _ hAm j hj hAj⟩,
      hdisj _ hAm _ hBm hAB]
  · ext x; simp only [mem_biUnion, mem_insert, mem_erase, id_eq, mem_univ, iff_true]
    obtain ⟨S, hS, hx⟩ := mem_biUnion.mp (huniv.symm ▸ mem_univ x)
    exact if h1 : S = i then ⟨i ∪ j, .inl rfl, mem_union_left _ (h1 ▸ hx)⟩
      else if h2 : S = j then ⟨i ∪ j, .inl rfl, mem_union_right _ (h2 ▸ hx)⟩
      else ⟨S, .inr ⟨h2, h1, hS⟩, hx⟩
lemma demandOfSize_merge_new {w : τ → ℕ} (hw : ∀ x, 0 < w x) {act : Finset (Finset τ)}
    (hp : IsActivePartition act) {i j : Finset τ} (hi : i ∈ act) (hj : j ∈ act) (hij : i ≠ j) :
    demandOfSize w (insert (i ∪ j) ((act.erase i).erase j))
        (superWeight w i + superWeight w j) =
      demandOfSize w act (superWeight w i + superWeight w j) + 1 := by
  classical set s := superWeight w i + superWeight w j; rcases hp with ⟨hne, hdisj, _⟩
  have hwi := superWeight_pos hw (hne i hi); have hwj := superWeight_pos hw (hne j hj)
  have hwij := superWeight_union_disjoint w (hdisj i hi j hj hij)
  have hne_i : i ∪ j ∉ act := fun hm ↦ let ⟨y, hy⟩ := hne i hi
    disjoint_left.mp (hdisj _ hm _ hi fun h ↦ by have := congrArg (superWeight w) h; omega)
      (mem_union_left _ hy) hy
  have hfilt : (insert (i ∪ j) ((act.erase i).erase j)).filter (fun S ↦ superWeight w S = s) =
      insert (i ∪ j) (act.filter fun S ↦ superWeight w S = s) := by
    ext S; simp only [mem_filter, mem_insert, mem_erase]
    exact ⟨fun h ↦ h.1.elim .inl (fun r ↦ .inr ⟨r.2.2, h.2⟩), fun h ↦ h.elim (fun e ↦ ⟨.inl e,
      e ▸ hwij⟩) (fun r ↦ ⟨.inr ⟨by rintro rfl; omega, by rintro rfl; omega, r.1⟩, r.2⟩)⟩
  simp [demandOfSize_def, hfilt, hne_i]
end Partition
end Superitems

/-! ### 2. Base Solutions and Swap Equivalence (`definition::equivalance`) -/

section EquivalenceClasses
variable {τ : Type*}
/-- Objective value `z(λ)` of solution `sol`: number of patterns/bins used. -/
def solObj (sol : Finset (Finset τ)) : ℕ := sol.card
lemma solObj_def (sol : Finset (Finset τ)) : solObj sol = sol.card := by rfl
section SwapOps
variable [DecidableEq τ] (sol : Finset (Finset τ)) (P₁ P₂ A S : Finset τ)
/-- Single swap operation exchanging `A ⊆ P₁` with `S ⊆ P₂` between `P₁, P₂ ∈ sol`. -/
def swapBlocks : Finset (Finset τ) :=
  insert ((P₂ \ S) ∪ A) (insert ((P₁ \ A) ∪ S) ((sol.erase P₁).erase P₂))
lemma swapBlocks_def : swapBlocks sol P₁ P₂ A S =
    insert ((P₂ \ S) ∪ A) (insert ((P₁ \ A) ∪ S) ((sol.erase P₁).erase P₂)) := by rfl
lemma swapBlocks_mem_left : (P₁ \ A) ∪ S ∈ swapBlocks sol P₁ P₂ A S :=
  mem_insert_of_mem (mem_insert_self _ _)
lemma swapBlocks_mem_right : (P₂ \ S) ∪ A ∈ swapBlocks sol P₁ P₂ A S := mem_insert_self _ _
lemma swapBlocks_mem_other {sol : Finset (Finset τ)} {P₁ P₂ A S Q : Finset τ} (hQ : Q ∈ sol)
    (hQ1 : Q ≠ P₁) (hQ2 : Q ≠ P₂) : Q ∈ swapBlocks sol P₁ P₂ A S :=
  mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hQ2, mem_erase.mpr ⟨hQ1, hQ⟩⟩))
end SwapOps

section BaseEqv
variable [Fintype τ] [DecidableEq τ]
/-- Base CSP feasibility (`article.tex:128, 228`): `sol` partitions items into bins ≤ `W`. -/
def IsBaseFeasible (w : τ → ℕ) (W : ℕ) (sol : Finset (Finset τ)) : Prop :=
  IsActivePartition sol ∧ ∀ P ∈ sol, superWeight w P ≤ W
@[simp] lemma isBaseFeasible_iff {w : τ → ℕ} {W : ℕ} {sol : Finset (Finset τ)} :
    IsBaseFeasible w W sol ↔ (IsActivePartition sol ∧ ∀ P ∈ sol, superWeight w P ≤ W) := Iff.rfl
lemma swapBlocks_partition {sol : Finset (Finset τ)} (hp : IsActivePartition sol)
    {P₁ P₂ A S : Finset τ} (hP1 : P₁ ∈ sol) (hP2 : P₂ ∈ sol) (hP12 : P₁ ≠ P₂)
    (hAP1 : A ⊆ P₁) (hSP2 : S ⊆ P₂) (hAne : A.Nonempty) (hSne : S.Nonempty) :
    IsActivePartition (swapBlocks sol P₁ P₂ A S) := by
  rcases hp with ⟨hne, hdisj, huniv⟩; have hd12 := hdisj P₁ hP1 P₂ hP2 hP12
  have hm : Disjoint ((P₂ \ S) ∪ A) ((P₁ \ A) ∪ S) := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr
      ⟨hd12.symm.mono sdiff_subset sdiff_subset, disjoint_sdiff_self_left⟩,
      disjoint_union_right.mpr ⟨disjoint_sdiff_self_right, hd12.mono hAP1 hSP2⟩⟩
  have hr {R} (hRm : R ∈ sol) (h1 : R ≠ P₁) (h2 : R ≠ P₂) :
      Disjoint R ((P₁ \ A) ∪ S) ∧ Disjoint R ((P₂ \ S) ∪ A) := And.intro
    (disjoint_union_right.mpr ⟨(hdisj _ hRm _ hP1 h1).mono_right sdiff_subset,
      (hdisj _ hRm _ hP2 h2).mono_right hSP2⟩) (disjoint_union_right.mpr
      ⟨(hdisj _ hRm _ hP2 h2).mono_right sdiff_subset, (hdisj _ hRm _ hP1 h1).mono_right hAP1⟩)
  refine ⟨fun Q hQ ↦ ?_, fun Q₁ h1 Q₂ h2 hne' ↦ ?_, ?_⟩
  · simp only [swapBlocks, mem_insert, mem_erase] at hQ; rcases hQ with rfl | rfl | ⟨_, _, hQ⟩
    exacts [hAne.mono subset_union_right, hSne.mono subset_union_right, hne Q hQ]
  · simp only [swapBlocks, mem_insert, mem_erase] at h1 h2
    rcases h1 with rfl | rfl | ⟨h12, h11, h1m⟩ <;> rcases h2 with rfl | rfl | ⟨h22, h21, h2m⟩
    exacts [(hne' rfl).elim, hm, (hr h2m h21 h22).2.symm, hm.symm, (hne' rfl).elim,
      (hr h2m h21 h22).1.symm, (hr h1m h11 h12).2, (hr h1m h11 h12).1, hdisj _ h1m _ h2m hne']
  · ext x; simp only [mem_biUnion, id_eq, mem_univ, iff_true]
    obtain ⟨Q, hQ, hx⟩ := mem_biUnion.mp (huniv.symm ▸ mem_univ x)
    exact if hA : x ∈ A then ⟨_, swapBlocks_mem_right _ _ _ _ _, mem_union_right _ hA⟩
      else if hS : x ∈ S then ⟨_, swapBlocks_mem_left _ _ _ _ _, mem_union_right _ hS⟩
      else if h1 : Q = P₁ then
        ⟨_, swapBlocks_mem_left _ _ _ _ _, mem_union_left _ (mem_sdiff.mpr ⟨h1 ▸ hx, hA⟩)⟩
      else if h2 : Q = P₂ then
        ⟨_, swapBlocks_mem_right _ _ _ _ _, mem_union_left _ (mem_sdiff.mpr ⟨h2 ▸ hx, hS⟩)⟩
      else ⟨Q, swapBlocks_mem_other hQ h1 h2, hx⟩
lemma swapBlocks_obj {sol : Finset (Finset τ)} (hp : IsActivePartition sol)
    {P₁ P₂ A S : Finset τ} (hP1 : P₁ ∈ sol) (hP2 : P₂ ∈ sol) (hP12 : P₁ ≠ P₂)
    (hAP1 : A ⊆ P₁) (hSP2 : S ⊆ P₂) (hAne : A.Nonempty) (hSne : S.Nonempty) :
    solObj (swapBlocks sol P₁ P₂ A S) = solObj sol := by
  have hd := hp.2.1
  have hm {X U P Q} (hUn : U.Nonempty) (hU : U ⊆ P) (hP : P ∈ sol) (hQ : Q ∈ sol)
      (hQP : Q ≠ P) : X ∪ U ≠ Q := fun e ↦ let ⟨_, hx⟩ := hUn
    disjoint_left.mp (hd _ hQ _ hP hQP) (e ▸ mem_union_right _ hx) (hU hx)
  have hn1 : (P₁ \ A) ∪ S ∉ (sol.erase P₁).erase P₂ := fun h ↦
    hm hSne hSP2 hP2 (mem_of_mem_erase (mem_erase.mp h).2) (mem_erase.mp h).1 rfl
  have hn2 : (P₂ \ S) ∪ A ∉ insert ((P₁ \ A) ∪ S) ((sol.erase P₁).erase P₂) := fun h ↦
    (mem_insert.mp h).elim (fun e ↦ let ⟨_, hx⟩ := hSne
      (mem_union.mp (e ▸ mem_union_right _ hx)).elim (fun hs ↦ (mem_sdiff.mp hs).2 hx)
        fun hA ↦ disjoint_left.mp ((hd _ hP1 _ hP2 hP12).mono hAP1 hSP2) hA hx)
      (fun h' ↦ hm hAne hAP1 hP1 (mem_of_mem_erase (mem_of_mem_erase h'))
        (mem_erase.mp (mem_of_mem_erase h')).1 rfl)
  rw [solObj_def, solObj_def, swapBlocks, card_insert_of_notMem hn2, card_insert_of_notMem hn1,
    card_erase_of_mem (mem_erase.mpr ⟨hP12.symm, hP2⟩), card_erase_of_mem hP1]
  have := one_lt_card.mpr ⟨P₁, hP1, P₂, hP2, hP12⟩; omega
/-- Single-step swap relation (`definition::equivalance`, `article.tex:228`). -/
def SolutionSwapStep (w : τ → ℕ) (sol₁ sol₂ : Finset (Finset τ)) : Prop :=
  IsActivePartition sol₁ ∧ ∃ P₁ ∈ sol₁, ∃ P₂ ∈ sol₁, P₁ ≠ P₂ ∧ ∃ A ⊆ P₁, ∃ S ⊆ P₂,
    A.Nonempty ∧ S.Nonempty ∧ superWeight w A = superWeight w S ∧
    sol₂ = swapBlocks sol₁ P₁ P₂ A S
lemma solutionSwapStep_iff {w : τ → ℕ} {s₁ s₂ : Finset (Finset τ)} :
    SolutionSwapStep w s₁ s₂ ↔ IsActivePartition s₁ ∧ ∃ P₁ ∈ s₁, ∃ P₂ ∈ s₁, P₁ ≠ P₂ ∧
      ∃ A ⊆ P₁, ∃ S ⊆ P₂, A.Nonempty ∧ S.Nonempty ∧ superWeight w A = superWeight w S ∧
      s₂ = swapBlocks s₁ P₁ P₂ A S := Iff.rfl
/-- Swap equivalence (`definition::equivalance`, `article.tex:228`). -/
def SolutionEquiv (w : τ → ℕ) (sol₁ sol₂ : Finset (Finset τ)) : Prop :=
  Relation.EqvGen (SolutionSwapStep w) sol₁ sol₂
lemma solutionEquiv_def (w : τ → ℕ) (s₁ s₂ : Finset (Finset τ)) :
    SolutionEquiv w s₁ s₂ = Relation.EqvGen (SolutionSwapStep w) s₁ s₂ := by rfl
theorem solutionEquiv_equivalence (w : τ → ℕ) : Equivalence (SolutionEquiv w) :=
  Relation.EqvGen.is_equivalence (SolutionSwapStep w)
theorem solutionEquiv_feasible {w : τ → ℕ} {W : ℕ} {s₁ s₂ : Finset (Finset τ)}
    (h : SolutionEquiv w s₁ s₂) : IsBaseFeasible w W s₁ ↔ IsBaseFeasible w W s₂ := by
  induction h with
  | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
  | rel _ _ hs =>
      rcases hs with ⟨hp1, P₁, hP1, P₂, hP2, hP12, A, hAP1, S, hSP2, hAne, hSne, hwAS, rfl⟩
      have hd := hp1.2.1 P₁ hP1 P₂ hP2 hP12
      have hw1 : superWeight w ((P₁ \ A) ∪ S) = superWeight w P₁ := by
        rw [superWeight_union_disjoint w (hd.mono sdiff_subset hSP2), ← hwAS,
          superWeight_sdiff_add w hAP1]
      have hw2 : superWeight w ((P₂ \ S) ∪ A) = superWeight w P₂ := by
        rw [superWeight_union_disjoint w (hd.symm.mono sdiff_subset hAP1), hwAS,
          superWeight_sdiff_add w hSP2]
      refine ⟨fun ⟨_, hwt⟩ ↦ ⟨swapBlocks_partition hp1 hP1 hP2 hP12 hAP1 hSP2 hAne hSne, ?_⟩,
          fun ⟨_, hwt⟩ ↦ ⟨hp1, fun Q hQ ↦ ?_⟩⟩
      · simp only [swapBlocks, mem_insert, mem_erase]; rintro Q (rfl | rfl | ⟨_, _, hQ⟩)
        exacts [hw2 ▸ hwt P₂ hP2, hw1 ▸ hwt P₁ hP1, hwt Q hQ]
      · exact if h1 : Q = P₁ then h1 ▸ hw1 ▸ hwt _ (swapBlocks_mem_left _ _ _ _ _)
          else if h2 : Q = P₂ then h2 ▸ hw2 ▸ hwt _ (swapBlocks_mem_right _ _ _ _ _)
          else hwt Q (swapBlocks_mem_other hQ h1 h2)
theorem solutionEquiv_obj {w : τ → ℕ} {s₁ s₂ : Finset (Finset τ)} (h : SolutionEquiv w s₁ s₂) :
    solObj s₁ = solObj s₂ := by
  induction h with
  | rel _ _ hs => rcases hs with ⟨hp1, P₁, hP1, P₂, hP2, hP12, A, hAP1, S, hSP2, hA, hS, _, rfl⟩
                  exact (swapBlocks_obj hp1 hP1 hP2 hP12 hAP1 hSP2 hA hS).symm
  | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
end BaseEqv
end EquivalenceClasses

/-! ### 3. Conflict Propagation Scheme (`definition::scheme`) and B&B Tree State -/

section BranchingScheme
private def branchLeftSpec {α : Type*} (C : ConflictSpec α) (x y z : α) (sc : Set α) :
    ConflictSpec α :=
  ⟨{ Adj := fun a b ↦ a ≠ b ∧ (C.graph.Adj a b ∨ (a = z ∧ (C.HasConflict x b ∨
       C.HasConflict y b)) ∨ (b = z ∧ (C.HasConflict x a ∨ C.HasConflict y a)))
     symm := ⟨fun _ _ ⟨hab, h⟩ ↦ ⟨hab.symm, h.elim (fun h' ↦ .inl (C.graph.symm.symm _ _ h'))
       (fun h' ↦ h'.elim (.inr ∘ .inr) (.inr ∘ .inl))⟩⟩
     loopless := ⟨fun _ ⟨haa, _⟩ ↦ haa rfl⟩ }, sc⟩
private lemma branchLeftSpec_hasConflict_of_ne {α : Type*} (C : ConflictSpec α) (x y z : α)
    (sc : Set α) {a b : α} (hab : a ≠ b) : (branchLeftSpec C x y z sc).HasConflict a b ↔
      C.HasConflict a b ∨ (a = z ∧ (C.HasConflict x b ∨ C.HasConflict y b)) ∨
        (b = z ∧ (C.HasConflict x a ∨ C.HasConflict y a)) := by
  simp [branchLeftSpec, ConflictSpec.hasConflict_iff_of_ne, hab]
private def branchRightSpec {α : Type*} (C : ConflictSpec α) (x y : α) : ConflictSpec α :=
  ⟨{ Adj := fun a b ↦ a ≠ b ∧ (C.graph.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x))
     symm := ⟨fun _ _ ⟨hab, h⟩ ↦ ⟨hab.symm, h.elim (fun h' ↦ .inl (C.graph.symm.symm _ _ h'))
       (fun h' ↦ h'.elim (fun ⟨h1, h2⟩ ↦ .inr (.inr ⟨h2, h1⟩))
         (fun ⟨h1, h2⟩ ↦ .inr (.inl ⟨h2, h1⟩)))⟩⟩
     loopless := ⟨fun _ ⟨haa, _⟩ ↦ haa rfl⟩ }, { a | a ∈ C.selfConflict ∨ (x = y ∧ a = x) }⟩
private lemma branchRightSpec_hasConflict_iff {α : Type*} (C : ConflictSpec α) (x y a b : α) :
    (branchRightSpec C x y).HasConflict a b ↔
      C.HasConflict a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  by_cases hab : a = b
  · subst hab; suffices a ∈ C.selfConflict ∨ (x = y ∧ a = x) ↔
        C.HasConflict a a ∨ (a = x ∧ a = y) ∨ (a = y ∧ a = x) by
      simpa [branchRightSpec, ConflictSpec.hasConflict_self_iff] using this
    rw [ConflictSpec.hasConflict_self_iff]; exact ⟨fun h ↦ h.elim .inl fun ⟨h1, h2⟩ ↦
      .inr (.inl ⟨h2, h1 ▸ h2⟩), fun h ↦ h.elim .inl fun h' ↦ h'.elim
      (fun ⟨h1, h2⟩ ↦ .inr ⟨h1 ▸ h2, h1⟩) fun ⟨h1, h2⟩ ↦ .inr ⟨h2 ▸ h1, h2⟩⟩
  · simp [branchRightSpec, ConflictSpec.hasConflict_iff_of_ne, hab]

/-- Grouped-by-size left-branch conflict update (`definition::scheme`, `article.tex:232`). -/
def groupedBranchLeft (C : ConflictSpec ℕ) (w₁ w₂ : ℕ) : ConflictSpec ℕ :=
  branchLeftSpec C w₁ w₂ (w₁ + w₂) { a | a ∈ C.selfConflict ∨
    (a = w₁ + w₂ ∧ (C.HasConflict w₁ (w₁ + w₂) ∨ C.HasConflict w₂ (w₁ + w₂))) }
@[simp] lemma groupedBranchLeft_hasConflict_iff (C : ConflictSpec ℕ) (w₁ w₂ a b : ℕ) :
    (groupedBranchLeft C w₁ w₂).HasConflict a b ↔ C.HasConflict a b ∨
      (a = w₁ + w₂ ∧ (C.HasConflict w₁ b ∨ C.HasConflict w₂ b)) ∨
      (b = w₁ + w₂ ∧ (C.HasConflict w₁ a ∨ C.HasConflict w₂ a)) := by
  by_cases hab : a = b
  · subst hab; suffices a ∈ C.selfConflict ∨
        (a = w₁ + w₂ ∧ (C.HasConflict w₁ (w₁ + w₂) ∨ C.HasConflict w₂ (w₁ + w₂))) ↔
        C.HasConflict a a ∨ (a = w₁ + w₂ ∧ (C.HasConflict w₁ a ∨ C.HasConflict w₂ a)) ∨
          (a = w₁ + w₂ ∧ (C.HasConflict w₁ a ∨ C.HasConflict w₂ a)) by
      simpa [groupedBranchLeft, branchLeftSpec, ConflictSpec.hasConflict_self_iff] using this
    rw [ConflictSpec.hasConflict_self_iff]; exact ⟨fun h ↦ h.elim .inl fun ⟨e, h'⟩ ↦
      .inr (.inl ⟨e, e ▸ h'⟩), fun h ↦ h.elim .inl fun h' ↦ h'.elim
      (fun ⟨e, h1⟩ ↦ .inr ⟨e, e ▸ h1⟩) fun ⟨e, h1⟩ ↦ .inr ⟨e, e ▸ h1⟩⟩
  · exact branchLeftSpec_hasConflict_of_ne C w₁ w₂ (w₁ + w₂) _ hab
/-- Grouped-by-size right-branch conflict update (`definition::scheme`, `article.tex:232`). -/
def groupedBranchRight (C : ConflictSpec ℕ) (w₁ w₂ : ℕ) : ConflictSpec ℕ :=
  branchRightSpec C w₁ w₂
@[simp] lemma groupedBranchRight_hasConflict_iff (C : ConflictSpec ℕ) (w₁ w₂ a b : ℕ) :
    (groupedBranchRight C w₁ w₂).HasConflict a b ↔ C.HasConflict a b ∨ (a = w₁ ∧ b = w₂) ∨
      (a = w₂ ∧ b = w₁) := branchRightSpec_hasConflict_iff C w₁ w₂ a b

/-- State at a B&B node: active superitems, ungrouped conflicts, and grouped conflicts. -/
@[ext] structure BBNodeState (τ : Type*) where
  /-- Active superitem partition `Ī`. -/
  active : Finset (Finset τ)
  /-- Ungrouped conflict graph (`article.tex:840`). -/
  ungrpConflicts : ConflictSpec (Finset τ)
  /-- Size-grouped conflict graph (`definition::scheme`, `article.tex:232`). -/
  grpConflicts : ConflictSpec ℕ

variable {τ : Type*}
/-- Every active superitem `S` lies inside a single pattern/bin `P ∈ sol`. -/
def RespectsMerges (active sol : Finset (Finset τ)) : Prop := ∀ S ∈ active, ∃ P ∈ sol, S ⊆ P
/-- Distinct active superitems sharing a bin do not have an ungrouped conflict. -/
def RespectsUngrpConflicts (act : Finset (Finset τ)) (E : ConflictSpec (Finset τ))
    (sol : Finset (Finset τ)) : Prop :=
  ∀ P ∈ sol, ∀ A ∈ act, ∀ B ∈ act, A ≠ B → A ⊆ P → B ⊆ P → ¬ E.HasConflict A B
/-- Distinct active superitems sharing a bin do not have a size-grouped conflict. -/
def RespectsGrpConflicts (w : τ → ℕ) (act : Finset (Finset τ)) (C : ConflictSpec ℕ)
    (sol : Finset (Finset τ)) : Prop := ∀ P ∈ sol, ∀ A ∈ act, ∀ B ∈ act,
  A ≠ B → A ⊆ P → B ⊆ P → ¬ C.HasConflict (superWeight w A) (superWeight w B)
lemma respectsMerges_iff {active sol : Finset (Finset τ)} :
    RespectsMerges active sol ↔ ∀ S ∈ active, ∃ P ∈ sol, S ⊆ P := Iff.rfl
lemma respectsUngrpConflicts_iff {act : Finset (Finset τ)} {E : ConflictSpec (Finset τ)}
    {sol : Finset (Finset τ)} : RespectsUngrpConflicts act E sol ↔
      ∀ P ∈ sol, ∀ A ∈ act, ∀ B ∈ act, A ≠ B → A ⊆ P → B ⊆ P → ¬ E.HasConflict A B := Iff.rfl
lemma respectsGrpConflicts_iff {w : τ → ℕ} {act : Finset (Finset τ)} {C : ConflictSpec ℕ}
    {sol : Finset (Finset τ)} : RespectsGrpConflicts w act C sol ↔ ∀ P ∈ sol, ∀ A ∈ act,
      ∀ B ∈ act, A ≠ B → A ⊆ P → B ⊆ P → ¬ C.HasConflict (superWeight w A) (superWeight w B) :=
  Iff.rfl

/-- Branching direction in the B&B tree. -/
inductive BranchDir where | left | right deriving DecidableEq
/-- Path of branching decisions from the root node. -/
inductive AncPath (τ : Type*) where
  | root : AncPath τ
  | step (parent : AncPath τ) (i j : Finset τ) (dir : BranchDir) : AncPath τ
/-- Binary Branch-and-Bound tree. -/
inductive BBTree (τ : Type*) where
  | leaf : BBTree τ | branch (i j : Finset τ) (left right : BBTree τ) : BBTree τ
/-- Leaf paths in DFS left-first traversal order. -/
def BBTree.leaves (p : AncPath τ) : BBTree τ → List (AncPath τ)
  | .leaf => [p]
  | .branch i j L R => L.leaves (.step p i j .left) ++ R.leaves (.step p i j .right)
@[simp] lemma BBTree.leaves_leaf (p : AncPath τ) :
    (BBTree.leaf : BBTree τ).leaves p = [p] := by rfl
@[simp] lemma BBTree.leaves_branch (p : AncPath τ) (i j : Finset τ) (L R : BBTree τ) :
    (BBTree.branch i j L R).leaves p =
      L.leaves (.step p i j .left) ++ R.leaves (.step p i j .right) := by rfl

/-- Ungrouped right-branch conflict update (`article.tex:843`): `E' = E ∪ {{i, j}}`. -/
def ungroupedBranchRight (E : ConflictSpec (Finset τ)) (i j : Finset τ) :
    ConflictSpec (Finset τ) := branchRightSpec E i j
@[simp] lemma ungroupedBranchRight_hasConflict_iff (E : ConflictSpec (Finset τ))
    (i j a b : Finset τ) : (ungroupedBranchRight E i j).HasConflict a b ↔
      E.HasConflict a b ∨ (a = i ∧ b = j) ∨ (a = j ∧ b = i) :=
  branchRightSpec_hasConflict_iff E i j a b
/-- Right child state at `v(i, j)`: preserve active superitems and add conflict `{i, j}`. -/
def branchRight (w : τ → ℕ) (n : BBNodeState τ) (i j : Finset τ) : BBNodeState τ :=
  ⟨n.active, ungroupedBranchRight n.ungrpConflicts i j,
    groupedBranchRight n.grpConflicts (superWeight w i) (superWeight w j)⟩
section
variable {w : τ → ℕ} {n : BBNodeState τ} {i j : Finset τ}
@[simp] lemma branchRight_active : (branchRight w n i j).active = n.active := by rfl
@[simp] lemma branchRight_ungrpConflicts :
    (branchRight w n i j).ungrpConflicts = ungroupedBranchRight n.ungrpConflicts i j := by rfl
@[simp] lemma branchRight_grpConflicts : (branchRight w n i j).grpConflicts =
    groupedBranchRight n.grpConflicts (superWeight w i) (superWeight w j) := by rfl
end

section DecEqOps
variable [DecidableEq τ]
/-- Ungrouped left-branch conflict update (`article.tex:841`). -/
def ungroupedBranchLeft (E : ConflictSpec (Finset τ)) (i j : Finset τ) :
    ConflictSpec (Finset τ) := branchLeftSpec E i j (i ∪ j) E.selfConflict
@[simp] lemma ungroupedBranchLeft_selfConflict (E : ConflictSpec (Finset τ)) (i j : Finset τ) :
    (ungroupedBranchLeft E i j).selfConflict = E.selfConflict := by rfl
lemma ungroupedBranchLeft_hasConflict_of_ne (E : ConflictSpec (Finset τ)) (i j : Finset τ)
    {a b : Finset τ} (hab : a ≠ b) : (ungroupedBranchLeft E i j).HasConflict a b ↔
      E.HasConflict a b ∨ (a = i ∪ j ∧ (E.HasConflict i b ∨ E.HasConflict j b)) ∨
      (b = i ∪ j ∧ (E.HasConflict i a ∨ E.HasConflict j a)) :=
  branchLeftSpec_hasConflict_of_ne E i j (i ∪ j) E.selfConflict hab
/-- Left child state at `v(i, j)`: merge `i` and `j` into `i ∪ j` and propagate conflicts. -/
def branchLeft (w : τ → ℕ) (n : BBNodeState τ) (i j : Finset τ) : BBNodeState τ :=
  ⟨insert (i ∪ j) ((n.active.erase i).erase j), ungroupedBranchLeft n.ungrpConflicts i j,
    groupedBranchLeft n.grpConflicts (superWeight w i) (superWeight w j)⟩
section
variable {w : τ → ℕ} {n : BBNodeState τ} {i j : Finset τ}
@[simp] lemma branchLeft_active :
    (branchLeft w n i j).active = insert (i ∪ j) ((n.active.erase i).erase j) := by rfl
@[simp] lemma branchLeft_ungrpConflicts :
    (branchLeft w n i j).ungrpConflicts = ungroupedBranchLeft n.ungrpConflicts i j := by rfl
@[simp] lemma branchLeft_grpConflicts : (branchLeft w n i j).grpConflicts =
    groupedBranchLeft n.grpConflicts (superWeight w i) (superWeight w j) := by rfl
end
end DecEqOps

section FintypeNode
variable [Fintype τ] [DecidableEq τ]
/-- Root B&B node with singleton superitems and empty conflict graphs. -/
def rootBBNode : BBNodeState τ :=
  ⟨Finset.univ.image (fun t : τ ↦ ({t} : Finset τ)), ConflictSpec.empty _, ConflictSpec.empty _⟩
@[simp] lemma rootBBNode_active :
    (rootBBNode : BBNodeState τ).active =
      Finset.univ.image (fun t : τ ↦ ({t} : Finset τ)) := by rfl
@[simp] lemma rootBBNode_ungrpConflicts :
    (rootBBNode : BBNodeState τ).ungrpConflicts = ConflictSpec.empty (Finset τ) := by rfl
@[simp] lemma rootBBNode_grpConflicts :
    (rootBBNode : BBNodeState τ).grpConflicts = ConflictSpec.empty ℕ := by rfl
/-- Solution `sol` is feasible under the ungrouped conflict spec at `node`. -/
def IsUngrpNodeFeasible (w : τ → ℕ) (W : ℕ) (n : BBNodeState τ) (sol : Finset (Finset τ)) :
    Prop := IsBaseFeasible w W sol ∧ RespectsMerges n.active sol ∧
  RespectsUngrpConflicts n.active n.ungrpConflicts sol
/-- Solution `sol` is feasible under the size-grouped conflict spec at `node`. -/
def IsGrpNodeFeasible (w : τ → ℕ) (W : ℕ) (n : BBNodeState τ) (sol : Finset (Finset τ)) : Prop :=
  IsBaseFeasible w W sol ∧ RespectsMerges n.active sol ∧
    RespectsGrpConflicts w n.active n.grpConflicts sol
/-- B&B node state reached along branching path `p`. -/
def AncPath.node (w : τ → ℕ) : AncPath τ → BBNodeState τ
  | .root => rootBBNode | .step p i j .left => branchLeft w (p.node w) i j
  | .step p i j .right => branchRight w (p.node w) i j
/-- Validity of branching decisions along `p`: distinct active pairs, capacity on left. -/
def AncPath.Valid (w : τ → ℕ) (W : ℕ) : AncPath τ → Prop
  | .root => True
  | .step p i j d => p.Valid w W ∧ i ∈ (p.node w).active ∧ j ∈ (p.node w).active ∧ i ≠ j ∧
      (d = .left → superWeight w i + superWeight w j ≤ W)
/-- **DFS left-first invariant** (`article.tex:214, 236, 857`): every right-branch ancestor's
left child has been explored without finding an improving grouped-feasible solution (`z < inc`).
-/
def DfsLeftFirstInvariant (w : τ → ℕ) (W inc : ℕ) : AncPath τ → Prop
  | .root => True | .step p _ _ .left => DfsLeftFirstInvariant w W inc p
  | .step p i j .right => DfsLeftFirstInvariant w W inc p ∧
      ∀ sol, IsGrpNodeFeasible w W (branchLeft w (p.node w) i j) sol → inc ≤ solObj sol
/-- Validity of a B&B tree `T` rooted at path `p`. -/
def BBTree.Valid (w : τ → ℕ) (W : ℕ) : AncPath τ → BBTree τ → Prop
  | _, .leaf => True
  | p, .branch i j L R => i ∈ (p.node w).active ∧ j ∈ (p.node w).active ∧ i ≠ j ∧
      superWeight w i + superWeight w j ≤ W ∧
      L.Valid w W (.step p i j .left) ∧ R.Valid w W (.step p i j .right)
section
variable {w : τ → ℕ} {W inc : ℕ} {n : BBNodeState τ} {sol : Finset (Finset τ)}
variable {p : AncPath τ} {i j : Finset τ} {d : BranchDir} {L R : BBTree τ}
@[simp] lemma isUngrpNodeFeasible_iff : IsUngrpNodeFeasible w W n sol ↔ (IsBaseFeasible w W sol ∧
    RespectsMerges n.active sol ∧ RespectsUngrpConflicts n.active n.ungrpConflicts sol) := Iff.rfl
@[simp] lemma isGrpNodeFeasible_iff : IsGrpNodeFeasible w W n sol ↔ (IsBaseFeasible w W sol ∧
    RespectsMerges n.active sol ∧ RespectsGrpConflicts w n.active n.grpConflicts sol) := Iff.rfl
@[simp] lemma AncPath.node_root : (AncPath.root : AncPath τ).node w = rootBBNode := by rfl
@[simp] lemma AncPath.node_left :
    (AncPath.step p i j .left).node w = branchLeft w (p.node w) i j := by rfl
@[simp] lemma AncPath.node_right :
    (AncPath.step p i j .right).node w = branchRight w (p.node w) i j := by rfl
@[simp] lemma AncPath.valid_root : (AncPath.root : AncPath τ).Valid w W ↔ True := Iff.rfl
@[simp] lemma AncPath.valid_step : (AncPath.step p i j d).Valid w W ↔ (p.Valid w W ∧
    i ∈ (p.node w).active ∧ j ∈ (p.node w).active ∧ i ≠ j ∧
    (d = .left → superWeight w i + superWeight w j ≤ W)) := Iff.rfl
@[simp] lemma dfsLeftFirstInvariant_root : DfsLeftFirstInvariant w W inc .root ↔ True := Iff.rfl
@[simp] lemma dfsLeftFirstInvariant_left : DfsLeftFirstInvariant w W inc (.step p i j .left) ↔
    DfsLeftFirstInvariant w W inc p := Iff.rfl
@[simp] lemma dfsLeftFirstInvariant_right : DfsLeftFirstInvariant w W inc (.step p i j .right) ↔
    (DfsLeftFirstInvariant w W inc p ∧
      ∀ sol, IsGrpNodeFeasible w W (branchLeft w (p.node w) i j) sol → inc ≤ solObj sol) :=
  Iff.rfl
@[simp] lemma BBTree.valid_leaf : (BBTree.leaf : BBTree τ).Valid w W p ↔ True := Iff.rfl
@[simp] lemma BBTree.valid_branch : (BBTree.branch i j L R).Valid w W p ↔
    (i ∈ (p.node w).active ∧ j ∈ (p.node w).active ∧ i ≠ j ∧
    superWeight w i + superWeight w j ≤ W ∧ L.Valid w W (.step p i j .left) ∧
    R.Valid w W (.step p i j .right)) := Iff.rfl
end

lemma AncPath.valid_active_partition {w : τ → ℕ} {W : ℕ} {p : AncPath τ} (hp : p.Valid w W) :
    IsActivePartition (p.node w).active := by
  induction p with
  | root => exact IsActivePartition.root
  | step _ _ _ dir ih =>
      rcases hp with ⟨hp', hi, hj, _⟩; cases dir; exacts [(ih hp').merge hi hj, ih hp']
lemma AncPath.ungrp_selfConflict_empty {w : τ → ℕ} {W : ℕ} {p : AncPath τ} (hp : p.Valid w W) :
    (p.node w).ungrpConflicts.selfConflict = ∅ := by
  induction p with
  | root => simp
  | step _ _ _ dir ih =>
      rcases hp with ⟨hp', _, _, hij, _⟩; cases dir; · simp [ih hp']
      ext; simp [ungroupedBranchRight, branchRightSpec, ih hp', hij]
private lemma ungrp_ne {w : τ → ℕ} {W : ℕ} {p : AncPath τ} (hp : p.Valid w W)
    {A B : Finset τ} (h : (p.node w).ungrpConflicts.HasConflict A B) : A ≠ B := fun e ↦ by
  subst e; rw [ConflictSpec.hasConflict_self_iff, AncPath.ungrp_selfConflict_empty hp] at h
  exact h
lemma AncPath.ungrp_le_grp {w : τ → ℕ} {W : ℕ} {p : AncPath τ} (hp : p.Valid w W)
    {A B : Finset τ} (h : (p.node w).ungrpConflicts.HasConflict A B) :
    (p.node w).grpConflicts.HasConflict (superWeight w A) (superWeight w B) := by
  induction p generalizing A B with
  | root => simp [ConflictSpec.hasConflict_def] at h
  | step p i j dir ih =>
      have hne := ungrp_ne hp h; rcases hp with ⟨hp', hi, hj, hij, _⟩
      have hw := superWeight_union_disjoint w
        ((AncPath.valid_active_partition hp').2.1 i hi j hj hij)
      cases dir
      · simp only [AncPath.node_left, branchLeft_grpConflicts, branchLeft_ungrpConflicts,
          ungroupedBranchLeft_hasConflict_of_ne _ _ _ hne,
          groupedBranchLeft_hasConflict_iff] at h ⊢
        rcases h with hE | ⟨rfl, h' | h'⟩ | ⟨rfl, h' | h'⟩
        exacts [.inl (ih hp' hE), .inr (.inl ⟨hw, .inl (ih hp' h')⟩),
          .inr (.inl ⟨hw, .inr (ih hp' h')⟩), .inr (.inr ⟨hw, .inl (ih hp' h')⟩),
          .inr (.inr ⟨hw, .inr (ih hp' h')⟩)]
      · simp only [AncPath.node_right, branchRight_grpConflicts, branchRight_ungrpConflicts,
          ungroupedBranchRight_hasConflict_iff, groupedBranchRight_hasConflict_iff] at h ⊢
        rcases h with hE | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [.inl (ih hp' hE), .inr (.inl ⟨rfl, rfl⟩), .inr (.inr ⟨rfl, rfl⟩)]
lemma IsGrpNodeFeasible.toUngrp {w : τ → ℕ} {W : ℕ} {p : AncPath τ} (hp : p.Valid w W)
    {sol : Finset (Finset τ)} (h : IsGrpNodeFeasible w W (p.node w) sol) :
    IsUngrpNodeFeasible w W (p.node w) sol :=
  ⟨h.1, h.2.1, fun P hP A hA B hB hAB hAP hBP hcon ↦
    h.2.2 P hP A hA B hB hAB hAP hBP (AncPath.ungrp_le_grp hp hcon)⟩
end FintypeNode
end BranchingScheme

/-! ### 4. Claims 1–3 and Conflict Propagation Lemma (`lemma::propagation`) -/

section PropagationProof
variable {τ : Type*}
private def BlockU (act : Finset (Finset τ)) (X : Finset τ) : Prop :=
  X.Nonempty ∧ ∀ S ∈ act, S ⊆ X ∨ Disjoint S X
private inductive AncPrefix (p : AncPath τ) : AncPath τ → Prop where
  | refl : AncPrefix p p | step {q i j d} : AncPrefix p q → AncPrefix p (.step q i j d)

section BlockDecEq
variable [DecidableEq τ] {act sol : Finset (Finset τ)} {i j X Y Z : Finset τ}
private lemma mem_merge {S : Finset τ} (hS : S ∈ act) :
    (S = i ∨ S = j) ∨ S ∈ insert (i ∪ j) ((act.erase i).erase j) :=
  if hi : S = i then .inl (.inl hi) else if hj : S = j then .inl (.inr hj)
  else .inr (mem_insert_of_mem (mem_erase.mpr ⟨hj, mem_erase.mpr ⟨hi, hS⟩⟩))
private lemma BlockU.merge_down (hX : BlockU (insert (i ∪ j) ((act.erase i).erase j)) X) :
    BlockU act X :=
  ⟨hX.1, fun S hS ↦ (mem_merge hS).elim (fun h ↦ by
    have hU : S ⊆ i ∪ j := h.elim (fun e ↦ e ▸ subset_union_left) (fun e ↦ e ▸ subset_union_right)
    exact (hX.2 (i ∪ j) (mem_insert_self _ _)).elim
      (fun hm ↦ .inl (hU.trans hm)) (fun hm ↦ .inr (hm.mono_left hU))) (hX.2 S)⟩
private lemma BlockU.sdiff_union_right (hX : BlockU act X) (hY : BlockU act Y)
    (hZ : BlockU act Z) : BlockU act ((Y \ X) ∪ Z) :=
  ⟨hZ.1.mono subset_union_right, fun S hS ↦ (hZ.2 S hS).elim (fun h ↦
    .inl (h.trans subset_union_right)) fun h1 ↦ (hX.2 S hS).elim (fun h2 ↦ .inr
    (disjoint_union_right.mpr ⟨Disjoint.mono_left h2 disjoint_sdiff_self_right, h1⟩)) fun h2 ↦
    (hY.2 S hS).elim (fun h3 ↦ .inl ((subset_sdiff.mpr ⟨h3, h2⟩).trans subset_union_left))
    fun h3 ↦ .inr (disjoint_union_right.mpr ⟨h3.mono_right sdiff_subset, h1⟩)⟩
private lemma rm_merge (h : RespectsMerges (insert (i ∪ j) ((act.erase i).erase j)) sol) :
    RespectsMerges act sol := fun S hS ↦ (mem_merge hS).elim (fun h12 ↦
  let ⟨P, hP, hP'⟩ := h (i ∪ j) (mem_insert_self _ _)
  ⟨P, hP, (by rcases h12 with rfl | rfl; exacts [subset_union_left, subset_union_right] :
    S ⊆ i ∪ j).trans hP'⟩) (h S)
private lemma rm_swap (hm : RespectsMerges act sol) {P₁ P₂ A S : Finset τ}
    (hAb : BlockU act A) (hSb : BlockU act S) : RespectsMerges act (swapBlocks sol P₁ P₂ A S) :=
  fun B hB ↦ let ⟨Q, _, hBQ⟩ := hm B hB
  if h1 : Q = P₁ then (hAb.2 B hB).elim (fun h ↦ ⟨_, swapBlocks_mem_right _ _ _ _ _,
    h.trans subset_union_right⟩) fun h ↦ ⟨_, swapBlocks_mem_left _ _ _ _ _,
    (subset_sdiff.mpr ⟨h1 ▸ hBQ, h⟩).trans subset_union_left⟩
  else if h2 : Q = P₂ then (hSb.2 B hB).elim (fun h ↦ ⟨_, swapBlocks_mem_left _ _ _ _ _,
    h.trans subset_union_right⟩) fun h ↦ ⟨_, swapBlocks_mem_right _ _ _ _ _,
    (subset_sdiff.mpr ⟨h2 ▸ hBQ, h⟩).trans subset_union_left⟩
  else ⟨Q, swapBlocks_mem_other ‹_› h1 h2, hBQ⟩
private lemma rm_ins (hm : RespectsMerges act sol) {a b P : Finset τ} (hP : P ∈ sol)
    (haP : a ⊆ P) (hbP : b ⊆ P) : RespectsMerges (insert (a ∪ b) ((act.erase a).erase b)) sol :=
  fun S hS ↦ (mem_insert.mp hS).elim (fun h ↦ ⟨P, hP, h ▸ union_subset haP hbP⟩)
    (fun h ↦ hm S (mem_of_mem_erase (mem_of_mem_erase h)))
end BlockDecEq

section PrivateHelpers
variable [Fintype τ] [DecidableEq τ] {w : τ → ℕ} {W : ℕ}
private def BlkCon (w : τ → ℕ) (W : ℕ) (act : Finset (Finset τ)) (C : ConflictSpec ℕ)
    (sol : Finset (Finset τ)) : Prop :=
  ∃ sol' P' X' Y', SolutionEquiv w sol sol' ∧ IsBaseFeasible w W sol' ∧
    RespectsMerges act sol' ∧ P' ∈ sol' ∧ Disjoint X' Y' ∧ X' ⊆ P' ∧ Y' ⊆ P' ∧
    BlockU act X' ∧ BlockU act Y' ∧ C.HasConflict (superWeight w X') (superWeight w Y')
private lemma BlockU.of_mem {act : Finset (Finset τ)} (hp : IsActivePartition act)
    {S : Finset τ} (hS : S ∈ act) : BlockU act S :=
  ⟨hp.1 S hS, fun T hT ↦ if h : T = S then .inl (h ▸ le_rfl) else .inr (hp.2.1 T hT S hS h)⟩
private lemma rm_uniq {sol : Finset (Finset τ)} (hp : IsActivePartition sol) {S P Q : Finset τ}
    (hSne : S.Nonempty) (hP : P ∈ sol) (hQ : Q ∈ sol) (hSP : S ⊆ P) (hSQ : S ⊆ Q) : P = Q := by
  by_contra hne; obtain ⟨x, hx⟩ := hSne
  exact (disjoint_left.mp (hp.2.1 P hP Q hQ hne) (hSP hx) (hSQ hx)).elim
private lemma dfs_anc {inc : ℕ} {q p : AncPath τ} {i j : Finset τ}
    (hanc : AncPrefix (.step q i j .right) p) (hinv : DfsLeftFirstInvariant w W inc p) :
    ∀ sol, IsGrpNodeFeasible w W (branchLeft w (q.node w) i j) sol → inc ≤ solObj sol := by
  induction hanc with
  | refl => exact hinv.2
  | step _ ih => cases ‹BranchDir› <;> [exact ih hinv; exact ih hinv.1]
private lemma swap_ok {act sol : Finset (Finset τ)} (hsol : IsBaseFeasible w W sol)
    (hm : RespectsMerges act sol) {P₁ P₂ A S : Finset τ} (hP1 : P₁ ∈ sol) (hP2 : P₂ ∈ sol)
    (hP12 : P₁ ≠ P₂) (hAP1 : A ⊆ P₁) (hSP2 : S ⊆ P₂) (hAb : BlockU act A) (hSb : BlockU act S)
    (hwAS : superWeight w A = superWeight w S) : SolutionEquiv w sol (swapBlocks sol P₁ P₂ A S) ∧
      IsBaseFeasible w W (swapBlocks sol P₁ P₂ A S) ∧
      RespectsMerges act (swapBlocks sol P₁ P₂ A S) :=
  have heqv : SolutionEquiv w sol (swapBlocks sol P₁ P₂ A S) := Relation.EqvGen.rel _ _
    ⟨hsol.1, P₁, hP1, P₂, hP2, hP12, A, hAP1, S, hSP2, hAb.1, hSb.1, hwAS, rfl⟩
  ⟨heqv, (solutionEquiv_feasible heqv).mp hsol, rm_swap hm hAb hSb⟩
private lemma blkCon_refl {act : Finset (Finset τ)} {C : ConflictSpec ℕ}
    {sol : Finset (Finset τ)} (hsol : IsBaseFeasible w W sol) (hm : RespectsMerges act sol)
    {P X Y : Finset τ} (hP : P ∈ sol) (hXY : Disjoint X Y) (hXP : X ⊆ P) (hYP : Y ⊆ P)
    (hXb : BlockU act X) (hYb : BlockU act Y)
    (hc : C.HasConflict (superWeight w X) (superWeight w Y)) : BlkCon w W act C sol :=
  ⟨sol, P, X, Y, .refl sol, hsol, hm, hP, hXY, hXP, hYP, hXb, hYb, hc⟩

private lemma swap_sameBin {act sol : Finset (Finset τ)} (hact : IsActivePartition act)
    (hsol : IsBaseFeasible w W sol) (hm : RespectsMerges act sol) {P₁ X Y a b : Finset τ}
    (hP1 : P₁ ∈ sol) (hXY : Disjoint X Y) (hXP1 : X ⊆ P₁) (hYP1 : Y ⊆ P₁) (hXb : BlockU act X)
    (hYb : BlockU act Y) (ha : a ∈ act) (hb : b ∈ act) (hwa : superWeight w a = superWeight w X)
    (hwb : superWeight w b = superWeight w Y) : ∃ sol', SolutionEquiv w sol sol' ∧
      IsBaseFeasible w W sol' ∧ RespectsMerges (insert (a ∪ b) ((act.erase a).erase b)) sol' := by
  obtain ⟨Pa, hPa, haPa⟩ := hm a ha
  have step2 {s₁ P' Z} (he1 : SolutionEquiv w sol s₁) (hs1 : IsBaseFeasible w W s₁)
      (hm1 : RespectsMerges act s₁) (hP' : P' ∈ s₁) (hZY : Disjoint Z Y) (hZP' : Z ⊆ P')
      (hYP' : Y ⊆ P') (hZb : BlockU act Z) (haP' : a ⊆ P')
      (hwaZ : superWeight w a = superWeight w Z) : ∃ sol', SolutionEquiv w sol sol' ∧
        IsBaseFeasible w W sol' ∧
        RespectsMerges (insert (a ∪ b) ((act.erase a).erase b)) sol' := by
    obtain ⟨Pb, hPb, hbPb⟩ := hm1 b hb
    by_cases hPb1 : Pb = P'; · exact ⟨s₁, he1, hs1, rm_ins hm1 hP' haP' (hPb1 ▸ hbPb)⟩
    obtain ⟨A, hAP', hAb, hwA, hdaA⟩ :
        ∃ A ⊆ P', BlockU act A ∧ superWeight w A = superWeight w b ∧ Disjoint a A := by
      rcases hYb.2 a ha with haY | hadY
      · exact ⟨(Y \ a) ∪ Z, union_subset (sdiff_subset.trans hYP') hZP',
          (BlockU.of_mem hact ha).sdiff_union_right hYb hZb, by
            have := superWeight_sdiff_add w haY
            rw [superWeight_union_disjoint w (hZY.symm.mono_left sdiff_subset)]; omega,
          disjoint_union_right.mpr ⟨disjoint_sdiff_self_right, hZY.symm.mono_left haY⟩⟩
      · exact ⟨Y, hYP', hYb, hwb.symm, hadY⟩
    obtain ⟨he2, hs2, hm2⟩ := swap_ok hs1 hm1 hP' hPb (Ne.symm hPb1) hAP' hbPb hAb
      (BlockU.of_mem hact hb) hwA
    exact ⟨_, .trans _ _ _ he1 he2, hs2, rm_ins hm2 (swapBlocks_mem_left _ _ _ _ _)
      ((subset_sdiff.mpr ⟨haP', hdaA⟩).trans subset_union_left) subset_union_right⟩
  by_cases hPa1 : Pa = P₁
  · exact step2 (.refl sol) hsol hm hP1 hXY hXP1 hYP1 hXb (hPa1 ▸ haPa) hwa
  obtain ⟨he1, hs1, hm1⟩ := swap_ok hsol hm hP1 hPa (Ne.symm hPa1) hXP1 haPa hXb
    (BlockU.of_mem hact ha) hwa.symm
  exact step2 he1 hs1 hm1 (swapBlocks_mem_left _ _ _ _ _)
    ((hsol.1.2.1 P₁ hP1 Pa hPa (Ne.symm hPa1)).symm.mono haPa hYP1) subset_union_right
    ((subset_sdiff.mpr ⟨hYP1, hXY.symm⟩).trans subset_union_left)
    (BlockU.of_mem hact ha) subset_union_right rfl

private lemma grpLeft_pull {act sol : Finset (Finset τ)} (hact : IsActivePartition act)
    (hsol : IsBaseFeasible w W sol) {i j : Finset τ} (hi : i ∈ act) (hj : j ∈ act) (hij : i ≠ j)
    (hm : RespectsMerges (insert (i ∪ j) ((act.erase i).erase j)) sol) {C : ConflictSpec ℕ}
    {P₁ X Y : Finset τ} (hP1 : P₁ ∈ sol) (hXY : Disjoint X Y) (hXP1 : X ⊆ P₁) (hYP1 : Y ⊆ P₁)
    (hXb : BlockU (insert (i ∪ j) ((act.erase i).erase j)) X)
    (hYb : BlockU (insert (i ∪ j) ((act.erase i).erase j)) Y)
    (hc : (groupedBranchLeft C (superWeight w i) (superWeight w j)).HasConflict
      (superWeight w X) (superWeight w Y)) : BlkCon w W act C sol := by
  let act' := insert (i ∪ j) ((act.erase i).erase j); have hmd := rm_merge hm
  have hwij := superWeight_union_disjoint w (hact.2.1 i hi j hj hij)
  have hkb := BlockU.of_mem (hact.merge hi hj) (mem_insert_self _ _)
  have aux {X₀ Y₀} (hd : Disjoint X₀ Y₀) (hX0 : X₀ ⊆ P₁) (hY0 : Y₀ ⊆ P₁) (hX0b : BlockU act' X₀)
      (hY0b : BlockU act' Y₀) (hwX : superWeight w X₀ = superWeight w i + superWeight w j)
      (hci : C.HasConflict (superWeight w i) (superWeight w Y₀) ∨
        C.HasConflict (superWeight w j) (superWeight w Y₀)) : BlkCon w W act C sol := by
    obtain ⟨u, hum, hus, hcuY⟩ : ∃ u ∈ act, u ⊆ i ∪ j ∧
        C.HasConflict (superWeight w u) (superWeight w Y₀) :=
      hci.elim (fun h ↦ ⟨i, hi, subset_union_left, h⟩) (fun h ↦ ⟨j, hj, subset_union_right, h⟩)
    have hub := BlockU.of_mem hact hum
    rcases hX0b.2 (i ∪ j) (mem_insert_self _ _) with hkX | hkdX
    · exact blkCon_refl hsol hmd hP1 (hd.mono_left (hus.trans hkX)) ((hus.trans hkX).trans hX0)
        hY0 hub hY0b.merge_down hcuY
    rcases hY0b.2 (i ∪ j) (mem_insert_self _ _) with hkY | hkdY
    · have hwY' : superWeight w ((Y₀ \ (i ∪ j)) ∪ X₀) = superWeight w Y₀ := by
        have := superWeight_sdiff_add w hkY
        rw [superWeight_union_disjoint w (hd.symm.mono_left sdiff_subset)]; omega
      exact blkCon_refl hsol hmd hP1 (disjoint_union_right.mpr
        ⟨Disjoint.mono_left hus disjoint_sdiff_self_right, hkdX.mono_left hus⟩)
        ((hus.trans hkY).trans hY0) (union_subset (sdiff_subset.trans hY0) hX0) hub
        (hkb.merge_down.sdiff_union_right hY0b.merge_down hX0b.merge_down) (hwY' ▸ hcuY)
    obtain ⟨Pk, hPk, hkPk⟩ := hm (i ∪ j) (mem_insert_self _ _)
    by_cases hPk1 : Pk = P₁
    · exact blkCon_refl hsol hmd hP1 (hkdY.mono_left hus) (hus.trans (hPk1 ▸ hkPk)) hY0 hub
        hY0b.merge_down hcuY
    obtain ⟨heqv, hsol', hm'⟩ := swap_ok hsol hm hP1 hPk (Ne.symm hPk1) hX0 hkPk hX0b hkb
      (hwX.trans hwij.symm)
    exact ⟨_, (P₁ \ X₀) ∪ (i ∪ j), u, Y₀, heqv, hsol', rm_merge hm',
      swapBlocks_mem_left _ _ _ _ _, hkdY.mono_left hus, hus.trans subset_union_right,
      (subset_sdiff.mpr ⟨hY0, hd.symm⟩).trans subset_union_left, hub, hY0b.merge_down, hcuY⟩
  rw [groupedBranchLeft_hasConflict_iff] at hc
  rcases hc with hC | ⟨hwX, hconX⟩ | ⟨hwY, hconY⟩
  exacts [blkCon_refl hsol hmd hP1 hXY hXP1 hYP1 hXb.merge_down hYb.merge_down hC,
    aux hXY hXP1 hYP1 hXb hYb hwX hconX, aux hXY.symm hYP1 hXP1 hYb hXb hwY hconY]

private lemma blkCon_elim {p : AncPath τ} (hp : p.Valid w W) {sol : Finset (Finset τ)}
    (hb : BlkCon w W (p.node w).active (p.node w).grpConflicts sol) : ∃ q a b sol',
      AncPrefix (.step q a b .right) p ∧ SolutionEquiv w sol sol' ∧
      IsGrpNodeFeasible w W (branchLeft w (q.node w) a b) sol' := by
  induction p generalizing sol with
  | root => rcases hb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hc⟩
            simp [ConflictSpec.hasConflict_def] at hc
  | step p i j dir ih =>
      rcases hb with ⟨sol₀, P₁, X, Y, he0, hsol, hm, hP1, hXY, hXP1, hYP1, hXb, hYb, hcon⟩
      rcases hp with ⟨hp', hi, hj, hij, _⟩; have hactp := AncPath.valid_active_partition hp'
      have wrap {s'} (h0 : SolutionEquiv w sol₀ s')
          (hbl : BlkCon w W (p.node w).active (p.node w).grpConflicts s') : ∃ q a b sol',
            AncPrefix (.step q a b .right) (.step p i j dir) ∧ SolutionEquiv w sol sol' ∧
            IsGrpNodeFeasible w W (branchLeft w (q.node w) a b) sol' := by
        obtain ⟨q, a, b, sS, hanc, he, hf⟩ := ih hp' hbl
        exact ⟨q, a, b, sS, .step hanc, .trans _ _ _ he0 (.trans _ _ _ h0 he), hf⟩
      cases dir
      · simp only [AncPath.node_left, branchLeft_active,
          branchLeft_grpConflicts] at hm hXb hYb hcon
        exact wrap (.refl _) (grpLeft_pull hactp hsol hi hj hij hm hP1 hXY hXP1 hYP1 hXb hYb hcon)
      · simp only [AncPath.node_right, branchRight_active, branchRight_grpConflicts,
          groupedBranchRight_hasConflict_iff] at hm hXb hYb hcon
        have right_step : ∀ {X₀ Y₀}, Disjoint X₀ Y₀ → X₀ ⊆ P₁ → Y₀ ⊆ P₁ →
            BlockU (p.node w).active X₀ → BlockU (p.node w).active Y₀ →
            superWeight w X₀ = superWeight w i → superWeight w Y₀ = superWeight w j →
            ∃ q a b sol', AncPrefix (.step q a b .right) (.step p i j .right) ∧
              SolutionEquiv w sol sol' ∧
              IsGrpNodeFeasible w W (branchLeft w (q.node w) a b) sol' :=
            fun hd hX0 hY0 hX0b hY0b hwX hwY ↦ by
          obtain ⟨s1, he1, hs1, hm1⟩ := swap_sameBin hactp hsol hm hP1 hd hX0 hY0 hX0b hY0b hi hj
            hwX.symm hwY.symm
          by_cases hgrp : RespectsGrpConflicts w (branchLeft w (p.node w) i j).active
              (branchLeft w (p.node w) i j).grpConflicts s1
          · exact ⟨p, i, j, s1, .refl, .trans _ _ _ he0 he1, hs1, hm1, hgrp⟩
          simp only [RespectsGrpConflicts, not_forall, not_not] at hgrp
          rcases hgrp with ⟨Q, hQ, A, hA, B, hB, hAB, hAQ, hBQ, hc⟩
          have hactL := hactp.merge hi hj
          exact wrap he1 (grpLeft_pull hactp hs1 hi hj hij hm1 hQ (hactL.2.1 A hA B hB hAB) hAQ
            hBQ (BlockU.of_mem hactL hA) (BlockU.of_mem hactL hB) hc)
        rcases hcon with hC | ⟨hwX, hwY⟩ | ⟨hwX, hwY⟩
        exacts [wrap (.refl _) (blkCon_refl hsol hm hP1 hXY hXP1 hYP1 hXb hYb hC),
          right_step hXY hXP1 hYP1 hXb hYb hwX hwY, right_step hXY.symm hYP1 hXP1 hYb hXb hwY hwX]

private lemma conflict_contra {inc : ℕ} {q : AncPath τ} (hq : q.Valid w W)
    (hinv : DfsLeftFirstInvariant w W inc q) {sol₀ : Finset (Finset τ)}
    (hsol : IsBaseFeasible w W sol₀) (hobj : solObj sol₀ < inc)
    (hm : RespectsMerges (q.node w).active sol₀) {P₁ A B : Finset τ} (hP1 : P₁ ∈ sol₀)
    (hA : A ∈ (q.node w).active) (hB : B ∈ (q.node w).active) (hAB : A ≠ B) (hAP : A ⊆ P₁)
    (hBP : B ⊆ P₁)
    (hc : (q.node w).grpConflicts.HasConflict (superWeight w A) (superWeight w B)) : False := by
  have hact := AncPath.valid_active_partition hq
  obtain ⟨_, _, _, sS, hanc, heqv, hfeas⟩ := blkCon_elim hq (blkCon_refl hsol hm hP1
    (hact.2.1 A hA B hB hAB) hAP hBP (BlockU.of_mem hact hA) (BlockU.of_mem hact hB) hc)
  have hle := dfs_anc hanc hinv sS hfeas; rw [← solutionEquiv_obj heqv] at hle; omega

private lemma blkCon_of_ng {p : AncPath τ} (hp : p.Valid w W) {sol : Finset (Finset τ)}
    (hu : IsUngrpNodeFeasible w W (p.node w) sol) (hng : ¬ IsGrpNodeFeasible w W (p.node w) sol) :
    BlkCon w W (p.node w).active (p.node w).grpConflicts sol := by
  have hgn : ¬ RespectsGrpConflicts w (p.node w).active (p.node w).grpConflicts sol :=
    fun h ↦ hng ⟨hu.1, hu.2.1, h⟩
  simp only [RespectsGrpConflicts, not_forall, not_not] at hgn
  rcases hgn with ⟨P₁, hP1, A, hA, B, hB, hAB, hAP, hBP, hcon⟩
  have hact := AncPath.valid_active_partition hp
  exact blkCon_refl hu.1 hu.2.1 hP1 (hact.2.1 A hA B hB hAB) hAP hBP
    (BlockU.of_mem hact hA) (BlockU.of_mem hact hB) hcon
end PrivateHelpers

section Claims
variable [Fintype τ] [DecidableEq τ] {w : τ → ℕ} {W inc : ℕ}
/-- **Claim 1 (`article.tex:851`)**: on the left branch of `v(i, j)`, `E'_k = E_{k'} ∪ E_i ∪ E_j`
discards only improving solutions equivalent to one in a prior right-ancestor's left child. -/
theorem claim_left_new_superitem_conflicts {p : AncPath τ} (hp : p.Valid w W)
    (hinv : DfsLeftFirstInvariant w W inc p) {i j k' h P₁ : Finset τ} {sol₀ : Finset (Finset τ)}
    (hi : i ∈ (p.node w).active) (hj : j ∈ (p.node w).active) (hij : i ≠ j)
    (hwij : superWeight w i + superWeight w j ≤ W)
    (hwk' : superWeight w k' = superWeight w (i ∪ j))
    (hh : h ∈ (branchLeft w (p.node w) i j).active) (hkh : i ∪ j ≠ h)
    (hsol : IsBaseFeasible w W sol₀) (hobj : solObj sol₀ < inc)
    (hm : RespectsMerges (branchLeft w (p.node w) i j).active sol₀) (hP1 : P₁ ∈ sol₀)
    (hkP1 : i ∪ j ⊆ P₁) (hhP1 : h ⊆ P₁)
    (hcon : (p.node w).grpConflicts.HasConflict (superWeight w k') (superWeight w h)) : False :=
  conflict_contra (q := .step p i j .left) (AncPath.valid_step.mpr ⟨hp, hi, hj, hij,
    fun _ ↦ hwij⟩) hinv hsol hobj hm hP1 (mem_insert_self _ _) hh hkh hkP1 hhP1
    (by simp [hwk'.symm ▸ hcon])

/-- **Claim 2 (`article.tex:863`)**: on the left branch of `v(i, j)`,
`E'_{k'} = E_{k'} ∪ E_i ∪ E_j` for existing `k'` of size `w_i + w_j` discards only solutions
equivalent to prior left children. -/
theorem claim_left_existing_superitem_conflicts {p : AncPath τ} (hp : p.Valid w W)
    (hinv : DfsLeftFirstInvariant w W inc p) {i j k' h P₁ : Finset τ} {sol₀ : Finset (Finset τ)}
    (hi : i ∈ (p.node w).active) (hj : j ∈ (p.node w).active) (hij : i ≠ j)
    (hwij : superWeight w i + superWeight w j ≤ W)
    (hk' : k' ∈ (branchLeft w (p.node w) i j).active)
    (hwk' : superWeight w k' = superWeight w i + superWeight w j)
    (hh : h ∈ (branchLeft w (p.node w) i j).active) (hk'h : k' ≠ h)
    (hsol : IsBaseFeasible w W sol₀) (hobj : solObj sol₀ < inc)
    (hm : RespectsMerges (branchLeft w (p.node w) i j).active sol₀) (hP1 : P₁ ∈ sol₀)
    (hk'P1 : k' ⊆ P₁) (hhP1 : h ⊆ P₁)
    (hcon : (p.node w).grpConflicts.HasConflict (superWeight w i) (superWeight w h) ∨
      (p.node w).grpConflicts.HasConflict (superWeight w j) (superWeight w h)) : False :=
  conflict_contra (q := .step p i j .left) (AncPath.valid_step.mpr ⟨hp, hi, hj, hij,
    fun _ ↦ hwij⟩) hinv hsol hobj hm hP1 hk' hh hk'h hk'P1 hhP1 (by
      rw [AncPath.node_left, branchLeft_grpConflicts, groupedBranchLeft_hasConflict_iff, hwk']
      exact .inr (.inl ⟨rfl, hcon⟩))

/-- **Claim 3 (`article.tex:871`)**: on the right branch of `v(i, j)`, adding `{i', j'}` for
same-size items discards only solutions equivalent to one in a left child of `v(i, j)` or
earlier. -/
theorem claim_right_same_size_conflicts {p : AncPath τ} {i j i' j' P₁ : Finset τ}
    {sol₀ : Finset (Finset τ)} (hp : p.Valid w W)
    (hinv : DfsLeftFirstInvariant w W inc (.step p i j .right)) (hi : i ∈ (p.node w).active)
    (hj : j ∈ (p.node w).active) (hij : i ≠ j) (hi' : i' ∈ (p.node w).active)
    (hj' : j' ∈ (p.node w).active) (hi'j' : i' ≠ j') (hwi' : superWeight w i' = superWeight w i)
    (hwj' : superWeight w j' = superWeight w j) (hsol : IsBaseFeasible w W sol₀)
    (hobj : solObj sol₀ < inc) (hm : RespectsMerges (p.node w).active sol₀) (hP1 : P₁ ∈ sol₀)
    (hi'P1 : i' ⊆ P₁) (hj'P1 : j' ⊆ P₁) : False :=
  conflict_contra (q := .step p i j .right) (AncPath.valid_step.mpr ⟨hp, hi, hj, hij,
    fun h ↦ by cases h⟩) hinv hsol hobj hm hP1 hi' hj' hi'j' hi'P1 hj'P1 (by simp [hwi', hwj'])

/-- **Conflict Propagation Lemma (`lemma::propagation`, path/DFS form, `article.tex:235`)**:
under `DfsLeftFirstInvariant`, every improving ungrouped-feasible solution at `p` is
grouped-feasible. -/
theorem conflict_propagation_path_sound {p : AncPath τ} (hp : p.Valid w W)
    (hinv : DfsLeftFirstInvariant w W inc p) {sol : Finset (Finset τ)}
    (hu : IsUngrpNodeFeasible w W (p.node w) sol) (hobj : solObj sol < inc) :
    IsGrpNodeFeasible w W (p.node w) sol := by
  by_contra hnot
  obtain ⟨_, _, _, sS, hanc, heqv, hfeas⟩ := blkCon_elim hp (blkCon_of_ng hp hu hnot)
  have hle := dfs_anc hanc hinv sS hfeas; rw [← solutionEquiv_obj heqv] at hle; omega
end Claims

section PrivateHelpers2
variable [Fintype τ] [DecidableEq τ] {w : τ → ℕ} {W : ℕ}
private lemma ungrp_sub {q : AncPath τ} (hq : q.Valid w W) {A C : Finset τ}
    (h : (q.node w).ungrpConflicts.HasConflict A C) : ∃ X ∈ (q.node w).active, A ⊆ X := by
  induction q generalizing A C with
  | root => simp [ConflictSpec.hasConflict_def] at h
  | step q a b dir ih =>
      have hne := ungrp_ne hq h; rcases hq with ⟨hq', ha, hb, _, _⟩
      have lift {S} (hS : ∃ X ∈ (q.node w).active, S ⊆ X) :
          ∃ X ∈ (branchLeft w (q.node w) a b).active, S ⊆ X := let ⟨X, hXq, hSX⟩ := hS
        if h1 : X = a then ⟨a ∪ b, by simp, hSX.trans (h1 ▸ subset_union_left)⟩
        else if h2 : X = b then ⟨a ∪ b, by simp, hSX.trans (h2 ▸ subset_union_right)⟩
        else ⟨X, by simp [h2, h1, hXq], hSX⟩
      cases dir
      · simp only [AncPath.node_left, branchLeft_ungrpConflicts,
          ungroupedBranchLeft_hasConflict_of_ne _ _ _ hne] at h
        rcases h with hE | ⟨rfl, _⟩ | ⟨rfl, haA | hbA⟩; exacts [lift (ih hq' hE),
          ⟨a ∪ b, by simp, Subset.rfl⟩, lift (ih hq' (ConflictSpec.hasConflict_symm haA)),
          lift (ih hq' (ConflictSpec.hasConflict_symm hbA))]
      · simp only [AncPath.node_right, branchRight_ungrpConflicts,
          ungroupedBranchRight_hasConflict_iff] at h
        rcases h with hE | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [ih hq' hE, ⟨A, by simp [ha], Subset.rfl⟩, ⟨A, by simp [hb], Subset.rfl⟩]

private lemma ungrp_noU {p : AncPath τ} (hp : p.Valid w W) {i j B : Finset τ}
    (hi : i ∈ (p.node w).active) (hj : j ∈ (p.node w).active) (hij : i ≠ j) :
    ¬ (p.node w).ungrpConflicts.HasConflict (i ∪ j) B := fun h ↦ by
  obtain ⟨X, hX, hs⟩ := ungrp_sub hp h; have ha := AncPath.valid_active_partition hp
  by_cases hXi : X = i
  · obtain ⟨x, hx⟩ := ha.1 j hj
    exact disjoint_left.mp (ha.2.1 i hi j hj hij) (hXi ▸ hs (mem_union_right _ hx)) hx
  · obtain ⟨x, hx⟩ := ha.1 i hi
    exact disjoint_left.mp (ha.2.1 X hX i hi hXi) (hs (mem_union_left _ hx)) hx

private lemma ungrp_leaf (T : BBTree τ) {p : AncPath τ} (hp : p.Valid w W) (hT : T.Valid w W p)
    {sol : Finset (Finset τ)} (hu : IsUngrpNodeFeasible w W (p.node w) sol) :
    ∃ q ∈ T.leaves p, IsUngrpNodeFeasible w W (q.node w) sol := by
  induction T generalizing p with
  | leaf => exact ⟨p, List.mem_singleton_self _, hu⟩
  | branch i j L R ihL ihR =>
      rcases hT with ⟨hi, hj, hij, hwij, hL, hR⟩
      obtain ⟨Pi, hPi, hiPi⟩ := hu.2.1 i hi; obtain ⟨Pj, hPj, hjPj⟩ := hu.2.1 j hj
      have hactp := AncPath.valid_active_partition hp
      by_cases hPij : Pi = Pj
      · subst hPij
        have hpL : (AncPath.step p i j .left).Valid w W :=
          AncPath.valid_step.mpr ⟨hp, hi, hj, hij, fun _ ↦ hwij⟩
        have hmid {P C} (hC : C ∈ (branchLeft w (p.node w) i j).active) (hne : C ≠ i ∪ j)
            (hCP : C ⊆ P) (hP : P ∈ sol) (hkP : i ∪ j ⊆ P) :
            ¬ ((p.node w).ungrpConflicts.HasConflict i C ∨
              (p.node w).ungrpConflicts.HasConflict j C) := fun h ↦ by
          simp only [branchLeft_active, mem_insert, mem_erase] at hC
          rcases hC with rfl | ⟨hCj, hCi, hCp⟩; · exact hne rfl
          obtain rfl := rm_uniq hu.1.1 (hactp.1 i hi) hP hPi (subset_union_left.trans hkP) hiPi
          exact h.elim (hu.2.2 P hP i hi C hCp hCi.symm hiPi hCP)
            (hu.2.2 P hP j hj C hCp hCj.symm hjPj hCP)
        obtain ⟨q, hq, hqu⟩ := ihL hpL hL ⟨hu.1, rm_ins hu.2.1 hPi hiPi hjPj,
          fun P hP A hA B hB hAB hAP hBP hc ↦ by
            simp only [AncPath.node_left, branchLeft_ungrpConflicts,
              ungroupedBranchLeft_hasConflict_of_ne _ _ _ hAB] at hc
            rcases hc with hE | ⟨rfl, h⟩ | ⟨rfl, h⟩
            · have hn {X Y} (h : (p.node w).ungrpConflicts.HasConflict X Y) : X ≠ i ∪ j :=
                fun e ↦ ungrp_noU hp hi hj hij (e ▸ h)
              simp only [AncPath.node_left, branchLeft_active, mem_insert, mem_erase] at hA hB
              exact hu.2.2 P hP A (hA.resolve_left (hn hE)).2.2 B
                (hB.resolve_left (hn (ConflictSpec.hasConflict_symm hE))).2.2 hAB hAP hBP hE
            exacts [hmid hB hAB.symm hBP hP hAP h, hmid hA hAB hAP hP hBP h]⟩
        exact ⟨q, List.mem_append_left _ hq, hqu⟩
      · have hpR : (AncPath.step p i j .right).Valid w W :=
          AncPath.valid_step.mpr ⟨hp, hi, hj, hij, fun h ↦ by cases h⟩
        obtain ⟨q, hq, hqu⟩ := ihR hpR hR ⟨hu.1, hu.2.1, fun P hP A hA B hB hAB hAP hBP hc ↦ by
          simp only [AncPath.node_right, branchRight_ungrpConflicts,
            ungroupedBranchRight_hasConflict_iff] at hc
          have hne : ¬ (i ⊆ P ∧ j ⊆ P) := fun ⟨hiP, hjP⟩ ↦ hPij
            ((rm_uniq hu.1.1 (hactp.1 i hi) hP hPi hiP hiPi).symm.trans
              (rm_uniq hu.1.1 (hactp.1 j hj) hP hPj hjP hjPj))
          rcases hc with hE | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [hu.2.2 P hP A hA B hB hAB hAP hBP hE, hne ⟨hAP, hBP⟩, hne ⟨hBP, hAP⟩]⟩
        exact ⟨q, List.mem_append_right _ hq, hqu⟩

private lemma dfs_aux (T : BBTree τ) {p : AncPath τ} (hp : p.Valid w W) (hT : T.Valid w W p)
    {k : ℕ} (hk : k < (T.leaves p).length) {sol : Finset (Finset τ)}
    (hu : IsUngrpNodeFeasible w W (((T.leaves p)[k]).node w) sol) :
    (∃ (k' : ℕ) (hk' : k' < (T.leaves p).length) (sol' : Finset (Finset τ)),
      k' ≤ k ∧ SolutionEquiv w sol sol' ∧
      IsGrpNodeFeasible w W (((T.leaves p)[k']).node w) sol') ∨
    (∃ q a b sol', AncPrefix (.step q a b .right) p ∧ SolutionEquiv w sol sol' ∧
      IsGrpNodeFeasible w W (branchLeft w (q.node w) a b) sol') := by
  induction T generalizing p k sol with
  | leaf =>
      simp only [BBTree.leaves_leaf, List.length_singleton, Nat.lt_one_iff] at hk; subst hk
      simp only [BBTree.leaves_leaf, List.getElem_singleton] at hu ⊢
      by_cases hgrp : IsGrpNodeFeasible w W (p.node w) sol
      exacts [.inl ⟨0, by simp, sol, le_rfl, .refl sol, hgrp⟩,
        .inr (blkCon_elim hp (blkCon_of_ng hp hu hgrp))]
  | branch i j L R ihL ihR =>
      rcases hT with ⟨hi, hj, hij, hwij, hL, hR⟩
      have hpL : (AncPath.step p i j .left).Valid w W :=
        AncPath.valid_step.mpr ⟨hp, hi, hj, hij, fun _ ↦ hwij⟩
      have hpR : (AncPath.step p i j .right).Valid w W :=
        AncPath.valid_step.mpr ⟨hp, hi, hj, hij, fun h ↦ by cases h⟩
      have hlen : ((BBTree.branch i j L R).leaves p).length = (L.leaves (.step p i j .left)).length
          + (R.leaves (.step p i j .right)).length := by simp
      by_cases hkL : k < (L.leaves (.step p i j .left)).length
      · simp only [BBTree.leaves_branch, List.getElem_append_left hkL] at hu
        rcases ihL hpL hL hkL hu with ⟨k', hk', s, hle, he, hf⟩ | ⟨q, a, b, s, ha, he, hf⟩
        · exact .inl ⟨k', hlen ▸ Nat.lt_add_right _ hk', s, hle, he,
            by simpa only [BBTree.leaves_branch, List.getElem_append_left hk'] using hf⟩
        · cases ha with | step h' => exact .inr ⟨q, a, b, s, h', he, hf⟩
      · have hle : (L.leaves (.step p i j .left)).length ≤ k := Nat.le_of_not_lt hkL
        have hkR : k - (L.leaves (.step p i j .left)).length <
            (R.leaves (.step p i j .right)).length := by rw [hlen] at hk; omega
        simp only [BBTree.leaves_branch, List.getElem_append_right hle] at hu
        rcases ihR hpR hR hkR hu with ⟨k', hk', s, _, he, hf⟩ | ⟨q, a, b, s, ha, he, hf⟩
        · exact .inl ⟨(L.leaves (.step p i j .left)).length + k',
            hlen ▸ Nat.add_lt_add_left hk' _, s, by omega, he, by
              simpa only [BBTree.leaves_branch, List.getElem_append_right (Nat.le_add_right _ _),
                Nat.add_sub_cancel_left] using hf⟩
        · cases ha with
          | step h' => exact .inr ⟨q, a, b, s, h', he, hf⟩
          | refl =>
              obtain ⟨l, hl, huL⟩ := ungrp_leaf L hpL hL (hf.toUngrp hpL)
              obtain ⟨k₁, hk₁, rfl⟩ := List.mem_iff_getElem.mp hl
              rcases ihL hpL hL hk₁ huL with ⟨k', hk', s₂, _, he2, hf2⟩ |
                  ⟨q', a', b', s₂, ha', he2, hf2⟩
              · exact .inl ⟨k', hlen ▸ Nat.lt_add_right _ hk', s₂, hk'.le.trans hle,
                  .trans _ _ _ he he2, by
                    simpa only [BBTree.leaves_branch, List.getElem_append_left hk'] using hf2⟩
              · cases ha' with | step h' => exact .inr ⟨q', a', b', s₂, h',
                  .trans _ _ _ he he2, hf2⟩
end PrivateHelpers2

/-- **Conflict Propagation Lemma (`lemma::propagation`, `article.tex:235`)**:
every ungrouped-feasible solution at leaf `l` is equivalent to a grouped-feasible solution at a
leaf `l'` visited at or before `l` in DFS left-first order, and every base-feasible solution has
an equivalent survivor in the grouped-conflict B&B tree `T`. -/
theorem conflict_propagation_soundness [Fintype τ] [DecidableEq τ] {w : τ → ℕ} {W : ℕ}
    (T : BBTree τ) (hT : T.Valid w W .root) :
    (∀ (k : ℕ) (hk : k < (T.leaves .root).length) (sol : Finset (Finset τ)),
      IsUngrpNodeFeasible w W (((T.leaves .root)[k]).node w) sol →
      ∃ (k' : ℕ) (hk' : k' < (T.leaves .root).length) (sol' : Finset (Finset τ)),
        k' ≤ k ∧ SolutionEquiv w sol sol' ∧
        IsGrpNodeFeasible w W (((T.leaves .root)[k']).node w) sol') ∧
    (∀ sol : Finset (Finset τ), IsBaseFeasible w W sol →
      ∃ l ∈ T.leaves .root, ∃ sol', SolutionEquiv w sol sol' ∧ IsBaseFeasible w W sol' ∧
        solObj sol' = solObj sol ∧ IsGrpNodeFeasible w W (l.node w) sol') := by
  have h1 (k) (hk : k < (T.leaves .root).length) (sol)
      (hu : IsUngrpNodeFeasible w W (((T.leaves .root)[k]).node w) sol) :=
    (dfs_aux T (AncPath.valid_root.mpr trivial) hT hk hu).elim id
      fun ⟨_, _, _, _, hanc, _⟩ ↦ by cases hanc
  refine ⟨h1, fun sol hsol ↦ ?_⟩
  have hu0 : IsUngrpNodeFeasible w W ((AncPath.root).node w) sol := by
    refine ⟨hsol, fun S hS ↦ ?_, fun P _ A _ B _ _ _ _ hcon ↦ by
      simp [ConflictSpec.hasConflict_def] at hcon⟩
    rcases mem_image.mp hS with ⟨t, _, rfl⟩
    rcases mem_biUnion.mp (hsol.1.2.2.symm ▸ mem_univ t) with ⟨P, hP, htP⟩
    exact ⟨P, hP, singleton_subset_iff.mpr htP⟩
  obtain ⟨l, hlmem, hul⟩ := ungrp_leaf T (AncPath.valid_root.mpr trivial) hT hu0
  obtain ⟨k, hklen, rfl⟩ := List.mem_iff_getElem.mp hlmem
  obtain ⟨k', hk'len, sol', _, heqv, hgrp'⟩ := h1 k hklen sol hul
  exact ⟨(T.leaves .root)[k'], List.getElem_mem hk'len, sol', heqv,
    (solutionEquiv_feasible heqv).mp hsol, (solutionEquiv_obj heqv).symm, hgrp'⟩
end PropagationProof

/-! ### 5. Concrete Non-Degenerate CSP Witness (`≥ 3` items, same-size superitem collision) -/

section Witness
/-- Non-degenerate 3-item CSP (`W = 7`, sizes `2, 4, 3`, demands `2, 1, 1`) with `2 + 2 = 4`. -/
def witnessCsp : CspInstance (Fin 3) where
  capacity := 7; size := ![2, 4, 3]; demand := ![2, 1, 1]; cap_pos := by decide
  size_pos := by intro i; fin_cases i <;> decide
  size_le := by intro i; fin_cases i <;> decide

/-- Same-size superitem collision witness (`2 + 2 = 4`): an ungrouped-feasible solution at a
right-descendant node is discarded by grouped conflicts and recovered at the root left child. -/
theorem witness_conflict_propagation :
    ∃ (pLeft pColl : AncPath (OriginalItem witnessCsp))
      (solBad solGood : Finset (Finset (OriginalItem witnessCsp))),
      pLeft.Valid (originalItemSize witnessCsp) witnessCsp.capacity ∧
      pColl.Valid (originalItemSize witnessCsp) witnessCsp.capacity ∧
      IsUngrpNodeFeasible (originalItemSize witnessCsp) witnessCsp.capacity
        (pColl.node (originalItemSize witnessCsp)) solBad ∧
      ¬ IsGrpNodeFeasible (originalItemSize witnessCsp) witnessCsp.capacity
        (pColl.node (originalItemSize witnessCsp)) solBad ∧
      SolutionEquiv (originalItemSize witnessCsp) solBad solGood ∧
      solObj solGood = solObj solBad ∧ IsGrpNodeFeasible (originalItemSize witnessCsp)
        witnessCsp.capacity (pLeft.node (originalItemSize witnessCsp)) solGood := by
  let t00 : OriginalItem witnessCsp := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
  let t01 : OriginalItem witnessCsp := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
  let t10 : OriginalItem witnessCsp := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
  let t20 : OriginalItem witnessCsp := ⟨⟨2, by decide⟩, ⟨0, by decide⟩⟩
  let w := originalItemSize witnessCsp; let pLeft : AncPath _ := .step .root {t10} {t20} .left
  let pColl : AncPath _ := .step (.step .root {t10} {t20} .right) {t00} {t01} .left
  let P1 : Finset _ := {t00, t01, t20}; let P2 : Finset _ := {t10}
  let solBad : Finset (Finset _) := {P1, P2}
  let solGood := swapBlocks solBad P1 P2 {t00, t01} {t10}
  have memR (t : OriginalItem witnessCsp) : {t} ∈ (rootBBNode : BBNodeState _).active :=
    mem_image.mpr ⟨t, mem_univ _, rfl⟩
  have tok_ne {a b : OriginalItem witnessCsp} (h : a.1.val ≠ b.1.val ∨ a.2.val ≠ b.2.val) :
      a ≠ b := fun e ↦ by subst e; exact h.elim (· rfl) (· rfl)
  have h01 : t00 ≠ t01 := tok_ne (.inr (by simp [t00, t01]))
  have h010 : t00 ≠ t10 := tok_ne (.inl (by simp [t00, t10]))
  have h020 : t00 ≠ t20 := tok_ne (.inl (by simp [t00, t20]))
  have h110 : t01 ≠ t10 := tok_ne (.inl (by simp [t01, t10]))
  have h120 : t01 ≠ t20 := tok_ne (.inl (by simp [t01, t20]))
  have h12 : t10 ≠ t20 := tok_ne (.inl (by simp [t10, t20]))
  have ht10 : t10 ∉ P1 := by simp [P1, h010.symm, h110.symm, h12]
  have hmemBad Q (hQ : Q ∈ solBad) : Q = P1 ∨ Q = P2 := by simpa [solBad] using hQ
  have hP12 : P1 ≠ P2 := fun h ↦ ht10 (h ▸ by simp [P2])
  have hmem4 (t : OriginalItem witnessCsp) : t = t00 ∨ t = t01 ∨ t = t10 ∨ t = t20 := by
    rcases t with ⟨⟨i, _⟩, ⟨j, hj⟩⟩; rcases i with _ | _ | _ | i <;> dsimp [witnessCsp] at hj
    · rcases j with _ | _ | j; exacts [.inl rfl, .inr (.inl rfl), by omega]
    · rcases j with _ | j; exacts [.inr (.inr (.inl rfl)), by omega]
    · rcases j with _ | j; exacts [.inr (.inr (.inr rfl)), by omega]
    · omega
  have hw00 : w t00 = 2 := rfl; have hw01 : w t01 = 2 := rfl
  have hw10 : w t10 = 4 := rfl; have hw20 : w t20 = 3 := rfl
  have hw01p : superWeight w {t00, t01} = 4 := by
    rw [superWeight_def, sum_pair h01, hw00, hw01]
  have hpLeft : pLeft.Valid w witnessCsp.capacity := AncPath.valid_step.mpr
    ⟨AncPath.valid_root.mpr trivial, memR t10, memR t20, Finset.singleton_injective.ne h12,
      fun _ ↦ by rw [superWeight_singleton, superWeight_singleton, hw10, hw20]; decide⟩
  have hpColl : pColl.Valid w witnessCsp.capacity := AncPath.valid_step.mpr
    ⟨AncPath.valid_step.mpr ⟨AncPath.valid_root.mpr trivial, memR t10, memR t20,
      Finset.singleton_injective.ne h12, fun h ↦ by cases h⟩, by simp, by simp,
      Finset.singleton_injective.ne h01,
      fun _ ↦ by rw [superWeight_singleton, superWeight_singleton, hw00, hw01]; decide⟩
  have hBaseBad : IsBaseFeasible w witnessCsp.capacity solBad := ⟨⟨
    fun Q hQ ↦ (hmemBad Q hQ).elim (· ▸ ⟨t00, by simp [P1]⟩) (· ▸ ⟨t10, by simp [P2]⟩),
    fun A hA B hB hAB ↦ by
      rcases hmemBad A hA with rfl | rfl <;> rcases hmemBad B hB with rfl | rfl
      exacts [(hAB rfl).elim, disjoint_singleton_right.mpr ht10,
        disjoint_singleton_left.mpr ht10, (hAB rfl).elim],
    by ext t; simp only [mem_biUnion, solBad, mem_insert, mem_singleton, id_eq, mem_univ,
         iff_true]; rcases hmem4 t with rfl | rfl | rfl | rfl
       exacts [⟨P1, .inl rfl, by simp [P1]⟩, ⟨P1, .inl rfl, by simp [P1]⟩,
         ⟨P2, .inr rfl, by simp [P2]⟩, ⟨P1, .inl rfl, by simp [P1]⟩]⟩,
    fun P hP ↦ (hmemBad P hP).elim (fun h ↦ by
      rw [h, superWeight_def, sum_insert (by simp [h01, h020]), sum_pair h120, hw00, hw01, hw20]
      decide) (fun h ↦ by rw [h, superWeight_singleton, hw10]; decide)⟩
  have hMergesColl : RespectsMerges (pColl.node w).active solBad := fun S hS ↦ by
    simp only [pColl, AncPath.node_left, AncPath.node_right, AncPath.node_root, branchLeft_active,
      branchRight_active, rootBBNode_active, mem_insert, mem_erase, mem_image] at hS
    rcases hS with rfl | ⟨_, _, t, _, rfl⟩; · exact ⟨P1, by simp [solBad], by simp [P1]⟩
    rcases hmem4 t with rfl | rfl | rfl | rfl
    exacts [⟨P1, by simp [solBad], by simp [P1]⟩, ⟨P1, by simp [solBad], by simp [P1]⟩,
      ⟨P2, by simp [solBad], by simp [P2]⟩, ⟨P1, by simp [solBad], by simp [P1]⟩]
  have hUngrpColl : RespectsUngrpConflicts (pColl.node w).active (pColl.node w).ungrpConflicts
      solBad := fun P hP A _ B _ hAB hAP hBP hcon ↦ by
    simp only [pColl, AncPath.node_left, AncPath.node_right, AncPath.node_root,
      branchLeft_ungrpConflicts, branchRight_ungrpConflicts, rootBBNode_ungrpConflicts] at hcon
    simp only [ungroupedBranchLeft_hasConflict_of_ne _ _ _ hAB,
      ungroupedBranchRight_hasConflict_iff] at hcon
    simp only [ConflictSpec.hasConflict_def, ConflictSpec.empty_selfConflict,
      ConflictSpec.empty_graph, SimpleGraph.bot_adj, Set.mem_empty_iff_false, and_false, or_self,
      false_or, Finset.singleton_injective.eq_iff, h010, h020, h110, h120, false_and,
      or_false] at hcon
    rcases hcon with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hmemBad P hP with rfl | rfl
    exacts [ht10 (hAP (mem_singleton_self t10)),
      absurd (hBP (mem_singleton_self t20)) (by simp [P2, h12.symm]),
      ht10 (hBP (mem_singleton_self t10)),
      absurd (hAP (mem_singleton_self t20)) (by simp [P2, h12.symm])]
  have hNotGrpColl : ¬ IsGrpNodeFeasible w witnessCsp.capacity (pColl.node w) solBad := by
    intro ⟨_, _, hgrp⟩
    refine hgrp P1 (by simp [solBad]) ({t00} ∪ {t01}) (mem_insert_self _ _) {t20}
      (mem_insert_of_mem (mem_erase.mpr ⟨Finset.singleton_injective.ne h120.symm,
        mem_erase.mpr ⟨Finset.singleton_injective.ne h020.symm, memR t20⟩⟩))
      (fun e ↦ h020 (mem_singleton.mp (e ▸ by simp))) (by simp [P1]) (by simp [P1]) ?_
    simp [pColl, singleton_union, hw01p, hw20, hw10]
  have hEqv : SolutionEquiv w solBad solGood := Relation.EqvGen.rel _ _ ⟨hBaseBad.1, P1,
    by simp [solBad], P2, by simp [solBad], hP12, {t00, t01}, by simp [P1], {t10}, by simp [P2],
    ⟨t00, by simp⟩, ⟨t10, by simp⟩, by rw [hw01p, superWeight_singleton, hw10], rfl⟩
  have hMergesLeft : RespectsMerges (pLeft.node w).active solGood := fun S hS ↦ by
    simp only [pLeft, AncPath.node_left, AncPath.node_root, branchLeft_active, rootBBNode_active,
      mem_insert, mem_erase, mem_image] at hS
    rcases hS with rfl | ⟨_, _, t, _, rfl⟩
    · exact ⟨_, swapBlocks_mem_left _ _ _ _ _, by simp [P1, h020.symm, h120.symm]⟩
    · rcases hmem4 t with rfl | rfl | rfl | rfl
      exacts [⟨_, swapBlocks_mem_right _ _ _ _ _, by simp⟩,
        ⟨_, swapBlocks_mem_right _ _ _ _ _, by simp⟩,
        ⟨_, swapBlocks_mem_left _ _ _ _ _, by simp⟩,
        ⟨_, swapBlocks_mem_left _ _ _ _ _, by simp [P1, h020.symm, h120.symm]⟩]
  exact ⟨pLeft, pColl, solBad, solGood, hpLeft, hpColl, ⟨hBaseBad, hMergesColl, hUngrpColl⟩,
    hNotGrpColl, hEqv, (solutionEquiv_obj hEqv).symm, ⟨(solutionEquiv_feasible hEqv).mp hBaseBad,
      hMergesLeft, fun P _ A _ B _ _ _ _ hcon ↦ by
        simp only [pLeft, AncPath.node_left, AncPath.node_root, branchLeft_grpConflicts,
          rootBBNode_grpConflicts, groupedBranchLeft_hasConflict_iff] at hcon
        simp [ConflictSpec.hasConflict_def] at hcon⟩⟩
end Witness
end Papers.arxiv_2308_03595
