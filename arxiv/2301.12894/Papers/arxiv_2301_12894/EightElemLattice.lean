module

/- Source paper attribution (adapted work):
   Adapted from: Abha Tripathi, S. P. Tiwari, and Sutapa Mahato, "F-transforms determined by
   overlap and grouping maps over a complete lattice", arXiv:2301.12894,
   https://arxiv.org/abs/2301.12894. Copyright (c) 2022 Abha Tripathi, S. P. Tiwari, and
   Sutapa Mahato, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2301_12894.Prerequisites.Logic.ManyValued.LatticeResidual

import Mathlib.Tactic.FinCases

/-!
# Eight-Element Complete Distributive Lattice of Figure 1

This module constructs the finite eight-element complete distributive lattice `EightElemLattice`
from Figure 1 and Example 3.1 of Tripathi, Tiwari, and
Mahato, *F-transforms determined by overlap and grouping maps over a complete lattice*
(`arXiv:2301.12894`), together with its frame/coframe instances, prime-bottom overlap map `thetaM`,
co-prime-top grouping map `etaM`, involutive negator `ex31Negator`, and computable residual and
co-residual tables `residOp` and `coResidOp`.

## Main declarations

- `EightElemLattice`: Figure 1's eight-element complete lattice `{0, p, q, r, s, t, u, 1}`.
- `EightElemLattice.thetaM`, `EightElemLattice.etaM`, `EightElemLattice.ex31Negator`,
  `EightElemLattice.isDual_thetaM_etaM`.
- `EightElemLattice.residOp`, `EightElemLattice.coResidOp`,
  `EightElemLattice.thetaM_resid_eq`, `EightElemLattice.etaM_coResid_eq`.

## Source correspondence

From `main.tex`:

- Figure 1 and Example 3.1: `EightElemLattice` and its
  lattice/connective infrastructure.

## Formalization Notes

- Example 3.1 (`\label{exa31}`, line 230) writes `\mathbf{N}(a) = u` in place of
  `\mathbf{N}(p) = u`; `ex31Negator` uses `.p ↦ .u` matching the involutive lattice symmetry.
-/

@[expose] public section

namespace Papers.arxiv_2301_12894

/-- Eight-element complete distributive lattice `{e0, p, q, r, s, t, u, e1}` ordered by
`e0 < p < {q, r} < s < u < e1` with `r < t < u` and `{q, r}`, `{s, t}` incomparable. -/
inductive EightElemLattice : Type
  | e0 | p | q | r | s | t | u | e1
  deriving DecidableEq

namespace EightElemLattice

/-- Finite enumeration of `EightElemLattice`. -/
instance instFintype : Fintype EightElemLattice where
  elems := {.e0, .p, .q, .r, .s, .t, .u, .e1}
  complete x := by cases x <;> simp

/-- List of all eight elements of `EightElemLattice`. -/
def elemList : List EightElemLattice := [.e0, .p, .q, .r, .s, .t, .u, .e1]

/-- Decidable order predicate on `EightElemLattice`. -/
def leRel (x y : EightElemLattice) : Bool :=
  match x, y with
  | .e0, _ => true
  | _, .e1 => true
  | .p, .p | .p, .q | .p, .r | .p, .s | .p, .t | .p, .u => true
  | .q, .q | .q, .s | .q, .u => true
  | .r, .r | .r, .s | .r, .t | .r, .u => true
  | .s, .s | .s, .u => true
  | .t, .t | .t, .u => true
  | .u, .u => true
  | _, _ => false

/-- Binary join on `EightElemLattice`. -/
def supOp (x y : EightElemLattice) : EightElemLattice :=
  match x, y with
  | .e1, _ | _, .e1 => .e1
  | .e0, z | z, .e0 => z
  | .u, _ | _, .u => .u
  | .p, z | z, .p => z
  | .s, .s | .s, .q | .q, .s | .s, .r | .r, .s => .s
  | .s, .t | .t, .s => .u
  | .t, .t | .t, .r | .r, .t => .t
  | .t, .q | .q, .t => .u
  | .q, .q => .q
  | .r, .r => .r
  | .q, .r | .r, .q => .s

/-- Binary meet on `EightElemLattice`. -/
def infOp (x y : EightElemLattice) : EightElemLattice :=
  match x, y with
  | .e0, _ | _, .e0 => .e0
  | .e1, z | z, .e1 => z
  | .p, _ | _, .p => .p
  | .u, z | z, .u => z
  | .r, .r | .r, .s | .s, .r | .r, .t | .t, .r => .r
  | .q, .q | .q, .s | .s, .q => .q
  | .q, .r | .r, .q | .q, .t | .t, .q => .p
  | .s, .s => .s
  | .t, .t => .t
  | .s, .t | .t, .s => .r

/-- Antitone involution on `EightElemLattice` exchanging `(e0, e1)`, `(p, u)`, `(q, t)`, and
`(r, s)`. -/
def negFun : EightElemLattice → EightElemLattice
  | .e0 => .e1
  | .p => .u
  | .q => .t
  | .r => .s
  | .s => .r
  | .t => .q
  | .u => .p
  | .e1 => .e0

/-- Helper: every element `≥ acc` and every element in `l` lies below `l.foldl supOp acc`. -/
private lemma le_foldl_supOp (acc : EightElemLattice) (l : List EightElemLattice)
    {w : EightElemLattice} (h : leRel w acc = true ∨ w ∈ l) :
    leRel w (l.foldl supOp acc) = true := by
  induction l generalizing acc with
  | nil =>
    rcases h with hle | hmem
    · exact hle
    · cases hmem
  | cons y ys ih =>
    rcases h with hle | hmem
    · refine ih (supOp acc y) (Or.inl ?_)
      cases w <;> cases acc <;> cases y <;> first | exact absurd hle (by decide) | decide
    · rcases List.mem_cons.mp hmem with rfl | hmem'
      · refine ih (supOp acc w) (Or.inl ?_)
        cases acc <;> cases w <;> decide
      · exact ih (supOp acc y) (Or.inr hmem')

/-- Helper: if `acc` and all elements of `l` are below `z`, then `l.foldl supOp acc ≤ z`. -/
private lemma foldl_supOp_le (acc z : EightElemLattice) (l : List EightElemLattice)
    (hacc : leRel acc z = true) (hl : ∀ w ∈ l, leRel w z = true) :
    leRel (l.foldl supOp acc) z = true := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons y ys ih =>
    refine ih (supOp acc y) ?_ fun w hw ↦ hl w (List.mem_cons_of_mem y hw)
    have hy : leRel y z = true := hl y List.mem_cons_self
    cases acc <;> cases y <;> cases z <;>
      first | exact absurd hacc (by decide) | exact absurd hy (by decide) | decide

/-- Helper: `l.foldl infOp acc` lies below `acc` (when `acc ≤ w`) and every element in `l`. -/
private lemma foldl_infOp_le (acc : EightElemLattice) (l : List EightElemLattice)
    {w : EightElemLattice} (h : leRel acc w = true ∨ w ∈ l) :
    leRel (l.foldl infOp acc) w = true := by
  induction l generalizing acc with
  | nil =>
    rcases h with hle | hmem
    · exact hle
    · cases hmem
  | cons y ys ih =>
    rcases h with hle | hmem
    · refine ih (infOp acc y) (Or.inl ?_)
      cases w <;> cases acc <;> cases y <;> first | exact absurd hle (by decide) | decide
    · rcases List.mem_cons.mp hmem with rfl | hmem'
      · refine ih (infOp acc w) (Or.inl ?_)
        cases acc <;> cases w <;> decide
      · exact ih (infOp acc y) (Or.inr hmem')

/-- Helper: if `z ≤ acc` and `z ≤ w` for all `w ∈ l`, then `z ≤ l.foldl infOp acc`. -/
private lemma le_foldl_infOp (acc z : EightElemLattice) (l : List EightElemLattice)
    (hacc : leRel z acc = true) (hl : ∀ w ∈ l, leRel z w = true) :
    leRel z (l.foldl infOp acc) = true := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons y ys ih =>
    refine ih (infOp acc y) ?_ fun w hw ↦ hl w (List.mem_cons_of_mem y hw)
    have hy : leRel z y = true := hl y List.mem_cons_self
    cases acc <;> cases y <;> cases z <;>
      first | exact absurd hacc (by decide) | exact absurd hy (by decide) | decide

/-- Complete supremum on `EightElemLattice`. -/
noncomputable def sSupOp (S : Set EightElemLattice) : EightElemLattice := by
  classical exact (elemList.filter fun x ↦ x ∈ S).foldl supOp .e0

/-- Complete infimum on `EightElemLattice`. -/
noncomputable def sInfOp (S : Set EightElemLattice) : EightElemLattice := by
  classical exact (elemList.filter fun x ↦ x ∈ S).foldl infOp .e1

/-- Bounded distributive lattice structure on `EightElemLattice`. -/
instance instDistribLattice : DistribLattice EightElemLattice where
  le x y := leRel x y = true
  lt x y := leRel x y = true ∧ ¬ leRel y x = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y := by cases x <;> cases y <;> decide
  sup := supOp
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf := infOp
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide
  le_sup_inf x y z := by cases x <;> cases y <;> cases z <;> decide

/-- Decidability of `≤` on `EightElemLattice`. -/
instance instDecidableLE : DecidableRel (· ≤ · : EightElemLattice → EightElemLattice → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leRel x y = true))

/-- Complete lattice structure on `EightElemLattice`. -/
noncomputable instance instCompleteLattice : CompleteLattice EightElemLattice where
  top := .e1
  bot := .e0
  le_top x := by cases x <;> decide
  bot_le x := by cases x <;> decide
  sSup := sSupOp
  isLUB_sSup S := by
    classical
    refine ⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩
    · refine le_foldl_supOp .e0 _ (Or.inr (List.mem_filter.mpr ⟨?_, by simpa using hx⟩))
      cases x <;> simp [elemList]
    · refine foldl_supOp_le .e0 z _ (by cases z <;> decide) fun w hw ↦ ?_
      exact hz (of_decide_eq_true (List.mem_filter.mp hw).2)
  sInf := sInfOp
  isGLB_sInf S := by
    classical
    refine ⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩
    · refine foldl_infOp_le .e1 _ (Or.inr (List.mem_filter.mpr ⟨?_, by simpa using hx⟩))
      cases x <;> simp [elemList]
    · refine le_foldl_infOp .e1 z _ (by cases z <;> decide) fun w hw ↦ ?_
      exact hz (of_decide_eq_true (List.mem_filter.mp hw).2)

/-- Frame instance on `EightElemLattice`. -/
noncomputable instance instFrame : Order.Frame EightElemLattice :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun x s' ↦ by
        classical
        refine Set.Finite.induction_on s' (Set.toFinite s')
          (motive := fun s' _ ↦ x ⊓ sSup s' ≤ ⨆ y ∈ s', x ⊓ y) ?_ ?_
        · simp
        · intro y t' _ _ ih
          rw [sSup_insert, inf_sup_left]
          refine sup_le ?_ (ih.trans (iSup_le fun z ↦ iSup_le fun hz ↦ ?_))
          · exact le_biSup (fun z ↦ x ⊓ z) (Set.mem_insert y t')
          · exact le_biSup (fun z ↦ x ⊓ z) (Set.mem_insert_of_mem y hz) }

/-- Coframe instance on `EightElemLattice`. -/
noncomputable instance instCoframe : Order.Coframe EightElemLattice :=
  Order.Coframe.ofMinimalAxioms
    { iInf_sup_le_sup_sInf := fun x s' ↦ by
        classical
        refine Set.Finite.induction_on s' (Set.toFinite s')
          (motive := fun s' _ ↦ ⨅ y ∈ s', x ⊔ y ≤ x ⊔ sInf s') ?_ ?_
        · simp
        · intro y t' _ _ ih
          rw [sInf_insert, sup_inf_left]
          refine le_inf (biInf_le (fun z ↦ x ⊔ z) (Set.mem_insert y t')) ?_
          refine le_trans (le_iInf₂ fun z hz ↦ ?_) ih
          exact biInf_le (fun w ↦ x ⊔ w) (Set.mem_insert_of_mem y hz) }

/-- Overlap map `θ_M = (· ⊓ ·)` on `EightElemLattice`. -/
noncomputable def thetaM : OverlapMap EightElemLattice :=
  OverlapMap.ofFramePrimeBot EightElemLattice fun x y h ↦ by
    cases x <;> cases y <;> first | exact Or.inl rfl | exact Or.inr rfl | cases h

/-- Pointwise evaluation of `thetaM`. -/
@[simp]
lemma thetaM_apply (x y : EightElemLattice) : thetaM x y = infOp x y := rfl

/-- Grouping map `η_M = (· ⊔ ·)` on `EightElemLattice`. -/
noncomputable def etaM : GroupingMap EightElemLattice :=
  GroupingMap.ofCoframeCoprimeTop EightElemLattice fun x y h ↦ by
    cases x <;> cases y <;> first | exact Or.inl rfl | exact Or.inr rfl | cases h

/-- Pointwise evaluation of `etaM`. -/
@[simp]
lemma etaM_apply (x y : EightElemLattice) : etaM x y = supOp x y := rfl

/-- Involutive lattice negator on `EightElemLattice` induced by `negFun`. -/
def ex31Negator : LatticeNegator EightElemLattice where
  toFun := negFun
  antitone' a b h := by cases a <;> cases b <;> first | exact absurd h (by decide) | decide
  map_bot' := rfl
  map_top' := rfl

/-- Pointwise evaluation of `ex31Negator`. -/
@[simp]
lemma ex31Negator_apply (x : EightElemLattice) : ex31Negator x = negFun x := rfl

/-- `ex31Negator` is involutive. -/
lemma isInvolutive_ex31Negator : ex31Negator.IsInvolutive := fun x ↦ by cases x <;> rfl

/-- `thetaM` and `etaM` are dual with respect to `ex31Negator`. -/
lemma isDual_thetaM_etaM : IsDualOverlapGrouping thetaM etaM ex31Negator :=
  isDualOverlapGrouping_of_involutive isInvolutive_ex31Negator fun a b ↦ by
    simp only [etaM, thetaM, GroupingMap.ofCoframeCoprimeTop_apply,
      OverlapMap.ofFramePrimeBot_apply, ex31Negator_apply]
    cases a <;> cases b <;> rfl

/-- Computable residual implicator table for `thetaM` on `EightElemLattice`. -/
def residOp (a b : EightElemLattice) : EightElemLattice :=
  (elemList.filter fun w ↦ leRel (infOp a w) b).foldl supOp .e0

/-- Computable co-residual implicator table for `etaM` on `EightElemLattice`. -/
def coResidOp (a b : EightElemLattice) : EightElemLattice :=
  (elemList.filter fun w ↦ leRel b (supOp a w)).foldl infOp .e1

/-- Exact evaluation of `thetaM.resid` via `residOp`. -/
theorem thetaM_resid_eq (a b : EightElemLattice) : thetaM.resid a b = residOp a b := by
  refine le_antisymm ?_ ?_
  · rw [thetaM.resid_apply]
    refine sSup_le fun w hw ↦ ?_
    change leRel (infOp a w) b = true at hw
    have hmem : w ∈ elemList.filter fun z ↦ leRel (infOp a z) b :=
      List.mem_filter.mpr ⟨by cases w <;> simp [elemList], hw⟩
    exact le_foldl_supOp .e0 _ (Or.inr hmem)
  · rw [← thetaM.apply_le_iff_le_resid]
    change leRel (infOp a (residOp a b)) b = true
    cases a <;> cases b <;> decide

/-- Exact evaluation of `etaM.coResid` via `coResidOp`. -/
theorem etaM_coResid_eq (a b : EightElemLattice) : etaM.coResid a b = coResidOp a b := by
  refine le_antisymm ?_ ?_
  · rw [← etaM.le_apply_iff_coResid_le]
    change leRel b (supOp a (coResidOp a b)) = true
    cases a <;> cases b <;> decide
  · rw [etaM.coResid_apply]
    refine le_sInf fun w hw ↦ ?_
    change leRel b (supOp a w) = true at hw
    have hmem : w ∈ elemList.filter fun z ↦ leRel b (supOp a z) :=
      List.mem_filter.mpr ⟨by cases w <;> simp [elemList], hw⟩
    exact foldl_infOp_le .e1 _ (Or.inr hmem)

/-- Indexed supremum expansion over `Fin 3` in `EightElemLattice`. -/
lemma iSup_fin3 (g : Fin 3 → EightElemLattice) :
    (⨆ x : Fin 3, g x) = supOp (g 0) (supOp (g 1) (g 2)) := by
  refine le_antisymm (iSup_le fun x ↦ ?_) ?_
  · fin_cases x
    · exact le_sup_left
    · exact (le_sup_left : g 1 ≤ supOp (g 1) (g 2)).trans le_sup_right
    · exact le_sup_right.trans le_sup_right
  · refine sup_le (le_iSup g 0) (sup_le (le_iSup g 1) (le_iSup g 2))

/-- Indexed infimum expansion over `Fin 3` in `EightElemLattice`. -/
lemma iInf_fin3 (g : Fin 3 → EightElemLattice) :
    (⨅ x : Fin 3, g x) = infOp (g 0) (infOp (g 1) (g 2)) := by
  refine le_antisymm ?_ (le_iInf fun x ↦ ?_)
  · refine le_inf (iInf_le g 0) (le_inf (iInf_le g 1) (iInf_le g 2))
  · fin_cases x
    · exact inf_le_left
    · exact (inf_le_left : infOp (g 1) (g 2) ≤ g 1).trans' inf_le_right
    · exact inf_le_right.trans inf_le_right

end EightElemLattice

end Papers.arxiv_2301_12894
