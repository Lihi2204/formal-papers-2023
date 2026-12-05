module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luís Cruz-Filipe, Fabrizio Montesi, "Now It
   Compiles! Certified Automatic Repair of Uncompilable Protocols", arXiv:2302.14622,
   https://arxiv.org/abs/2302.14622. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14622.CoreChoreographiesConfluence
public import Papers.arxiv_2302_14622.StatefulProcesses

/-!
# Endpoint Projection (EPP): Merging, Behaviour Projection, and Projectability

This module formalizes behaviour merging (`Merge`, `OptMerge`, `mergeOpt`), the branching
preorder (`MoreBranches`), behaviour projection (`BProj`, `bprojOpt`), projectability
(`ProjectableB`, `projectableBDec`, `ProjectableC`, `ProjectableP`), and Endpoint Projection
(`epp`) from Cruz-Filipe and Montesi,
*Now It Compiles! Certified Automatic Repair of Uncompilable Protocols* (`arXiv:2302.14622`, §2.3,
Figures 3–4).

## Main definitions

- `Merge`, `OptMerge`, `mergeOpt`, `MoreBranches`: behaviour merge relation, computable merge,
  and branching preorder `MoreBranches b₁ b₂ := Merge b₁ b₂ b₂`.
- `BProj`, `bprojOpt`: behaviour projection relation and computable projection.
- `ProjectableB`, `projectableBDec`, `ProjectableC`, `ProjectableP`: projectability
  predicates and decidable test (`projectable_B_dec`).
- `eppD`, `eppNet`, `epp`: Endpoint Projection mapping projectable CC programs to SP programs.

## Main results

- `mergeOpt_eq_some_iff`, `bprojOpt_eq_some_iff`: exact equivalence of relational and
  computable definitions.
- `merge_refl`, `merge_symm`, `merge_det`, `moreBranches_trans`, `merge_exists_of_moreBranches`:
  lattice/preorder properties of merging.
- `epp_proof_irrel`, `epp_networkWF`: proof irrelevance and well-formedness of EPP.
-/

public section

namespace Papers.arxiv_2302_14622

open Cslib

/-! ## Merging and the Branching Preorder -/

section Merge

variable {Pid Var Expr BExpr RecVar : Type*}

mutual

/-- Behaviour merge relation (`B₁ [V] B₂ == B`, Figure 4 of the paper, covering all 16
branch-option combinations via `OptMerge`). -/
inductive Merge :
    Behaviour Pid Var Expr BExpr RecVar → Behaviour Pid Var Expr BExpr RecVar →
    Behaviour Pid Var Expr BExpr RecVar → Prop where
  /-- Rule `merge_End`. -/
  | nil : Merge .nil .nil .nil
  /-- Homomorphic merge for `send`. -/
  | send {p e b₁ b₂ b} (h : Merge b₁ b₂ b) :
      Merge (.send p e b₁) (.send p e b₂) (.send p e b)
  /-- Homomorphic merge for `recv`. -/
  | recv {p x b₁ b₂ b} (h : Merge b₁ b₂ b) :
      Merge (.recv p x b₁) (.recv p x b₂) (.recv p x b)
  /-- Rule `merge_Sel`. -/
  | sel {p l b₁ b₂ b} (h : Merge b₁ b₂ b) :
      Merge (.sel p l b₁) (.sel p l b₂) (.sel p l b)
  /-- Rule `merge_Cond`. -/
  | cond {g bt₁ bt₂ bt be₁ be₂ be} (ht : Merge bt₁ bt₂ bt) (he : Merge be₁ be₂ be) :
      Merge (.cond g bt₁ be₁) (.cond g bt₂ be₂) (.cond g bt be)
  /-- Homomorphic merge for `call`. -/
  | call {X} : Merge (.call X) (.call X) (.call X)
  /-- Branching merge combining all 16 `Option` cases (`NNNN`, `SNNN`, `SNNS`, `SNSN`, `SSSN`,
  `SSSS`, and symmetric cases). -/
  | branch {p mL₁ mL₂ mL mR₁ mR₂ mR}
      (hL : OptMerge mL₁ mL₂ mL) (hR : OptMerge mR₁ mR₂ mR) :
      Merge (.branch p mL₁ mR₁) (.branch p mL₂ mR₂) (.branch p mL mR)

/-- Option-level branch merge used in `Merge.branch`. -/
inductive OptMerge :
    Option (Behaviour Pid Var Expr BExpr RecVar) →
    Option (Behaviour Pid Var Expr BExpr RecVar) →
    Option (Behaviour Pid Var Expr BExpr RecVar) → Prop where
  /-- Neither side offers a branch (`NN`). -/
  | noneNone : OptMerge none none none
  /-- Only the left side offers a branch (`SN`). -/
  | someNone {b} : OptMerge (some b) none (some b)
  /-- Only the right side offers a branch (`NS`). -/
  | noneSome {b} : OptMerge none (some b) (some b)
  /-- Both sides offer branches, merged recursively (`SS`). -/
  | someSome {b₁ b₂ b} (h : Merge b₁ b₂ b) : OptMerge (some b₁) (some b₂) (some b)

end

/-- The branching preorder (`b₁ ⊑ b₂`): `b₂` offers at least all branches offered by `b₁`. -/
@[expose]
def MoreBranches (b₁ b₂ : Behaviour Pid Var Expr BExpr RecVar) : Prop :=
  Merge b₁ b₂ b₂

/-- Merging is reflexive (`B [V] B == B`). -/
theorem merge_refl : ∀ (b : Behaviour Pid Var Expr BExpr RecVar), Merge b b b
  | .nil => .nil
  | .send _ _ b => .send (merge_refl b)
  | .recv _ _ b => .recv (merge_refl b)
  | .sel _ _ b => .sel (merge_refl b)
  | .cond _ b₁ b₂ => .cond (merge_refl b₁) (merge_refl b₂)
  | .call _ => .call
  | .branch _ mL mR => by
    refine .branch ?_ ?_
    · cases mL with
      | none => exact .noneNone
      | some b => exact .someSome (merge_refl b)
    · cases mR with
      | none => exact .noneNone
      | some b => exact .someSome (merge_refl b)

/-- `MoreBranches` is reflexive. -/
theorem moreBranches_refl (b : Behaviour Pid Var Expr BExpr RecVar) : MoreBranches b b :=
  merge_refl b

/-- Merging is symmetric. -/
theorem merge_symm : ∀ {b₁ b₂ b : Behaviour Pid Var Expr BExpr RecVar},
    Merge b₁ b₂ b → Merge b₂ b₁ b
  | .nil, _, _, .nil => .nil
  | .send _ _ _, _, _, .send h => .send (merge_symm h)
  | .recv _ _ _, _, _, .recv h => .recv (merge_symm h)
  | .sel _ _ _, _, _, .sel h => .sel (merge_symm h)
  | .cond _ _ _, _, _, .cond ht he => .cond (merge_symm ht) (merge_symm he)
  | .call _, _, _, .call => .call
  | .branch _ _ _, _, _, .branch hL hR => by
    refine .branch ?_ ?_
    · cases hL with
      | noneNone => exact .noneNone
      | someNone => exact .noneSome
      | noneSome => exact .someNone
      | someSome hm => exact .someSome (merge_symm hm)
    · cases hR with
      | noneNone => exact .noneNone
      | someNone => exact .noneSome
      | noneSome => exact .someNone
      | someSome hm => exact .someSome (merge_symm hm)
termination_by b₁ => sizeOf b₁

/-- Merging is deterministic (functional). -/
theorem merge_det : ∀ {b₁ b₂ b b' : Behaviour Pid Var Expr BExpr RecVar},
    Merge b₁ b₂ b → Merge b₁ b₂ b' → b = b'
  | .nil, _, _, _, .nil, .nil => rfl
  | .send _ _ _, _, _, _, .send h₁, .send h₂ => congrArg _ (merge_det h₁ h₂)
  | .recv _ _ _, _, _, _, .recv h₁, .recv h₂ => congrArg _ (merge_det h₁ h₂)
  | .sel _ _ _, _, _, _, .sel h₁, .sel h₂ => congrArg _ (merge_det h₁ h₂)
  | .cond _ _ _, _, _, _, .cond ht₁ he₁, .cond ht₂ he₂ => by
    rw [merge_det ht₁ ht₂, merge_det he₁ he₂]
  | .call _, _, _, _, .call, .call => rfl
  | .branch _ _ _, _, .branch _ mL mR, .branch _ mL' mR', .branch hL₁ hR₁, .branch hL₂ hR₂ => by
    have heqL : mL = mL' := by
      cases hL₁ with
      | noneNone => cases hL₂; rfl
      | someNone => cases hL₂; rfl
      | noneSome => cases hL₂; rfl
      | someSome hm₁ => cases hL₂ with | someSome hm₂ => exact congrArg some (merge_det hm₁ hm₂)
    have heqR : mR = mR' := by
      cases hR₁ with
      | noneNone => cases hR₂; rfl
      | someNone => cases hR₂; rfl
      | noneSome => cases hR₂; rfl
      | someSome hm₁ => cases hR₂ with | someSome hm₂ => exact congrArg some (merge_det hm₁ hm₂)
    rw [heqL, heqR]
termination_by b₁ => sizeOf b₁

/-- Merging yields an upper bound on its left input (`b₁ ⊑ b`). -/
theorem merge_moreBranches_left : ∀ {b₁ b₂ b : Behaviour Pid Var Expr BExpr RecVar},
    Merge b₁ b₂ b → MoreBranches b₁ b
  | .nil, _, _, .nil => .nil
  | .send _ _ _, _, _, .send h => .send (merge_moreBranches_left h)
  | .recv _ _ _, _, _, .recv h => .recv (merge_moreBranches_left h)
  | .sel _ _ _, _, _, .sel h => .sel (merge_moreBranches_left h)
  | .cond _ _ _, _, _, .cond ht he =>
    .cond (merge_moreBranches_left ht) (merge_moreBranches_left he)
  | .call _, _, _, .call => .call
  | .branch _ _ _, _, _, .branch hL hR => by
    refine .branch ?_ ?_
    · cases hL with
      | noneNone => exact .noneNone
      | someNone => exact .someSome (merge_refl _)
      | noneSome => exact .noneSome
      | someSome hm => exact .someSome (merge_moreBranches_left hm)
    · cases hR with
      | noneNone => exact .noneNone
      | someNone => exact .someSome (merge_refl _)
      | noneSome => exact .noneSome
      | someSome hm => exact .someSome (merge_moreBranches_left hm)
termination_by b₁ => sizeOf b₁

/-- Merging yields an upper bound on its right input (`b₂ ⊑ b`). -/
theorem merge_moreBranches_right {b₁ b₂ b : Behaviour Pid Var Expr BExpr RecVar}
    (h : Merge b₁ b₂ b) : MoreBranches b₂ b :=
  merge_moreBranches_left (merge_symm h)

/-- `MoreBranches` is transitive. -/
theorem moreBranches_trans : ∀ {b₁ b₂ b₃ : Behaviour Pid Var Expr BExpr RecVar},
    MoreBranches b₁ b₂ → MoreBranches b₂ b₃ → MoreBranches b₁ b₃
  | .nil, _, _, .nil, .nil => .nil
  | .send _ _ _, _, _, .send h₁, .send h₂ => .send (moreBranches_trans h₁ h₂)
  | .recv _ _ _, _, _, .recv h₁, .recv h₂ => .recv (moreBranches_trans h₁ h₂)
  | .sel _ _ _, _, _, .sel h₁, .sel h₂ => .sel (moreBranches_trans h₁ h₂)
  | .cond _ _ _, _, _, .cond ht₁ he₁, .cond ht₂ he₂ =>
    .cond (moreBranches_trans ht₁ ht₂) (moreBranches_trans he₁ he₂)
  | .call _, _, _, .call, .call => .call
  | .branch _ _ _, _, _, .branch hL₁ hR₁, .branch hL₂ hR₂ => by
    refine .branch ?_ ?_
    · cases hL₁ with
      | noneNone => exact hL₂
      | noneSome =>
        cases hL₂ with
        | someSome _ => exact .noneSome
      | someSome hm₁ =>
        cases hL₂ with
        | someSome hm₂ => exact .someSome (moreBranches_trans hm₁ hm₂)
    · cases hR₁ with
      | noneNone => exact hR₂
      | noneSome =>
        cases hR₂ with
        | someSome _ => exact .noneSome
      | someSome hm₁ =>
        cases hR₂ with
        | someSome hm₂ => exact .someSome (moreBranches_trans hm₁ hm₂)
termination_by b₁ => sizeOf b₁

/-- Two behaviours sharing a common upper bound `m` under `MoreBranches` have a merge bounded
by `m`. -/
theorem merge_exists_of_moreBranches :
    ∀ {b₁ b₂ m : Behaviour Pid Var Expr BExpr RecVar},
      MoreBranches b₁ m → MoreBranches b₂ m → ∃ b, Merge b₁ b₂ b ∧ MoreBranches b m
  | .nil, _, _, .nil, .nil => ⟨.nil, .nil, .nil⟩
  | .send p e _, _, _, .send h₁, .send h₂ => by
    obtain ⟨b, hm, hle⟩ := merge_exists_of_moreBranches h₁ h₂
    exact ⟨.send p e b, .send hm, .send hle⟩
  | .recv p x _, _, _, .recv h₁, .recv h₂ => by
    obtain ⟨b, hm, hle⟩ := merge_exists_of_moreBranches h₁ h₂
    exact ⟨.recv p x b, .recv hm, .recv hle⟩
  | .sel p l _, _, _, .sel h₁, .sel h₂ => by
    obtain ⟨b, hm, hle⟩ := merge_exists_of_moreBranches h₁ h₂
    exact ⟨.sel p l b, .sel hm, .sel hle⟩
  | .cond g _ _, _, _, .cond ht₁ he₁, .cond ht₂ he₂ => by
    obtain ⟨bt, hmt, hlt⟩ := merge_exists_of_moreBranches ht₁ ht₂
    obtain ⟨be, hme, hle⟩ := merge_exists_of_moreBranches he₁ he₂
    exact ⟨.cond g bt be, .cond hmt hme, .cond hlt hle⟩
  | .call X, _, _, .call, .call => ⟨.call X, .call, .call⟩
  | .branch p mL₁ mR₁, b₂, m, h₁, h₂ => by
    cases b₂ with
    | branch _ mL₂ mR₂ =>
      cases m with
      | branch _ mLm mRm =>
        cases h₁ with
        | branch hL₁ hR₁ =>
          cases h₂ with
          | branch hL₂ hR₂ =>
            have hL : ∃ o, OptMerge mL₁ mL₂ o ∧ OptMerge o mLm mLm := by
              cases hL₁ with
              | noneNone => cases hL₂ with | noneNone => exact ⟨none, .noneNone, .noneNone⟩
              | noneSome =>
                cases hL₂ with
                | noneSome => exact ⟨none, .noneNone, .noneSome⟩
                | someSome hm₂ => exact ⟨some _, .noneSome, .someSome hm₂⟩
              | someSome hm₁ =>
                cases hL₂ with
                | noneSome => exact ⟨some _, .someNone, .someSome hm₁⟩
                | someSome hm₂ =>
                  obtain ⟨b, hm, hle⟩ := merge_exists_of_moreBranches hm₁ hm₂
                  exact ⟨some b, .someSome hm, .someSome hle⟩
            have hR : ∃ o, OptMerge mR₁ mR₂ o ∧ OptMerge o mRm mRm := by
              cases hR₁ with
              | noneNone => cases hR₂ with | noneNone => exact ⟨none, .noneNone, .noneNone⟩
              | noneSome =>
                cases hR₂ with
                | noneSome => exact ⟨none, .noneNone, .noneSome⟩
                | someSome hm₂ => exact ⟨some _, .noneSome, .someSome hm₂⟩
              | someSome hm₁ =>
                cases hR₂ with
                | noneSome => exact ⟨some _, .someNone, .someSome hm₁⟩
                | someSome hm₂ =>
                  obtain ⟨b, hm, hle⟩ := merge_exists_of_moreBranches hm₁ hm₂
                  exact ⟨some b, .someSome hm, .someSome hle⟩
            obtain ⟨oL, hLm, hLle⟩ := hL
            obtain ⟨oR, hRm, hRle⟩ := hR
            exact ⟨.branch p oL oR, .branch hLm hRm, .branch hLle hRle⟩
      | _ => cases h₁
    | _ => cases h₁; cases h₂
termination_by b₁ => sizeOf b₁

/-- Inversion of `MoreBranches` for `nil`. -/
theorem eq_nil_of_moreBranches_nil {b : Behaviour Pid Var Expr BExpr RecVar}
    (h : MoreBranches .nil b) : b = .nil := by
  cases h; rfl

/-- Inversion of `MoreBranches` for `send`. -/
theorem moreBranches_send_inv {p : Pid} {e : Expr}
    {b₁ b₂ : Behaviour Pid Var Expr BExpr RecVar}
    (h : MoreBranches (.send p e b₁) b₂) :
    ∃ b₂', b₂ = .send p e b₂' ∧ MoreBranches b₁ b₂' := by
  cases h with | send h' => exact ⟨_, rfl, h'⟩

/-- Inversion of `MoreBranches` for `recv`. -/
theorem moreBranches_recv_inv {p : Pid} {x : Var}
    {b₁ b₂ : Behaviour Pid Var Expr BExpr RecVar}
    (h : MoreBranches (.recv p x b₁) b₂) :
    ∃ b₂', b₂ = .recv p x b₂' ∧ MoreBranches b₁ b₂' := by
  cases h with | recv h' => exact ⟨_, rfl, h'⟩

/-- Inversion of `MoreBranches` for `sel`. -/
theorem moreBranches_sel_inv {p : Pid} {l : Label}
    {b₁ b₂ : Behaviour Pid Var Expr BExpr RecVar}
    (h : MoreBranches (.sel p l b₁) b₂) :
    ∃ b₂', b₂ = .sel p l b₂' ∧ MoreBranches b₁ b₂' := by
  cases h with | sel h' => exact ⟨_, rfl, h'⟩

/-- Inversion of `MoreBranches` for a left-only `branch`. -/
theorem moreBranches_branch_left_inv {p : Pid}
    {bL b₂ : Behaviour Pid Var Expr BExpr RecVar}
    (h : MoreBranches (.branch p (some bL) none) b₂) :
    ∃ bL' mR, b₂ = .branch p (some bL') mR ∧ MoreBranches bL bL' := by
  cases h with
  | branch hL _ =>
    cases hL with
    | someSome h' => exact ⟨_, _, rfl, h'⟩

/-- Inversion of `MoreBranches` for a right-only `branch`. -/
theorem moreBranches_branch_right_inv {p : Pid}
    {bR b₂ : Behaviour Pid Var Expr BExpr RecVar}
    (h : MoreBranches (.branch p none (some bR)) b₂) :
    ∃ mL bR', b₂ = .branch p mL (some bR') ∧ MoreBranches bR bR' := by
  cases h with
  | branch _ hR =>
    cases hR with
    | someSome h' => exact ⟨_, _, rfl, h'⟩

/-- Inversion of `MoreBranches` for `cond`. -/
theorem moreBranches_cond_inv {g : BExpr}
    {bt be b₂ : Behaviour Pid Var Expr BExpr RecVar}
    (h : MoreBranches (.cond g bt be) b₂) :
    ∃ bt' be', b₂ = .cond g bt' be' ∧ MoreBranches bt bt' ∧ MoreBranches be be' := by
  cases h with | cond ht he => exact ⟨_, _, rfl, ht, he⟩

/-- Inversion of `MoreBranches` for `call`. -/
theorem moreBranches_call_inv {X : RecVar}
    {b₂ : Behaviour Pid Var Expr BExpr RecVar}
    (h : MoreBranches (.call X) b₂) : b₂ = .call X := by
  cases h; rfl

/-- Merging preserves `Behaviour.WF p`. -/
theorem merge_wf : ∀ {p : Pid} {b₁ b₂ b : Behaviour Pid Var Expr BExpr RecVar},
    b₁.WF p → b₂.WF p → Merge b₁ b₂ b → b.WF p
  | _, .nil, _, _, _, _, .nil => by simp [Behaviour.WF]
  | _, .send _ _ _, _, _, h₁, h₂, .send hm => by
    simp only [Behaviour.WF] at h₁ h₂ ⊢
    exact ⟨h₁.1, merge_wf h₁.2 h₂.2 hm⟩
  | _, .recv _ _ _, _, _, h₁, h₂, .recv hm => by
    simp only [Behaviour.WF] at h₁ h₂ ⊢
    exact ⟨h₁.1, merge_wf h₁.2 h₂.2 hm⟩
  | _, .sel _ _ _, _, _, h₁, h₂, .sel hm => by
    simp only [Behaviour.WF] at h₁ h₂ ⊢
    exact ⟨h₁.1, merge_wf h₁.2 h₂.2 hm⟩
  | _, .cond _ _ _, _, _, h₁, h₂, .cond hmt hme => by
    simp only [Behaviour.WF] at h₁ h₂ ⊢
    exact ⟨merge_wf h₁.1 h₂.1 hmt, merge_wf h₁.2 h₂.2 hme⟩
  | _, .call _, _, _, _, _, .call => by simp [Behaviour.WF]
  | _, .branch _ _ _, .branch _ _ _, .branch _ _ _, h₁, h₂, .branch hL hR => by
    simp only [Behaviour.WF] at h₁ h₂ ⊢
    refine ⟨h₁.1, ?_, ?_⟩
    · intro bL hbL
      cases hL with
      | noneNone => cases hbL
      | someNone => cases hbL; exact h₁.2.1 _ rfl
      | noneSome => cases hbL; exact h₂.2.1 _ rfl
      | someSome hm => cases hbL; exact merge_wf (h₁.2.1 _ rfl) (h₂.2.1 _ rfl) hm
    · intro bR hbR
      cases hR with
      | noneNone => cases hbR
      | someNone => cases hbR; exact h₁.2.2 _ rfl
      | noneSome => cases hbR; exact h₂.2.2 _ rfl
      | someSome hm => cases hbR; exact merge_wf (h₁.2.2 _ rfl) (h₂.2.2 _ rfl) hm
termination_by _ b₁ => sizeOf b₁

section ComputableMerge

variable [DecidableEq Pid] [DecidableEq Var] [DecidableEq Expr] [DecidableEq BExpr]
  [DecidableEq RecVar]

/-- Computable partial merge function for behaviours. -/
@[expose]
def mergeOpt :
    Behaviour Pid Var Expr BExpr RecVar → Behaviour Pid Var Expr BExpr RecVar →
    Option (Behaviour Pid Var Expr BExpr RecVar)
  | .nil, .nil => some .nil
  | .send p₁ e₁ b₁, .send p₂ e₂ b₂ =>
    if p₁ = p₂ ∧ e₁ = e₂ then (mergeOpt b₁ b₂).map (.send p₁ e₁) else none
  | .recv p₁ x₁ b₁, .recv p₂ x₂ b₂ =>
    if p₁ = p₂ ∧ x₁ = x₂ then (mergeOpt b₁ b₂).map (.recv p₁ x₁) else none
  | .sel p₁ l₁ b₁, .sel p₂ l₂ b₂ =>
    if p₁ = p₂ ∧ l₁ = l₂ then (mergeOpt b₁ b₂).map (.sel p₁ l₁) else none
  | .cond g₁ bt₁ be₁, .cond g₂ bt₂ be₂ =>
    if g₁ = g₂ then
      match mergeOpt bt₁ bt₂, mergeOpt be₁ be₂ with
      | some bt, some be => some (.cond g₁ bt be)
      | _, _ => none
    else none
  | .call X₁, .call X₂ => if X₁ = X₂ then some (.call X₁) else none
  | .branch p₁ mL₁ mR₁, .branch p₂ mL₂ mR₂ =>
    if p₁ = p₂ then
      let rL := match mL₁, mL₂ with
        | none, none => some none
        | some b, none => some (some b)
        | none, some b => some (some b)
        | some b₁, some b₂ => (mergeOpt b₁ b₂).map some
      let rR := match mR₁, mR₂ with
        | none, none => some none
        | some b, none => some (some b)
        | none, some b => some (some b)
        | some b₁, some b₂ => (mergeOpt b₁ b₂).map some
      match rL, rR with
      | some mL, some mR => some (.branch p₁ mL mR)
      | _, _ => none
    else none
  | _, _ => none
termination_by b₁ => sizeOf b₁

/-- Exact equivalence between computable `mergeOpt` and inductive `Merge`. -/
theorem mergeOpt_eq_some_iff :
    ∀ {b₁ b₂ b : Behaviour Pid Var Expr BExpr RecVar},
      mergeOpt b₁ b₂ = some b ↔ Merge b₁ b₂ b := by
  intro b₁
  cases b₁ with
  | nil =>
    intro b₂ b
    cases b₂ with
    | nil =>
      constructor
      · intro h; simp only [mergeOpt, Option.some.injEq] at h; subst h; exact .nil
      · intro h; cases h; simp [mergeOpt]
    | _ => exact ⟨(fun h => by simp [mergeOpt] at h), (fun h => by cases h)⟩
  | send p₁ e₁ b₁ =>
    intro b₂ b
    cases b₂ with
    | send p₂ e₂ b₂ =>
      constructor
      · intro h
        simp only [mergeOpt] at h
        split_ifs at h with hpe
        obtain ⟨rfl, rfl⟩ := hpe
        cases hm : mergeOpt b₁ b₂ with
        | none => rw [hm] at h; cases h
        | some b' =>
          rw [hm, Option.map_some, Option.some.injEq] at h
          subst h
          exact .send (mergeOpt_eq_some_iff.1 hm)
      · intro h; cases h with
        | send hm => simp [mergeOpt, mergeOpt_eq_some_iff.2 hm]
    | _ => exact ⟨(fun h => by simp [mergeOpt] at h), (fun h => by cases h)⟩
  | recv p₁ x₁ b₁ =>
    intro b₂ b
    cases b₂ with
    | recv p₂ x₂ b₂ =>
      constructor
      · intro h
        simp only [mergeOpt] at h
        split_ifs at h with hpx
        obtain ⟨rfl, rfl⟩ := hpx
        cases hm : mergeOpt b₁ b₂ with
        | none => rw [hm] at h; cases h
        | some b' =>
          rw [hm, Option.map_some, Option.some.injEq] at h
          subst h
          exact .recv (mergeOpt_eq_some_iff.1 hm)
      · intro h; cases h with
        | recv hm => simp [mergeOpt, mergeOpt_eq_some_iff.2 hm]
    | _ => exact ⟨(fun h => by simp [mergeOpt] at h), (fun h => by cases h)⟩
  | sel p₁ l₁ b₁ =>
    intro b₂ b
    cases b₂ with
    | sel p₂ l₂ b₂ =>
      constructor
      · intro h
        simp only [mergeOpt] at h
        split_ifs at h with hpl
        obtain ⟨rfl, rfl⟩ := hpl
        cases hm : mergeOpt b₁ b₂ with
        | none => rw [hm] at h; cases h
        | some b' =>
          rw [hm, Option.map_some, Option.some.injEq] at h
          subst h
          exact .sel (mergeOpt_eq_some_iff.1 hm)
      · intro h; cases h with
        | sel hm => simp [mergeOpt, mergeOpt_eq_some_iff.2 hm]
    | _ => exact ⟨(fun h => by simp [mergeOpt] at h), (fun h => by cases h)⟩
  | cond g₁ bt₁ be₁ =>
    intro b₂ b
    cases b₂ with
    | cond g₂ bt₂ be₂ =>
      constructor
      · intro h
        simp only [mergeOpt] at h
        split_ifs at h with hg
        subst hg
        cases hmt : mergeOpt bt₁ bt₂ with
        | none => rw [hmt] at h; cases h
        | some bt =>
          cases hme : mergeOpt be₁ be₂ with
          | none => rw [hmt, hme] at h; cases h
          | some be =>
            rw [hmt, hme] at h; cases h
            exact .cond (mergeOpt_eq_some_iff.1 hmt) (mergeOpt_eq_some_iff.1 hme)
      · intro h; cases h with
        | cond hmt hme =>
          simp [mergeOpt, mergeOpt_eq_some_iff.2 hmt, mergeOpt_eq_some_iff.2 hme]
    | _ => exact ⟨(fun h => by simp [mergeOpt] at h), (fun h => by cases h)⟩
  | call X₁ =>
    intro b₂ b
    cases b₂ with
    | call X₂ =>
      constructor
      · intro h; simp only [mergeOpt] at h
        split_ifs at h with hX
        subst hX; cases h; exact .call
      · intro h; cases h; unfold mergeOpt; simp
    | _ => exact ⟨(fun h => by simp [mergeOpt] at h), (fun h => by cases h)⟩
  | branch p₁ mL₁ mR₁ =>
    intro b₂ b
    cases b₂ with
    | branch p₂ mL₂ mR₂ =>
      constructor
      · intro h
        unfold mergeOpt at h
        split_ifs at h with hp
        subst hp
        dsimp only at h
        have hstepL : ∃ mL, OptMerge mL₁ mL₂ mL ∧
            (match some mL,
              (match mR₁, mR₂ with
                | none, none => some none
                | some b, none => some (some b)
                | none, some b => some (some b)
                | some x, some y => (mergeOpt x y).map some) with
              | some mL', some mR' => some (Behaviour.branch p₁ mL' mR')
              | _, _ => none) = some b := by
          cases mL₁ with
          | none =>
            cases mL₂ with
            | none => exact ⟨none, .noneNone, h⟩
            | some y => exact ⟨some y, .noneSome, h⟩
          | some x =>
            cases mL₂ with
            | none => exact ⟨some x, .someNone, h⟩
            | some y =>
              cases hm : mergeOpt x y with
              | none => simp only [hm, Option.map_none] at h; cases h
              | some z =>
                simp only [hm, Option.map_some] at h
                have : sizeOf x < sizeOf (Behaviour.branch p₁ (some x) mR₁) := by simp; omega
                exact ⟨some z, .someSome (mergeOpt_eq_some_iff.1 hm), h⟩
        obtain ⟨mL, hL, h⟩ := hstepL
        cases mR₁ with
        | none =>
          cases mR₂ with
          | none => cases h; exact .branch hL .noneNone
          | some y => cases h; exact .branch hL .noneSome
        | some x =>
          cases mR₂ with
          | none => cases h; exact .branch hL .someNone
          | some y =>
            cases hm : mergeOpt x y with
            | none => simp only [hm, Option.map_none] at h; cases h
            | some z =>
              simp only [hm, Option.map_some] at h; cases h
              have : sizeOf x < sizeOf (Behaviour.branch p₁ mL₁ (some x)) := by simp; omega
              exact .branch hL (.someSome (mergeOpt_eq_some_iff.1 hm))
      · intro h
        cases h with
        | @branch _ _ _ mL _ _ mR hL hR =>
          unfold mergeOpt
          simp only [↓reduceIte]
          cases hL with
          | noneNone =>
            cases hR with
            | noneNone => rfl
            | someNone => rfl
            | noneSome => rfl
            | @someSome x y z hm =>
              have : sizeOf x < sizeOf (Behaviour.branch p₁ none (some x)) := by simp; omega
              simp [mergeOpt_eq_some_iff.2 hm]
          | @someNone b₁ =>
            cases hR with
            | noneNone => rfl
            | someNone => rfl
            | noneSome => rfl
            | @someSome x y z hm =>
              have : sizeOf x < sizeOf (Behaviour.branch p₁ (some b₁) (some x)) := by simp; omega
              simp [mergeOpt_eq_some_iff.2 hm]
          | noneSome =>
            cases hR with
            | noneNone => rfl
            | someNone => rfl
            | noneSome => rfl
            | @someSome x y z hm =>
              have : sizeOf x < sizeOf (Behaviour.branch p₁ none (some x)) := by simp; omega
              simp [mergeOpt_eq_some_iff.2 hm]
          | @someSome x₁ y₁ z₁ hm₁ =>
            have : sizeOf x₁ < sizeOf (Behaviour.branch p₁ (some x₁) mR₁) := by simp; omega
            have h1 := mergeOpt_eq_some_iff.2 hm₁
            cases hR with
            | noneNone => simp [h1]
            | someNone => simp [h1]
            | noneSome => simp [h1]
            | @someSome x₂ y₂ z₂ hm₂ =>
              have : sizeOf x₂ < sizeOf (Behaviour.branch p₁ (some x₁) (some x₂)) := by simp; omega
              simp [h1, mergeOpt_eq_some_iff.2 hm₂]
    | _ => exact ⟨(fun h => by simp [mergeOpt] at h), (fun h => by cases h)⟩
termination_by b₁ => sizeOf b₁

end ComputableMerge

end Merge

/-! ## Behaviour Projection (`BProj`) and Endpoint Projection (`epp`) -/

section Projection

variable {Pid Var Expr BExpr RecVar : Type*}

/-- Behaviour projection relation (`[[D, C | r]] == B`, Figure 3 of the paper plus `call`,
`rtCall`, and `nil`). -/
inductive BProj (D : DefSet Pid Var Expr BExpr RecVar) :
    Choreography Pid Var Expr BExpr RecVar → Pid →
    Behaviour Pid Var Expr BExpr RecVar → Prop where
  /-- Rule `bproj_Send`. -/
  | send {p e q x c b} (h : BProj D c p b) :
      BProj D (.com p e q x c) p (.send q e b)
  /-- Rule `bproj_Recv`. -/
  | recv {p e q x c b} (hne : p ≠ q) (h : BProj D c q b) :
      BProj D (.com p e q x c) q (.recv p x b)
  /-- Rule `bproj_Com`. -/
  | comOther {p e q x c r b} (hp : p ≠ r) (hq : q ≠ r) (h : BProj D c r b) :
      BProj D (.com p e q x c) r b
  /-- Rule `bproj_Pick`. -/
  | pick {p q l c b} (h : BProj D c p b) :
      BProj D (.sel p q l c) p (.sel q l b)
  /-- Rule `bproj_Left`. -/
  | left {p q c b} (hne : p ≠ q) (h : BProj D c q b) :
      BProj D (.sel p q .left c) q (.branch p (some b) none)
  /-- Rule `bproj_Right`. -/
  | right {p q c b} (hne : p ≠ q) (h : BProj D c q b) :
      BProj D (.sel p q .right c) q (.branch p none (some b))
  /-- Rule `bproj_Sel`. -/
  | selOther {p q l c r b} (hp : p ≠ r) (hq : q ≠ r) (h : BProj D c r b) :
      BProj D (.sel p q l c) r b
  /-- Rule `bproj_Cond`. -/
  | condGuard {p g c₁ c₂ b₁ b₂} (h₁ : BProj D c₁ p b₁) (h₂ : BProj D c₂ p b₂) :
      BProj D (.cond p g c₁ c₂) p (.cond g b₁ b₂)
  /-- Rule `bproj_Cond'`. -/
  | condOther {p g c₁ c₂ r b₁ b₂ b} (hne : p ≠ r)
      (h₁ : BProj D c₁ r b₁) (h₂ : BProj D c₂ r b₂) (hm : Merge b₁ b₂ b) :
      BProj D (.cond p g c₁ c₂) r b
  /-- Projection of `Call X` onto a participating process. -/
  | callIn {X r} (hr : r ∈ (D X).1) : BProj D (.call X) r (.call X)
  /-- Projection of `Call X` onto a non-participating process. -/
  | callOut {X r} (hr : r ∉ (D X).1) : BProj D (.call X) r .nil
  /-- Projection of `RT_Call X qs c` onto a waiting process. -/
  | rtCallIn {X qs c r} (hr : r ∈ qs) : BProj D (.rtCall X qs c) r (.call X)
  /-- Projection of `RT_Call X qs c` onto a process not in the waiting list. -/
  | rtCallOut {X qs c r b} (hr : r ∉ qs) (h : BProj D c r b) :
      BProj D (.rtCall X qs c) r b
  /-- Projection of `End`. -/
  | nil {r} : BProj D .nil r .nil

/-- `BProj` is deterministic (functional). -/
theorem bproj_det {D : DefSet Pid Var Expr BExpr RecVar}
    {c : Choreography Pid Var Expr BExpr RecVar} {r : Pid}
    {b₁ b₂ : Behaviour Pid Var Expr BExpr RecVar}
    (h₁ : BProj D c r b₁) (h₂ : BProj D c r b₂) : b₁ = b₂ := by
  induction c generalizing b₁ b₂ with
  | com p e q x c₀ ih =>
    cases h₁ with
    | send h₁' =>
      cases h₂ with
      | send h₂' => exact congrArg _ (ih h₁' h₂')
      | recv hne => exact False.elim (hne rfl)
      | comOther hp => exact False.elim (hp rfl)
    | recv hne h₁' =>
      cases h₂ with
      | send => exact False.elim (hne rfl)
      | recv _ h₂' => exact congrArg _ (ih h₁' h₂')
      | comOther _ hq => exact False.elim (hq rfl)
    | comOther hp hq h₁' =>
      cases h₂ with
      | send => exact False.elim (hp rfl)
      | recv => exact False.elim (hq rfl)
      | comOther _ _ h₂' => exact ih h₁' h₂'
  | sel p q l c₀ ih =>
    cases h₁ with
    | pick h₁' =>
      cases h₂ with
      | pick h₂' => exact congrArg _ (ih h₁' h₂')
      | left hne => exact False.elim (hne rfl)
      | right hne => exact False.elim (hne rfl)
      | selOther hp => exact False.elim (hp rfl)
    | left hne h₁' =>
      cases h₂ with
      | pick => exact False.elim (hne rfl)
      | left _ h₂' => exact congrArg (fun b => Behaviour.branch p (some b) none) (ih h₁' h₂')
      | selOther _ hq => exact False.elim (hq rfl)
    | right hne h₁' =>
      cases h₂ with
      | pick => exact False.elim (hne rfl)
      | right _ h₂' => exact congrArg (fun b => Behaviour.branch p none (some b)) (ih h₁' h₂')
      | selOther _ hq => exact False.elim (hq rfl)
    | selOther hp hq h₁' =>
      cases h₂ with
      | pick => exact False.elim (hp rfl)
      | left => exact False.elim (hq rfl)
      | right => exact False.elim (hq rfl)
      | selOther _ _ h₂' => exact ih h₁' h₂'
  | cond p g ca cb iha ihb =>
    cases h₁ with
    | condGuard ha₁ hb₁ =>
      cases h₂ with
      | condGuard ha₂ hb₂ => rw [iha ha₁ ha₂, ihb hb₁ hb₂]
      | condOther hne => exact False.elim (hne rfl)
    | condOther hne ha₁ hb₁ hm₁ =>
      cases h₂ with
      | condGuard => exact False.elim (hne rfl)
      | condOther _ ha₂ hb₂ hm₂ =>
        rw [iha ha₁ ha₂, ihb hb₁ hb₂] at hm₁
        exact merge_det hm₁ hm₂
  | call X =>
    cases h₁ with
    | callIn hr => cases h₂ with | callIn => rfl | callOut hnr => exact False.elim (hnr hr)
    | callOut hnr => cases h₂ with | callIn hr => exact False.elim (hnr hr) | callOut => rfl
  | rtCall X qs c₀ ih =>
    cases h₁ with
    | rtCallIn hr => cases h₂ with | rtCallIn => rfl | rtCallOut hnr => exact False.elim (hnr hr)
    | rtCallOut hnr h₁' =>
      cases h₂ with
      | rtCallIn hr => exact False.elim (hnr hr)
      | rtCallOut _ h₂' => exact ih h₁' h₂'
  | nil => cases h₁; cases h₂; rfl

/-- `BProj` depends only on the declared participant lists `fun X ↦ (D X).1` of `D`. -/
theorem bproj_congr_fst {D₁ D₂ : DefSet Pid Var Expr BExpr RecVar}
    (hfst : ∀ X, (D₁ X).1 = (D₂ X).1)
    {c : Choreography Pid Var Expr BExpr RecVar} {r : Pid}
    {b : Behaviour Pid Var Expr BExpr RecVar} :
    BProj D₁ c r b ↔ BProj D₂ c r b := by
  constructor <;> intro h
  · induction h with
    | send _ ih => exact .send ih
    | recv hne _ ih => exact .recv hne ih
    | comOther hp hq _ ih => exact .comOther hp hq ih
    | pick _ ih => exact .pick ih
    | left hne _ ih => exact .left hne ih
    | right hne _ ih => exact .right hne ih
    | selOther hp hq _ ih => exact .selOther hp hq ih
    | condGuard _ _ ih₁ ih₂ => exact .condGuard ih₁ ih₂
    | condOther hne _ _ hm ih₁ ih₂ => exact .condOther hne ih₁ ih₂ hm
    | callIn hr => exact .callIn (hfst _ ▸ hr)
    | callOut hnr => exact .callOut (hfst _ ▸ hnr)
    | rtCallIn hr => exact .rtCallIn hr
    | rtCallOut hnr _ ih => exact .rtCallOut hnr ih
    | nil => exact .nil
  · induction h with
    | send _ ih => exact .send ih
    | recv hne _ ih => exact .recv hne ih
    | comOther hp hq _ ih => exact .comOther hp hq ih
    | pick _ ih => exact .pick ih
    | left hne _ ih => exact .left hne ih
    | right hne _ ih => exact .right hne ih
    | selOther hp hq _ ih => exact .selOther hp hq ih
    | condGuard _ _ ih₁ ih₂ => exact .condGuard ih₁ ih₂
    | condOther hne _ _ hm ih₁ ih₂ => exact .condOther hne ih₁ ih₂ hm
    | callIn hr => exact .callIn ((hfst _).symm ▸ hr)
    | callOut hnr => exact .callOut ((hfst _).symm ▸ hnr)
    | rtCallIn hr => exact .rtCallIn hr
    | rtCallOut hnr _ ih => exact .rtCallOut hnr ih
    | nil => exact .nil

/-- Any process not occurring in `c.usedProcs D` projects to `Behaviour.nil`. -/
theorem bproj_nil_of_not_mem_usedProcs {D : DefSet Pid Var Expr BExpr RecVar}
    {c : Choreography Pid Var Expr BExpr RecVar} {r : Pid}
    (hr : r ∉ c.usedProcs D) : BProj D c r .nil := by
  induction c with
  | com p e q x c₀ ih =>
    simp only [Choreography.usedProcs_com, List.mem_cons, not_or] at hr
    exact .comOther (Ne.symm hr.1) (Ne.symm hr.2.1) (ih hr.2.2)
  | sel p q l c₀ ih =>
    simp only [Choreography.usedProcs_sel, List.mem_cons, not_or] at hr
    exact .selOther (Ne.symm hr.1) (Ne.symm hr.2.1) (ih hr.2.2)
  | cond p g c₁ c₂ ih₁ ih₂ =>
    simp only [Choreography.usedProcs_cond, List.mem_cons, List.mem_append, not_or] at hr
    exact .condOther (Ne.symm hr.1) (ih₁ hr.2.1) (ih₂ hr.2.2) .nil
  | call X => exact .callOut hr
  | rtCall X qs c₀ ih =>
    simp only [Choreography.usedProcs_rtCall, List.mem_append, not_or] at hr
    exact .rtCallOut hr.1.1 (ih hr.2)
  | nil => exact .nil

/-- Projection of a well-formed choreography yields a well-formed local behaviour. -/
theorem bproj_wf {D : DefSet Pid Var Expr BExpr RecVar}
    {c : Choreography Pid Var Expr BExpr RecVar} {r : Pid}
    {b : Behaviour Pid Var Expr BExpr RecVar}
    (hwf : c.WF) (h : BProj D c r b) : b.WF r := by
  induction h with
  | send _ ih => exact (Behaviour.wf_send ..).2 ⟨hwf.1, ih hwf.2⟩
  | recv _ _ ih => exact (Behaviour.wf_recv ..).2 ⟨hwf.1.symm, ih hwf.2⟩
  | comOther _ _ _ ih => exact ih hwf.2
  | pick _ ih => exact (Behaviour.wf_sel ..).2 ⟨hwf.1, ih hwf.2⟩
  | left _ _ ih =>
    refine (Behaviour.wf_branch ..).2 ⟨hwf.1.symm, ?_, (fun _ h => by cases h)⟩
    intro b' hb'; cases hb'; exact ih hwf.2
  | right _ _ ih =>
    refine (Behaviour.wf_branch ..).2 ⟨hwf.1.symm, (fun _ h => by cases h), ?_⟩
    intro b' hb'; cases hb'; exact ih hwf.2
  | selOther _ _ _ ih => exact ih hwf.2
  | condGuard _ _ ih₁ ih₂ => exact (Behaviour.wf_cond ..).2 ⟨ih₁ hwf.1, ih₂ hwf.2⟩
  | condOther _ _ _ hm ih₁ ih₂ => exact merge_wf (ih₁ hwf.1) (ih₂ hwf.2) hm
  | callIn => exact Behaviour.wf_call ..
  | callOut => exact Behaviour.wf_nil _
  | rtCallIn => exact Behaviour.wf_call ..
  | rtCallOut _ _ ih => exact ih hwf.2.2
  | nil => exact Behaviour.wf_nil _

/-- A choreography `c` is projectable on process `r` (`projectable_B` in the paper). -/
@[expose]
def ProjectableB (D : DefSet Pid Var Expr BExpr RecVar)
    (c : Choreography Pid Var Expr BExpr RecVar) (r : Pid) : Prop :=
  ∃ b, BProj D c r b

/-- A choreography `c` is projectable on all processes in `ps` (`projectable_C` in the paper). -/
@[expose]
def ProjectableC (D : DefSet Pid Var Expr BExpr RecVar)
    (c : Choreography Pid Var Expr BExpr RecVar) (ps : List Pid) : Prop :=
  ∀ r ∈ ps, ProjectableB D c r

/-- A choreographic program `P` is projectable (`projectable_P` in the paper): its main
choreography is projectable on `ccpPn P`, and every procedure body is projectable on its
declared participants. -/
@[expose]
def ProjectableP (P : CCProgram Pid Var Expr BExpr RecVar) : Prop :=
  ProjectableC P.procs P.main P.ccpPn ∧
    ∀ X, ProjectableC P.procs (P.procs X).2 (P.procs X).1

/-- Every process `r` admits a behaviour projection of a projectable program's main choreography. -/
theorem projectableB_all_of_projectableP {P : CCProgram Pid Var Expr BExpr RecVar}
    (hproj : ProjectableP P) (r : Pid) : ProjectableB P.procs P.main r := by
  classical
  by_cases hr : r ∈ P.ccpPn
  · exact hproj.1 r hr
  · exact ⟨.nil, bproj_nil_of_not_mem_usedProcs hr⟩

/-- Every process `r` admits a behaviour projection of any reachable procedure body in a
well-formed projectable program. -/
theorem projectableB_proc_all_of_projectableP {P : CCProgram Pid Var Expr BExpr RecVar}
    (hwf : ProgramWF P) (hproj : ProjectableP P) {X : RecVar}
    (hX : ReachableProc P.procs P.main X) (r : Pid) :
    ProjectableB P.procs (P.procs X).2 r := by
  classical
  by_cases hr : r ∈ (P.procs X).1
  · exact hproj.2 X r hr
  · have hnot : r ∉ (P.procs X).2.usedProcs P.procs := fun hmem =>
      hr ((hwf.2.2 X hX).2.2.2.2 r hmem)
    exact ⟨.nil, bproj_nil_of_not_mem_usedProcs hnot⟩

section ComputableBProj

variable [DecidableEq Pid] [DecidableEq Var] [DecidableEq Expr] [DecidableEq BExpr]
  [DecidableEq RecVar]

/-- Computable partial behaviour projection function. -/
@[expose]
def bprojOpt (D : DefSet Pid Var Expr BExpr RecVar) :
    Choreography Pid Var Expr BExpr RecVar → Pid →
    Option (Behaviour Pid Var Expr BExpr RecVar)
  | .com p e q x c, r =>
    if r = p then (bprojOpt D c r).map (.send q e)
    else if r = q then (bprojOpt D c r).map (.recv p x)
    else bprojOpt D c r
  | .sel p q l c, r =>
    if r = p then (bprojOpt D c r).map (.sel q l)
    else if r = q then
      match l with
      | .left => (bprojOpt D c r).map (fun b => .branch p (some b) none)
      | .right => (bprojOpt D c r).map (fun b => .branch p none (some b))
    else bprojOpt D c r
  | .cond p g c₁ c₂, r =>
    if r = p then
      match bprojOpt D c₁ r, bprojOpt D c₂ r with
      | some b₁, some b₂ => some (.cond g b₁ b₂)
      | _, _ => none
    else
      match bprojOpt D c₁ r, bprojOpt D c₂ r with
      | some b₁, some b₂ => mergeOpt b₁ b₂
      | _, _ => none
  | .call X, r => if r ∈ (D X).1 then some (.call X) else some .nil
  | .rtCall X qs c, r => if r ∈ qs then some (.call X) else bprojOpt D c r
  | .nil, _ => some .nil

/-- Exact equivalence between computable `bprojOpt` and inductive `BProj`. -/
theorem bprojOpt_eq_some_iff {D : DefSet Pid Var Expr BExpr RecVar}
    {c : Choreography Pid Var Expr BExpr RecVar} {r : Pid}
    {b : Behaviour Pid Var Expr BExpr RecVar} :
    bprojOpt D c r = some b ↔ BProj D c r b := by
  induction c generalizing b with
  | com p e q x c₀ ih =>
    simp only [bprojOpt]
    by_cases hrp : r = p
    · subst hrp
      simp only [↓reduceIte, Option.map_eq_some_iff]
      constructor
      · rintro ⟨b', hb', rfl⟩; exact .send (ih.1 hb')
      · intro h
        cases h with
        | send h' => exact ⟨_, ih.2 h', rfl⟩
        | recv hne => exact False.elim (hne rfl)
        | comOther hp => exact False.elim (hp rfl)
    · by_cases hrq : r = q
      · subst hrq
        simp only [hrp, ↓reduceIte, Option.map_eq_some_iff]
        constructor
        · rintro ⟨b', hb', rfl⟩; exact .recv (Ne.symm hrp) (ih.1 hb')
        · intro h
          cases h with
          | send => exact False.elim (hrp rfl)
          | recv _ h' => exact ⟨_, ih.2 h', rfl⟩
          | comOther _ hq => exact False.elim (hq rfl)
      · simp only [hrp, hrq, ↓reduceIte]
        constructor
        · intro h; exact .comOther (Ne.symm hrp) (Ne.symm hrq) (ih.1 h)
        · intro h
          cases h with
          | send => exact False.elim (hrp rfl)
          | recv => exact False.elim (hrq rfl)
          | comOther _ _ h' => exact ih.2 h'
  | sel p q l c₀ ih =>
    simp only [bprojOpt]
    by_cases hrp : r = p
    · subst hrp
      simp only [↓reduceIte, Option.map_eq_some_iff]
      constructor
      · rintro ⟨b', hb', rfl⟩; exact .pick (ih.1 hb')
      · intro h
        cases h with
        | pick h' => exact ⟨_, ih.2 h', rfl⟩
        | left hne => exact False.elim (hne rfl)
        | right hne => exact False.elim (hne rfl)
        | selOther hp => exact False.elim (hp rfl)
    · by_cases hrq : r = q
      · subst hrq
        simp only [hrp, ↓reduceIte]
        cases l with
        | left =>
          simp only [Option.map_eq_some_iff]
          constructor
          · rintro ⟨b', hb', rfl⟩; exact .left (Ne.symm hrp) (ih.1 hb')
          · intro h
            cases h with
            | pick => exact False.elim (hrp rfl)
            | left _ h' => exact ⟨_, ih.2 h', rfl⟩
            | selOther _ hq => exact False.elim (hq rfl)
        | right =>
          simp only [Option.map_eq_some_iff]
          constructor
          · rintro ⟨b', hb', rfl⟩; exact .right (Ne.symm hrp) (ih.1 hb')
          · intro h
            cases h with
            | pick => exact False.elim (hrp rfl)
            | right _ h' => exact ⟨_, ih.2 h', rfl⟩
            | selOther _ hq => exact False.elim (hq rfl)
      · simp only [hrp, hrq, ↓reduceIte]
        constructor
        · intro h; exact .selOther (Ne.symm hrp) (Ne.symm hrq) (ih.1 h)
        · intro h
          cases h with
          | pick => exact False.elim (hrp rfl)
          | left => exact False.elim (hrq rfl)
          | right => exact False.elim (hrq rfl)
          | selOther _ _ h' => exact ih.2 h'
  | cond p g ca cb iha ihb =>
    simp only [bprojOpt]
    by_cases hrp : r = p
    · subst hrp
      simp only [↓reduceIte]
      constructor
      · intro h
        cases ha : bprojOpt D ca r with
        | none => rw [ha] at h; cases h
        | some ba =>
          cases hb : bprojOpt D cb r with
          | none => rw [ha, hb] at h; cases h
          | some bb =>
            rw [ha, hb] at h; cases h
            exact .condGuard (iha.1 ha) (ihb.1 hb)
      · intro h
        cases h with
        | condGuard ha hb => rw [iha.2 ha, ihb.2 hb]
        | condOther hne => exact False.elim (hne rfl)
    · simp only [hrp, ↓reduceIte]
      constructor
      · intro h
        cases ha : bprojOpt D ca r with
        | none => rw [ha] at h; cases h
        | some ba =>
          cases hb : bprojOpt D cb r with
          | none => rw [ha, hb] at h; cases h
          | some bb =>
            rw [ha, hb] at h
            exact .condOther (Ne.symm hrp) (iha.1 ha) (ihb.1 hb) (mergeOpt_eq_some_iff.1 h)
      · intro h
        cases h with
        | condGuard => exact False.elim (hrp rfl)
        | condOther _ ha hb hm =>
          rw [iha.2 ha, ihb.2 hb]
          exact mergeOpt_eq_some_iff.2 hm
  | call X =>
    simp only [bprojOpt]
    by_cases hr : r ∈ (D X).1
    · simp only [hr, ↓reduceIte, Option.some.injEq]
      exact ⟨fun h => h ▸ .callIn hr, fun h => by cases h with
        | callIn => rfl
        | callOut hnr => exact False.elim (hnr hr)⟩
    · simp only [hr, ↓reduceIte, Option.some.injEq]
      exact ⟨fun h => h ▸ .callOut hr, fun h => by cases h with
        | callIn h' => exact False.elim (hr h')
        | callOut => rfl⟩
  | rtCall X qs c₀ ih =>
    simp only [bprojOpt]
    by_cases hr : r ∈ qs
    · simp only [hr, ↓reduceIte, Option.some.injEq]
      exact ⟨fun h => h ▸ .rtCallIn hr, fun h => by cases h with
        | rtCallIn => rfl
        | rtCallOut hnr => exact False.elim (hnr hr)⟩
    · simp only [hr, ↓reduceIte]
      exact ⟨fun h => .rtCallOut hr (ih.1 h), fun h => by cases h with
        | rtCallIn h' => exact False.elim (hr h')
        | rtCallOut _ h' => exact ih.2 h'⟩
  | nil =>
    simp only [bprojOpt, Option.some.injEq]
    exact ⟨fun h => h ▸ .nil, fun h => by cases h; rfl⟩

/-- Decidable projectability test (`projectable_B_dec` in the paper). -/
@[expose]
def projectableBDec (D : DefSet Pid Var Expr BExpr RecVar)
    (c : Choreography Pid Var Expr BExpr RecVar) (r : Pid) : Bool :=
  (bprojOpt D c r).isSome

/-- Soundness and completeness of `projectableBDec`. -/
theorem projectableBDec_eq_true_iff {D : DefSet Pid Var Expr BExpr RecVar}
    {c : Choreography Pid Var Expr BExpr RecVar} {r : Pid} :
    projectableBDec D c r = true ↔ ProjectableB D c r := by
  simp only [projectableBDec, Option.isSome_iff_exists, ProjectableB, bprojOpt_eq_some_iff]

/-- Endpoint projection of procedure definitions. -/
@[expose]
def eppD (D : DefSet Pid Var Expr BExpr RecVar) : DefSetB Pid Var Expr BExpr RecVar :=
  fun X r => (bprojOpt D (D X).2 r).getD .nil

/-- Endpoint projection of a choreography to a network. -/
@[expose]
def eppNet (D : DefSet Pid Var Expr BExpr RecVar)
    (c : Choreography Pid Var Expr BExpr RecVar) : Network Pid Var Expr BExpr RecVar :=
  fun r => (bprojOpt D c r).getD .nil

/-- Endpoint Projection (`epp` in §2.3 of the paper) mapping a projectable choreographic
program to an SP program. -/
@[expose]
def epp (P : CCProgram Pid Var Expr BExpr RecVar) (_ : ProjectableP P) :
    SPProgram Pid Var Expr BExpr RecVar :=
  ⟨eppD P.procs, eppNet P.procs P.main⟩

/-- Network component of `epp P h`. -/
theorem epp_net (P : CCProgram Pid Var Expr BExpr RecVar) (h : ProjectableP P) :
    (epp P h).net = eppNet P.procs P.main := rfl

/-- Procedure table component of `epp P h`. -/
theorem epp_procs (P : CCProgram Pid Var Expr BExpr RecVar) (h : ProjectableP P) :
    (epp P h).procs = eppD P.procs := rfl

/-- The result of `epp` does not depend on the projectability proof term (§2.3 of the paper). -/
theorem epp_proof_irrel (P : CCProgram Pid Var Expr BExpr RecVar)
    (h₁ h₂ : ProjectableP P) : epp P h₁ = epp P h₂ :=
  rfl

/-- If `BProj D c r b`, then `eppNet D c r = b`. -/
theorem eppNet_eq_of_bproj {D : DefSet Pid Var Expr BExpr RecVar}
    {c : Choreography Pid Var Expr BExpr RecVar} {r : Pid}
    {b : Behaviour Pid Var Expr BExpr RecVar} (h : BProj D c r b) :
    eppNet D c r = b := by
  simp [eppNet, bprojOpt_eq_some_iff.2 h]

/-- If `BProj D (D X).2 r b`, then `eppD D X r = b`. -/
theorem eppD_eq_of_bproj {D : DefSet Pid Var Expr BExpr RecVar} {X : RecVar} {r : Pid}
    {b : Behaviour Pid Var Expr BExpr RecVar} (h : BProj D (D X).2 r b) :
    eppD D X r = b := by
  simp [eppD, bprojOpt_eq_some_iff.2 h]

/-- Endpoint projection of a well-formed projectable program produces a well-formed SP network. -/
theorem epp_networkWF {P : CCProgram Pid Var Expr BExpr RecVar}
    (hwf : ProgramWF P) (hproj : ProjectableP P) :
    NetworkWF (epp P hproj).net := by
  intro r
  obtain ⟨b, hb⟩ := projectableB_all_of_projectableP hproj r
  change (eppNet P.procs P.main r).WF r
  rw [eppNet_eq_of_bproj hb]
  exact bproj_wf hwf.1 hb

end ComputableBProj

end Projection

end Papers.arxiv_2302_14622
