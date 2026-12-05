module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper Nalbach, Valentin Promies, Erika
   Ábrahám, Paul Kobialka, "FMplex: A Novel Method for Solving Linear Real Arithmetic Problems",
   arXiv:2310.00995, https://arxiv.org/abs/2310.00995, DOI: https://doi.org/10.4204/EPTCS.390.2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00995.Defs
public import Papers.arxiv_2310_00995.Preliminaries
public import Papers.arxiv_2310_00995.VarElim
public import Papers.arxiv_2310_00995.Algorithm
public import Papers.arxiv_2310_00995.Soundness
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Basis Uniqueness and Global-Conflict Termination of Algorithm 1b

Formalizes **Theorem 9** (`main.tex:762-765`) and **Theorem 10** (`thm:unique-base-termination`,
`main.tex:775-778`) of *FMplex: A Novel Method for Solving Linear Real Arithmetic Problems*
(`arXiv:2310.00995`).

## Main definitions

- `CallState1b`, `rootCall1b`, `accIgnored`, `Step1bUnbounded`, `Step1bBounded`,
  `UnboundedSubtree1b`, `Subtree1b`, `InTree1b`: recursion tree and ancestor relations of
  Algorithm 1b.

## Main results

- `fmplex1b_unique_nonbasis`: **Theorem 9** (`main.tex:762-765`), paired with the row-deletion
  embedding `UnboundedSubtree1b.exists_row_embedding`.
- `fmplex1b_global_conflict_iff_unsat`: **Theorem 10** (`thm:unique-base-termination`,
  `main.tex:775-778`).
-/

public section

namespace Papers.arxiv_2310_00995

open Matrix

/-! ### Theorem 9: Non-Basis Uniqueness of Algorithm 1b (`main.tex:762-765`) -/

/-- A call state `(m, A, b, F, N, I, bmap, rem)` in the recursion tree of Algorithm 1b. -/
structure CallState1b (m₀ n : ℕ) where
  /-- Number of rows of the intermediate system. -/
  rows : ℕ
  /-- Coefficient matrix `A`. -/
  mat : Matrix (Fin rows) (Fin n) ℚ
  /-- Right-hand side vector `b`. -/
  rhs : Fin rows → ℚ
  /-- Origin combination matrix `F` (`F A₀ = A`, `F b₀ = b`). -/
  comb : Matrix (Fin rows) (Fin m₀) ℚ
  /-- Current non-basis `N ⊆ Fin m₀`. -/
  nonBasis : Finset (Fin m₀)
  /-- Current ignored-constraint set `I ⊆ Fin m₀`. -/
  ignored : Finset (Fin m₀)
  /-- Basis mapping `B_{N,F} : Fin rows → Fin m₀`. -/
  bmap : Fin rows → Fin m₀
  /-- Remaining uneliminated variables `rem ⊆ Fin n`. -/
  rem : Finset (Fin n)

/-- Initial root call state of Algorithm 1b for `A₀ x ≤ b₀`. -/
def rootCall1b {m₀ n : ℕ} (A₀ : Matrix (Fin m₀) (Fin n) ℚ) (b₀ : Fin m₀ → ℚ) :
    CallState1b m₀ n where
  rows := m₀
  mat := A₀
  rhs := b₀
  comb := 1
  nonBasis := ∅
  ignored := ∅
  bmap := id
  rem := Finset.univ

/-- Accumulated ignored set `I_k` passed to the `k`-th bounded branch of Algorithm 1b. -/
def accIgnored {m₀ m : ℕ} (bmap : Fin m → Fin m₀) (I : Finset (Fin m₀)) :
    List (Fin m) → ℕ → Finset (Fin m₀)
  | [], _ => I
  | _, 0 => I
  | i :: rest, k + 1 => accIgnored bmap (insert (bmap i) I) rest k

/-- `accIgnored` always contains the initial ignored set `I`. -/
theorem subset_accIgnored {m₀ m : ℕ} (bmap : Fin m → Fin m₀) (I : Finset (Fin m₀))
    (l : List (Fin m)) (k : ℕ) :
    I ⊆ accIgnored bmap I l k := by
  induction l generalizing I k with
  | nil => exact Finset.Subset.refl _
  | cons i rest ih =>
    cases k with
    | zero => exact Finset.Subset.refl _
    | succ k' =>
      exact (Finset.subset_insert (bmap i) I).trans (ih (insert (bmap i) I) k')

/-- Every earlier pivot `t < k` in `l` has its basis image in `accIgnored bmap I l k`. -/
theorem mem_accIgnored_of_lt {m₀ m : ℕ} (bmap : Fin m → Fin m₀) (I : Finset (Fin m₀))
    (l : List (Fin m)) {t k : ℕ} (htk : t < k) (ht : t < l.length) :
    bmap (l[t]'ht) ∈ accIgnored bmap I l k := by
  induction l generalizing I t k with
  | nil => simp at ht
  | cons i rest ih =>
    cases k with
    | zero => omega
    | succ k' =>
      cases t with
      | zero =>
        exact subset_accIgnored bmap (insert (bmap i) I) rest k' (Finset.mem_insert_self _ _)
      | succ t' =>
        exact ih (insert (bmap i) I) (Nat.lt_of_succ_lt_succ htk) (Nat.lt_of_succ_lt_succ ht)

/-- Single unbounded elimination transition in the recursion tree of Algorithm 1b. -/
def Step1bUnbounded {m₀ n : ℕ} (strat : BranchStrategy m₀ n)
    (s s' : CallState1b m₀ n) : Prop :=
  ¬ IsTrivialSat s.mat s.rhs ∧
    findGlobalConflict s.mat s.rhs s.comb = none ∧
    ∃ hrem : s.rem.Nonempty,
      let I_cur : Finset (Fin s.rows) := Finset.univ.filter fun r => s.bmap r ∈ s.ignored
      let sel := strat s.rows s.mat s.rhs s.comb s.nonBasis s.ignored s.rem I_cur hrem
      sel.side = none ∧
      s' =
        { rows := (noBounds s.mat sel.var).card
          mat := projMatrixUnbounded s.mat sel.var * s.mat
          rhs := projMatrixUnbounded s.mat sel.var *ᵥ s.rhs
          comb := projMatrixUnbounded s.mat sel.var * s.comb
          nonBasis := s.nonBasis
          ignored := s.ignored
          bmap := fun k => s.bmap (unboundedParentRow s.mat sel.var k)
          rem := s.rem.erase sel.var }

/-- Single `k`-th bounded elimination transition in the recursion tree of Algorithm 1b, matching
the exact execution order (earlier siblings `t < k` returned `.partialUnsat`). -/
def Step1bBounded {m₀ n : ℕ} (strat : BranchStrategy m₀ n)
    (s : CallState1b m₀ n) (k : ℕ) (s' : CallState1b m₀ n) : Prop :=
  ¬ IsTrivialSat s.mat s.rhs ∧
    findGlobalConflict s.mat s.rhs s.comb = none ∧
    ∃ hrem : s.rem.Nonempty,
      let I_cur : Finset (Fin s.rows) := Finset.univ.filter fun r => s.bmap r ∈ s.ignored
      let sel := strat s.rows s.mat s.rhs s.comb s.nonBasis s.ignored s.rem I_cur hrem
      (∃ b : Bool, sel.side = some b) ∧
      ∃ hk : k < sel.order.length,
        (∀ t : ℕ, (htk : t < k) →
          let i_t := sel.order[t]'(Nat.lt_trans htk hk)
          fmplex1bRec strat (s.rows - 1)
            (projMatrix s.mat sel.var i_t * s.mat) (projMatrix s.mat sel.var i_t *ᵥ s.rhs)
            (projMatrix s.mat sel.var i_t * s.comb) (insert (s.bmap i_t) s.nonBasis)
            (accIgnored s.bmap s.ignored sel.order t)
            (fun r => s.bmap (projParentRow i_t r)) (s.rem.erase sel.var) = .partialUnsat) ∧
        let i := sel.order[k]'hk
        s' =
          { rows := s.rows - 1
            mat := projMatrix s.mat sel.var i * s.mat
            rhs := projMatrix s.mat sel.var i *ᵥ s.rhs
            comb := projMatrix s.mat sel.var i * s.comb
            nonBasis := insert (s.bmap i) s.nonBasis
            ignored := accIgnored s.bmap s.ignored sel.order k
            bmap := fun r => s.bmap (projParentRow i r)
            rem := s.rem.erase sel.var }

/-- Descendant relation in Algorithm 1b using only unbounded eliminations. -/
inductive UnboundedSubtree1b {m₀ n : ℕ} (strat : BranchStrategy m₀ n) :
    CallState1b m₀ n → CallState1b m₀ n → Prop
  | refl (s : CallState1b m₀ n) : UnboundedSubtree1b strat s s
  | step {s s₁ t : CallState1b m₀ n} :
      Step1bUnbounded strat s s₁ → UnboundedSubtree1b strat s₁ t →
      UnboundedSubtree1b strat s t

/-- General descendant relation in the recursion tree of Algorithm 1b. -/
inductive Subtree1b {m₀ n : ℕ} (strat : BranchStrategy m₀ n) :
    CallState1b m₀ n → CallState1b m₀ n → Prop
  | refl (s : CallState1b m₀ n) : Subtree1b strat s s
  | step_unbounded {s s₁ t : CallState1b m₀ n} :
      Step1bUnbounded strat s s₁ → Subtree1b strat s₁ t → Subtree1b strat s t
  | step_bounded {s s₁ t : CallState1b m₀ n} {k : ℕ} :
      Step1bBounded strat s k s₁ → Subtree1b strat s₁ t → Subtree1b strat s t

/-- Calls reachable in the recursion tree of `fmplex1b strat A₀ b₀`. -/
def InTree1b {m₀ n : ℕ} (strat : BranchStrategy m₀ n)
    (A₀ : Matrix (Fin m₀) (Fin n) ℚ) (b₀ : Fin m₀ → ℚ) (s : CallState1b m₀ n) : Prop :=
  Subtree1b strat (rootCall1b A₀ b₀) s

/-- Every unbounded-only descendant results from the ancestor by deleting some rows
(formalizing the parenthetical remark in Theorem 9, `main.tex:764`). -/
theorem UnboundedSubtree1b.exists_row_embedding {m₀ n : ℕ} {strat : BranchStrategy m₀ n}
    {s t : CallState1b m₀ n} (h : UnboundedSubtree1b strat s t) :
    ∃ ρ : Fin t.rows → Fin s.rows, Function.Injective ρ ∧
      ∀ r : Fin t.rows, t.mat r = s.mat (ρ r) ∧ t.rhs r = s.rhs (ρ r) := by
  induction h with
  | refl s => exact ⟨id, Function.injective_id, fun _ => ⟨rfl, rfl⟩⟩
  | @step s s₁ t hstep _ ih =>
    obtain ⟨_, _, hrem, _, hs₁⟩ := hstep
    obtain ⟨ρ₁, hρ₁_inj, hρ₁_eq⟩ := ih
    subst hs₁
    let I_cur : Finset (Fin s.rows) := Finset.univ.filter fun r => s.bmap r ∈ s.ignored
    let sel := strat s.rows s.mat s.rhs s.comb s.nonBasis s.ignored s.rem I_cur hrem
    refine ⟨fun r => unboundedParentRow s.mat sel.var (ρ₁ r),
      (unboundedParentRow_injective s.mat sel.var).comp hρ₁_inj, fun r => ?_⟩
    obtain ⟨hm, hr⟩ := hρ₁_eq r
    refine ⟨?_, ?_⟩
    · rw [hm]
      exact projMatrixUnbounded_mul_row s.mat sel.var s.mat (ρ₁ r)
    · rw [hr]
      change projMatrixUnbounded s.mat sel.var (ρ₁ r) ⬝ᵥ s.rhs = _
      rw [projMatrixUnbounded_row, single_dotProduct, one_mul]

/-- Every `UnboundedSubtree1b` witness is in particular a `Subtree1b` witness. -/
theorem UnboundedSubtree1b.toSubtree1b {m₀ n : ℕ} {strat : BranchStrategy m₀ n}
    {s t : CallState1b m₀ n} (h : UnboundedSubtree1b strat s t) :
    Subtree1b strat s t := by
  induction h with
  | refl s => exact .refl s
  | step hstep _ ih => exact .step_unbounded hstep ih

/-- `Step1bUnbounded` preserves `ValidState`. -/
private theorem Step1bUnbounded.validState {m₀ n : ℕ} {strat : BranchStrategy m₀ n}
    {A₀ : Matrix (Fin m₀) (Fin n) ℚ} {b₀ : Fin m₀ → ℚ} {s s' : CallState1b m₀ n}
    (hv : ValidState A₀ b₀ s.mat s.rhs s.comb s.nonBasis s.bmap s.rem)
    (h : Step1bUnbounded strat s s') :
    ValidState A₀ b₀ s'.mat s'.rhs s'.comb s'.nonBasis s'.bmap s'.rem := by
  obtain ⟨_, _, hrem, hside, hs'⟩ := h
  subst hs'
  set I_cur : Finset (Fin s.rows) := Finset.univ.filter fun r => s.bmap r ∈ s.ignored
  set sel := strat s.rows s.mat s.rhs s.comb s.nonBasis s.ignored s.rem I_cur hrem
  exact hv.step_unbounded (branchSelection_unbounded_of_none sel hside)

/-- `Step1bBounded` preserves `ValidState`. -/
private theorem Step1bBounded.validState {m₀ n : ℕ} {strat : BranchStrategy m₀ n}
    {A₀ : Matrix (Fin m₀) (Fin n) ℚ} {b₀ : Fin m₀ → ℚ} {s s' : CallState1b m₀ n} {k : ℕ}
    (hv : ValidState A₀ b₀ s.mat s.rhs s.comb s.nonBasis s.bmap s.rem)
    (h : Step1bBounded strat s k s') :
    ValidState A₀ b₀ s'.mat s'.rhs s'.comb s'.nonBasis s'.bmap s'.rem := by
  obtain ⟨_, _, hrem, _, hk, _, hs'⟩ := h
  subst hs'
  set I_cur : Finset (Fin s.rows) := Finset.univ.filter fun r => s.bmap r ∈ s.ignored
  set sel := strat s.rows s.mat s.rhs s.comb s.nonBasis s.ignored s.rem I_cur hrem
  have hne : s.mat (sel.order[k]'hk) sel.var ≠ 0 :=
    branchSelection_coeff_ne_zero sel (List.getElem_mem hk)
  exact hv.step_bounded sel.var_mem hne

/-- Monotonicity of `nonBasis` and `ignored` along `Subtree1b`. -/
private theorem Subtree1b.nonBasis_and_ignored_subset {m₀ n : ℕ} {strat : BranchStrategy m₀ n}
    {s t : CallState1b m₀ n} (h : Subtree1b strat s t) :
    s.nonBasis ⊆ t.nonBasis ∧ s.ignored ⊆ t.ignored := by
  induction h with
  | refl _ => exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
  | step_unbounded hstep _ ih =>
    obtain ⟨_, _, _, _, hs₁⟩ := hstep
    subst hs₁
    exact ih
  | step_bounded hstep _ ih =>
    obtain ⟨_, _, _, _, _, _, hs₁⟩ := hstep
    subst hs₁
    exact ⟨(Finset.subset_insert _ _).trans ih.1, (subset_accIgnored _ _ _ _).trans ih.2⟩

/-- Key pruning invariant of Algorithm 1b: no newly added non-basis element below `s` lies in
`s.ignored`. -/
private theorem Subtree1b.new_nonBasis_not_mem_ignored {m₀ n : ℕ} {strat : BranchStrategy m₀ n}
    {s t : CallState1b m₀ n} (h : Subtree1b strat s t) :
    ∀ x ∈ t.nonBasis, x ∉ s.nonBasis → x ∉ s.ignored := by
  induction h with
  | refl _ => intro _ hx hnot; exact (hnot hx).elim
  | step_unbounded hstep _ ih =>
    obtain ⟨_, _, _, _, hs₁⟩ := hstep
    subst hs₁
    exact ih
  | @step_bounded s s₁ t k hstep _ ih =>
    obtain ⟨_, _, hrem, ⟨b, hside⟩, hk, _, hs₁⟩ := hstep
    subst hs₁
    set I_cur : Finset (Fin s.rows) := Finset.univ.filter fun r => s.bmap r ∈ s.ignored
    set sel := strat s.rows s.mat s.rhs s.comb s.nonBasis s.ignored s.rem I_cur hrem
    have hnot_ign : s.bmap (sel.order[k]'hk) ∉ s.ignored := by
      have hnot_cur : sel.order[k]'hk ∉ I_cur := by
        cases b with
        | false =>
          exact (Finset.mem_sdiff.mp
            ((branchSelection_mem_order_false sel hside _).mp (List.getElem_mem hk))).2
        | true =>
          exact (Finset.mem_sdiff.mp
            ((branchSelection_mem_order_true sel hside _).mp (List.getElem_mem hk))).2
      intro hign
      exact hnot_cur (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hign⟩)
    intro x hxt hxnot
    by_cases hx1 : x = s.bmap (sel.order[k]'hk)
    · exact hx1 ▸ hnot_ign
    · have hnot1 : x ∉ insert (s.bmap (sel.order[k]'hk)) s.nonBasis := by
        intro hmem
        rcases Finset.mem_insert.mp hmem with heq | hN
        · exact hx1 heq
        · exact hxnot hN
      have hnot_acc := ih x hxt hnot1
      exact fun hign => hnot_acc (subset_accIgnored s.bmap s.ignored sel.order k hign)

/-- If `s` has a `ValidState` and `t` lies below `s` with the same non-basis, then only
unbounded eliminations occur between `s` and `t`. -/
private theorem Subtree1b.toUnbounded_of_eq_nonBasis {m₀ n : ℕ} {strat : BranchStrategy m₀ n}
    {A₀ : Matrix (Fin m₀) (Fin n) ℚ} {b₀ : Fin m₀ → ℚ} {s t : CallState1b m₀ n}
    (hv : ValidState A₀ b₀ s.mat s.rhs s.comb s.nonBasis s.bmap s.rem)
    (h : Subtree1b strat s t) (heq : s.nonBasis = t.nonBasis) :
    UnboundedSubtree1b strat s t := by
  induction h with
  | refl s => exact .refl s
  | @step_unbounded s s₁ t hstep hrest ih =>
    have hv₁ := hstep.validState hv
    have heq₁ : s₁.nonBasis = t.nonBasis := by
      obtain ⟨_, _, _, _, hs₁⟩ := hstep
      subst hs₁
      exact heq
    exact .step hstep (ih hv₁ heq₁)
  | @step_bounded s s₁ t k hstep hrest _ =>
    exfalso
    obtain ⟨_, _, hrem, _, hk, _, hs₁⟩ := hstep
    subst hs₁
    let I_cur : Finset (Fin s.rows) := Finset.univ.filter fun r => s.bmap r ∈ s.ignored
    let sel := strat s.rows s.mat s.rhs s.comb s.nonBasis s.ignored s.rem I_cur hrem
    have hmem_t : s.bmap (sel.order[k]'hk) ∈ t.nonBasis :=
      hrest.nonBasis_and_ignored_subset.1 (Finset.mem_insert_self _ _)
    rw [← heq] at hmem_t
    exact hv.bmap_not_mem (sel.order[k]'hk) hmem_t

/-- General LCA theorem for Algorithm 1b subtrees rooted at any `ValidState` node `w`. -/
private theorem fmplex1b_unique_nonbasis_from {m₀ n : ℕ} {strat : BranchStrategy m₀ n}
    {A₀ : Matrix (Fin m₀) (Fin n) ℚ} {b₀ : Fin m₀ → ℚ} {w s t : CallState1b m₀ n}
    (hv : ValidState A₀ b₀ w.mat w.rhs w.comb w.nonBasis w.bmap w.rem)
    (hws : Subtree1b strat w s) (hwt : Subtree1b strat w t) :
    s.nonBasis ≠ t.nonBasis ∨ UnboundedSubtree1b strat s t ∨ UnboundedSubtree1b strat t s := by
  induction hws generalizing t with
  | refl w =>
    by_cases heq : w.nonBasis = t.nonBasis
    · exact Or.inr (Or.inl (hwt.toUnbounded_of_eq_nonBasis hv heq))
    · exact Or.inl heq
  | @step_unbounded w s₁ s hstep₁ h₁s ih =>
    cases hwt with
    | refl _ =>
      by_cases heq : w.nonBasis = s.nonBasis
      · exact Or.inr (Or.inr
          ((Subtree1b.step_unbounded hstep₁ h₁s).toUnbounded_of_eq_nonBasis hv heq))
      · exact Or.inl (Ne.symm heq)
    | @step_unbounded _ s₂ _ hstep₂ h₂t =>
      have hs₁₂ : s₁ = s₂ := by
        obtain ⟨_, _, hrem₁, _, h₁⟩ := hstep₁
        obtain ⟨_, _, hrem₂, _, h₂⟩ := hstep₂
        rw [h₁, h₂]
      subst hs₁₂
      exact ih (hstep₁.validState hv) h₂t
    | @step_bounded _ _ _ _ hstep₂ _ =>
      exfalso
      obtain ⟨_, _, _, hside₁, _⟩ := hstep₁
      obtain ⟨_, _, _, ⟨b, hside₂⟩, _⟩ := hstep₂
      rw [hside₁] at hside₂
      cases hside₂
  | @step_bounded w s₁ s k₁ hstep₁ h₁s ih =>
    cases hwt with
    | refl _ =>
      left
      intro heq
      obtain ⟨_, _, hrem, _, hk₁, _, hs₁⟩ := hstep₁
      subst hs₁
      let I_cur : Finset (Fin w.rows) := Finset.univ.filter fun r => w.bmap r ∈ w.ignored
      let sel := strat w.rows w.mat w.rhs w.comb w.nonBasis w.ignored w.rem I_cur hrem
      have hmem_s : w.bmap (sel.order[k₁]'hk₁) ∈ s.nonBasis :=
        h₁s.nonBasis_and_ignored_subset.1 (Finset.mem_insert_self _ _)
      rw [heq] at hmem_s
      exact hv.bmap_not_mem (sel.order[k₁]'hk₁) hmem_s
    | @step_unbounded _ _ _ hstep₂ _ =>
      exfalso
      obtain ⟨_, _, _, ⟨b, hside₁⟩, _⟩ := hstep₁
      obtain ⟨_, _, _, hside₂, _⟩ := hstep₂
      rw [hside₂] at hside₁
      cases hside₁
    | @step_bounded _ s₂ _ k₂ hstep₂ h₂t =>
      rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
      · left
        intro hNeq
        obtain ⟨_, _, hrem, _, hk₁, _, hs₁⟩ := hstep₁
        obtain ⟨_, _, _, _, hk₂, _, hs₂⟩ := hstep₂
        subst hs₁
        subst hs₂
        let I_cur : Finset (Fin w.rows) := Finset.univ.filter fun r => w.bmap r ∈ w.ignored
        let sel := strat w.rows w.mat w.rhs w.comb w.nonBasis w.ignored w.rem I_cur hrem
        have hmem_s : w.bmap (sel.order[k₁]'hk₁) ∈ s.nonBasis :=
          h₁s.nonBasis_and_ignored_subset.1 (Finset.mem_insert_self _ _)
        have hmem_t : w.bmap (sel.order[k₁]'hk₁) ∈ t.nonBasis := hNeq ▸ hmem_s
        have hmem_ign₂ : w.bmap (sel.order[k₁]'hk₁) ∈ accIgnored w.bmap w.ignored sel.order k₂ :=
          mem_accIgnored_of_lt w.bmap w.ignored sel.order hlt hk₁
        have hnot_N₂ :
            w.bmap (sel.order[k₁]'hk₁) ∉ insert (w.bmap (sel.order[k₂]'hk₂)) w.nonBasis := by
          intro hmem
          rcases Finset.mem_insert.mp hmem with heq_b | hN
          · have hord_eq : sel.order[k₁]'hk₁ = sel.order[k₂]'hk₂ := hv.bmap_inj heq_b
            have hk_eq : k₁ = k₂ := (List.Nodup.getElem_inj_iff sel.order_nodup).mp hord_eq
            omega
          · exact hv.bmap_not_mem (sel.order[k₁]'hk₁) hN
        exact h₂t.new_nonBasis_not_mem_ignored (w.bmap (sel.order[k₁]'hk₁))
          hmem_t hnot_N₂ hmem_ign₂
      · subst heq
        have hs₁₂ : s₁ = s₂ := by
          obtain ⟨_, _, _, _, _, _, h₁⟩ := hstep₁
          obtain ⟨_, _, _, _, _, _, h₂⟩ := hstep₂
          rw [h₁, h₂]
        subst hs₁₂
        exact ih (hstep₁.validState hv) h₂t
      · left
        intro hNeq
        obtain ⟨_, _, hrem, _, hk₁, _, hs₁⟩ := hstep₁
        obtain ⟨_, _, _, _, hk₂, _, hs₂⟩ := hstep₂
        subst hs₁
        subst hs₂
        let I_cur : Finset (Fin w.rows) := Finset.univ.filter fun r => w.bmap r ∈ w.ignored
        let sel := strat w.rows w.mat w.rhs w.comb w.nonBasis w.ignored w.rem I_cur hrem
        have hmem_t : w.bmap (sel.order[k₂]'hk₂) ∈ t.nonBasis :=
          h₂t.nonBasis_and_ignored_subset.1 (Finset.mem_insert_self _ _)
        have hmem_s : w.bmap (sel.order[k₂]'hk₂) ∈ s.nonBasis := hNeq.symm ▸ hmem_t
        have hmem_ign₁ : w.bmap (sel.order[k₂]'hk₂) ∈ accIgnored w.bmap w.ignored sel.order k₁ :=
          mem_accIgnored_of_lt w.bmap w.ignored sel.order hgt hk₂
        have hnot_N₁ :
            w.bmap (sel.order[k₂]'hk₂) ∉ insert (w.bmap (sel.order[k₁]'hk₁)) w.nonBasis := by
          intro hmem
          rcases Finset.mem_insert.mp hmem with heq_b | hN
          · have hord_eq : sel.order[k₂]'hk₂ = sel.order[k₁]'hk₁ := hv.bmap_inj heq_b
            have hk_eq : k₂ = k₁ := (List.Nodup.getElem_inj_iff sel.order_nodup).mp hord_eq
            omega
          · exact hv.bmap_not_mem (sel.order[k₂]'hk₂) hN
        exact h₁s.new_nonBasis_not_mem_ignored (w.bmap (sel.order[k₂]'hk₂))
          hmem_s hnot_N₁ hmem_ign₁

/-- **Theorem 9** (`main.tex:762-765`):
Let `s` and `t` be two calls in the recursion tree of `fmplex1b strat A₀ b₀`. Then either their
non-bases are distinct (`s.nonBasis ≠ t.nonBasis`), or one occurs in the subtree below the other
with only unbounded variables eliminated between them (so one results from the other by deleting
rows, via `UnboundedSubtree1b.exists_row_embedding`). -/
theorem fmplex1b_unique_nonbasis {m₀ n : ℕ} (strat : BranchStrategy m₀ n)
    {A₀ : Matrix (Fin m₀) (Fin n) ℚ} {b₀ : Fin m₀ → ℚ}
    {s t : CallState1b m₀ n} (hs : InTree1b strat A₀ b₀ s) (ht : InTree1b strat A₀ b₀ t) :
    s.nonBasis ≠ t.nonBasis ∨ UnboundedSubtree1b strat s t ∨ UnboundedSubtree1b strat t s :=
  fmplex1b_unique_nonbasis_from (validState_root A₀ b₀) hs ht

/-! ### Theorem 10: Global-Conflict Termination of Algorithm 1b (`main.tex:775-778`) -/

/-- Helper: if every generator `A s` with `0 < c s` lies in the span of `{A' k | 0 < c' k}` up to
`A i`, then any vector `w` in `span {A s | 0 < c s}` shifted by `lam • A i` with `w j = 0` lies in
`span {A' k | 0 < c' k}`. -/
private theorem mem_span_proj_of_col_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {j : Fin n}
    {i : Fin m} (hi : A i j ≠ 0) {c : Fin m → ℚ} (hc : ∀ r, 0 ≤ c r)
    {w : Fin n → ℚ} (hwj : w j = 0) {lam : ℚ}
    (hmem : w - lam • A i ∈
      Submodule.span ℚ { v : Fin n → ℚ | ∃ r : Fin m, 0 < c r ∧ v = A r }) :
    w ∈ Submodule.span ℚ
      { v : Fin n → ℚ | ∃ k : Fin (m - 1), 0 < liftCoeff A j i c k ∧
        v = (projMatrix A j i * A) k } := by
  set S' : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ
    { v : Fin n → ℚ | ∃ k : Fin (m - 1), 0 < liftCoeff A j i c k ∧
      v = (projMatrix A j i * A) k }
  set T : Submodule ℚ (Fin n → ℚ) := S' ⊔ Submodule.span ℚ {A i}
  have hgen : { v : Fin n → ℚ | ∃ r : Fin m, 0 < c r ∧ v = A r } ⊆ (T : Set (Fin n → ℚ)) := by
    rintro v ⟨r, hr, rfl⟩
    by_cases hri : r = i
    · subst hri
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    · set k := projRowOfNe i r hri
      have hp : projParentRow i k = r := projParentRow_projRowOfNe i r hri
      have hck : 0 < liftCoeff A j i c k := (liftCoeff_pos_iff hc k).mpr (hp ▸ hr)
      obtain ⟨α, β, hβ, hrow⟩ := projMatrix_mul_row_decomp A j i A k
      rw [hp] at hrow
      have hAk : (projMatrix A j i * A) k ∈ S' :=
        Submodule.subset_span ⟨k, hck, rfl⟩
      have hAi : A i ∈ Submodule.span ℚ {A i} := Submodule.subset_span (Set.mem_singleton _)
      have hAr_eq : A r = β⁻¹ • (projMatrix A j i * A) k + (-(β⁻¹ * α)) • A i := by
        funext t
        have ht := congr_fun hrow t
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ht ⊢
        have hβne : β ≠ 0 := hβ.ne'
        rw [ht]
        field_simp [hβne]
        ring
      rw [hAr_eq]
      exact T.add_mem (Submodule.mem_sup_left (S'.smul_mem β⁻¹ hAk))
        (Submodule.mem_sup_right ((Submodule.span ℚ {A i}).smul_mem (-(β⁻¹ * α)) hAi))
  have hw_sub : w - lam • A i ∈ T := Submodule.span_le.mpr hgen hmem
  have hw_in : w ∈ T := by
    have hlam : lam • A i ∈ T :=
      Submodule.mem_sup_right ((Submodule.span ℚ {A i}).smul_mem lam
        (Submodule.subset_span (Set.mem_singleton _)))
    have := T.add_mem hw_sub hlam
    simpa [sub_add_cancel] using this
  obtain ⟨v', hv', z, hz, hvz⟩ := Submodule.mem_sup.mp hw_in
  obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.mp hz
  have hv'j : v' j = 0 := by
    refine Submodule.span_induction (s := { v : Fin n → ℚ | ∃ k : Fin (m - 1),
        0 < liftCoeff A j i c k ∧ v = (projMatrix A j i * A) k })
      (p := fun v _ => v j = 0) ?_ ?_ ?_ ?_ hv'
    · rintro _ ⟨k, _, rfl⟩; exact projMatrix_mul_col_self hi k
    · rfl
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro a x _ hx; simp [hx]
  have hμ : μ = 0 := by
    have hj := congr_fun hvz j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv'j, zero_add, hwj] at hj
    exact (mul_eq_zero.mp hj).resolve_right hi
  rw [hμ, zero_smul, add_zero] at hvz
  rwa [← hvz]

/-- Inductive subspace invariant proving **Theorem 10** (`fmplex1b` terminates with a global
conflict whenever `A₀ x ≤ b₀` has an MUS `K̂`). -/
private theorem fmplex1bRec_unsat_complete {m₀ n : ℕ} (strat : BranchStrategy m₀ n)
    {A₀ : Matrix (Fin m₀) (Fin n) ℚ} {b₀ : Fin m₀ → ℚ}
    {Khat : Finset (Fin m₀)} (hK : IsMinimalUnsat A₀ b₀ Khat)
    {y : Fin m₀ → ℚ} (hy_nonneg : ∀ t, 0 ≤ y t) (hy_pos : ∀ t, 0 < y t ↔ t ∈ Khat)
    (hyA : y ᵥ* A₀ = 0) (hyb : y ⬝ᵥ b₀ < 0) :
    ∀ k : ℕ, ∀ {m : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
      {F : Matrix (Fin m) (Fin m₀) ℚ} {N I : Finset (Fin m₀)} {bmap : Fin m → Fin m₀}
      {rem : Finset (Fin n)} {c : Fin m → ℚ} {U : Submodule ℚ (Fin m₀ → ℚ)},
      rem.card = k → ValidState A₀ b₀ A b F N bmap rem →
      (∀ r, 0 ≤ c r) → c ᵥ* F = y →
      (∀ r, 0 < c r → F r ∈ U) →
      (∀ u ∈ U, u ᵥ* A₀ = 0 → ∀ t, u t ≠ 0 → t ∈ Khat) →
      (∀ w : Fin n → ℚ, (∃ u ∈ U, u ᵥ* A₀ = w) → (∀ p ∉ rem, w p = 0) →
        w ∈ Submodule.span ℚ { v : Fin n → ℚ | ∃ r : Fin m, 0 < c r ∧ v = A r }) →
      (∀ r : Fin m, bmap r ∈ I → ∃ u ∈ U, u ᵥ* A₀ = A r) →
      (∀ t ∈ I, t ∉ Khat) →
      ∃ K : Finset (Fin m₀), fmplex1bRec strat m A b F N I bmap rem = .unsat K := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m A b F N I bmap rem c U hcard hv hc hcy hP3 hP4 hP5 hP6 hP7
    obtain ⟨hnot_triv, r_ex, hr_ex⟩ := exists_pos_and_not_trivialSat A hc hcy hv.mul_rhs hyb
    have hc_pos_iff : ∀ r : Fin m, 0 < c r ↔ bmap r ∈ Khat := by
      intro r
      have heq := validState_comb_bmap_eq hv hcy r
      have hFpos := hv.comb_bmap_pos r
      rw [← hy_pos (bmap r), heq]
      constructor
      · intro hcr; exact mul_pos hcr hFpos
      · intro hmul
        rcases lt_or_eq_of_le (hc r) with hp | hz
        · exact hp
        · rw [← hz, zero_mul] at hmul; exact (lt_irrefl 0 hmul).elim
    rw [fmplex1bRec_eq]
    simp only [hnot_triv, ↓reduceIte]
    cases hgc : findGlobalConflict A b F with
    | some i => exact ⟨rowSupport (F i), rfl⟩
    | none =>
      dsimp only
      have hrow_nonzero : ∀ r : Fin m, 0 < c r → ∃ j : Fin n, A r j ≠ 0 := by
        intro r hr
        by_contra hall0
        push Not at hall0
        have hFrA : F r ᵥ* A₀ = 0 := by
          funext j
          have : (F * A₀) r j = (F r ᵥ* A₀) j := rfl
          rw [← this, hv.mul_mat, hall0 j]
          rfl
        have hsupp_r : ∀ t, F r t ≠ 0 → t ∈ Khat := hP4 (F r) (hP3 r hr) hFrA
        have hpos_neg := minimalUnsat_pos_and_neg_rhs hK hy_nonneg hy_pos hyA hyb
          hsupp_r hFrA (hv.comb_bmap_pos r)
        have hbr : b r < 0 := by
          have : F r ⬝ᵥ b₀ = (F *ᵥ b₀) r := rfl
          rw [← hv.mul_rhs, ← this]
          exact hpos_neg.2
        have hg : IsGlobalConflict A b F r :=
          isGlobalConflict_iff.mpr ⟨isConflict_iff.mpr ⟨hall0, hbr⟩, hpos_neg.1⟩
        exact findGlobalConflict_eq_none hgc r hg
      have hrem : rem.Nonempty := by
        obtain ⟨j₀, hj₀⟩ := hrow_nonzero r_ex hr_ex
        refine ⟨j₀, ?_⟩
        by_contra hnot
        exact hj₀ (hv.col_zero j₀ hnot r_ex)
      simp only [hrem, ↓reduceDIte]
      set I_cur : Finset (Fin m) := Finset.univ.filter fun r => bmap r ∈ I
      set sel := strat m A b F N I rem I_cur hrem
      set j := sel.var
      set rem' := rem.erase j
      have hlt : rem'.card < k := hcard ▸ Finset.card_erase_lt_of_mem sel.var_mem
      have hcol : ∑ r : Fin m, c r * A r j = 0 := by
        have hvec : c ᵥ* A = 0 := by
          rw [← hv.mul_mat, ← Matrix.vecMul_vecMul, hcy, hyA]
        exact congr_fun hvec j
      by_cases hall_zero : ∀ r : Fin m, 0 < c r → A r j = 0
      · have hI_zero : ∀ r : Fin m, bmap r ∈ I → A r j = 0 := by
          intro r hr
          have hmem_span : A r ∈ Submodule.span ℚ
              { v : Fin n → ℚ | ∃ s : Fin m, 0 < c s ∧ v = A s } :=
            hP5 (A r) (hP6 r hr) (fun p hp => hv.col_zero p hp r)
          refine Submodule.span_induction (p := fun v _ => v j = 0) ?_ ?_ ?_ ?_ hmem_span
          · rintro _ ⟨s, hs, rfl⟩; exact hall_zero s hs
          · rfl
          · intro x y _ _ hx hy; simp [hx, hy]
          · intro a x _ hx; simp [hx]
        cases hside : sel.side with
        | none =>
          dsimp only
          have hunb := branchSelection_unbounded_of_none sel hside
          have hv' := hv.step_unbounded hunb
          let c' := liftCoeffUnbounded A j c
          have hc' : ∀ r', 0 ≤ c' r' := fun r' => by
            dsimp only [c']; rw [liftCoeffUnbounded_apply]; exact hc _
          have hcy' : c' ᵥ* (projMatrixUnbounded A j * F) = y := by
            rw [← Matrix.vecMul_vecMul, liftCoeffUnbounded_vecMul hc hall_zero, hcy]
          have hP3' : ∀ r', 0 < c' r' → (projMatrixUnbounded A j * F) r' ∈ U := by
            intro r' hr'
            dsimp only [c'] at hr'
            rw [liftCoeffUnbounded_apply] at hr'
            rw [projMatrixUnbounded_mul_row]
            exact hP3 _ hr'
          have hP5' : ∀ w : Fin n → ℚ, (∃ u ∈ U, u ᵥ* A₀ = w) → (∀ p ∉ rem', w p = 0) →
              w ∈ Submodule.span ℚ
                { v | ∃ r', 0 < c' r' ∧ v = (projMatrixUnbounded A j * A) r' } := by
            intro w hw hwp
            have hmem := hP5 w hw (fun p hp => hwp p (fun h => hp (Finset.mem_of_mem_erase h)))
            refine Submodule.span_mono ?_ hmem
            rintro v ⟨s, hs, rfl⟩
            obtain ⟨r', hr'⟩ := exists_unboundedParentRow_eq (hall_zero s hs)
            refine ⟨r', ?_, ?_⟩
            · dsimp only [c']; rw [liftCoeffUnbounded_apply, hr']; exact hs
            · rw [projMatrixUnbounded_mul_row, hr']
          have hP6' : ∀ r', bmap (unboundedParentRow A j r') ∈ I →
              ∃ u ∈ U, u ᵥ* A₀ = (projMatrixUnbounded A j * A) r' := by
            intro r' hr'
            rw [projMatrixUnbounded_mul_row]
            exact hP6 _ hr'
          obtain ⟨K, hK'⟩ := ih rem'.card hlt rfl hv' hc' hcy' hP3' hP4 hP5' hP6' hP7
          exact ⟨K, by rw [hK']⟩
        | some sideb =>
          dsimp only
          have hLU := branchSelection_bounded_of_some sel hside
          have hne_ord : sel.order ≠ [] := by
            cases sideb with
            | false =>
              obtain ⟨i₀, hi₀⟩ := hLU.1
              have hnot_cur : i₀ ∉ I_cur := fun hmem =>
                ne_of_lt (mem_lowerBounds.mp hi₀) (hI_zero i₀ (Finset.mem_filter.mp hmem).2)
              have hmem : i₀ ∈ sel.order := (branchSelection_mem_order_false sel hside i₀).mpr
                (Finset.mem_sdiff.mpr ⟨hi₀, hnot_cur⟩)
              exact List.ne_nil_of_mem hmem
            | true =>
              obtain ⟨i₀, hi₀⟩ := hLU.2
              have hnot_cur : i₀ ∉ I_cur := fun hmem =>
                ne_of_gt (mem_upperBounds.mp hi₀) (hI_zero i₀ (Finset.mem_filter.mp hmem).2)
              have hmem : i₀ ∈ sel.order := (branchSelection_mem_order_true sel hside i₀).mpr
                (Finset.mem_sdiff.mpr ⟨hi₀, hnot_cur⟩)
              exact List.ne_nil_of_mem hmem
          rcases List.exists_cons_of_ne_nil hne_ord with ⟨i, rest, hord⟩
          have hi : A i j ≠ 0 := branchSelection_coeff_ne_zero sel (hord ▸ List.mem_cons_self)
          have hv' := hv.step_bounded sel.var_mem hi
          let c' := liftCoeff A j i c
          have hc' : ∀ r', 0 ≤ c' r' := liftCoeff_nonneg hc
          have hcy' : c' ᵥ* (projMatrix A j i * F) = y := by
            rw [← Matrix.vecMul_vecMul, liftCoeff_vecMul_projMatrix hi hcol, hcy]
          have hP3' : ∀ r', 0 < c' r' → (projMatrix A j i * F) r' ∈ U := by
            intro r' hr'
            have hr_pos : 0 < c (projParentRow i r') := (liftCoeff_pos_iff hc r').mp hr'
            rw [projMatrix_mul_row_of_zero A j i F (hall_zero _ hr_pos)]
            exact hP3 _ hr_pos
          have hP5' : ∀ w : Fin n → ℚ, (∃ u ∈ U, u ᵥ* A₀ = w) → (∀ p ∉ rem', w p = 0) →
              w ∈ Submodule.span ℚ { v | ∃ r', 0 < c' r' ∧ v = (projMatrix A j i * A) r' } := by
            intro w hw hwp
            have hmem := hP5 w hw (fun p hp => hwp p (fun h => hp (Finset.mem_of_mem_erase h)))
            refine Submodule.span_mono ?_ hmem
            rintro v ⟨s, hs, rfl⟩
            have hsi : s ≠ i := fun heq => hi (heq ▸ hall_zero s hs)
            set r' := projRowOfNe i s hsi
            have hp : projParentRow i r' = s := projParentRow_projRowOfNe i s hsi
            refine ⟨r', (liftCoeff_pos_iff hc r').mpr (hp ▸ hs), ?_⟩
            rw [projMatrix_mul_row_of_zero A j i A (hp ▸ hall_zero s hs), hp]
          have hP6' : ∀ r', bmap (projParentRow i r') ∈ I →
              ∃ u ∈ U, u ᵥ* A₀ = (projMatrix A j i * A) r' := by
            intro r' hr'
            rw [projMatrix_mul_row_of_zero A j i A (hI_zero _ hr')]
            exact hP6 _ hr'
          obtain ⟨K, hK'⟩ := ih rem'.card hlt rfl hv' hc' hcy' hP3' hP4 hP5' hP6' hP7
          rw [hord, fmplex1bLoop_cons]
          exact ⟨K, by rw [hK']⟩
      · push Not at hall_zero
        obtain ⟨r₀, hr₀, hne₀⟩ := hall_zero
        obtain ⟨⟨r₁, hr₁, hlt₁⟩, ⟨r₂, hr₂, hgt₂⟩⟩ := exists_pos_lower_and_upper hc hcol hr₀ hne₀
        cases hside : sel.side with
        | none =>
          exfalso
          exact branchSelection_unbounded_of_none sel hside
            ⟨⟨r₁, mem_lowerBounds.mpr hlt₁⟩, ⟨r₂, mem_upperBounds.mpr hgt₂⟩⟩
        | some sideb =>
          dsimp only
          have hex_pos : ∃ r ∈ sel.order, 0 < c r := by
            cases sideb with
            | false =>
              have hnot_cur : r₁ ∉ I_cur := fun hmem =>
                hP7 (bmap r₁) (Finset.mem_filter.mp hmem).2 ((hc_pos_iff r₁).mp hr₁)
              refine ⟨r₁, (branchSelection_mem_order_false sel hside r₁).mpr ?_, hr₁⟩
              exact Finset.mem_sdiff.mpr ⟨mem_lowerBounds.mpr hlt₁, hnot_cur⟩
            | true =>
              have hnot_cur : r₂ ∉ I_cur := fun hmem =>
                hP7 (bmap r₂) (Finset.mem_filter.mp hmem).2 ((hc_pos_iff r₂).mp hr₂)
              refine ⟨r₂, (branchSelection_mem_order_true sel hside r₂).mpr ?_, hr₂⟩
              exact Finset.mem_sdiff.mpr ⟨mem_upperBounds.mpr hgt₂, hnot_cur⟩
          have hloop : ∀ l : List (Fin m), ∀ I_acc : Finset (Fin m₀),
              (∀ i ∈ l, A i j ≠ 0) → (∃ r ∈ l, 0 < c r) →
              (∀ r : Fin m, bmap r ∈ I_acc → ∃ u ∈ U, u ᵥ* A₀ = A r) →
              (∀ t ∈ I_acc, t ∉ Khat) →
              ∃ K : Finset (Fin m₀), fmplex1bLoop bmap
                (fun i I' => fmplex1bRec strat (m - 1)
                  (projMatrix A j i * A) (projMatrix A j i *ᵥ b)
                  (projMatrix A j i * F) (insert (bmap i) N) I'
                  (fun k => bmap (projParentRow i k)) rem')
                (fun i α => Function.update α j (boundValRat A b j i α))
                l I_acc = .unsat K := by
            intro l
            induction l with
            | nil => rintro _ _ ⟨r, hr, _⟩ _ _; exact (List.not_mem_nil hr).elim
            | cons i rest ihr =>
              intro I_acc hall hex hP6_acc hP7_acc
              have hi : A i j ≠ 0 := hall i List.mem_cons_self
              have hv' := hv.step_bounded sel.var_mem hi
              let c' := liftCoeff A j i c
              have hc' : ∀ r', 0 ≤ c' r' := liftCoeff_nonneg hc
              have hcy' : c' ᵥ* (projMatrix A j i * F) = y := by
                rw [← Matrix.vecMul_vecMul, liftCoeff_vecMul_projMatrix hi hcol, hcy]
              have hFiA : F i ᵥ* A₀ = A i := by
                funext t
                have : (F * A₀) i t = (F i ᵥ* A₀) t := rfl
                rw [← this, hv.mul_mat]
              rw [fmplex1bLoop_cons]
              by_cases hci : 0 < c i
              · have hP3' : ∀ r', 0 < c' r' → (projMatrix A j i * F) r' ∈ U := by
                  intro r' hr'
                  have hr_pos : 0 < c (projParentRow i r') := (liftCoeff_pos_iff hc r').mp hr'
                  obtain ⟨α, β, _, hrow⟩ := projMatrix_mul_row_decomp A j i F r'
                  rw [hrow]
                  exact U.add_mem (U.smul_mem α (hP3 i hci)) (U.smul_mem β (hP3 _ hr_pos))
                have hP5' : ∀ w : Fin n → ℚ, (∃ u ∈ U, u ᵥ* A₀ = w) → (∀ p ∉ rem', w p = 0) →
                    w ∈ Submodule.span ℚ
                      { v | ∃ r', 0 < c' r' ∧ v = (projMatrix A j i * A) r' } := by
                  intro w hw hwp
                  have hmem := hP5 w hw
                    (fun p hp => hwp p (fun h => hp (Finset.mem_of_mem_erase h)))
                  have hwj : w j = 0 := hwp j (Finset.notMem_erase j rem)
                  exact mem_span_proj_of_col_zero hi hc hwj (lam := 0) (by simpa using hmem)
                have hP6' : ∀ r', bmap (projParentRow i r') ∈ I_acc →
                    ∃ u ∈ U, u ᵥ* A₀ = (projMatrix A j i * A) r' := by
                  intro r' hr'
                  obtain ⟨u_r, hu_rU, hu_rA⟩ := hP6_acc _ hr'
                  obtain ⟨α, β, _, hrow⟩ := projMatrix_mul_row_decomp A j i A r'
                  refine ⟨α • F i + β • u_r, U.add_mem (U.smul_mem α (hP3 i hci))
                    (U.smul_mem β hu_rU), ?_⟩
                  rw [add_vecMul, smul_vecMul, smul_vecMul, hFiA, hu_rA, hrow]
                obtain ⟨K, hK'⟩ := ih rem'.card hlt rfl hv' hc' hcy' hP3' hP4 hP5' hP6' hP7_acc
                exact ⟨K, by rw [hK']⟩
              · by_cases hAi_in : ∃ u ∈ U, u ᵥ* A₀ = A i
                · cases hres : fmplex1bRec strat (m - 1)
                      (projMatrix A j i * A) (projMatrix A j i *ᵥ b)
                      (projMatrix A j i * F) (insert (bmap i) N) I_acc
                      (fun k => bmap (projParentRow i k)) rem' with
                  | unsat K => exact ⟨K, rfl⟩
                  | sat α =>
                    exfalso
                    have hsat' := (fmplex1bRec_sound strat A₀ b₀ rem'.card rfl hv').1 α hres
                    obtain ⟨β, _, hβsat, _⟩ :=
                      (hv'.sol_iff _).mp (satisfiesReal_of_satisfiesRat hsat')
                    exact not_isSatisfiable_of_isMinimalUnsat hK (isSatisfiable_iff.mpr ⟨β, hβsat⟩)
                  | partialUnsat =>
                    obtain ⟨r, hr_mem, hr_pos⟩ := hex
                    rcases List.mem_cons.mp hr_mem with rfl | hr_rest
                    · exact (hci hr_pos).elim
                    · refine ihr (insert (bmap i) I_acc)
                        (fun t ht => hall t (List.mem_cons_of_mem i ht))
                        ⟨r, hr_rest, hr_pos⟩ ?_ ?_
                      · intro s hs
                        rcases Finset.mem_insert.mp hs with heq | hacc
                        · have hsi : s = i := hv.bmap_inj heq
                          exact hsi ▸ hAi_in
                        · exact hP6_acc s hacc
                      · intro t ht
                        rcases Finset.mem_insert.mp ht with rfl | hacc
                        · exact fun hmem => hci ((hc_pos_iff i).mpr hmem)
                        · exact hP7_acc t hacc
                · set U' : Submodule ℚ (Fin m₀ → ℚ) := U ⊔ Submodule.span ℚ {F i}
                  have hFiU' : F i ∈ U' :=
                    Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
                  have hP3' : ∀ r', 0 < c' r' → (projMatrix A j i * F) r' ∈ U' := by
                    intro r' hr'
                    have hr_pos : 0 < c (projParentRow i r') := (liftCoeff_pos_iff hc r').mp hr'
                    obtain ⟨α, β, _, hrow⟩ := projMatrix_mul_row_decomp A j i F r'
                    rw [hrow]
                    exact U'.add_mem (U'.smul_mem α hFiU')
                      (U'.smul_mem β (Submodule.mem_sup_left (hP3 _ hr_pos)))
                  have hP4' : ∀ u' ∈ U', u' ᵥ* A₀ = 0 → ∀ t, u' t ≠ 0 → t ∈ Khat := by
                    intro u' hu' hu'A
                    obtain ⟨u₀, hu₀, z, hz, rfl⟩ := Submodule.mem_sup.mp hu'
                    obtain ⟨lam, rfl⟩ := Submodule.mem_span_singleton.mp hz
                    have hlam : lam = 0 := by
                      by_contra hne
                      apply hAi_in
                      refine ⟨(-lam⁻¹) • u₀, U.smul_mem _ hu₀, ?_⟩
                      rw [smul_vecMul]
                      funext t
                      have ht := congr_fun hu'A t
                      rw [add_vecMul, smul_vecMul, hFiA] at ht
                      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ht ⊢
                      have : (u₀ ᵥ* A₀) t = -(lam * A i t) := by linarith
                      rw [this]
                      field_simp [hne]
                    rw [hlam, zero_smul, add_zero] at hu'A ⊢
                    exact hP4 u₀ hu₀ hu'A
                  have hP5' : ∀ w : Fin n → ℚ, (∃ u' ∈ U', u' ᵥ* A₀ = w) →
                      (∀ p ∉ rem', w p = 0) →
                      w ∈ Submodule.span ℚ
                        { v | ∃ r', 0 < c' r' ∧ v = (projMatrix A j i * A) r' } := by
                    rintro w ⟨u', hu', hu'A⟩ hwp
                    obtain ⟨u₀, hu₀, z, hz, rfl⟩ := Submodule.mem_sup.mp hu'
                    obtain ⟨lam, rfl⟩ := Submodule.mem_span_singleton.mp hz
                    have hu₀A : u₀ ᵥ* A₀ = w - lam • A i := by
                      rw [← hu'A, add_vecMul, smul_vecMul, hFiA, add_sub_cancel_right]
                    have hsub_zero : ∀ p ∉ rem, (w - lam • A i) p = 0 := by
                      intro p hp
                      have hwp' : w p = 0 := hwp p (fun h => hp (Finset.mem_of_mem_erase h))
                      have hAp : A i p = 0 := hv.col_zero p hp i
                      simp [hwp', hAp]
                    have hmem := hP5 (w - lam • A i) ⟨u₀, hu₀, hu₀A⟩ hsub_zero
                    have hwj : w j = 0 := hwp j (Finset.notMem_erase j rem)
                    exact mem_span_proj_of_col_zero hi hc hwj hmem
                  have hP6' : ∀ r', bmap (projParentRow i r') ∈ I_acc →
                      ∃ u' ∈ U', u' ᵥ* A₀ = (projMatrix A j i * A) r' := by
                    intro r' hr'
                    obtain ⟨u_r, hu_rU, hu_rA⟩ := hP6_acc _ hr'
                    obtain ⟨α, β, _, hrow⟩ := projMatrix_mul_row_decomp A j i A r'
                    refine ⟨α • F i + β • u_r, U'.add_mem (U'.smul_mem α hFiU')
                      (U'.smul_mem β (Submodule.mem_sup_left hu_rU)), ?_⟩
                    rw [add_vecMul, smul_vecMul, smul_vecMul, hFiA, hu_rA, hrow]
                  obtain ⟨K, hK'⟩ := ih rem'.card hlt rfl hv' hc' hcy' hP3' hP4' hP5' hP6' hP7_acc
                  exact ⟨K, by rw [hK']⟩
          exact hloop sel.order I (fun i hi => branchSelection_coeff_ne_zero sel hi)
            hex_pos hP6 hP7

/-- **Theorem 10** (`thm:unique-base-termination`, `main.tex:775-778`):
`A₀ x ≤ b₀` is unsatisfiable if and only if the call `FMplex(A₀ x ≤ b₀)` to **Algorithm 1b**
terminates with a global conflict (yielding an MUS `K`). Holds for every valid branching
strategy `strat`. -/
theorem fmplex1b_global_conflict_iff_unsat {m₀ n : ℕ} (strat : BranchStrategy m₀ n)
    (A₀ : Matrix (Fin m₀) (Fin n) ℚ) (b₀ : Fin m₀ → ℚ) :
    ¬ IsSatisfiable A₀ b₀ ↔ ∃ K : Finset (Fin m₀), fmplex1b strat A₀ b₀ = .unsat K := by
  constructor
  · intro hunsat
    rw [fmplex1b_eq]
    obtain ⟨Khat, hK⟩ := exists_minimalUnsat hunsat
    obtain ⟨y, hy_nonneg, hy_pos, hyA, hyb⟩ := minimalUnsat_exists_pos_farkas hK
    set U₀ : Submodule ℚ (Fin m₀ → ℚ) :=
      Submodule.span ℚ { v : Fin m₀ → ℚ | ∃ t ∈ Khat, v = Pi.single t 1 }
    have hU₀_supp : ∀ u ∈ U₀, ∀ t, u t ≠ 0 → t ∈ Khat := by
      intro u hu
      refine Submodule.span_induction (p := fun u _ => ∀ t, u t ≠ 0 → t ∈ Khat) ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨s, hs, rfl⟩ t ht
        have hts : t = s := by_contra fun hne => ht (Pi.single_eq_of_ne hne 1)
        exact hts ▸ hs
      · intro t ht; exact (ht rfl).elim
      · intro x y _ _ hx hy t ht
        by_contra hnot
        have hx0 : x t = 0 := by_contra fun h => hnot (hx t h)
        have hy0 : y t = 0 := by_contra fun h => hnot (hy t h)
        exact ht (by simp [hx0, hy0])
      · intro a x _ hx t ht
        exact hx t (right_ne_zero_of_mul ht)
    refine fmplex1bRec_unsat_complete strat hK hy_nonneg hy_pos hyA hyb Finset.univ.card rfl
      (validState_root A₀ b₀) hy_nonneg (Matrix.vecMul_one y) (U := U₀) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      refine Submodule.subset_span ⟨r, (hy_pos r).mp hr, ?_⟩
      funext t
      by_cases hrt : t = r
      · subst hrt; simp
      · simp [Matrix.one_apply_ne (Ne.symm hrt), Pi.single_eq_of_ne hrt]
    · intro u hu _
      exact hU₀_supp u hu
    · rintro w ⟨u, hu, rfl⟩ _
      have hu_eq : u = ∑ r ∈ Khat, u r • (Pi.single r 1 : Fin m₀ → ℚ) := by
        funext t
        rw [Finset.sum_apply]
        by_cases ht : t ∈ Khat
        · rw [Finset.sum_eq_single t]
          · simp
          · intro r _ hrt; simp [Pi.single_eq_of_ne (Ne.symm hrt)]
          · intro hnot; exact (hnot ht).elim
        · rw [Finset.sum_eq_zero]
          · exact by_contra fun hne => ht (hU₀_supp u hu t hne)
          · intro r hr
            have htr : t ≠ r := fun heq => ht (heq ▸ hr)
            simp [Pi.single_eq_of_ne htr]
      have hw_eq : u ᵥ* A₀ = ∑ r ∈ Khat, u r • A₀ r := by
        conv_lhs => rw [hu_eq]
        funext j
        simp only [vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single r]
        · simp
        · intro t _ htr; simp [Pi.single_eq_of_ne htr]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      rw [hw_eq]
      refine Submodule.sum_mem _ fun r hr => Submodule.smul_mem _ (u r) ?_
      exact Submodule.subset_span ⟨r, (hy_pos r).mpr hr, rfl⟩
    · intro _ ht; exact (Finset.notMem_empty _ ht).elim
    · intro _ ht; exact (Finset.notMem_empty _ ht).elim
  · rintro ⟨K, hK⟩
    exact (fmplex1b_unsat_sound strat hK).2

end Papers.arxiv_2310_00995
