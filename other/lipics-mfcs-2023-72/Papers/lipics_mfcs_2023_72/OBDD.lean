module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Ovcharov, "OBDD(Join) Proofs Cannot Be
   Balanced", lipics-mfcs-2023-72, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2023.72. Original
   paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Computability.BranchingProgram.Basic
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Ordered Binary Decision Diagrams (OBDDs)

This module defines Ordered Binary Decision Diagrams (OBDDs) on top of
`Cslib.BranchingPrograms.BranchingProgram`, proves the fooling-set lower bound for fixed-order
OBDDs, and constructs linear-size `π`-OBDDs for conjunctions of variables (Proposition 16) and
single clauses. It also provides order-preserving renaming and variable-embedding pullback.

## Main definitions

* `Papers.«lipics-mfcs-2023-72».nodeStep`: extracts the action at a node of a branching program.
* `Papers.«lipics-mfcs-2023-72».IsOBDD`: the variable-ordering predicate for a `π`-OBDD
  (Definition 2).
* `Papers.«lipics-mfcs-2023-72».OBDD`: a branching program paired with a linear variable ordering
  satisfying `IsOBDD`.
* `Papers.«lipics-mfcs-2023-72».OBDD.pullback`: pulls an OBDD on `W` back along `e : V ↪ W`
  without increasing size.

## Main results

* `Papers.«lipics-mfcs-2023-72».OBDD.card_le_size_of_fooling`: fooling-set / communication-cut
  size lower bound for `π`-OBDDs.
* `Papers.«lipics-mfcs-2023-72».exists_obdd_conj`: Proposition 16, linear-size `π`-OBDD for a
  conjunction of positive variables.
* `Papers.«lipics-mfcs-2023-72».exists_obdd_clause`: linear-size `π`-OBDD for an arbitrary clause.
-/

public section

namespace Papers.lipics_mfcs_2023_72

open Cslib.BranchingPrograms Cslib.Logic.PL

section NodeStep

variable {ι κ α : Type*}

/-- Lift the target indices of a branching program step from `Fin n` to `Fin (n + 1)`. -/
def stepCastSucc {n : ℕ} : BranchingProgram.Step ι α (Fin n) →
    BranchingProgram.Step ι α (Fin (n + 1))
  | .sink b => .sink b
  | .branch i next => .branch i fun a => (next a).castSucc

/-- Extract the action (sink or branch) at node `v` of a branching program sequence `P`, with
successor indices lifted into `Fin n`. -/
def nodeStep : {n : ℕ} → BranchingProgram.Nodes ι α n → (v : Fin n) →
    BranchingProgram.Step ι α (Fin n)
  | _, .empty, v => v.elim0
  | _, .node P step, v =>
    Fin.lastCases (stepCastSucc step) (fun u => stepCastSucc (nodeStep P u)) v

/-- Every successor of a branch node in `nodeStep` has strictly smaller index. -/
theorem nodeStep_branch_lt : ∀ {n : ℕ} (P : BranchingProgram.Nodes ι α n) (v : Fin n)
    {i : ι} {next : α → Fin n}, nodeStep P v = .branch i next →
    ∀ a, (next a).val < v.val
  | _, .empty, v, _, _, _ => v.elim0
  | _ + 1, .node P step, v, i, next, h => by
    induction v using Fin.lastCases with
    | last =>
      simp only [nodeStep, Fin.lastCases_last] at h
      cases step with
      | sink b => simp [stepCastSucc] at h
      | branch i₀ next₀ =>
        simp only [stepCastSucc, BranchingProgram.Step.branch.injEq] at h
        obtain ⟨rfl, hnext⟩ := h
        intro a
        rw [← hnext]
        exact (next₀ a).isLt
    | cast u =>
      simp only [nodeStep, Fin.lastCases_castSucc] at h
      cases hstep : nodeStep P u with
      | sink b => simp [hstep, stepCastSucc] at h
      | branch i₀ next₀ =>
        simp only [hstep, stepCastSucc, BranchingProgram.Step.branch.injEq] at h
        obtain ⟨rfl, hnext⟩ := h
        intro a
        rw [← hnext]
        exact nodeStep_branch_lt P u hstep a

/-- Evaluating `P` at a sink node returns the sink's Boolean value. -/
theorem eval_of_nodeStep_sink : ∀ {n : ℕ} (P : BranchingProgram.Nodes ι α n) (x : ι → α)
    (v : Fin n) {b : Bool}, nodeStep P v = .sink b → P.eval x v = b
  | _, .empty, _, v, _, _ => v.elim0
  | _ + 1, .node P step, x, v, b, h => by
    induction v using Fin.lastCases with
    | last =>
      simp only [nodeStep, Fin.lastCases_last] at h
      cases step with
      | sink b₀ =>
        simp only [stepCastSucc, BranchingProgram.Step.sink.injEq] at h
        subst h
        exact BranchingProgram.Nodes.eval_node_last_sink P b₀ x
      | branch i₀ next₀ => simp [stepCastSucc] at h
    | cast u =>
      simp only [nodeStep, Fin.lastCases_castSucc] at h
      cases hstep : nodeStep P u with
      | sink b₀ =>
        simp only [hstep, stepCastSucc, BranchingProgram.Step.sink.injEq] at h
        subst h
        rw [BranchingProgram.Nodes.eval_node_castSucc]
        exact eval_of_nodeStep_sink P x u hstep
      | branch i₀ next₀ => simp [hstep, stepCastSucc] at h

/-- Evaluating `P` at a branch node follows the transition chosen by `x i`. -/
theorem eval_of_nodeStep_branch : ∀ {n : ℕ} (P : BranchingProgram.Nodes ι α n) (x : ι → α)
    (v : Fin n) {i : ι} {next : α → Fin n}, nodeStep P v = .branch i next →
    P.eval x v = P.eval x (next (x i))
  | _, .empty, _, v, _, _, _ => v.elim0
  | _ + 1, .node P step, x, v, i, next, h => by
    induction v using Fin.lastCases with
    | last =>
      simp only [nodeStep, Fin.lastCases_last] at h
      cases step with
      | sink b₀ => simp [stepCastSucc] at h
      | branch i₀ next₀ =>
        simp only [stepCastSucc, BranchingProgram.Step.branch.injEq] at h
        obtain ⟨rfl, hnext⟩ := h
        rw [← hnext]
        simp only [BranchingProgram.Nodes.eval_node_last_branch,
          BranchingProgram.Nodes.eval_node_castSucc]
    | cast u =>
      simp only [nodeStep, Fin.lastCases_castSucc] at h
      cases hstep : nodeStep P u with
      | sink b₀ => simp [hstep, stepCastSucc] at h
      | branch i₀ next₀ =>
        simp only [hstep, stepCastSucc, BranchingProgram.Step.branch.injEq] at h
        obtain ⟨rfl, hnext⟩ := h
        rw [← hnext]
        simp only [BranchingProgram.Nodes.eval_node_castSucc]
        exact eval_of_nodeStep_branch P x u hstep

/-- `nodeStep` of `Nodes.ofFn f` at a sink node. -/
theorem nodeStep_ofFn_sink : ∀ {n : ℕ} (f : (k : ℕ) → k < n → BranchingProgram.Step ι α (Fin k))
    (k : ℕ) (hk : k < n) {b : Bool}, f k hk = .sink b →
    nodeStep (BranchingProgram.Nodes.ofFn f) ⟨k, hk⟩ = .sink b
  | 0, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, f, k, hk, b, hf => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · change nodeStep (BranchingProgram.Nodes.node _ _) (Fin.castSucc ⟨k, hlt⟩) = .sink b
      simp only [nodeStep, Fin.lastCases_castSucc]
      rw [nodeStep_ofFn_sink (fun k hk => f k (Nat.lt_succ_of_lt hk)) k hlt hf]
      rfl
    · change nodeStep (BranchingProgram.Nodes.node _ _) (Fin.last k) = .sink b
      simp only [nodeStep, Fin.lastCases_last, hf, stepCastSucc]

/-- `nodeStep` of `Nodes.ofFn f` at a branch node. -/
theorem nodeStep_ofFn_branch : ∀ {n : ℕ} (f : (k : ℕ) → k < n → BranchingProgram.Step ι α (Fin k))
    (k : ℕ) (hk : k < n) {i : ι} {next : α → Fin k}, f k hk = .branch i next →
    nodeStep (BranchingProgram.Nodes.ofFn f) ⟨k, hk⟩ =
      .branch i (fun a => (next a).castLE hk.le)
  | 0, _, _, hk, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, f, k, hk, i, next, hf => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · change nodeStep (BranchingProgram.Nodes.node _ _) (Fin.castSucc ⟨k, hlt⟩) = _
      simp only [nodeStep, Fin.lastCases_castSucc]
      rw [nodeStep_ofFn_branch (fun k hk => f k (Nat.lt_succ_of_lt hk)) k hlt hf]
      rfl
    · change nodeStep (BranchingProgram.Nodes.node _ _) (Fin.last k) = _
      simp only [nodeStep, Fin.lastCases_last, hf, stepCastSucc]
      rfl

/-- `nodeStep` commutes with coordinate renaming. -/
theorem nodeStep_rename (f : ι → κ) : ∀ {n : ℕ} (P : BranchingProgram.Nodes ι α n) (v : Fin n),
    nodeStep (P.rename f) v = (nodeStep P v).rename f
  | _, .empty, v => v.elim0
  | _ + 1, .node P step, v => by
    induction v using Fin.lastCases with
    | last =>
      cases step <;> simp [BranchingProgram.Nodes.rename, nodeStep, stepCastSucc,
        BranchingProgram.Step.rename]
    | cast u =>
      simp only [BranchingProgram.Nodes.rename, nodeStep, Fin.lastCases_castSucc,
        nodeStep_rename f P u]
      cases nodeStep P u <;> simp [stepCastSucc, BranchingProgram.Step.rename]

end NodeStep

/-! ### Ordered Binary Decision Diagrams (Definition 2) -/

section OBDDDef

variable {V W : Type*}

/-- A deterministic branching program `P` is a `π`-OBDD (Definition 2) if along every edge between
two query nodes, the queried variable strictly increases with respect to the linear order `π`. -/
def IsOBDD (π : LinearOrder V) (P : BranchingProgram V Bool) : Prop :=
  ∀ (v : Fin P.size) (i : V) (next : Bool → Fin P.size),
    nodeStep P.nodes v = .branch i next →
    ∀ (b : Bool) (j : V) (next' : Bool → Fin P.size),
      nodeStep P.nodes (next b) = .branch j next' → π.lt i j

/-- An Ordered Binary Decision Diagram (OBDD) over Boolean variables `V`: a variable order `order`
together with a deterministic branching program `prog` respecting `order`. -/
structure OBDD (V : Type*) where
  /-- The fixed linear variable ordering `π`. -/
  order : LinearOrder V
  /-- The underlying deterministic branching program. -/
  prog : BranchingProgram V Bool
  /-- Variables strictly increase along every path from source to sinks. -/
  isOBDD : IsOBDD order prog

namespace OBDD

/-- The Boolean function computed by an OBDD. -/
def eval (D : OBDD V) (x : V → Bool) : Bool :=
  D.prog.eval x

/-- The size (number of nodes) of an OBDD. -/
def size (D : OBDD V) : ℕ :=
  D.prog.size

/-- Every OBDD has at least one node (its start node). -/
theorem size_pos (D : OBDD V) : 1 ≤ D.size :=
  Nat.one_le_of_lt D.prog.start.isLt

/-- The constant one-node `π`-OBDD returning `b`. -/
def const (π : LinearOrder V) (b : Bool) : OBDD V where
  order := π
  prog := BranchingProgram.const V Bool b
  isOBDD := by
    intro v i next hv
    have hv0 : v = Fin.last 0 := Fin.ext (Nat.lt_one_iff.mp v.isLt)
    subst hv0
    simp only [BranchingProgram.const, nodeStep, Fin.lastCases_last, stepCastSucc] at hv
    cases hv

/-- The constant OBDD evaluates to its Boolean constant. -/
@[simp] theorem eval_const (π : LinearOrder V) (b : Bool) (x : V → Bool) :
    (const π b).eval x = b :=
  BranchingProgram.eval_const b x

/-- The constant OBDD has size `1`. -/
@[simp] theorem size_const (π : LinearOrder V) (b : Bool) :
    (const π b).size = 1 := by
  rfl

/-- The constant OBDD uses the given variable ordering. -/
@[simp] theorem order_const (π : LinearOrder V) (b : Bool) :
    (const π b).order = π := by
  rfl

/-- Rename variables of an OBDD along a strictly order-preserving map `f`. -/
def rename (f : V → W) (πW : LinearOrder W) (D : OBDD V)
    (hf : ∀ a b, D.order.lt a b → πW.lt (f a) (f b)) : OBDD W where
  order := πW
  prog := D.prog.rename f
  isOBDD := by
    intro v i next hv b j next' hv'
    let v' : Fin D.prog.size := v
    let next'' : Bool → Fin D.prog.size := next
    have hv₁ : nodeStep (D.prog.nodes.rename f) v' = .branch i next'' := hv
    have hv₂ : nodeStep (D.prog.nodes.rename f) (next'' b) = .branch j next' := hv'
    rw [nodeStep_rename] at hv₁ hv₂
    cases hstep : nodeStep D.prog.nodes v' with
    | sink s => simp [hstep, BranchingProgram.Step.rename] at hv₁
    | branch i₀ next₀ =>
      simp only [hstep, BranchingProgram.Step.rename, BranchingProgram.Step.branch.injEq] at hv₁
      obtain ⟨rfl, hnext⟩ := hv₁
      have hv₂' : (nodeStep D.prog.nodes (next₀ b)).rename f = .branch j next' := by
        simpa [hnext] using hv₂
      cases hstep' : nodeStep D.prog.nodes (next₀ b) with
      | sink s => simp [hstep', BranchingProgram.Step.rename] at hv₂'
      | branch j₀ next₀' =>
        simp only [hstep', BranchingProgram.Step.rename] at hv₂'
        cases hv₂'
        exact hf i₀ j₀ (D.isOBDD v' i₀ next₀ hstep b j₀ next' hstep')

/-- Evaluating a renamed OBDD on `x` evaluates the original OBDD on `x ∘ f`. -/
@[simp] theorem eval_rename (f : V → W) (πW : LinearOrder W) (D : OBDD V)
    (hf : ∀ a b, D.order.lt a b → πW.lt (f a) (f b)) (x : W → Bool) :
    (D.rename f πW hf).eval x = D.eval (x ∘ f) :=
  BranchingProgram.eval_rename f D.prog x

/-- Renaming preserves OBDD size. -/
@[simp] theorem size_rename (f : V → W) (πW : LinearOrder W) (D : OBDD V)
    (hf : ∀ a b, D.order.lt a b → πW.lt (f a) (f b)) :
    (D.rename f πW hf).size = D.size := by
  rfl

/-- The renamed OBDD has the target variable ordering. -/
@[simp] theorem order_rename (f : V → W) (πW : LinearOrder W) (D : OBDD V)
    (hf : ∀ a b, D.order.lt a b → πW.lt (f a) (f b)) :
    (D.rename f πW hf).order = πW := by
  rfl

end OBDD

end OBDDDef

/-! ### Pullback of an OBDD along a Variable Embedding -/

section Pullback

variable {V W : Type*}

/-- Extend an assignment `x : V → Bool` along an embedding `e : V ↪ W` by assigning `false` outside
`Set.range e`. -/
noncomputable def extendFalse (e : V ↪ W) (x : V → Bool) (w : W) : Bool := by
  classical
  exact if h : ∃ v : V, e v = w then x h.choose else false

/-- `extendFalse e x` agrees with `x` on `e v`. -/
@[simp] theorem extendFalse_apply (e : V ↪ W) (x : V → Bool) (v : V) :
    extendFalse e x (e v) = x v := by
  classical
  have h : ∃ u : V, e u = e v := ⟨v, rfl⟩
  simp only [extendFalse, h, ↓reduceDIte]
  exact congrArg x (e.injective h.choose_spec)

/-- `extendFalse e x` is `false` outside the range of `e`. -/
theorem extendFalse_of_not_mem (e : V ↪ W) (x : V → Bool) {w : W} (hw : ¬ ∃ v : V, e v = w) :
    extendFalse e x w = false := by
  classical
  simp [extendFalse, hw]

/-- Skip all nodes of `P` querying variables outside `Set.range e` by taking their `false` edge. -/
private noncomputable def skipTarget (e : V ↪ W) {n : ℕ}
    (P : BranchingProgram.Nodes W Bool n) (k : Fin n) : Fin n :=
  match _h : nodeStep P k with
  | .sink _ => k
  | .branch w next =>
    @ite _ (∃ v : V, e v = w) (Classical.propDecidable _) k (skipTarget e P (next false))
termination_by k.val
decreasing_by exact nodeStep_branch_lt P k _h false

private theorem skipTarget_le (e : V ↪ W) {n : ℕ} (P : BranchingProgram.Nodes W Bool n)
    (k : Fin n) : (skipTarget e P k).val ≤ k.val := by
  induction hk : k.val using Nat.strong_induction_on generalizing k with
  | ind m ih =>
    classical
    unfold skipTarget
    split
    · omega
    · rename_i w next hstep
      split
      · omega
      · have hlt : (next false).val < m := hk ▸ nodeStep_branch_lt P k hstep false
        have hrec := ih _ hlt (next false) rfl
        omega

private theorem skipTarget_not_skipped (e : V ↪ W) {n : ℕ} (P : BranchingProgram.Nodes W Bool n)
    (k : Fin n) {w : W} {next : Bool → Fin n}
    (h : nodeStep P (skipTarget e P k) = .branch w next) : ∃ v : V, e v = w := by
  induction hk : k.val using Nat.strong_induction_on generalizing k with
  | ind m ih =>
    classical
    unfold skipTarget at h
    split at h
    · rename_i b hstep
      rw [hstep] at h
      cases h
    · rename_i w₀ next₀ hstep
      split at h
      · rename_i hmem
        rw [hstep] at h
        cases h
        exact hmem
      · have hlt : (next₀ false).val < m := hk ▸ nodeStep_branch_lt P k hstep false
        exact ih _ hlt (next₀ false) h rfl

private theorem eval_skipTarget (e : V ↪ W) {n : ℕ} (P : BranchingProgram.Nodes W Bool n)
    (x : V → Bool) (k : Fin n) :
    P.eval (extendFalse e x) (skipTarget e P k) = P.eval (extendFalse e x) k := by
  induction hk : k.val using Nat.strong_induction_on generalizing k with
  | ind m ih =>
    classical
    unfold skipTarget
    split
    · rfl
    · rename_i w next hstep
      split
      · rfl
      · rename_i hnot
        have hlt : (next false).val < m := hk ▸ nodeStep_branch_lt P k hstep false
        rw [ih _ hlt (next false) rfl, eval_of_nodeStep_branch P (extendFalse e x) k hstep,
          extendFalse_of_not_mem e x hnot]

private theorem lt_of_skipTarget_branch (e : V ↪ W) (D : OBDD W) :
    ∀ (u : Fin D.prog.size) {w₀ w' : W} {next' : Bool → Fin D.prog.size},
      (∀ w₁ next₁, nodeStep D.prog.nodes u = .branch w₁ next₁ → D.order.lt w₀ w₁) →
      nodeStep D.prog.nodes (skipTarget e D.prog.nodes u) = .branch w' next' →
      D.order.lt w₀ w' := by
  intro u
  induction hu : u.val using Nat.strong_induction_on generalizing u with
  | ind m ih =>
    intro w₀ w' next' hlt0 hbr
    classical
    unfold skipTarget at hbr
    split at hbr
    · rename_i b hstep
      rw [hstep] at hbr
      cases hbr
    · rename_i w₁ next₁ hstep
      split at hbr
      · rw [hstep] at hbr
        cases hbr
        exact hlt0 w' next' hstep
      · have hltm : (next₁ false).val < m := hu ▸ nodeStep_branch_lt D.prog.nodes u hstep false
        have h01 : D.order.lt w₀ w₁ := hlt0 w₁ next₁ hstep
        refine ih _ hltm (next₁ false) rfl (fun w₂ next₂ hstep2 => ?_) hbr
        have h12 : D.order.lt w₁ w₂ := D.isOBDD u w₁ next₁ hstep false w₂ next₂ hstep2
        let _ : LinearOrder W := D.order
        exact lt_trans h01 h12

private noncomputable def pullbackStep (e : V ↪ W) {n : ℕ} (P : BranchingProgram.Nodes W Bool n)
    (k : ℕ) (hk : k < n) : BranchingProgram.Step V Bool (Fin k) :=
  match hstep : nodeStep P ⟨k, hk⟩ with
  | .sink b => .sink b
  | .branch w next =>
    @dite _ (∃ v : V, e v = w) (Classical.propDecidable _)
      (fun h => .branch h.choose fun b =>
        ⟨(skipTarget e P (next b)).val,
          Nat.lt_of_le_of_lt (skipTarget_le e P (next b))
            (nodeStep_branch_lt P ⟨k, hk⟩ hstep b)⟩)
      (fun _ => .sink false)

private theorem pullbackStep_sink (e : V ↪ W) {n : ℕ} (P : BranchingProgram.Nodes W Bool n)
    (k : ℕ) (hk : k < n) {b : Bool} (hstep : nodeStep P ⟨k, hk⟩ = .sink b) :
    pullbackStep e P k hk = .sink b := by
  unfold pullbackStep
  split <;> rename_i h <;> rw [hstep] at h <;> cases h
  rfl

private theorem pullbackStep_branch_mem (e : V ↪ W) {n : ℕ} (P : BranchingProgram.Nodes W Bool n)
    (k : ℕ) (hk : k < n) {w : W} {next : Bool → Fin n}
    (hstep : nodeStep P ⟨k, hk⟩ = .branch w next) (hmem : ∃ v : V, e v = w) :
    pullbackStep e P k hk = .branch hmem.choose fun b =>
      ⟨(skipTarget e P (next b)).val,
        Nat.lt_of_le_of_lt (skipTarget_le e P (next b))
          (nodeStep_branch_lt P ⟨k, hk⟩ hstep b)⟩ := by
  classical
  unfold pullbackStep
  split <;> rename_i h <;> rw [hstep] at h <;> cases h
  simp [hmem]

private theorem pullbackStep_branch_not_mem (e : V ↪ W) {n : ℕ}
    (P : BranchingProgram.Nodes W Bool n) (k : ℕ) (hk : k < n) {w : W} {next : Bool → Fin n}
    (hstep : nodeStep P ⟨k, hk⟩ = .branch w next) (hmem : ¬ ∃ v : V, e v = w) :
    pullbackStep e P k hk = .sink false := by
  classical
  unfold pullbackStep
  split <;> rename_i h <;> rw [hstep] at h <;> cases h
  simp [hmem]

/-- Pull an OBDD `D` over `W` back along an embedding `e : V ↪ W` by fixing variables outside
`Set.range e` to `false`. Preserves OBDD size and uses the lifted linear order on `V`. -/
noncomputable def OBDD.pullback (e : V ↪ W) (D : OBDD W) : OBDD V where
  order := @LinearOrder.lift' _ _ D.order e e.injective
  prog :=
    { nodes := BranchingProgram.Nodes.ofFn (pullbackStep e D.prog.nodes)
      start := skipTarget e D.prog.nodes D.prog.start }
  isOBDD := by
    intro v i next hv b j next' hv'
    classical
    rcases v with ⟨k, hk⟩
    cases hstep : nodeStep D.prog.nodes ⟨k, hk⟩ with
    | sink s =>
      have hs := pullbackStep_sink e D.prog.nodes k hk hstep
      have := nodeStep_ofFn_sink (pullbackStep e D.prog.nodes) k hk hs
      rw [this] at hv; cases hv
    | branch w₀ next₀ =>
      by_cases hmem : ∃ u : V, e u = w₀
      · have hbr := pullbackStep_branch_mem e D.prog.nodes k hk hstep hmem
        have hns := nodeStep_ofFn_branch (pullbackStep e D.prog.nodes) k hk hbr
        rw [hns] at hv
        simp only [BranchingProgram.Step.branch.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        have hv'' : nodeStep (BranchingProgram.Nodes.ofFn (pullbackStep e D.prog.nodes))
            (skipTarget e D.prog.nodes (next₀ b)) = .branch j next' := hv'
        rcases hu' : skipTarget e D.prog.nodes (next₀ b) with ⟨k', hk'⟩
        rw [hu'] at hv''
        cases hstep' : nodeStep D.prog.nodes ⟨k', hk'⟩ with
        | sink s' =>
          have hs' := pullbackStep_sink e D.prog.nodes k' hk' hstep'
          have := nodeStep_ofFn_sink (pullbackStep e D.prog.nodes) k' hk' hs'
          rw [this] at hv''; cases hv''
        | branch w' next₀' =>
          by_cases hmem' : ∃ u : V, e u = w'
          · have hbr' := pullbackStep_branch_mem e D.prog.nodes k' hk' hstep' hmem'
            have hns' := nodeStep_ofFn_branch (pullbackStep e D.prog.nodes) k' hk' hbr'
            rw [hns'] at hv''
            simp only [BranchingProgram.Step.branch.injEq] at hv''
            obtain ⟨rfl, _⟩ := hv''
            change D.order.lt (e hmem.choose) (e hmem'.choose)
            rw [hmem.choose_spec, hmem'.choose_spec]
            have hstep'' : nodeStep D.prog.nodes (skipTarget e D.prog.nodes (next₀ b)) =
                .branch w' next₀' := by rw [hu', hstep']
            exact lt_of_skipTarget_branch e D (next₀ b)
              (fun w₁ next₁ hs₁ => D.isOBDD ⟨k, hk⟩ w₀ next₀ hstep b w₁ next₁ hs₁) hstep''
          · have hs' := pullbackStep_branch_not_mem e D.prog.nodes k' hk' hstep' hmem'
            have := nodeStep_ofFn_sink (pullbackStep e D.prog.nodes) k' hk' hs'
            rw [this] at hv''; cases hv''
      · have hs := pullbackStep_branch_not_mem e D.prog.nodes k hk hstep hmem
        have := nodeStep_ofFn_sink (pullbackStep e D.prog.nodes) k hk hs
        rw [this] at hv; cases hv

/-- Pulling back preserves OBDD size. -/
@[simp] theorem OBDD.size_pullback (e : V ↪ W) (D : OBDD W) : (D.pullback e).size = D.size := by
  rfl

/-- Pulling back yields the lifted linear order. -/
theorem OBDD.order_pullback (e : V ↪ W) (D : OBDD W) :
    (D.pullback e).order = @LinearOrder.lift' _ _ D.order e e.injective := by
  rfl

/-- Evaluating a pulled-back OBDD on `x` equals evaluating `D` on `extendFalse e x`. -/
theorem OBDD.eval_pullback (e : V ↪ W) (D : OBDD W) (x : V → Bool) :
    (D.pullback e).eval x = D.eval (extendFalse e x) := by
  have hmain : ∀ (k : Fin D.prog.size),
      (∀ w next, nodeStep D.prog.nodes k = .branch w next → ∃ v : V, e v = w) →
      (BranchingProgram.Nodes.ofFn (pullbackStep e D.prog.nodes)).eval x k =
        D.prog.nodes.eval (extendFalse e x) k := by
    intro k
    induction hk : k.val using Nat.strong_induction_on generalizing k with
    | ind m ih =>
      intro hok
      classical
      rcases k with ⟨kv, hkv⟩
      cases hstep : nodeStep D.prog.nodes ⟨kv, hkv⟩ with
      | sink b =>
        have hs := pullbackStep_sink e D.prog.nodes kv hkv hstep
        rw [BranchingProgram.Nodes.eval_ofFn_sink x (pullbackStep e D.prog.nodes) kv hkv hs,
          eval_of_nodeStep_sink D.prog.nodes (extendFalse e x) ⟨kv, hkv⟩ hstep]
      | branch w next =>
        have hmem : ∃ v : V, e v = w := hok w next hstep
        have hbr := pullbackStep_branch_mem e D.prog.nodes kv hkv hstep hmem
        rw [BranchingProgram.Nodes.eval_ofFn_branch x (pullbackStep e D.prog.nodes) kv hkv hbr,
          eval_of_nodeStep_branch D.prog.nodes (extendFalse e x) ⟨kv, hkv⟩ hstep]
        let v₀ : V := hmem.choose
        have hv₀ : e v₀ = w := hmem.choose_spec
        have heq_val : extendFalse e x w = x v₀ := by
          rw [← hv₀, extendFalse_apply]
        rw [heq_val]
        have hlt : (skipTarget e D.prog.nodes (next (x v₀))).val < m :=
          hk ▸ Nat.lt_of_le_of_lt (skipTarget_le e D.prog.nodes (next (x v₀)))
            (nodeStep_branch_lt D.prog.nodes ⟨kv, hkv⟩ hstep (x v₀))
        have hrec := ih _ hlt (skipTarget e D.prog.nodes (next (x v₀))) rfl
          (fun w' next' h' => skipTarget_not_skipped e D.prog.nodes _ h')
        rw [← eval_skipTarget e D.prog.nodes x (next (x v₀))]
        exact hrec
  change (BranchingProgram.Nodes.ofFn (pullbackStep e D.prog.nodes)).eval x
    (skipTarget e D.prog.nodes D.prog.start) = D.prog.nodes.eval (extendFalse e x) D.prog.start
  rw [hmain (skipTarget e D.prog.nodes D.prog.start)
    (fun w next h => skipTarget_not_skipped e D.prog.nodes D.prog.start h)]
  exact eval_skipTarget e D.prog.nodes x D.prog.start

end Pullback

/-! ### Fooling-Set Lower Bound for OBDDs -/

section FoolingSet

variable {V : Type*}

/-- Follow transitions of `P` starting from `v` on input `x` as long as the queried variable lies
in `A`, stopping at the first sink or query outside `A`. -/
private noncomputable def exitNode {n : ℕ} (P : BranchingProgram.Nodes V Bool n)
    (A : Set V) [DecidablePred (· ∈ A)] (x : V → Bool) (v : Fin n) : Fin n :=
  match _h : nodeStep P v with
  | .sink _ => v
  | .branch i next =>
    if i ∈ A then exitNode P A x (next (x i))
    else v
termination_by v.val
decreasing_by exact nodeStep_branch_lt P v _h (x i)

/-- The exit node is either a sink or queries a variable outside `A`. -/
private theorem exitNode_not_branch_mem {n : ℕ} (P : BranchingProgram.Nodes V Bool n)
    (A : Set V) [DecidablePred (· ∈ A)] (x : V → Bool) (v : Fin n) :
    ∀ {i : V} {next : Bool → Fin n},
      nodeStep P (exitNode P A x v) = .branch i next → i ∉ A := by
  induction hv : v.val using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    unfold exitNode
    split
    · rename_i b hstep
      intro i next hbr
      rw [hstep] at hbr
      cases hbr
    · rename_i i₀ next₀ hstep
      split
      · rename_i hiA
        have hlt : (next₀ (x i₀)).val < k := hv ▸ nodeStep_branch_lt P v hstep (x i₀)
        intro i next hbr
        exact ih _ hlt (next₀ (x i₀)) rfl hbr
      · rename_i hiA
        intro i next hbr
        rw [hstep] at hbr
        cases hbr
        exact hiA

/-- `exitNode` depends only on the values of `x` on `A`. -/
private theorem exitNode_congr_on {n : ℕ} (P : BranchingProgram.Nodes V Bool n)
    (A : Set V) [DecidablePred (· ∈ A)] {x y : V → Bool} (hxy : ∀ a ∈ A, x a = y a) (v : Fin n) :
    exitNode P A x v = exitNode P A y v := by
  induction hv : v.val using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    unfold exitNode
    split
    · rfl
    · rename_i i₀ next₀ hstep
      split
      · rename_i hiA
        rw [hxy i₀ hiA]
        have hlt : (next₀ (y i₀)).val < k := hv ▸ nodeStep_branch_lt P v hstep (y i₀)
        exact ih _ hlt (next₀ (y i₀)) rfl
      · rfl

/-- Evaluating `P` from `v` yields the same result as evaluating from `exitNode P A x v`. -/
private theorem eval_eq_eval_exitNode {n : ℕ} (P : BranchingProgram.Nodes V Bool n)
    (A : Set V) [DecidablePred (· ∈ A)] (x : V → Bool) (v : Fin n) :
    P.eval x v = P.eval x (exitNode P A x v) := by
  induction hv : v.val using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    conv_rhs => unfold exitNode
    split
    · rfl
    · rename_i i₀ next₀ hstep
      split
      · rename_i hiA
        rw [eval_of_nodeStep_branch P x v hstep]
        have hlt : (next₀ (x i₀)).val < k := hv ▸ nodeStep_branch_lt P v hstep (x i₀)
        exact ih _ hlt (next₀ (x i₀)) rfl
      · rfl

/-- Once an OBDD reaches a node that does not query any variable in a downward-closed prefix `A`,
its evaluation from that node depends only on the values of the input outside `A`. -/
private theorem eval_congr_compl_of_not_branch_mem (D : OBDD V) (A : Set V)
    (hA : ∀ a ∈ A, ∀ b, b ∉ A → D.order.lt a b)
    {x y : V → Bool} (hxy : ∀ b, b ∉ A → x b = y b) (v : Fin D.prog.size)
    (hv : ∀ {i : V} {next : Bool → Fin D.prog.size},
      nodeStep D.prog.nodes v = .branch i next → i ∉ A) :
    D.prog.nodes.eval x v = D.prog.nodes.eval y v := by
  induction hvn : v.val using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    cases hstep : nodeStep D.prog.nodes v with
    | sink b =>
      rw [eval_of_nodeStep_sink D.prog.nodes x v hstep,
        eval_of_nodeStep_sink D.prog.nodes y v hstep]
    | branch i next =>
      have hi : i ∉ A := hv hstep
      rw [eval_of_nodeStep_branch D.prog.nodes x v hstep,
        eval_of_nodeStep_branch D.prog.nodes y v hstep, hxy i hi]
      have hlt : (next (y i)).val < k := hvn ▸ nodeStep_branch_lt D.prog.nodes v hstep (y i)
      refine ih _ hlt (next (y i)) ?_ rfl
      intro j next' hstep' hjA
      have hij : D.order.lt i j := D.isOBDD v i next hstep (y i) j next' hstep'
      have hji : D.order.lt j i := hA j hjA i hi
      let _ : LinearOrder V := D.order
      exact lt_asymm hij hji

/-- **Fooling-set lower bound for OBDDs**: if `A` is a downward-closed prefix of `D.order` and a
finite family `ρ : ι → (V → Bool)` of assignments on `A` produces pairwise distinct residual
Boolean functions on `Aᶜ`, then `Fintype.card ι ≤ D.size`. -/
theorem OBDD.card_le_size_of_fooling {ι : Type*} [Fintype ι] (D : OBDD V) (A : Set V)
    (hA : ∀ a ∈ A, ∀ b, b ∉ A → D.order.lt a b) (ρ : ι → (V → Bool))
    (hsep : ∀ i j : ι, i ≠ j → ∃ τ : V → Bool,
      D.eval (fun v => @ite _ (v ∈ A) (Classical.propDecidable _) (ρ i v) (τ v)) ≠
      D.eval (fun v => @ite _ (v ∈ A) (Classical.propDecidable _) (ρ j v) (τ v))) :
    Fintype.card ι ≤ D.size := by
  let _ : DecidablePred (· ∈ A) := Classical.decPred (· ∈ A)
  let f : ι → Fin D.prog.size := fun i => exitNode D.prog.nodes A (ρ i) D.prog.start
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    obtain ⟨τ, hτ⟩ := hsep i j hne
    let xi : V → Bool := fun v => if v ∈ A then ρ i v else τ v
    let xj : V → Bool := fun v => if v ∈ A then ρ j v else τ v
    have hxi_exit : exitNode D.prog.nodes A xi D.prog.start = f i :=
      exitNode_congr_on D.prog.nodes A (fun a ha => by simp [xi, ha]) D.prog.start
    have hxj_exit : exitNode D.prog.nodes A xj D.prog.start = f j :=
      exitNode_congr_on D.prog.nodes A (fun a ha => by simp [xj, ha]) D.prog.start
    have heq : D.eval xi = D.eval xj := by
      change D.prog.nodes.eval xi D.prog.start = D.prog.nodes.eval xj D.prog.start
      rw [eval_eq_eval_exitNode D.prog.nodes A xi D.prog.start,
        eval_eq_eval_exitNode D.prog.nodes A xj D.prog.start, hxi_exit, hxj_exit, hij]
      refine eval_congr_compl_of_not_branch_mem D A hA (fun b hb => ?_) (f j) ?_
      · simp [xi, xj, hb]
      · exact exitNode_not_branch_mem D.prog.nodes A (ρ j) D.prog.start
    exact hτ heq
  simpa [OBDD.size] using Fintype.card_le_of_injective f hfinj

end FoolingSet

/-! ### Proposition 16 and Single-Clause OBDD Constructions -/

section Constructions

variable {V : Type*}

/-- Build the node-step function for a conjunction of a strictly sorted list of variables `L`. -/
private def conjStep (L : List V) (k : ℕ) (hk : k < L.length + 2) :
    BranchingProgram.Step V Bool (Fin k) :=
  match k with
  | 0 => .sink false
  | 1 => .sink true
  | t + 2 =>
    .branch L[L.length - 1 - t] fun b =>
      if b then ⟨t + 1, by omega⟩ else ⟨0, by omega⟩

private theorem eval_conjNodes (L : List V) (x : V → Bool) :
    ∀ (t : ℕ) (ht : t ≤ L.length),
      (BranchingProgram.Nodes.ofFn (conjStep L)).eval x ⟨t + 1, by omega⟩ = true ↔
        ∀ idx : ℕ, (hidx : L.length - t ≤ idx) → (hidx' : idx < L.length) → x L[idx] = true
  | 0, _ => by
    have hs : conjStep L 1 (by omega) = .sink true := rfl
    rw [BranchingProgram.Nodes.eval_ofFn_sink x (conjStep L) 1 (by omega) hs]
    simp only [Nat.sub_zero, true_iff]
    intro idx h1 h2
    omega
  | t + 1, ht => by
    have hb : conjStep L (t + 2) (by omega) =
        .branch L[L.length - 1 - t] (fun b => if b then ⟨t + 1, by omega⟩ else ⟨0, by omega⟩) :=
      rfl
    rw [BranchingProgram.Nodes.eval_ofFn_branch x (conjStep L) (t + 2) (by omega) hb]
    cases hx : x L[L.length - 1 - t] with
    | false =>
      have hs0 : conjStep L 0 (by omega) = .sink false := rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      change (BranchingProgram.Nodes.ofFn (conjStep L)).eval x ⟨0, by omega⟩ = true ↔ _
      rw [BranchingProgram.Nodes.eval_ofFn_sink x (conjStep L) 0 (by omega) hs0]
      simp only [Bool.false_eq_true, false_iff, not_forall]
      refine ⟨L.length - 1 - t, by omega, by omega, ?_⟩
      simp [hx]
    | true =>
      simp only [↓reduceIte]
      change (BranchingProgram.Nodes.ofFn (conjStep L)).eval x ⟨t + 1, by omega⟩ = true ↔ _
      rw [eval_conjNodes L x t (by omega)]
      constructor
      · intro h idx h1 h2
        rcases eq_or_lt_of_le h1 with rfl | hlt
        · have heq : L.length - (t + 1) = L.length - 1 - t := by omega
          simpa [heq] using hx
        · exact h idx (by omega) h2
      · intro h idx h1 h2
        exact h idx (by omega) h2

private theorem pairwise_lt_sort (π : LinearOrder V) (Y : Finset V) :
    let _ : LinearOrder V := π
    (Y.sort (· ≤ ·)).Pairwise (· < ·) := by
  let _ : LinearOrder V := π
  have hle : (Y.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort Y (· ≤ ·)
  have hne : (Y.sort (· ≤ ·)).Pairwise (· ≠ ·) := Finset.sort_nodup Y (· ≤ ·)
  exact (hle.and hne).imp fun h => lt_of_le_of_ne h.1 h.2

/-- **Proposition 16**: For any finite subset `Y` of Boolean variables and any linear variable
ordering `π`, the conjunction `⋀_{y ∈ Y} y` has a `π`-OBDD of size `Y.card + 2` (in particular
`O(|Y|)`). -/
theorem exists_obdd_conj (π : LinearOrder V) (Y : Finset V) :
    ∃ D : OBDD V, D.order = π ∧ D.size = Y.card + 2 ∧
      ∀ x : V → Bool, D.eval x = true ↔ ∀ y ∈ Y, x y = true := by
  let _ : LinearOrder V := π
  let L : List V := Y.sort (· ≤ ·)
  have hlen : L.length = Y.card := Finset.length_sort (· ≤ ·)
  have hmem : ∀ y, y ∈ L ↔ y ∈ Y := fun y => Finset.mem_sort (· ≤ ·)
  have hpair : L.Pairwise (· < ·) := pairwise_lt_sort π Y
  let P : BranchingProgram V Bool :=
    { nodes := BranchingProgram.Nodes.ofFn (conjStep L)
      start := ⟨L.length + 1, by omega⟩ }
  have hPsize : P.size = L.length + 2 := rfl
  have hisOBDD : IsOBDD π P := by
    intro v i next hv b j next' hv'
    rcases v with ⟨k, hk⟩
    have hk' : k < L.length + 2 := hPsize ▸ hk
    match k with
    | 0 =>
      have hs := nodeStep_ofFn_sink (conjStep L) 0 hk' (b := false) rfl
      rw [hs] at hv
      cases hv
    | 1 =>
      have hs := nodeStep_ofFn_sink (conjStep L) 1 hk' (b := true) rfl
      rw [hs] at hv
      cases hv
    | t + 2 =>
      have hbr := nodeStep_ofFn_branch (conjStep L) (t + 2) hk'
        (i := L[L.length - 1 - t]'(by omega))
        (next := fun b => if b then ⟨t + 1, by omega⟩ else ⟨0, by omega⟩) rfl
      rw [hbr] at hv
      simp only [BranchingProgram.Step.branch.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hv'
        have hs0 := nodeStep_ofFn_sink (conjStep L) 0 (by omega) (b := false) rfl
        change nodeStep _ ⟨0, _⟩ = _ at hv'
        rw [hs0] at hv'
        cases hv'
      | true =>
        simp only [↓reduceIte] at hv'
        cases t with
        | zero =>
          have hs1 := nodeStep_ofFn_sink (conjStep L) 1 (by omega) (b := true) rfl
          change nodeStep _ ⟨1, _⟩ = _ at hv'
          rw [hs1] at hv'
          cases hv'
        | succ t' =>
          have hbr' := nodeStep_ofFn_branch (conjStep L) (t' + 2) (by omega)
            (i := L[L.length - 1 - t']'(by omega))
            (next := fun b => if b then ⟨t' + 1, by omega⟩ else ⟨0, by omega⟩) rfl
          change nodeStep _ ⟨t' + 2, _⟩ = _ at hv'
          rw [hbr'] at hv'
          simp only [BranchingProgram.Step.branch.injEq] at hv'
          obtain ⟨rfl, _⟩ := hv'
          exact List.pairwise_iff_getElem.mp hpair (L.length - 1 - (t' + 1))
            (L.length - 1 - t') (by omega) (by omega) (by omega)
  refine ⟨⟨π, P, hisOBDD⟩, rfl, by simp [OBDD.size, P, hlen], fun x => ?_⟩
  change (BranchingProgram.Nodes.ofFn (conjStep L)).eval x ⟨L.length + 1, by omega⟩ = true ↔ _
  rw [eval_conjNodes L x L.length le_rfl]
  simp only [Nat.sub_self, Nat.zero_le, true_imp_iff]
  constructor
  · intro h y hy
    have hyL : y ∈ L := (hmem y).mpr hy
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hyL
    exact h idx hidx
  · intro h idx hidx
    exact h L[idx] ((hmem _).mp (List.getElem_mem hidx))

/-- Build the node-step function for a clause given a strictly sorted list `L` of its variables and
a polarity map `pol : V → Bool`. -/
private def clauseStep (L : List V) (pol : V → Bool) (k : ℕ) (hk : k < L.length + 2) :
    BranchingProgram.Step V Bool (Fin k) :=
  match k with
  | 0 => .sink false
  | 1 => .sink true
  | t + 2 =>
    .branch L[L.length - 1 - t] fun b =>
      if b == pol L[L.length - 1 - t] then ⟨1, by omega⟩
      else if t = 0 then ⟨0, by omega⟩
      else ⟨t + 1, by omega⟩

private theorem eval_clauseNodes (L : List V) (pol : V → Bool) (x : V → Bool) :
    ∀ (t : ℕ) (ht : t < L.length),
      (BranchingProgram.Nodes.ofFn (clauseStep L pol)).eval x ⟨t + 2, by omega⟩ = true ↔
        ∃ idx : ℕ, L.length - 1 - t ≤ idx ∧ ∃ (hidx : idx < L.length),
          x L[idx] = pol L[idx]
  | 0, ht => by
    have hb : clauseStep L pol 2 (by omega) =
        .branch L[L.length - 1 - 0] (fun b =>
          if b == pol L[L.length - 1 - 0] then ⟨1, by omega⟩ else ⟨0, by omega⟩) := rfl
    rw [BranchingProgram.Nodes.eval_ofFn_branch x (clauseStep L pol) 2 (by omega) hb]
    by_cases heq : x L[L.length - 1 - 0] = pol L[L.length - 1 - 0]
    · simp only [heq, beq_self_eq_true, ↓reduceIte]
      change (BranchingProgram.Nodes.ofFn (clauseStep L pol)).eval x ⟨1, by omega⟩ = true ↔ _
      rw [BranchingProgram.Nodes.eval_ofFn_sink x (clauseStep L pol) 1 (by omega) rfl]
      simp only [true_iff]
      exact ⟨L.length - 1, by omega, by omega, by simpa using heq⟩
    · have hbeq : (x L[L.length - 1 - 0] == pol L[L.length - 1 - 0]) = false :=
        beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      change (BranchingProgram.Nodes.ofFn (clauseStep L pol)).eval x ⟨0, by omega⟩ = true ↔ _
      rw [BranchingProgram.Nodes.eval_ofFn_sink x (clauseStep L pol) 0 (by omega) rfl]
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro idx h1 h2
      have : idx = L.length - 1 - 0 := by omega
      subst this
      exact heq
  | t + 1, ht => by
    have hb : clauseStep L pol (t + 3) (by omega) =
        .branch L[L.length - 1 - (t + 1)] (fun b =>
          if b == pol L[L.length - 1 - (t + 1)] then ⟨1, by omega⟩
          else if t + 1 = 0 then ⟨0, by omega⟩
          else ⟨t + 2, by omega⟩) := rfl
    rw [BranchingProgram.Nodes.eval_ofFn_branch x (clauseStep L pol) (t + 3) (by omega) hb]
    by_cases heq : x L[L.length - 1 - (t + 1)] = pol L[L.length - 1 - (t + 1)]
    · simp only [heq, beq_self_eq_true, ↓reduceIte]
      change (BranchingProgram.Nodes.ofFn (clauseStep L pol)).eval x ⟨1, by omega⟩ = true ↔ _
      rw [BranchingProgram.Nodes.eval_ofFn_sink x (clauseStep L pol) 1 (by omega) rfl]
      simp only [true_iff]
      exact ⟨L.length - 1 - (t + 1), le_rfl, by omega, heq⟩
    · have hbeq : (x L[L.length - 1 - (t + 1)] == pol L[L.length - 1 - (t + 1)]) = false :=
        beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      change (BranchingProgram.Nodes.ofFn (clauseStep L pol)).eval x ⟨t + 2, by omega⟩ = true ↔ _
      rw [eval_clauseNodes L pol x t (by omega)]
      constructor
      · rintro ⟨idx, h1, h2, hval⟩
        exact ⟨idx, by omega, h2, hval⟩
      · rintro ⟨idx, h1, h2, hval⟩
        rcases eq_or_lt_of_le h1 with rfl | hlt
        · exact absurd hval heq
        · exact ⟨idx, by omega, h2, hval⟩

/-- Every clause `C` has a `π`-OBDD of size at most `C.length + 2` for every variable order `π`. -/
theorem exists_obdd_clause (π : LinearOrder V) (C : Clause V) :
    ∃ D : OBDD V, D.order = π ∧ D.size ≤ C.length + 2 ∧
      ∀ x : V → Bool, D.eval x = C.eval x := by
  classical
  by_cases htaut : ∃ v : V, (v, true) ∈ C ∧ (v, false) ∈ C
  · obtain ⟨v, hvt, hvf⟩ := htaut
    refine ⟨OBDD.const π true, rfl, by simp, fun x => ?_⟩
    symm
    rw [OBDD.eval_const, Clause.eval_eq_true_iff]
    cases hx : x v
    · exact ⟨(v, false), hvf, hx⟩
    · exact ⟨(v, true), hvt, hx⟩
  · push Not at htaut
    let _ : LinearOrder V := π
    let Y : Finset V := (C.map Prod.fst).toFinset
    let L : List V := Y.sort (· ≤ ·)
    have hlen : L.length = Y.card := Finset.length_sort (· ≤ ·)
    have hcard_le : Y.card ≤ C.length := by
      calc Y.card ≤ (C.map Prod.fst).length := List.toFinset_card_le _
        _ = C.length := List.length_map ..
    have hmem : ∀ v, v ∈ L ↔ v ∈ Y := fun v => Finset.mem_sort (· ≤ ·)
    have hpair : L.Pairwise (· < ·) := pairwise_lt_sort π Y
    let pol : V → Bool := fun v => decide ((v, true) ∈ C)
    by_cases hL0 : L.length = 0
    · refine ⟨OBDD.const π false, rfl, by simp, fun x => ?_⟩
      symm
      rw [OBDD.eval_const]
      cases hC : C.eval x with
      | false => rfl
      | true =>
        rw [Clause.eval_eq_true_iff] at hC
        obtain ⟨⟨v, b⟩, hvC, _⟩ := hC
        have hvY : v ∈ Y := List.mem_toFinset.mpr (List.mem_map.mpr ⟨(v, b), hvC, rfl⟩)
        have hpos : 0 < Y.card := Finset.card_pos.mpr ⟨v, hvY⟩
        omega
    · let P : BranchingProgram V Bool :=
        { nodes := BranchingProgram.Nodes.ofFn (clauseStep L pol)
          start := ⟨L.length + 1, by omega⟩ }
      have hPsize : P.size = L.length + 2 := rfl
      have hisOBDD : IsOBDD π P := by
        intro v i next hv b j next' hv'
        rcases v with ⟨k, hk⟩
        have hk' : k < L.length + 2 := hPsize ▸ hk
        match k with
        | 0 =>
          have hs := nodeStep_ofFn_sink (clauseStep L pol) 0 hk' (b := false) rfl
          rw [hs] at hv
          cases hv
        | 1 =>
          have hs := nodeStep_ofFn_sink (clauseStep L pol) 1 hk' (b := true) rfl
          rw [hs] at hv
          cases hv
        | t + 2 =>
          have hbr := nodeStep_ofFn_branch (clauseStep L pol) (t + 2) hk'
            (i := L[L.length - 1 - t]'(by omega))
            (next := fun b =>
              if b == pol (L[L.length - 1 - t]'(by omega)) then ⟨1, by omega⟩
              else if t = 0 then ⟨0, by omega⟩
              else ⟨t + 1, by omega⟩) rfl
          rw [hbr] at hv
          simp only [BranchingProgram.Step.branch.injEq] at hv
          obtain ⟨rfl, rfl⟩ := hv
          by_cases hpol : (b == pol (L[L.length - 1 - t]'(by omega))) = true
          · simp only [hpol, ↓reduceIte] at hv'
            have hs1 := nodeStep_ofFn_sink (clauseStep L pol) 1 (by omega) (b := true) rfl
            change nodeStep _ ⟨1, _⟩ = _ at hv'
            rw [hs1] at hv'
            cases hv'
          · simp only [hpol, Bool.false_eq_true, ↓reduceIte] at hv'
            cases t with
            | zero =>
              simp only [↓reduceIte] at hv'
              have hs0 := nodeStep_ofFn_sink (clauseStep L pol) 0 (by omega) (b := false) rfl
              change nodeStep _ ⟨0, _⟩ = _ at hv'
              rw [hs0] at hv'
              cases hv'
            | succ t' =>
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hv'
              have hbr' := nodeStep_ofFn_branch (clauseStep L pol) (t' + 2) (by omega)
                (i := L[L.length - 1 - t']'(by omega))
                (next := fun b =>
                  if b == pol (L[L.length - 1 - t']'(by omega)) then ⟨1, by omega⟩
                  else if t' = 0 then ⟨0, by omega⟩
                  else ⟨t' + 1, by omega⟩) rfl
              change nodeStep _ ⟨t' + 2, _⟩ = _ at hv'
              rw [hbr'] at hv'
              simp only [BranchingProgram.Step.branch.injEq] at hv'
              obtain ⟨rfl, _⟩ := hv'
              exact List.pairwise_iff_getElem.mp hpair (L.length - 1 - (t' + 1))
                (L.length - 1 - t') (by omega) (by omega) (by omega)
      refine ⟨⟨π, P, hisOBDD⟩, rfl, ?_, fun x => ?_⟩
      · change L.length + 2 ≤ C.length + 2
        omega
      · rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff]
        have hidx_eq : (⟨L.length + 1, by omega⟩ : Fin (L.length + 2)) =
            ⟨(L.length - 1) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
        change (BranchingProgram.Nodes.ofFn (clauseStep L pol)).eval x
          ⟨L.length + 1, by omega⟩ = true ↔ _
        rw [hidx_eq, eval_clauseNodes L pol x (L.length - 1) (by omega)]
        constructor
        · rintro ⟨idx, _, hidx, hval⟩
          have hvY : L[idx] ∈ Y := (hmem _).mp (List.getElem_mem hidx)
          have hvC : ∃ b, (L[idx], b) ∈ C := by
            have := List.mem_map.mp (List.mem_toFinset.mp hvY)
            obtain ⟨⟨v, b⟩, hvb, rfl⟩ := this
            exact ⟨b, hvb⟩
          by_cases htrue : (L[idx], true) ∈ C
          · refine ⟨(L[idx], true), htrue, ?_⟩
            simpa [pol, htrue] using hval
          · obtain ⟨b, hb⟩ := hvC
            cases b with
            | true => exact absurd hb htrue
            | false =>
              refine ⟨(L[idx], false), hb, ?_⟩
              simpa [pol, htrue] using hval
        · rintro ⟨⟨v, b⟩, hvb, hxv⟩
          have hvY : v ∈ Y := List.mem_toFinset.mpr (List.mem_map.mpr ⟨(v, b), hvb, rfl⟩)
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ((hmem v).mpr hvY)
          refine ⟨idx, by omega, hidx, ?_⟩
          cases b with
          | true =>
            simpa [pol, hvb] using hxv
          | false =>
            have hnt : (L[idx], true) ∉ C := fun h => htaut L[idx] h hvb
            simpa [pol, hnt] using hxv

end Constructions

end Papers.lipics_mfcs_2023_72
