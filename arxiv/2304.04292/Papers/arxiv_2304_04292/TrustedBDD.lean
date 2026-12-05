module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mate Soos, Randal E. Bryant, "Proof
   Generation for CDCL Solvers Using Gauss-Jordan Elimination", arXiv:2304.04292,
   https://arxiv.org/abs/2304.04292. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04292.BDD
public import Papers.arxiv_2304_04292.ExtProof
import Mathlib.Order.RelClasses

/-!
# Trusted BDDs (`TBDD`): Encoding, Implication/Upgrade, Clause Justification, and Refutation

This module formalizes Bryant's Trusted BDD (`TBDD`) proof-generating architecture as used by
`tbuddy` in Section 2.1 of Mate Soos and Randal E. Bryant, *Proof Generation for CDCL Solvers
Using Gauss-Jordan Elimination* (`arXiv:2304.04292`, `main.tex`, lines 445–476).

Every BDD node is encoded into `ProofState φ` via fresh extension variables and blocked (RAT)
defining clauses (`addSinkDef` / `addIteDef`). The upgrade (`tbddUpgrade`), single-RUP clause
justification (`tbddJustifyClause`), and leaf-zero refutation (`TBDD.refute_of_leafZero`)
operations constructively emit explicit RUP hint sequences verified by
`Cslib.Logic.PL.CNF.propagateHints` (via the reusable hint-chaining primitives
`propagateHints_step` and `propagateHints_done`). Conjunction (`andBDD` and `tbddConjunction`)
lives in the companion module `Papers.arxiv_2304_04292.TBDDConjunction`.

## Main definitions

- `Papers.arxiv_2304_04292.EncodedNodes`: encoding of a `BranchingProgram.Nodes ℕ Bool n` into a
  clause database via fresh extension variables and sink/ITE defining clauses.
- `Papers.arxiv_2304_04292.TBDD`: a trusted BDD pairing an encoded `BranchingProgram ℕ Bool`
  with a verified unit-clause proof `[(extVar start, true)]`.
- `Papers.arxiv_2304_04292.encodeBDD`: bottom-up encoding of any `BranchingProgram ℕ Bool` into
  `ProofState φ`.
- `Papers.arxiv_2304_04292.tbddUpgrade`: upgrades a regular ordered BDD `B₂` to a `TBDD` from a
  trusted ordered BDD `B₁` whenever `B₁ → B₂`, emitting verified RUP implication proofs.
- `Papers.arxiv_2304_04292.tbddJustifyClause`: justifies a falsifying-path clause `C` from a
  `TBDD` in a single RUP step.

## Main results

- `Papers.arxiv_2304_04292.EncodedNodes.eval_extVar`: every model of `db` assigns each node's
  extension variable the exact Boolean value computed by the BDD at that node.
- `Papers.arxiv_2304_04292.TBDD.eval_eq_true_of_sat`: every satisfying assignment of `φ`
  evaluates any `TBDD` of `ProofState φ` to `true`.
- `Papers.arxiv_2304_04292.TBDD.refute_of_leafZero`: a `TBDD` whose root is `.sink false`
  (`Ṫ₀`) yields an explicit verified refutation (`checkExtRefutation φ steps = true`) and proves
  `¬ φ.Satisfiable`.
- `Papers.arxiv_2304_04292.tbddJustifyClause_single_rup`: `tbddJustifyClause` adds exactly one
  `ExtStep.addRup` step.
-/

public section

namespace Papers.arxiv_2304_04292

open Cslib.Logic.PL (Literal Clause CNF)
open Cslib.BranchingPrograms (BranchingProgram)

/-! ### Propagation and BDD Variable-Bound Helpers -/

section Helpers

/-- One unit-propagation step along hint `h` using `db.lookup`. -/
theorem propagateHints_step {db : List (ℕ × Clause ℕ)} {t : List (Literal ℕ)}
    {h : ℕ} {hs : List ℕ} {c : Clause ℕ} {l : Literal ℕ}
    (hc : db.lookup h = some c)
    (hfalse : ∀ m ∈ c, m ≠ l → Std.Sat.Literal.negate m ∈ t)
    (hnext : CNF.propagateHints db (l :: t) hs = true) :
    CNF.propagateHints db t (h :: hs) = true :=
  CNF.propagateWith_cons_of_forall_ne hc hfalse (fun _ _ => hnext)

/-- Final conflict step along hint `h` when all literals of `c` are falsified by trail `t`. -/
theorem propagateHints_done {db : List (ℕ × Clause ℕ)} {t : List (Literal ℕ)}
    {h : ℕ} {hs : List ℕ} {c : Clause ℕ}
    (hc : db.lookup h = some c)
    (hfalse : ∀ m ∈ c, Std.Sat.Literal.negate m ∈ t) :
    CNF.propagateHints db t (h :: hs) = true := by
  simp only [CNF.propagateHints, CNF.propagateWith, hc, Clause.residual_eq_empty_iff.mpr hfalse]

theorem propagateHints_unit {db : List (ℕ × Clause ℕ)} {t : List (Literal ℕ)}
    {id : ℕ} {hs : List ℕ} {a : ℕ} {b : Bool}
    (hc : db.lookup id = some [(a, b)])
    (hnext : CNF.propagateHints db ((a, b) :: t) hs = true) :
    CNF.propagateHints db t (id :: hs) = true :=
  propagateHints_step hc (fun _ hm hne => (hne (List.mem_singleton.mp hm)).elim) hnext

theorem propagateHints_unit_done {db : List (ℕ × Clause ℕ)} {t : List (Literal ℕ)}
    {id : ℕ} {hs : List ℕ} {a : ℕ} {b : Bool}
    (hc : db.lookup id = some [(a, b)]) (hneg : (a, !b) ∈ t) :
    CNF.propagateHints db t (id :: hs) = true :=
  propagateHints_done hc fun _ hm => by
    rw [List.mem_singleton.mp hm]; simpa [Std.Sat.Literal.negate] using hneg

theorem propagateHints_bin {db : List (ℕ × Clause ℕ)} {t : List (Literal ℕ)}
    {id : ℕ} {hs : List ℕ} {a b : ℕ}
    (hc : db.lookup id = some [(a, false), (b, true)]) (ha : (a, true) ∈ t)
    (hnext : CNF.propagateHints db ((b, true) :: t) hs = true) :
    CNF.propagateHints db t (id :: hs) = true :=
  propagateHints_step hc (fun m hm hne => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · simpa [Std.Sat.Literal.negate] using ha
    · exact (hne rfl).elim) hnext

theorem propagateHints_bin_done {db : List (ℕ × Clause ℕ)} {t : List (Literal ℕ)}
    {id : ℕ} {hs : List ℕ} {a b : ℕ}
    (hc : db.lookup id = some [(a, false), (b, true)])
    (ha : (a, true) ∈ t) (hb : (b, false) ∈ t) :
    CNF.propagateHints db t (id :: hs) = true :=
  propagateHints_done hc fun m hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · simpa [Std.Sat.Literal.negate] using ha
    · simpa [Std.Sat.Literal.negate] using hb

theorem propagateHints_tern {db : List (ℕ × Clause ℕ)} {t : List (Literal ℕ)}
    {id : ℕ} {hs : List ℕ} {a b c : ℕ}
    (hc : db.lookup id = some [(a, false), (b, false), (c, true)])
    (ha : (a, true) ∈ t) (hb : (b, true) ∈ t)
    (hnext : CNF.propagateHints db ((c, true) :: t) hs = true) :
    CNF.propagateHints db t (id :: hs) = true :=
  propagateHints_step hc (fun m hm hne => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · simpa [Std.Sat.Literal.negate] using ha
    · simpa [Std.Sat.Literal.negate] using hb
    · exact (hne rfl).elim) hnext

theorem propagateHints_tern_done {db : List (ℕ × Clause ℕ)} {t : List (Literal ℕ)}
    {id : ℕ} {hs : List ℕ} {a b c : ℕ}
    (hc : db.lookup id = some [(a, false), (b, false), (c, true)])
    (ha : (a, true) ∈ t) (hb : (b, true) ∈ t) (hcc : (c, false) ∈ t) :
    CNF.propagateHints db t (id :: hs) = true :=
  propagateHints_done hc fun m hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · simpa [Std.Sat.Literal.negate] using ha
    · simpa [Std.Sat.Literal.negate] using hb
    · simpa [Std.Sat.Literal.negate] using hcc

theorem propagateHints_x3_false {db : List (ℕ × Clause ℕ)} {t : List (Literal ℕ)}
    {id : ℕ} {hs : List ℕ} {x a b : ℕ}
    (hc : db.lookup id = some [(x, false), (a, false), (b, true)])
    (ha : (a, true) ∈ t) (hb : (b, false) ∈ t)
    (hnext : CNF.propagateHints db ((x, false) :: t) hs = true) :
    CNF.propagateHints db t (id :: hs) = true :=
  propagateHints_step hc (fun m hm hne => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact (hne rfl).elim
    · simpa [Std.Sat.Literal.negate] using ha
    · simpa [Std.Sat.Literal.negate] using hb) hnext

theorem propagateHints_x4_false {db : List (ℕ × Clause ℕ)} {t : List (Literal ℕ)}
    {id : ℕ} {hs : List ℕ} {x a b c : ℕ}
    (hc : db.lookup id = some [(x, false), (a, false), (b, false), (c, true)])
    (ha : (a, true) ∈ t) (hb : (b, true) ∈ t) (hcc : (c, false) ∈ t)
    (hnext : CNF.propagateHints db ((x, false) :: t) hs = true) :
    CNF.propagateHints db t (id :: hs) = true :=
  propagateHints_step hc (fun m hm hne => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · simpa [Std.Sat.Literal.negate] using ha
    · simpa [Std.Sat.Literal.negate] using hb
    · simpa [Std.Sat.Literal.negate] using hcc) hnext

theorem propagateHints_iteHL {db : List (ℕ × Clause ℕ)} {t : List (Literal ℕ)}
    {id : ℕ} {hs : List ℕ} {x h z : ℕ}
    (hc : db.lookup id = some (iteDefHL x h z))
    (hx : (x, true) ∈ t) (hz : (z, true) ∈ t)
    (hnext : CNF.propagateHints db ((h, true) :: t) hs = true) :
    CNF.propagateHints db t (id :: hs) = true :=
  propagateHints_step hc (fun m hm hne => by
    rcases mem_iteDefHL_iff.mp hm with rfl | rfl | rfl
    · simpa [Std.Sat.Literal.negate] using hx
    · exact (hne rfl).elim
    · simpa [Std.Sat.Literal.negate] using hz) hnext

theorem propagateHints_iteLL {db : List (ℕ × Clause ℕ)} {t : List (Literal ℕ)}
    {id : ℕ} {hs : List ℕ} {x ℓ z : ℕ}
    (hc : db.lookup id = some (iteDefLL x ℓ z))
    (hx : (x, false) ∈ t) (hz : (z, true) ∈ t)
    (hnext : CNF.propagateHints db ((ℓ, true) :: t) hs = true) :
    CNF.propagateHints db t (id :: hs) = true :=
  propagateHints_step hc (fun m hm hne => by
    rcases mem_iteDefLL_iff.mp hm with rfl | rfl | rfl
    · simpa [Std.Sat.Literal.negate] using hx
    · exact (hne rfl).elim
    · simpa [Std.Sat.Literal.negate] using hz) hnext

theorem propagateHints_iteHH_done {db : List (ℕ × Clause ℕ)} {t : List (Literal ℕ)}
    {id : ℕ} {hs : List ℕ} {x h z : ℕ}
    (hc : db.lookup id = some (iteDefHH x h z))
    (hx : (x, true) ∈ t) (hh : (h, true) ∈ t) (hz : (z, false) ∈ t) :
    CNF.propagateHints db t (id :: hs) = true :=
  propagateHints_done hc fun m hm => by
    rcases mem_iteDefHH_iff.mp hm with rfl | rfl | rfl
    · simpa [Std.Sat.Literal.negate] using hx
    · simpa [Std.Sat.Literal.negate] using hh
    · simpa [Std.Sat.Literal.negate] using hz

theorem propagateHints_iteLH_done {db : List (ℕ × Clause ℕ)} {t : List (Literal ℕ)}
    {id : ℕ} {hs : List ℕ} {x ℓ z : ℕ}
    (hc : db.lookup id = some (iteDefLH x ℓ z))
    (hx : (x, false) ∈ t) (hℓ : (ℓ, true) ∈ t) (hz : (z, false) ∈ t) :
    CNF.propagateHints db t (id :: hs) = true :=
  propagateHints_done hc fun m hm => by
    rcases mem_iteDefLH_iff.mp hm with rfl | rfl | rfl
    · simpa [Std.Sat.Literal.negate] using hx
    · simpa [Std.Sat.Literal.negate] using hℓ
    · simpa [Std.Sat.Literal.negate] using hz

/-- Every branch node of `P` queries a variable strictly less than `N`. -/
def BDDNodesVarsLt {n : ℕ} (P : BranchingProgram.Nodes ℕ Bool n) (N : ℕ) : Prop :=
  ∀ (v : Fin n) (x : ℕ) (next : Bool → Fin n), bddGetStep P v = .branch x next → x < N

/-- Every branch node of `B` queries a variable strictly less than `N`. -/
def BDDVarsLt (B : BranchingProgram ℕ Bool) (N : ℕ) : Prop :=
  BDDNodesVarsLt B.nodes N

theorem bddVarsLt_iff (B : BranchingProgram ℕ Bool) (N : ℕ) :
    BDDVarsLt B N ↔
      ∀ (v : Fin B.size) (x : ℕ) (next : Bool → Fin B.size),
        bddGetStep B.nodes v = .branch x next → x < N := by rfl

theorem BDDVarsLt.lt {B : BranchingProgram ℕ Bool} {N : ℕ} (h : BDDVarsLt B N)
    {v : Fin B.size} {x : ℕ} {next : Bool → Fin B.size}
    (hv : bddGetStep B.nodes v = .branch x next) : x < N :=
  h v x next hv

theorem BDDNodesVarsLt.mono {n : ℕ} {P : BranchingProgram.Nodes ℕ Bool n} {M N : ℕ}
    (h : BDDNodesVarsLt P M) (hle : M ≤ N) : BDDNodesVarsLt P N :=
  fun v x next hv => lt_of_lt_of_le (h v x next hv) hle

theorem BDDVarsLt.mono {B : BranchingProgram ℕ Bool} {M N : ℕ}
    (h : BDDVarsLt B M) (hle : M ≤ N) : BDDVarsLt B N :=
  BDDNodesVarsLt.mono h hle

/-- Evaluation of a BDD whose variables are `< N` depends only on the values of `σ` below `N`. -/
theorem eval_congr_of_varsLt {n : ℕ} {P : BranchingProgram.Nodes ℕ Bool n} {N : ℕ}
    (hvars : BDDNodesVarsLt P N) {σ₁ σ₂ : ℕ → Bool} (hagree : ∀ v < N, σ₁ v = σ₂ v) :
    ∀ v : Fin n, P.eval σ₁ v = P.eval σ₂ v := by
  have haux : ∀ (m : ℕ) (v : Fin n), v.1 = m → P.eval σ₁ v = P.eval σ₂ v := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro v hvm
      rcases hs : bddGetStep P v with b | ⟨x, next⟩
      · rw [eval_of_bddGetStep_sink P v σ₁ hs, eval_of_bddGetStep_sink P v σ₂ hs]
      · have hx : x < N := hvars v x next hs
        rw [eval_of_bddGetStep_branch P v σ₁ hs, eval_of_bddGetStep_branch P v σ₂ hs,
          hagree x hx]
        have hlt : (next (σ₂ x)).1 < m := hvm ▸ bddGetStep_lt P v hs (σ₂ x)
        exact ih (next (σ₂ x)).1 hlt (next (σ₂ x)) rfl
  exact fun v => haux v.1 v rfl

theorem stepMapNode_comp {V : Type*} {a b c : ℕ} (f : Fin b → Fin c) (g : Fin a → Fin b)
    (s : BranchingProgram.Step V Bool (Fin a)) :
    stepMapNode f (stepMapNode g s) = stepMapNode (f ∘ g) s := by
  cases s with
  | sink b => simp only [stepMapNode_sink]
  | branch i next => simp only [stepMapNode_branch]; rfl

/-- Build a `BranchingProgram.Nodes` from a topologically ordered step table. -/
def nodesOfSteps {V : Type*} {N : ℕ}
    (f : (i : Fin N) → BranchingProgram.Step V Bool (Fin i.1)) :
    (k : ℕ) → k ≤ N → BranchingProgram.Nodes V Bool k
  | 0, _ => .empty
  | k + 1, hk => (nodesOfSteps f k (Nat.le_of_succ_le hk)).node (f ⟨k, hk⟩)

theorem bddGetStep_nodesOfSteps {V : Type*} {N : ℕ}
    (f : (i : Fin N) → BranchingProgram.Step V Bool (Fin i.1)) :
    ∀ (k : ℕ) (hk : k ≤ N) (v : Fin k),
      bddGetStep (nodesOfSteps f k hk) v =
        stepMapNode (Fin.castLE (le_of_lt v.isLt)) (f ⟨v.1, lt_of_lt_of_le v.isLt hk⟩) := by
  intro k
  induction k with
  | zero => intro _ v; exact v.elim0
  | succ k ih =>
    intro hk v
    induction v using Fin.lastCases with
    | last =>
      simp only [nodesOfSteps, bddGetStep_node_last, Fin.val_last]
      rfl
    | cast u =>
      simp only [nodesOfSteps, bddGetStep_node_castSucc, Fin.val_castSucc]
      rw [ih (Nat.le_of_succ_le hk) u, stepMapNode_comp]
      rfl

/-- Result of deriving clause `c` in a monotone extension of `st`. -/
structure ClauseDeriv {φ : CNF ℕ} (st : ProofState φ) (c : Clause ℕ) where
  /-- Resulting proof state containing `c`. -/
  state : ProofState φ
  /-- Clause ID of `c` in `state.db`. -/
  clauseId : ℕ
  /-- `state` monotonically extends `st`. -/
  extends_st : st.Extends state
  /-- `clauseId` resolves to `c` in `state.db`. -/
  lookup_eq : state.db.lookup clauseId = some c

end Helpers

/-! ### Encoding BDDs and Trusted BDDs (`TBDD`) (`main.tex:445-458`) -/

section EncodedAndTBDD

/-- An encoding of every node of `P : BranchingProgram.Nodes ℕ Bool n` into a clause database `db`
via extension variables and verified sink / ITE defining clauses (`main.tex:325-331, 450-455`). -/
structure EncodedNodes (db : List (ℕ × Clause ℕ)) {n : ℕ}
    (P : BranchingProgram.Nodes ℕ Bool n) where
  /-- Extension variable assigned to each node of `P`. -/
  extVar : Fin n → ℕ
  /-- Clause ID of the unit defining clause when the node is a sink. -/
  sinkDefId : Fin n → ℕ
  /-- Clause ID of `iteDefHH` when the node is a branch. -/
  iteIdHH : Fin n → ℕ
  /-- Clause ID of `iteDefLH` when the node is a branch. -/
  iteIdLH : Fin n → ℕ
  /-- Clause ID of `iteDefHL` when the node is a branch. -/
  iteIdHL : Fin n → ℕ
  /-- Clause ID of `iteDefLL` when the node is a branch. -/
  iteIdLL : Fin n → ℕ
  /-- Sink nodes have their defining unit clause `[(extVar v, b)]` in `db`. -/
  sink_lookup : ∀ v b, bddGetStep P v = .sink b →
    db.lookup (sinkDefId v) = some [(extVar v, b)]
  /-- Branch nodes have all four ITE defining clauses in `db`. -/
  ite_lookup : ∀ v x next, bddGetStep P v = .branch x next →
    db.lookup (iteIdHH v) = some (iteDefHH x (extVar (next true)) (extVar v)) ∧
    db.lookup (iteIdLH v) = some (iteDefLH x (extVar (next false)) (extVar v)) ∧
    db.lookup (iteIdHL v) = some (iteDefHL x (extVar (next true)) (extVar v)) ∧
    db.lookup (iteIdLL v) = some (iteDefLL x (extVar (next false)) (extVar v))

/-- Transport an `EncodedNodes` witness along any lookup-preserving extension of `db`. -/
def EncodedNodes.weaken {db₁ db₂ : List (ℕ × Clause ℕ)} {n : ℕ}
    {P : BranchingProgram.Nodes ℕ Bool n} (enc : EncodedNodes db₁ P)
    (hmono : ∀ id c, db₁.lookup id = some c → db₂.lookup id = some c) :
    EncodedNodes db₂ P where
  extVar := enc.extVar
  sinkDefId := enc.sinkDefId
  iteIdHH := enc.iteIdHH
  iteIdLH := enc.iteIdLH
  iteIdHL := enc.iteIdHL
  iteIdLL := enc.iteIdLL
  sink_lookup := fun v b hv => hmono _ _ (enc.sink_lookup v b hv)
  ite_lookup := fun v x next hv => by
    obtain ⟨h1, h2, h3, h4⟩ := enc.ite_lookup v x next hv
    exact ⟨hmono _ _ h1, hmono _ _ h2, hmono _ _ h3, hmono _ _ h4⟩

@[simp] theorem EncodedNodes.extVar_weaken {db₁ db₂ : List (ℕ × Clause ℕ)} {n : ℕ}
    {P : BranchingProgram.Nodes ℕ Bool n} (enc : EncodedNodes db₁ P)
    (hmono : ∀ id c, db₁.lookup id = some c → db₂.lookup id = some c) :
    (enc.weaken hmono).extVar = enc.extVar := by rfl

private theorem eval_of_lookup {db : List (ℕ × Clause ℕ)} {σ : ℕ → Bool}
    (hdb : ∀ e ∈ db, e.2.eval σ = true) {id : ℕ} {c : Clause ℕ}
    (hlook : db.lookup id = some c) : c.eval σ = true := by
  obtain ⟨l₁, l₂, hl, _⟩ := List.lookup_eq_some_iff.mp hlook
  exact hdb (id, c) (by simp [hl])

/-- **Semantic fidelity of BDD extension variables**: in any model `σ` of `db`, every node's
extension variable equals the Boolean function computed by `P` at that node. -/
theorem EncodedNodes.eval_extVar {db : List (ℕ × Clause ℕ)} {n : ℕ}
    {P : BranchingProgram.Nodes ℕ Bool n} (enc : EncodedNodes db P)
    {σ : ℕ → Bool} (hdb : ∀ e ∈ db, e.2.eval σ = true) :
    ∀ v : Fin n, σ (enc.extVar v) = P.eval σ v := by
  have haux : ∀ (m : ℕ) (v : Fin n), v.1 = m → σ (enc.extVar v) = P.eval σ v := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro v hvm
      rcases hs : bddGetStep P v with b | ⟨x, next⟩
      · rw [eval_of_bddGetStep_sink P v σ hs]
        have hev := eval_of_lookup hdb (enc.sink_lookup v b hs)
        simpa [Clause.eval_cons, Clause.eval_nil] using hev
      · obtain ⟨h1, h2, h3, h4⟩ := enc.ite_lookup v x next hs
        have hite := (eval_iteDef_iff σ x (enc.extVar (next true)) (enc.extVar (next false))
          (enc.extVar v)).mp
          ⟨eval_of_lookup hdb h1, eval_of_lookup hdb h2,
           eval_of_lookup hdb h3, eval_of_lookup hdb h4⟩
        have hH := ih (next true).1 (hvm ▸ bddGetStep_lt P v hs true) (next true) rfl
        have hL := ih (next false).1 (hvm ▸ bddGetStep_lt P v hs false) (next false) rfl
        rw [eval_of_bddGetStep_branch P v σ hs, hite]
        cases σ x <;> simpa using (by assumption)
  exact fun v => haux v.1 v rfl

/-- Result of encoding `P` into a monotone extension of `st`. -/
structure EncodeNodesResult {φ : CNF ℕ} (st : ProofState φ) {n : ℕ}
    (P : BranchingProgram.Nodes ℕ Bool n) where
  /-- Updated proof state containing all defining clauses of `P`. -/
  state : ProofState φ
  /-- Verified encoding of `P` in `state.db`. -/
  enc : EncodedNodes state.db P
  /-- `state` monotonically extends `st`. -/
  extends_st : st.Extends state
  /-- Every node's extension variable is strictly less than `state.nextVar`. -/
  extVar_lt : ∀ v : Fin n, enc.extVar v < state.nextVar

/-- Bottom-up encoding of a `BranchingProgram.Nodes` into `ProofState φ`. -/
def encodeBDDNodes {φ : CNF ℕ} :
    {n : ℕ} → (P : BranchingProgram.Nodes ℕ Bool n) →
    (st : ProofState φ) → BDDNodesVarsLt P st.nextVar → EncodeNodesResult st P
  | 0, .empty, st, _ =>
    { state := st
      enc :=
        { extVar := fun v => v.elim0
          sinkDefId := fun v => v.elim0
          iteIdHH := fun v => v.elim0
          iteIdLH := fun v => v.elim0
          iteIdHL := fun v => v.elim0
          iteIdLL := fun v => v.elim0
          sink_lookup := fun v => v.elim0
          ite_lookup := fun v => v.elim0 }
      extends_st := ProofState.Extends.refl st
      extVar_lt := fun v => v.elim0 }
  | k + 1, .node P step, st, hvars =>
    have hvarsP : BDDNodesVarsLt P st.nextVar := fun u x next hu => by
      have hcast : bddGetStep (P.node step) u.castSucc =
          .branch x (Fin.castSucc ∘ next) := by
        rw [bddGetStep_node_castSucc, hu, stepMapNode_branch]
      exact hvars u.castSucc x _ hcast
    let resP := encodeBDDNodes P st hvarsP
    let st₁ := resP.state
    let encP := resP.enc
    match step, hvars with
    | .sink b, _ =>
      let st₂ := st₁.addSinkDef b
      let hext₁₂ := st₁.extends_addSinkDef b
      let encP₂ := encP.weaken hext₁₂.lookup_mono
      { state := st₂
        enc :=
          { extVar := Fin.lastCases st₁.nextVar encP₂.extVar
            sinkDefId := Fin.lastCases st₁.nextId encP₂.sinkDefId
            iteIdHH := Fin.lastCases 0 encP₂.iteIdHH
            iteIdLH := Fin.lastCases 0 encP₂.iteIdLH
            iteIdHL := Fin.lastCases 0 encP₂.iteIdHL
            iteIdLL := Fin.lastCases 0 encP₂.iteIdLL
            sink_lookup := fun v b' hv => by
              induction v using Fin.lastCases with
              | last =>
                rw [bddGetStep_node_last, stepMapNode_sink] at hv
                cases hv
                simpa using st₁.lookup_addSinkDef b
              | cast u =>
                rw [bddGetStep_node_castSucc] at hv
                rcases hu : bddGetStep P u with c | ⟨_, _⟩
                · rw [hu, stepMapNode_sink] at hv
                  cases hv
                  simpa using encP₂.sink_lookup u b' hu
                · rw [hu, stepMapNode_branch] at hv
                  cases hv
            ite_lookup := fun v x next hv => by
              induction v using Fin.lastCases with
              | last =>
                rw [bddGetStep_node_last, stepMapNode_sink] at hv
                cases hv
              | cast u =>
                rw [bddGetStep_node_castSucc] at hv
                rcases hu : bddGetStep P u with _ | ⟨x₀, next₀⟩
                · rw [hu, stepMapNode_sink] at hv
                  cases hv
                · rw [hu, stepMapNode_branch] at hv
                  cases hv
                  simpa using encP₂.ite_lookup u x next₀ hu }
        extends_st := resP.extends_st.trans hext₁₂
        extVar_lt := fun v => by
          induction v using Fin.lastCases with
          | last =>
            simp only [Fin.lastCases_last, st₂, ProofState.nextVar_addSinkDef]
            exact Nat.lt_succ_self st₁.nextVar
          | cast u =>
            simp only [Fin.lastCases_castSucc, st₂, ProofState.nextVar_addSinkDef]
            exact Nat.lt_succ_of_lt (resP.extVar_lt u) }
    | .branch x next, hvars =>
      have hx : x < st₁.nextVar := by
        have hlast : bddGetStep (P.node (.branch x next)) (Fin.last k) =
            .branch x (Fin.castSucc ∘ next) := by
          rw [bddGetStep_node_last, stepMapNode_branch]
        exact lt_of_lt_of_le (hvars (Fin.last k) x _ hlast) resP.extends_st.nextVar_le
      let st₂ := st₁.addIteDef x (encP.extVar (next true)) (encP.extVar (next false))
        hx (resP.extVar_lt (next true)) (resP.extVar_lt (next false))
      let hext₁₂ := st₁.extends_addIteDef x (encP.extVar (next true)) (encP.extVar (next false))
        hx (resP.extVar_lt (next true)) (resP.extVar_lt (next false))
      let encP₂ := encP.weaken hext₁₂.lookup_mono
      { state := st₂
        enc :=
          { extVar := Fin.lastCases st₁.nextVar encP₂.extVar
            sinkDefId := Fin.lastCases 0 encP₂.sinkDefId
            iteIdHH := Fin.lastCases st₁.nextId encP₂.iteIdHH
            iteIdLH := Fin.lastCases (st₁.nextId + 1) encP₂.iteIdLH
            iteIdHL := Fin.lastCases (st₁.nextId + 2) encP₂.iteIdHL
            iteIdLL := Fin.lastCases (st₁.nextId + 3) encP₂.iteIdLL
            sink_lookup := fun v b' hv => by
              induction v using Fin.lastCases with
              | last =>
                rw [bddGetStep_node_last, stepMapNode_branch] at hv
                cases hv
              | cast u =>
                rw [bddGetStep_node_castSucc] at hv
                rcases hu : bddGetStep P u with c | ⟨_, _⟩
                · rw [hu, stepMapNode_sink] at hv
                  cases hv
                  simpa using encP₂.sink_lookup u b' hu
                · rw [hu, stepMapNode_branch] at hv
                  cases hv
            ite_lookup := fun v x' next' hv => by
              induction v using Fin.lastCases with
              | last =>
                rw [bddGetStep_node_last, stepMapNode_branch] at hv
                cases hv
                simpa [st₂, encP₂, EncodedNodes.extVar_weaken] using
                  st₁.lookup_addIteDef x (encP.extVar (next true)) (encP.extVar (next false))
                    hx (resP.extVar_lt (next true)) (resP.extVar_lt (next false))
              | cast u =>
                rw [bddGetStep_node_castSucc] at hv
                rcases hu : bddGetStep P u with _ | ⟨x₀, next₀⟩
                · rw [hu, stepMapNode_sink] at hv
                  cases hv
                · rw [hu, stepMapNode_branch] at hv
                  cases hv
                  simpa using encP₂.ite_lookup u x' next₀ hu }
        extends_st := resP.extends_st.trans hext₁₂
        extVar_lt := fun v => by
          induction v using Fin.lastCases with
          | last =>
            simp only [Fin.lastCases_last, st₂, ProofState.nextVar_addIteDef]
            exact Nat.lt_succ_self st₁.nextVar
          | cast u =>
            simp only [Fin.lastCases_castSucc, st₂, ProofState.nextVar_addIteDef]
            exact Nat.lt_succ_of_lt (resP.extVar_lt u) }

/-- Encode a complete `BranchingProgram ℕ Bool` into `ProofState φ`. -/
def encodeBDD {φ : CNF ℕ} (st : ProofState φ) (B : BranchingProgram ℕ Bool)
    (hvars : BDDVarsLt B st.nextVar) : EncodeNodesResult st B.nodes :=
  encodeBDDNodes B.nodes st hvars

/-- A **Trusted BDD (`TBDD`)** (`main.tex:447-458`): an encoded BDD `B` together with a clause ID
proving the root unit clause `[(enc.extVar B.start, true)]` in `db`. -/
structure TBDD (db : List (ℕ × Clause ℕ)) (B : BranchingProgram ℕ Bool) where
  /-- Verified node encoding of `B` in `db`. -/
  enc : EncodedNodes db B.nodes
  /-- Clause ID of the root unit clause `[(enc.extVar B.start, true)]`. -/
  unitId : ℕ
  /-- The root unit clause is active at `unitId` in `db`. -/
  unit_lookup : db.lookup unitId = some [(enc.extVar B.start, true)]

/-- Transport a `TBDD` across a lookup-preserving extension of `db`. -/
def TBDD.weaken {db₁ db₂ : List (ℕ × Clause ℕ)} {B : BranchingProgram ℕ Bool}
    (U : TBDD db₁ B) (hmono : ∀ id c, db₁.lookup id = some c → db₂.lookup id = some c) :
    TBDD db₂ B where
  enc := U.enc.weaken hmono
  unitId := U.unitId
  unit_lookup := hmono _ _ U.unit_lookup

/-- Result of constructing a `TBDD` for `B` in a monotone extension of `st`. -/
structure TBDDResult {φ : CNF ℕ} (st : ProofState φ) (B : BranchingProgram ℕ Bool) where
  /-- Resulting proof state. -/
  state : ProofState φ
  /-- Verified `TBDD` for `B` in `state.db`. -/
  tbdd : TBDD state.db B
  /-- `state` monotonically extends `st`. -/
  extends_st : st.Extends state
  /-- Every node's extension variable is strictly less than `state.nextVar`. -/
  extVar_lt : ∀ v : Fin B.size, tbdd.enc.extVar v < state.nextVar

/-- **Soundness of Trusted BDDs** (`main.tex:448-455`): every assignment satisfying `φ` evaluates
any `TBDD` (over variables `< st.initBound`) in `ProofState φ` to `true`. -/
theorem TBDD.eval_eq_true_of_sat {φ : CNF ℕ} {st : ProofState φ} {B : BranchingProgram ℕ Bool}
    (U : TBDD st.db B) (hvars : BDDVarsLt B st.initBound) {σ₀ : ℕ → Bool}
    (hσ₀ : φ.eval σ₀ = true) : B.eval σ₀ = true := by
  obtain ⟨σ, hdb, hagree⟩ := st.model_extends hσ₀
  have hunit := eval_of_lookup hdb U.unit_lookup
  have hroot : σ (U.enc.extVar B.start) = true := by
    simpa [Clause.eval_cons, Clause.eval_nil] using hunit
  have heval : B.nodes.eval σ B.start = true := by
    rw [← U.enc.eval_extVar hdb B.start, hroot]
  have hcongr := eval_congr_of_varsLt hvars hagree B.start
  simpa [BranchingProgram.eval, hcongr] using heval

/-- **Leaf-zero refutation (`Ṫ₀` yields empty clause)** (`main.tex:455-458`): if a `TBDD` has
root node `.sink false`, a two-hint `addEmpty` step closes `st` into a verified refutation of `φ`,
proving `¬ φ.Satisfiable`. -/
theorem TBDD.refute_of_leafZero {φ : CNF ℕ} {st : ProofState φ} {B : BranchingProgram ℕ Bool}
    (U : TBDD st.db B) (hzero : bddGetStep B.nodes B.start = .sink false) :
    let hints := [U.unitId, U.enc.sinkDefId B.start]
    checkExtRefutation φ (st.steps ++ [.addEmpty st.nextId hints]) = true ∧ ¬ φ.Satisfiable := by
  have hempty : CNF.propagateHints st.db [] [U.unitId, U.enc.sinkDefId B.start] = true :=
    propagateHints_unit U.unit_lookup <|
      propagateHints_unit_done (U.enc.sink_lookup B.start false hzero) (by simp)
  exact st.closeEmpty [U.unitId, U.enc.sinkDefId B.start] hempty

/-- The constant-true trusted BDD `Ṫ₁` (`BranchingProgram.const ℕ Bool true`). -/
def tbddTrue {φ : CNF ℕ} (st : ProofState φ) :
    TBDDResult st (BranchingProgram.const ℕ Bool true) :=
  have hvars : BDDVarsLt (BranchingProgram.const ℕ Bool true) st.nextVar := by
    intro v x next hv
    have hv0 : v = Fin.last 0 := Fin.ext (by
      have hlt : v.1 < 1 := v.isLt
      simp only [Fin.val_last]
      omega)
    rw [hv0] at hv
    dsimp only [BranchingProgram.const] at hv
    rw [bddGetStep_node_last, stepMapNode_sink] at hv
    cases hv
  let res := encodeBDD st (BranchingProgram.const ℕ Bool true) hvars
  have hsink : bddGetStep (BranchingProgram.const ℕ Bool true).nodes
      (BranchingProgram.const ℕ Bool true).start = .sink true := by
    have hv0 : (BranchingProgram.const ℕ Bool true).start = Fin.last 0 := Fin.ext rfl
    rw [hv0]
    dsimp only [BranchingProgram.const]
    rw [bddGetStep_node_last, stepMapNode_sink]
  { state := res.state
    tbdd :=
      { enc := res.enc
        unitId := res.enc.sinkDefId (BranchingProgram.const ℕ Bool true).start
        unit_lookup := res.enc.sink_lookup _ true hsink }
    extends_st := res.extends_st
    extVar_lt := res.extVar_lt }

end EncodedAndTBDD

/-! ### Constructive Implication Prover and `TBDD` Upgrade (`main.tex:467-470`) -/

section ImplicationAndUpgrade

private def resolveImpLeft {φ : CNF ℕ} {st : ProofState φ}
    {m n : ℕ} {P : BranchingProgram.Nodes ℕ Bool m} {Q : BranchingProgram.Nodes ℕ Bool n}
    (U : EncodedNodes st.db P) (V : EncodedNodes st.db Q)
    (u : Fin m) (v : Fin n) {x : ℕ} {nu : Bool → Fin m}
    (hu : bddGetStep P u = .branch x nu)
    (hx : x < st.nextVar) (hzu : U.extVar u < st.nextVar) (hzv : V.extVar v < st.nextVar)
    {idH idL : ℕ}
    (hidH : st.db.lookup idH = some [(U.extVar (nu true), false), (V.extVar v, true)])
    (hidL : st.db.lookup idL = some [(U.extVar (nu false), false), (V.extVar v, true)]) :
    ClauseDeriv st [(U.extVar u, false), (V.extVar v, true)] :=
  let cH : Clause ℕ := [(x, false), (U.extVar u, false), (V.extVar v, true)]
  have hite := U.ite_lookup u x nu hu
  have hpropH : CNF.propagateHints st.db (cH.map Std.Sat.Literal.negate) [U.iteIdHL u, idH] =
      true :=
    propagateHints_iteHL hite.2.2.1 (by simp [cH, Std.Sat.Literal.negate])
      (by simp [cH, Std.Sat.Literal.negate]) <|
      propagateHints_bin_done hidH (by simp) (by simp [cH, Std.Sat.Literal.negate])
  have hvarsH : ∀ l ∈ cH, l.1 < st.nextVar := by
    intro l hl; simp only [cH, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> assumption
  let st₁ := st.addRup cH [U.iteIdHL u, idH] hpropH hvarsH
  let hext₁ := st.extends_addRup cH [U.iteIdHL u, idH] hpropH hvarsH
  let cRes : Clause ℕ := [(U.extVar u, false), (V.extVar v, true)]
  have hpropR : CNF.propagateHints st₁.db (cRes.map Std.Sat.Literal.negate)
      [st.nextId, U.iteIdLL u, idL] = true :=
    propagateHints_x3_false (st.lookup_addRup cH _ hpropH hvarsH)
      (by simp [cRes, Std.Sat.Literal.negate]) (by simp [cRes, Std.Sat.Literal.negate]) <|
    propagateHints_iteLL (hext₁.lookup_mono _ _ hite.2.2.2) (by simp)
      (by simp [cRes, Std.Sat.Literal.negate]) <|
    propagateHints_bin_done (hext₁.lookup_mono _ _ hidL) (by simp)
      (by simp [cRes, Std.Sat.Literal.negate])
  have hvarsR : ∀ l ∈ cRes, l.1 < st₁.nextVar := by
    intro l hl; simp only [cRes, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simpa [st₁]
  { state := st₁.addRup cRes [st.nextId, U.iteIdLL u, idL] hpropR hvarsR
    clauseId := st₁.nextId
    extends_st := hext₁.trans (st₁.extends_addRup cRes _ hpropR hvarsR)
    lookup_eq := st₁.lookup_addRup cRes _ hpropR hvarsR }

private def resolveImpRight {φ : CNF ℕ} {st : ProofState φ}
    {m n : ℕ} {P : BranchingProgram.Nodes ℕ Bool m} {Q : BranchingProgram.Nodes ℕ Bool n}
    (U : EncodedNodes st.db P) (V : EncodedNodes st.db Q)
    (u : Fin m) (v : Fin n) {y : ℕ} {nv : Bool → Fin n}
    (hv : bddGetStep Q v = .branch y nv)
    (hy : y < st.nextVar) (hzu : U.extVar u < st.nextVar) (hzv : V.extVar v < st.nextVar)
    {idH idL : ℕ}
    (hidH : st.db.lookup idH = some [(U.extVar u, false), (V.extVar (nv true), true)])
    (hidL : st.db.lookup idL = some [(U.extVar u, false), (V.extVar (nv false), true)]) :
    ClauseDeriv st [(U.extVar u, false), (V.extVar v, true)] :=
  let cH : Clause ℕ := [(y, false), (U.extVar u, false), (V.extVar v, true)]
  have hite := V.ite_lookup v y nv hv
  have hpropH : CNF.propagateHints st.db (cH.map Std.Sat.Literal.negate) [idH, V.iteIdHH v] =
      true :=
    propagateHints_bin hidH (by simp [cH, Std.Sat.Literal.negate]) <|
      propagateHints_iteHH_done hite.1 (by simp [cH, Std.Sat.Literal.negate]) (by simp)
        (by simp [cH, Std.Sat.Literal.negate])
  have hvarsH : ∀ l ∈ cH, l.1 < st.nextVar := by
    intro l hl; simp only [cH, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> assumption
  let st₁ := st.addRup cH [idH, V.iteIdHH v] hpropH hvarsH
  let hext₁ := st.extends_addRup cH [idH, V.iteIdHH v] hpropH hvarsH
  let cRes : Clause ℕ := [(U.extVar u, false), (V.extVar v, true)]
  have hpropR : CNF.propagateHints st₁.db (cRes.map Std.Sat.Literal.negate)
      [st.nextId, idL, V.iteIdLH v] = true :=
    propagateHints_x3_false (st.lookup_addRup cH _ hpropH hvarsH)
      (by simp [cRes, Std.Sat.Literal.negate]) (by simp [cRes, Std.Sat.Literal.negate]) <|
    propagateHints_bin (hext₁.lookup_mono _ _ hidL) (by simp [cRes, Std.Sat.Literal.negate]) <|
    propagateHints_iteLH_done (hext₁.lookup_mono _ _ hite.2.1) (by simp) (by simp)
      (by simp [cRes, Std.Sat.Literal.negate])
  have hvarsR : ∀ l ∈ cRes, l.1 < st₁.nextVar := by
    intro l hl; simp only [cRes, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simpa [st₁]
  { state := st₁.addRup cRes [st.nextId, idL, V.iteIdLH v] hpropR hvarsR
    clauseId := st₁.nextId
    extends_st := hext₁.trans (st₁.extends_addRup cRes _ hpropR hvarsR)
    lookup_eq := st₁.lookup_addRup cRes _ hpropR hvarsR }

private def resolveImpBoth {φ : CNF ℕ} {st : ProofState φ}
    {m n : ℕ} {P : BranchingProgram.Nodes ℕ Bool m} {Q : BranchingProgram.Nodes ℕ Bool n}
    (U : EncodedNodes st.db P) (V : EncodedNodes st.db Q)
    (u : Fin m) (v : Fin n) {x : ℕ} {nu : Bool → Fin m} {nv : Bool → Fin n}
    (hu : bddGetStep P u = .branch x nu) (hv : bddGetStep Q v = .branch x nv)
    (hx : x < st.nextVar) (hzu : U.extVar u < st.nextVar) (hzv : V.extVar v < st.nextVar)
    {idH idL : ℕ}
    (hidH : st.db.lookup idH = some [(U.extVar (nu true), false), (V.extVar (nv true), true)])
    (hidL : st.db.lookup idL = some [(U.extVar (nu false), false), (V.extVar (nv false), true)]) :
    ClauseDeriv st [(U.extVar u, false), (V.extVar v, true)] :=
  let cH : Clause ℕ := [(x, false), (U.extVar u, false), (V.extVar v, true)]
  have hiteU := U.ite_lookup u x nu hu
  have hiteV := V.ite_lookup v x nv hv
  have hpropH : CNF.propagateHints st.db (cH.map Std.Sat.Literal.negate)
      [U.iteIdHL u, idH, V.iteIdHH v] = true :=
    propagateHints_iteHL hiteU.2.2.1 (by simp [cH, Std.Sat.Literal.negate])
      (by simp [cH, Std.Sat.Literal.negate]) <|
    propagateHints_bin hidH (by simp) <|
    propagateHints_iteHH_done hiteV.1 (by simp [cH, Std.Sat.Literal.negate]) (by simp)
      (by simp [cH, Std.Sat.Literal.negate])
  have hvarsH : ∀ l ∈ cH, l.1 < st.nextVar := by
    intro l hl; simp only [cH, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> assumption
  let st₁ := st.addRup cH [U.iteIdHL u, idH, V.iteIdHH v] hpropH hvarsH
  let hext₁ := st.extends_addRup cH [U.iteIdHL u, idH, V.iteIdHH v] hpropH hvarsH
  let cRes : Clause ℕ := [(U.extVar u, false), (V.extVar v, true)]
  have hpropR : CNF.propagateHints st₁.db (cRes.map Std.Sat.Literal.negate)
      [st.nextId, U.iteIdLL u, idL, V.iteIdLH v] = true :=
    propagateHints_x3_false (st.lookup_addRup cH _ hpropH hvarsH)
      (by simp [cRes, Std.Sat.Literal.negate]) (by simp [cRes, Std.Sat.Literal.negate]) <|
    propagateHints_iteLL (hext₁.lookup_mono _ _ hiteU.2.2.2) (by simp)
      (by simp [cRes, Std.Sat.Literal.negate]) <|
    propagateHints_bin (hext₁.lookup_mono _ _ hidL) (by simp) <|
    propagateHints_iteLH_done (hext₁.lookup_mono _ _ hiteV.2.1) (by simp) (by simp)
      (by simp [cRes, Std.Sat.Literal.negate])
  have hvarsR : ∀ l ∈ cRes, l.1 < st₁.nextVar := by
    intro l hl; simp only [cRes, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simpa [st₁]
  { state := st₁.addRup cRes [st.nextId, U.iteIdLL u, idL, V.iteIdLH v] hpropR hvarsR
    clauseId := st₁.nextId
    extends_st := hext₁.trans (st₁.extends_addRup cRes _ hpropR hvarsR)
    lookup_eq := st₁.lookup_addRup cRes _ hpropR hvarsR }

private theorem imp_branch_left {lt : ℕ → ℕ → Prop} [IsStrictOrder ℕ lt]
    {m n : ℕ} {P : BranchingProgram.Nodes ℕ Bool m} {Q : BranchingProgram.Nodes ℕ Bool n}
    (hordP : BDDNodesOrdered lt P) (hordQ : BDDNodesOrdered lt Q)
    {u : Fin m} {v : Fin n} {x : ℕ} {nu : Bool → Fin m}
    (hu : bddGetStep P u = .branch x nu)
    (hvlt : ∀ y nv, bddGetStep Q v = .branch y nv → lt x y)
    (himp : ∀ σ, P.eval σ u = true → Q.eval σ v = true) (b : Bool) :
    ∀ σ, P.eval σ (nu b) = true → Q.eval σ v = true := by
  intro σ hP
  have hP' : P.eval (Function.update σ x b) u = true := by
    rw [eval_of_bddGetStep_branch P u _ hu, Function.update_self]
    rw [eval_update_of_lt hordP (nu b) x (fun z nz hz => hordP.lt_child hu b hz)]
    exact hP
  have hQ' := himp (Function.update σ x b) hP'
  rwa [eval_update_of_lt hordQ v x hvlt] at hQ'

private theorem imp_branch_right {lt : ℕ → ℕ → Prop} [IsStrictOrder ℕ lt]
    {m n : ℕ} {P : BranchingProgram.Nodes ℕ Bool m} {Q : BranchingProgram.Nodes ℕ Bool n}
    (hordP : BDDNodesOrdered lt P) (hordQ : BDDNodesOrdered lt Q)
    {u : Fin m} {v : Fin n} {y : ℕ} {nv : Bool → Fin n}
    (hv : bddGetStep Q v = .branch y nv)
    (hult : ∀ x nu, bddGetStep P u = .branch x nu → lt y x)
    (himp : ∀ σ, P.eval σ u = true → Q.eval σ v = true) (b : Bool) :
    ∀ σ, P.eval σ u = true → Q.eval σ (nv b) = true := by
  intro σ hP
  have hP' : P.eval (Function.update σ y b) u = true := by
    rwa [eval_update_of_lt hordP u y hult]
  have hQ' := himp (Function.update σ y b) hP'
  rw [eval_of_bddGetStep_branch Q v _ hv, Function.update_self] at hQ'
  rwa [eval_update_of_lt hordQ (nv b) y (fun z nz hz => hordQ.lt_child hv b hz)] at hQ'

private theorem imp_branch_both {lt : ℕ → ℕ → Prop} [IsStrictOrder ℕ lt]
    {m n : ℕ} {P : BranchingProgram.Nodes ℕ Bool m} {Q : BranchingProgram.Nodes ℕ Bool n}
    (hordP : BDDNodesOrdered lt P) (hordQ : BDDNodesOrdered lt Q)
    {u : Fin m} {v : Fin n} {x : ℕ} {nu : Bool → Fin m} {nv : Bool → Fin n}
    (hu : bddGetStep P u = .branch x nu) (hv : bddGetStep Q v = .branch x nv)
    (himp : ∀ σ, P.eval σ u = true → Q.eval σ v = true) (b : Bool) :
    ∀ σ, P.eval σ (nu b) = true → Q.eval σ (nv b) = true := by
  intro σ hP
  have hP' : P.eval (Function.update σ x b) u = true := by
    rw [eval_of_bddGetStep_branch P u _ hu, Function.update_self]
    rw [eval_update_of_lt hordP (nu b) x (fun z nz hz => hordP.lt_child hu b hz)]
    exact hP
  have hQ' := himp (Function.update σ x b) hP'
  rw [eval_of_bddGetStep_branch Q v _ hv, Function.update_self] at hQ'
  rwa [eval_update_of_lt hordQ (nv b) x (fun z nz hz => hordQ.lt_child hv b hz)] at hQ'

/-- **Constructive BDD implication prover** (`main.tex:467-470`): given ordered encoded BDDs `P`
and `Q` under any decidable strict total order `lt` with `∀ σ, P.eval σ u = true → Q.eval σ v =
true`, emits verified RUP steps deriving `[(U.extVar u, false), (V.extVar v, true)]`. -/
def proveImplication {φ : CNF ℕ} (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt] [DecidableRel lt]
    {m n : ℕ} {P : BranchingProgram.Nodes ℕ Bool m} {Q : BranchingProgram.Nodes ℕ Bool n}
    (hordP : BDDNodesOrdered lt P) (hordQ : BDDNodesOrdered lt Q)
    (st : ProofState φ)
    (hvarsP : BDDNodesVarsLt P st.nextVar) (hvarsQ : BDDNodesVarsLt Q st.nextVar)
    (U : EncodedNodes st.db P) (V : EncodedNodes st.db Q)
    (hU : ∀ u', U.extVar u' < st.nextVar) (hV : ∀ v', V.extVar v' < st.nextVar)
    (u : Fin m) (v : Fin n)
    (himp : ∀ σ : ℕ → Bool, P.eval σ u = true → Q.eval σ v = true) :
    ClauseDeriv st [(U.extVar u, false), (V.extVar v, true)] :=
  let c : Clause ℕ := [(U.extVar u, false), (V.extVar v, true)]
  have hvarsC : ∀ l ∈ c, l.1 < st.nextVar := by
    intro l hl; simp only [c, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact hU u
    · exact hV v
  match hu : bddGetStep P u, hv : bddGetStep Q v with
  | .sink false, _ =>
    have hprop : CNF.propagateHints st.db (c.map Std.Sat.Literal.negate) [U.sinkDefId u] = true :=
      propagateHints_unit_done (U.sink_lookup u false hu) (by simp [c, Std.Sat.Literal.negate])
    { state := st.addRup c [U.sinkDefId u] hprop hvarsC
      clauseId := st.nextId
      extends_st := st.extends_addRup c [U.sinkDefId u] hprop hvarsC
      lookup_eq := st.lookup_addRup c [U.sinkDefId u] hprop hvarsC }
  | _, .sink true =>
    have hprop : CNF.propagateHints st.db (c.map Std.Sat.Literal.negate) [V.sinkDefId v] = true :=
      propagateHints_unit_done (V.sink_lookup v true hv) (by simp [c, Std.Sat.Literal.negate])
    { state := st.addRup c [V.sinkDefId v] hprop hvarsC
      clauseId := st.nextId
      extends_st := st.extends_addRup c [V.sinkDefId v] hprop hvarsC
      lookup_eq := st.lookup_addRup c [V.sinkDefId v] hprop hvarsC }
  | .sink true, .sink false =>
    False.elim <| by
      have h1 : P.eval (fun _ => false) u = true := eval_of_bddGetStep_sink P u _ hu
      have h2 : Q.eval (fun _ => false) v = false := eval_of_bddGetStep_sink Q v _ hv
      have h3 := himp (fun _ => false) h1
      rw [h2] at h3; cases h3
  | .branch x nu, .sink false =>
    have hvlt : ∀ y nv, bddGetStep Q v = .branch y nv → lt x y := fun _ _ h => by
      rw [hv] at h; cases h
    have _hdecH : (nu true).1 + v.1 < u.1 + v.1 :=
      Nat.add_lt_add_right (bddGetStep_lt P u hu true) _
    have _hdecL : (nu false).1 + v.1 < u.1 + v.1 :=
      Nat.add_lt_add_right (bddGetStep_lt P u hu false) _
    let dH := proveImplication lt hordP hordQ st hvarsP hvarsQ U V hU hV (nu true) v
      (imp_branch_left hordP hordQ hu hvlt himp true)
    let e₁ := dH.extends_st
    let dL := proveImplication lt hordP hordQ dH.state
      (hvarsP.mono e₁.nextVar_le) (hvarsQ.mono e₁.nextVar_le)
      (U.weaken e₁.lookup_mono) (V.weaken e₁.lookup_mono)
      (fun u' => lt_of_lt_of_le (hU u') e₁.nextVar_le)
      (fun v' => lt_of_lt_of_le (hV v') e₁.nextVar_le)
      (nu false) v (imp_branch_left hordP hordQ hu hvlt himp false)
    let e₀₂ := e₁.trans dL.extends_st
    let dRes := resolveImpLeft (U.weaken e₀₂.lookup_mono) (V.weaken e₀₂.lookup_mono) u v hu
      (lt_of_lt_of_le (hvarsP u x nu hu) e₀₂.nextVar_le)
      (lt_of_lt_of_le (hU u) e₀₂.nextVar_le) (lt_of_lt_of_le (hV v) e₀₂.nextVar_le)
      (dL.extends_st.lookup_mono _ _ dH.lookup_eq) dL.lookup_eq
    { state := dRes.state
      clauseId := dRes.clauseId
      extends_st := e₀₂.trans dRes.extends_st
      lookup_eq := dRes.lookup_eq }
  | .sink true, .branch y nv =>
    have hult : ∀ x nu, bddGetStep P u = .branch x nu → lt y x := fun _ _ h => by
      rw [hu] at h; cases h
    have _hdecH : u.1 + (nv true).1 < u.1 + v.1 :=
      Nat.add_lt_add_left (bddGetStep_lt Q v hv true) _
    have _hdecL : u.1 + (nv false).1 < u.1 + v.1 :=
      Nat.add_lt_add_left (bddGetStep_lt Q v hv false) _
    let dH := proveImplication lt hordP hordQ st hvarsP hvarsQ U V hU hV u (nv true)
      (imp_branch_right hordP hordQ hv hult himp true)
    let e₁ := dH.extends_st
    let dL := proveImplication lt hordP hordQ dH.state
      (hvarsP.mono e₁.nextVar_le) (hvarsQ.mono e₁.nextVar_le)
      (U.weaken e₁.lookup_mono) (V.weaken e₁.lookup_mono)
      (fun u' => lt_of_lt_of_le (hU u') e₁.nextVar_le)
      (fun v' => lt_of_lt_of_le (hV v') e₁.nextVar_le)
      u (nv false) (imp_branch_right hordP hordQ hv hult himp false)
    let e₀₂ := e₁.trans dL.extends_st
    let dRes := resolveImpRight (U.weaken e₀₂.lookup_mono) (V.weaken e₀₂.lookup_mono) u v hv
      (lt_of_lt_of_le (hvarsQ v y nv hv) e₀₂.nextVar_le)
      (lt_of_lt_of_le (hU u) e₀₂.nextVar_le) (lt_of_lt_of_le (hV v) e₀₂.nextVar_le)
      (dL.extends_st.lookup_mono _ _ dH.lookup_eq) dL.lookup_eq
    { state := dRes.state
      clauseId := dRes.clauseId
      extends_st := e₀₂.trans dRes.extends_st
      lookup_eq := dRes.lookup_eq }
  | .branch x nu, .branch y nv =>
    if hxy : lt x y then
      have hvlt : ∀ y' nv', bddGetStep Q v = .branch y' nv' → lt x y' := fun _ _ h => by
        rw [hv] at h; cases h; exact hxy
      have _hdecH : (nu true).1 + v.1 < u.1 + v.1 :=
        Nat.add_lt_add_right (bddGetStep_lt P u hu true) _
      have _hdecL : (nu false).1 + v.1 < u.1 + v.1 :=
        Nat.add_lt_add_right (bddGetStep_lt P u hu false) _
      let dH := proveImplication lt hordP hordQ st hvarsP hvarsQ U V hU hV (nu true) v
        (imp_branch_left hordP hordQ hu hvlt himp true)
      let e₁ := dH.extends_st
      let dL := proveImplication lt hordP hordQ dH.state
        (hvarsP.mono e₁.nextVar_le) (hvarsQ.mono e₁.nextVar_le)
        (U.weaken e₁.lookup_mono) (V.weaken e₁.lookup_mono)
        (fun u' => lt_of_lt_of_le (hU u') e₁.nextVar_le)
        (fun v' => lt_of_lt_of_le (hV v') e₁.nextVar_le)
        (nu false) v (imp_branch_left hordP hordQ hu hvlt himp false)
      let e₀₂ := e₁.trans dL.extends_st
      let dRes := resolveImpLeft (U.weaken e₀₂.lookup_mono) (V.weaken e₀₂.lookup_mono) u v hu
        (lt_of_lt_of_le (hvarsP u x nu hu) e₀₂.nextVar_le)
        (lt_of_lt_of_le (hU u) e₀₂.nextVar_le) (lt_of_lt_of_le (hV v) e₀₂.nextVar_le)
        (dL.extends_st.lookup_mono _ _ dH.lookup_eq) dL.lookup_eq
      { state := dRes.state
        clauseId := dRes.clauseId
        extends_st := e₀₂.trans dRes.extends_st
        lookup_eq := dRes.lookup_eq }
    else if hyx : lt y x then
      have hult : ∀ x' nu', bddGetStep P u = .branch x' nu' → lt y x' := fun _ _ h => by
        rw [hu] at h; cases h; exact hyx
      have _hdecH : u.1 + (nv true).1 < u.1 + v.1 :=
        Nat.add_lt_add_left (bddGetStep_lt Q v hv true) _
      have _hdecL : u.1 + (nv false).1 < u.1 + v.1 :=
        Nat.add_lt_add_left (bddGetStep_lt Q v hv false) _
      let dH := proveImplication lt hordP hordQ st hvarsP hvarsQ U V hU hV u (nv true)
        (imp_branch_right hordP hordQ hv hult himp true)
      let e₁ := dH.extends_st
      let dL := proveImplication lt hordP hordQ dH.state
        (hvarsP.mono e₁.nextVar_le) (hvarsQ.mono e₁.nextVar_le)
        (U.weaken e₁.lookup_mono) (V.weaken e₁.lookup_mono)
        (fun u' => lt_of_lt_of_le (hU u') e₁.nextVar_le)
        (fun v' => lt_of_lt_of_le (hV v') e₁.nextVar_le)
        u (nv false) (imp_branch_right hordP hordQ hv hult himp false)
      let e₀₂ := e₁.trans dL.extends_st
      let dRes := resolveImpRight (U.weaken e₀₂.lookup_mono) (V.weaken e₀₂.lookup_mono) u v hv
        (lt_of_lt_of_le (hvarsQ v y nv hv) e₀₂.nextVar_le)
        (lt_of_lt_of_le (hU u) e₀₂.nextVar_le) (lt_of_lt_of_le (hV v) e₀₂.nextVar_le)
        (dL.extends_st.lookup_mono _ _ dH.lookup_eq) dL.lookup_eq
      { state := dRes.state
        clauseId := dRes.clauseId
        extends_st := e₀₂.trans dRes.extends_st
        lookup_eq := dRes.lookup_eq }
    else
      have heq : x = y := by
        rcases trichotomous_of lt x y with h1 | h2 | h3
        · exact (hxy h1).elim
        · exact h2
        · exact (hyx h3).elim
      have hv' : bddGetStep Q v = .branch x nv := heq ▸ hv
      have _hdecH : (nu true).1 + (nv true).1 < u.1 + v.1 :=
        Nat.add_lt_add (bddGetStep_lt P u hu true) (bddGetStep_lt Q v hv' true)
      have _hdecL : (nu false).1 + (nv false).1 < u.1 + v.1 :=
        Nat.add_lt_add (bddGetStep_lt P u hu false) (bddGetStep_lt Q v hv' false)
      let dH := proveImplication lt hordP hordQ st hvarsP hvarsQ U V hU hV (nu true) (nv true)
        (imp_branch_both hordP hordQ hu hv' himp true)
      let e₁ := dH.extends_st
      let dL := proveImplication lt hordP hordQ dH.state
        (hvarsP.mono e₁.nextVar_le) (hvarsQ.mono e₁.nextVar_le)
        (U.weaken e₁.lookup_mono) (V.weaken e₁.lookup_mono)
        (fun u' => lt_of_lt_of_le (hU u') e₁.nextVar_le)
        (fun v' => lt_of_lt_of_le (hV v') e₁.nextVar_le)
        (nu false) (nv false) (imp_branch_both hordP hordQ hu hv' himp false)
      let e₀₂ := e₁.trans dL.extends_st
      let dRes := resolveImpBoth (U.weaken e₀₂.lookup_mono) (V.weaken e₀₂.lookup_mono) u v hu hv'
        (lt_of_lt_of_le (hvarsP u x nu hu) e₀₂.nextVar_le)
        (lt_of_lt_of_le (hU u) e₀₂.nextVar_le) (lt_of_lt_of_le (hV v) e₀₂.nextVar_le)
        (dL.extends_st.lookup_mono _ _ dH.lookup_eq) dL.lookup_eq
      { state := dRes.state
        clauseId := dRes.clauseId
        extends_st := e₀₂.trans dRes.extends_st
        lookup_eq := dRes.lookup_eq }
termination_by u.1 + v.1

/-- **TBDD `upgrade` operation** (`main.tex:467-470`): given a trusted ordered BDD `U` for `B₁`
and a regular ordered BDD `B₂` semantically implied by `B₁` (`∀ σ, B₁.eval σ = true →
B₂.eval σ = true`), encodes `B₂`, emits verified RUP steps proving `u → v`, and derives the unit
clause `[v]` upgrading `B₂` to a `TBDD`. -/
def tbddUpgrade {φ : CNF ℕ} (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt] [DecidableRel lt]
    {st : ProofState φ} {B₁ : BranchingProgram ℕ Bool} (U : TBDD st.db B₁)
    (hord₁ : BDDNodesOrdered lt B₁.nodes) (hvars₁ : BDDVarsLt B₁ st.nextVar)
    (hU : ∀ u', U.enc.extVar u' < st.nextVar)
    (B₂ : BranchingProgram ℕ Bool)
    (hord₂ : BDDNodesOrdered lt B₂.nodes) (hvars₂ : BDDVarsLt B₂ st.nextVar)
    (himp : ∀ σ : ℕ → Bool, B₁.eval σ = true → B₂.eval σ = true) :
    TBDDResult st B₂ :=
  let encRes := encodeBDD st B₂ hvars₂
  let e₁ := encRes.extends_st
  let impRes := proveImplication lt hord₁ hord₂ encRes.state
    (hvars₁.mono e₁.nextVar_le) (hvars₂.mono e₁.nextVar_le)
    (U.enc.weaken e₁.lookup_mono) encRes.enc
    (fun u' => lt_of_lt_of_le (hU u') e₁.nextVar_le) encRes.extVar_lt
    B₁.start B₂.start himp
  let st₂ := impRes.state
  let e₂ := impRes.extends_st
  let e₀₂ := e₁.trans e₂
  let unitClause : Clause ℕ := [(encRes.enc.extVar B₂.start, true)]
  have hprop : CNF.propagateHints st₂.db (unitClause.map Std.Sat.Literal.negate)
      [U.unitId, impRes.clauseId] = true :=
    propagateHints_unit (e₀₂.lookup_mono _ _ U.unit_lookup) <|
      propagateHints_bin_done impRes.lookup_eq (by simp)
        (by simp [unitClause, Std.Sat.Literal.negate])
  have hvarsUnit : ∀ l ∈ unitClause, l.1 < st₂.nextVar := by
    intro l hl
    rw [List.mem_singleton.mp hl]
    exact lt_of_lt_of_le (encRes.extVar_lt B₂.start) e₂.nextVar_le
  let st₃ := st₂.addRup unitClause [U.unitId, impRes.clauseId] hprop hvarsUnit
  let e₃ := st₂.extends_addRup unitClause [U.unitId, impRes.clauseId] hprop hvarsUnit
  { state := st₃
    tbdd :=
      { enc := encRes.enc.weaken (e₂.trans e₃).lookup_mono
        unitId := st₂.nextId
        unit_lookup := st₂.lookup_addRup unitClause _ hprop hvarsUnit }
    extends_st := e₀₂.trans e₃
    extVar_lt := fun v => lt_of_lt_of_le (encRes.extVar_lt v) (e₂.trans e₃).nextVar_le }

end ImplicationAndUpgrade

/-! ### Single-RUP Clause Justification from a `TBDD` (`main.tex:471-475, 617-620`) -/

section ClauseJustification

private def falsifyingPathHints {db : List (ℕ × Clause ℕ)} {n : ℕ}
    {P : BranchingProgram.Nodes ℕ Bool n} (enc : EncodedNodes db P) (y : ℕ → Bool)
    (v : Fin n) : List ℕ :=
  match _h : bddGetStep P v with
  | .sink _ => [enc.sinkDefId v]
  | .branch x next =>
    (if y x then enc.iteIdHL v else enc.iteIdLL v) :: falsifyingPathHints enc y (next (y x))
termination_by v.1
decreasing_by exact bddGetStep_lt P v _h (y x)

private theorem propagateHints_falsifyingPath {db : List (ℕ × Clause ℕ)} {n : ℕ}
    {P : BranchingProgram.Nodes ℕ Bool n} (enc : EncodedNodes db P) (y : ℕ → Bool) :
    ∀ (v : Fin n) (t : List (Literal ℕ)),
      P.eval y v = false →
      (enc.extVar v, true) ∈ t →
      (∀ (w : Fin n) (x : ℕ) (next : Bool → Fin n),
        bddGetStep P w = .branch x next → (x, y x) ∈ t) →
      CNF.propagateHints db t (falsifyingPathHints enc y v) = true := by
  have haux : ∀ (m : ℕ) (v : Fin n), v.1 = m → ∀ (t : List (Literal ℕ)),
      P.eval y v = false →
      (enc.extVar v, true) ∈ t →
      (∀ (w : Fin n) (x : ℕ) (next : Bool → Fin n),
        bddGetStep P w = .branch x next → (x, y x) ∈ t) →
      CNF.propagateHints db t (falsifyingPathHints enc y v) = true := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro v hvm t hev hvt hall
      rw [falsifyingPathHints]
      split
      · rename_i b hs
        rw [eval_of_bddGetStep_sink P v y hs] at hev
        subst hev
        exact propagateHints_unit_done (enc.sink_lookup v false hs) hvt
      · rename_i x next hs
        rw [eval_of_bddGetStep_branch P v y hs] at hev
        have hlt : (next (y x)).1 < m := hvm ▸ bddGetStep_lt P v hs (y x)
        have hite := enc.ite_lookup v x next hs
        have hxt : (x, y x) ∈ t := hall v x next hs
        cases hyx : y x
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hyx] at hev hlt hxt
          exact propagateHints_iteLL hite.2.2.2 hxt hvt <|
            ih (next false).1 hlt (next false) rfl _ hev List.mem_cons_self
              (fun w z nz hw => List.mem_cons_of_mem _ (hall w z nz hw))
        · simp only [↓reduceIte]
          rw [hyx] at hev hlt hxt
          exact propagateHints_iteHL hite.2.2.1 hxt hvt <|
            ih (next true).1 hlt (next true) rfl _ hev List.mem_cons_self
              (fun w z nz hw => List.mem_cons_of_mem _ (hall w z nz hw))
  exact fun v => haux v.1 v rfl

/-- **Single-RUP clause justification from a `TBDD`** (`main.tex:471-475, 617-620`): given a `TBDD`
`U` and a clause `C` whose negated literals match an assignment `y` on every branch variable of
`B` with `B.eval y = false`, justifies `C` in **one single `addRup` step**. -/
def tbddJustifyClause {φ : CNF ℕ} {st : ProofState φ} {B : BranchingProgram ℕ Bool}
    (U : TBDD st.db B) (C : Clause ℕ) (y : ℕ → Bool)
    (heval : B.eval y = false)
    (hcov : ∀ (w : Fin B.size) (x : ℕ) (next : Bool → Fin B.size),
      bddGetStep B.nodes w = .branch x next → (x, !(y x)) ∈ C)
    (hvarsC : ∀ l ∈ C, l.1 < st.nextVar) :
    ClauseDeriv st C :=
  let hints := U.unitId :: falsifyingPathHints U.enc y B.start
  have hprop : CNF.propagateHints st.db (C.map Std.Sat.Literal.negate) hints = true :=
    propagateHints_unit U.unit_lookup <|
      propagateHints_falsifyingPath U.enc y B.start _ heval List.mem_cons_self fun w x next hw => by
        refine List.mem_cons_of_mem _ ?_
        have hneg : Std.Sat.Literal.negate (x, !(y x)) = (x, y x) := by
          simp [Std.Sat.Literal.negate]
        rw [← hneg]
        exact List.mem_map_of_mem (hcov w x next hw)
  { state := st.addRup C hints hprop hvarsC
    clauseId := st.nextId
    extends_st := st.extends_addRup C hints hprop hvarsC
    lookup_eq := st.lookup_addRup C hints hprop hvarsC }

/-- `tbddJustifyClause` appends exactly one `ExtStep.addRup` step (`main.tex:619-620`). -/
theorem tbddJustifyClause_single_rup {φ : CNF ℕ} {st : ProofState φ}
    {B : BranchingProgram ℕ Bool} (U : TBDD st.db B) (C : Clause ℕ) (y : ℕ → Bool)
    (heval : B.eval y = false)
    (hcov : ∀ (w : Fin B.size) (x : ℕ) (next : Bool → Fin B.size),
      bddGetStep B.nodes w = .branch x next → (x, !(y x)) ∈ C)
    (hvarsC : ∀ l ∈ C, l.1 < st.nextVar) :
    (tbddJustifyClause U C y heval hcov hvarsC).state.steps.length = st.steps.length + 1 := by
  simp [tbddJustifyClause, ProofState.steps_addRup]

end ClauseJustification

end Papers.arxiv_2304_04292
