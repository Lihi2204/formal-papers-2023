module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Pacheco, "Game semantics for the
   constructive $\mu$-calculus", arXiv:2308.16697v1, https://arxiv.org/abs/2308.16697v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_16697.Models
public import Mathlib.Logic.Relation

/-!
# Evaluation Game Arena, Positions, Moves, and Role Invariance

Formalization of the constructive $\mu$-calculus evaluation game arena, positions, transition rules,
fixed-point ownership, and role invariance from Section 3 of Leonardo Pacheco's "Game semantics for
the constructive $\mu$-calculus" (`arXiv:2308.16697v1`).

## Main declarations

- `Role`, `Role.dual`, `Player`, `Player.dual`, `Role.playerOf`, `Role.ofPlayer`: verifier/refuter
  roles and players $\mathsf{I}, \mathsf{II}$.
- `Position`, `Position.world`, `Position.role`, `Position.formula`, `Position.ownerRole`,
  `Position.owner`: main positions $\langle v, \psi, Q \rangle$ and auxiliary positions (`diaAux`,
  `boxAux`, `impAux`) with ownership assignments.
- `EvalStep`, `IsTerminal`, `EvalGame`: single-step transitions, terminal positions (including
  fallible worlds $W^\bot$), and the evaluation game bundle $\mathcal{G}(M, w \models \varphi)$.
- `fixOpsList`, `findFixOp?`, `occursAtFlip`, `fixReachRole`, `fixOwnedByP1`, `fixOwner`:
  outermost-first enumeration of fixed-point subformulas and reachable role/ownership
  classification.
- `reachable_role_eq_fixReachRole`, `prop_role_invariant`,
  `prop_role_invariant_of_isWellNamed`: role invariance of fixed-point
  subformulas across all reachable plays.

## Source correspondence

- `mu-game-semantics.tex`:
  - Evaluation game arena and rules (Table 1, L404–509): `Role`, `Player`, `Position`,
    `Position.ownerRole`, `Position.owner`, `EvalStep`, `IsTerminal`, `EvalGame`.
  - Role-invariance proposition (Proposition 6, L510–525): `prop_role_invariant`,
    `prop_role_invariant_of_isWellNamed`, `fixReachRole`, `fixOwnedByP1`, `fixOwner`.

## Formalization Notes

- Table 1 (L462–463) prints $v \preceq v$ instead of $v \preceq u$ in the $\neg \psi$ and
  $\psi \to \theta$ rules, and omits explicit rows for $\bot$ and $\top$ on non-fallible worlds;
  `EvalStep` uses $v \preceq u$ (matching L495–497) and assigns non-fallible $\bot$ to `verifier`
  with no moves and $\top$ to `refuter` with no moves.
- L500 prose states that $\eta X.\psi_X$ and $X$ are owned by $\mathsf{V}$ when $\eta = \nu$ and
  by $\mathsf{R}$ when $\eta = \mu$, reversing Table 1 (L450–452, L473–475); `Position.ownerRole`
  follows Table 1 (`verifier` for $\mu$, `refuter` for $\nu$), matching the ownership clause L523.
- L483 makes main positions at $v \in W^\bot$ terminal for `refuter`; `Position.ownerRole` and
  `EvalStep` uniformly make all positions at $v \in W^\bot$ terminal and owned by `refuter`.
-/

@[expose] public section

namespace Papers.arxiv_2308_16697

universe u v w

/-! ### Roles, Players, Positions, and Evaluation Game Arena -/

/-- Player role in an evaluation game: `verifier` ($\mathsf{V}$) or `refuter` ($\mathsf{R}$). -/
inductive Role : Type
  /-- Verifier role $\mathsf{V}$. -/ | verifier : Role
  /-- Refuter role $\mathsf{R}$. -/ | refuter : Role
  deriving DecidableEq, Repr

namespace Role

/-- Dual role swapping `verifier` and `refuter`. -/
@[grind =] def dual : Role → Role | .verifier => .refuter | .refuter => .verifier

@[simp, grind =] lemma dual_verifier : dual .verifier = .refuter := rfl
@[simp, grind =] lemma dual_refuter : dual .refuter = .verifier := rfl

/-- Role dualization is involutive. -/
@[simp, grind =] lemma dual_dual (r : Role) : r.dual.dual = r := by cases r <;> rfl

/-- Role dualization is injective. -/
lemma dual_injective : Function.Injective dual := fun a b h ↦ by
  cases a <;> cases b <;> cases h <;> rfl

/-- `Role` is inhabited by `.verifier`. -/
instance instInhabited : Inhabited Role := ⟨.verifier⟩

/-- `Role` is nontrivial. -/
instance instNontrivial : Nontrivial Role := ⟨⟨.verifier, .refuter, by rintro ⟨⟩⟩⟩

end Role

/-- The two players of the evaluation game: $\mathsf{I}$ (`P1`) and $\mathsf{II}$ (`P2`). -/
inductive Player : Type
  /-- Player $\mathsf{I}$. -/ | P1 : Player
  /-- Player $\mathsf{II}$. -/ | P2 : Player
  deriving DecidableEq, Repr

namespace Player

/-- Dual player swapping `P1` and `P2`. -/
@[grind =] def dual : Player → Player | .P1 => .P2 | .P2 => .P1

@[simp, grind =] lemma dual_P1 : dual .P1 = .P2 := rfl
@[simp, grind =] lemma dual_P2 : dual .P2 = .P1 := rfl

/-- Player dualization is involutive. -/
@[simp, grind =] lemma dual_dual (p : Player) : p.dual.dual = p := by cases p <;> rfl

/-- Player dualization is injective. -/
lemma dual_injective : Function.Injective dual := fun a b h ↦ by
  cases a <;> cases b <;> cases h <;> rfl

/-- `Player` is inhabited by `.P1`. -/
instance instInhabited : Inhabited Player := ⟨.P1⟩

/-- `Player` is nontrivial. -/
instance instNontrivial : Nontrivial Player := ⟨⟨.P1, .P2, by rintro ⟨⟩⟩⟩

end Player

namespace Role

/-- Player holding `owner` when `P1` currently holds role `r`. -/
@[grind =]
def playerOf (r owner : Role) : Player :=
  if r = owner then .P1 else .P2

@[simp, grind =] lemma playerOf_self (r : Role) : playerOf r r = .P1 := by simp [playerOf]
@[simp, grind =] lemma playerOf_verifier_refuter : playerOf .verifier .refuter = .P2 := rfl
@[simp, grind =] lemma playerOf_refuter_verifier : playerOf .refuter .verifier = .P2 := rfl

/-- Dualizing the first player's role dualizes `playerOf`. -/
@[simp, grind =]
lemma playerOf_dual_left (r owner : Role) : playerOf r.dual owner = (playerOf r owner).dual := by
  cases r <;> cases owner <;> rfl

/-- Dualizing the owner role dualizes `playerOf`. -/
@[simp, grind =]
lemma playerOf_dual_right (r owner : Role) : playerOf r owner.dual = (playerOf r owner).dual := by
  cases r <;> cases owner <;> rfl

/-- Role held by a given player when `P1` holds `verifier`. -/
@[simp, grind =]
def ofPlayer : Player → Role | .P1 => .verifier | .P2 => .refuter

end Role

/-- Positions of the constructive $\mu$-calculus evaluation game over worlds `W`. -/
inductive Position (P : Type u) (V : Type v) (W : Type w) : Type (max u v w)
  /-- Main position $\langle v, \psi, Q \rangle$. -/
  | main (v : W) (ψ : Formula P V) (r : Role) : Position P V W
  /-- Auxiliary possibility position $\langle \langle v \rangle, \psi, Q \rangle$. -/
  | diaAux (v : W) (ψ : Formula P V) (r : Role) : Position P V W
  /-- Auxiliary necessity position $\langle [v], \psi, Q \rangle$. -/
  | boxAux (v : W) (ψ : Formula P V) (r : Role) : Position P V W
  /-- Auxiliary implication position $\langle v, \psi ? \theta, Q \rangle$. -/
  | impAux (v : W) (ψ θ : Formula P V) (r : Role) : Position P V W
  deriving DecidableEq, Repr

namespace Position

variable {P : Type u} {V : Type v} {W : Type w}

/-- World component of a game position. -/
@[simp, grind =]
def world : Position P V W → W
  | .main v _ _ | .diaAux v _ _ | .boxAux v _ _ | .impAux v _ _ _ => v

/-- Current role held by player `P1` at a game position. -/
@[simp, grind =]
def role : Position P V W → Role
  | .main _ _ r | .diaAux _ _ r | .boxAux _ _ r | .impAux _ _ _ r => r

/-- Formula represented by a position (wrapping auxiliary positions in their parent connective). -/
@[simp, grind =]
def formula : Position P V W → Formula P V
  | .main _ ψ _ => ψ
  | .diaAux _ ψ _ => .dia ψ
  | .boxAux _ ψ _ => .box ψ
  | .impAux _ ψ θ _ => .imp ψ θ

end Position

/-- Structural lookup of the fixed-point operator and body binding `x` in `φ`. -/
@[simp, grind =]
def findFixOp? {P : Type u} {V : Type v} [DecidableEq V] (x : V) :
    Formula P V → Option (FixOp × Formula P V)
  | .prop _ | .var _ | .bot | .top => none
  | .neg ψ | .box ψ | .dia ψ => findFixOp? x ψ
  | .and ψ θ | .or ψ θ | .imp ψ θ => (findFixOp? x ψ).or (findFixOp? x θ)
  | .mu y ψ => if y = x then some (.mu, ψ) else findFixOp? x ψ
  | .nu y ψ => if y = x then some (.nu, ψ) else findFixOp? x ψ

section FindFixOpLemmas

variable {P : Type u} {V : Type v} [DecidableEq V]

/-- If `findFixOp? x φ = some (op, body)`, then `Formula.fixOp op x body ∈ φ.subformulas`. -/
lemma fixOp_mem_subformulas_of_findFixOp? [DecidableEq P] {x : V} {φ body : Formula P V}
    {op : FixOp} (h : findFixOp? x φ = some (op, body)) :
    Formula.fixOp op x body ∈ φ.subformulas := by
  induction φ with
  | prop _ | var _ | bot | top => simp at h
  | neg _ ih | box _ ih | dia _ ih =>
      simp only [findFixOp?] at h
      exact Finset.mem_insert_of_mem (ih h)
  | and ψ₁ ψ₂ ih₁ ih₂ | or ψ₁ ψ₂ ih₁ ih₂ | imp ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [findFixOp?] at h
      cases h₁ : findFixOp? x ψ₁ with
      | some p =>
          rw [h₁] at h; simp only [Option.some_or, Option.some.injEq] at h
          subst h
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ih₁ h₁))
      | none =>
          rw [h₁] at h; simp only [Option.none_or] at h
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ih₂ h))
  | mu y ψ ih | nu y ψ ih =>
      simp only [findFixOp?] at h
      split_ifs at h with hy
      · subst hy; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; simp
      · exact Finset.mem_insert_of_mem (ih h)

/-- `findFixOp? x φ` returns `some` iff `x ∈ φ.boundVars`. -/
lemma findFixOp?_isSome_of_mem_boundVars {x : V} {φ : Formula P V} (hx : x ∈ φ.boundVars) :
    (findFixOp? x φ).isSome := by
  induction φ with
  | prop _ | var _ | bot | top => simp at hx
  | neg _ ih | box _ ih | dia _ ih => exact ih hx
  | and ψ₁ ψ₂ ih₁ ih₂ | or ψ₁ ψ₂ ih₁ ih₂ | imp ψ₁ ψ₂ ih₁ ih₂ =>
      have hx' : x ∈ ψ₁.boundVars ∨ x ∈ ψ₂.boundVars := by simpa using hx
      rcases hx' with hx | hx
      · simp [findFixOp?, ih₁ hx]
      · cases h₁ : findFixOp? x ψ₁ <;> simp [findFixOp?, h₁, ih₂ hx]
  | mu y ψ ih | nu y ψ ih =>
      have hx' : x = y ∨ x ∈ ψ.boundVars := by simpa using hx
      rcases hx' with rfl | hx
      · simp [findFixOp?]
      · by_cases hy : y = x <;> simp [findFixOp?, hy, ih hx]

/-- If `x ∉ φ.boundVars`, then `findFixOp? x φ = none`. -/
lemma findFixOp?_eq_none_of_not_mem_boundVars {x : V} {φ : Formula P V}
    (hx : x ∉ φ.boundVars) : findFixOp? x φ = none := by
  induction φ with
  | prop _ | var _ | bot | top => rfl
  | neg _ ih | box _ ih | dia _ ih => exact ih hx
  | and ψ₁ ψ₂ ih₁ ih₂ | or ψ₁ ψ₂ ih₁ ih₂ | imp ψ₁ ψ₂ ih₁ ih₂ =>
      have hx' : x ∉ ψ₁.boundVars ∧ x ∉ ψ₂.boundVars := by simpa using hx
      simp [findFixOp?, ih₁ hx'.1, ih₂ hx'.2]
  | mu y ψ ih | nu y ψ ih =>
      have hx' : x ≠ y ∧ x ∉ ψ.boundVars := by simpa using hx
      simp [findFixOp?, Ne.symm hx'.1, ih hx'.2]

/-- Under `UniqueBinders`, `findFixOp? x φ = some (op, body)` iff `fixOp op x body` is a
subformula of `φ`. -/
lemma findFixOp?_eq_some_iff_of_uniqueBinders [DecidableEq P] {x : V} {φ body : Formula P V}
    {op : FixOp} (hu : φ.UniqueBinders) :
    findFixOp? x φ = some (op, body) ↔ Formula.fixOp op x body ∈ φ.subformulas := by
  refine ⟨fixOp_mem_subformulas_of_findFixOp?, fun hmem ↦ ?_⟩
  have hx : x ∈ φ.boundVars :=
    (Formula.mem_boundVars_iff_exists_fixOp φ x).2 ⟨op, body, hmem⟩
  obtain ⟨⟨op', body'⟩, hsome⟩ := Option.isSome_iff_exists.1 (findFixOp?_isSome_of_mem_boundVars hx)
  have hmem' := fixOp_mem_subformulas_of_findFixOp? hsome
  have ⟨hop, hbody⟩ := hu.eq_of_fixOp_mem_subformulas hmem' hmem
  subst hop hbody; exact hsome

end FindFixOpLemmas

namespace Position

variable {P : Type u} {V : Type v}

/-- Role (`verifier` or `refuter`) owning a position in the evaluation game for `φ`. -/
noncomputable def ownerRole (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
    (φ : Formula P V) (pos : Position P V M.W) : Role := by
  classical
  exact if pos.world ∈ M.fallible then .refuter else match pos with
  | .main v (.prop p) _ => if v ∈ M.val p then .refuter else .verifier
  | .main v (.var x) _ => match findFixOp? x φ with
      | some (.mu, _) => .verifier
      | some (.nu, _) => .refuter
      | none => if v ∈ env x then .refuter else .verifier
  | .main _ .bot _ => .verifier
  | .main _ .top _ => .refuter
  | .main _ (.neg _) _ => .refuter
  | .main _ (.and _ _) _ => .refuter
  | .main _ (.or _ _) _ => .verifier
  | .main _ (.imp _ _) _ => .refuter
  | .main _ (.box _) _ => .refuter
  | .main _ (.dia _) _ => .refuter
  | .main _ (.mu _ _) _ => .verifier
  | .main _ (.nu _ _) _ => .refuter
  | .diaAux _ _ _ => .verifier
  | .boxAux _ _ _ => .refuter
  | .impAux _ _ _ _ => .verifier

/-- Player (`P1` or `P2`) owning a position in the evaluation game for `φ`. -/
noncomputable def owner (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
    (φ : Formula P V) (pos : Position P V M.W) : Player :=
  Role.playerOf pos.role (ownerRole M env φ pos)

/-- Unfolding lemma for `Position.owner`. -/
lemma owner_def (M : CKModel P) [DecidableEq V] (env : V → Set M.W)
    (φ : Formula P V) (pos : Position P V M.W) :
    pos.owner M env φ = Role.playerOf pos.role (pos.ownerRole M env φ) := rfl

end Position

/-- Valid single-step transition `EvalStep M env φ pos pos'` in the evaluation game. -/
def EvalStep {P : Type u} {V : Type v} (M : CKModel P) [DecidableEq V]
    (_env : V → Set M.W) (φ : Formula P V) (pos pos' : Position P V M.W) : Prop :=
  pos.world ∉ M.fallible ∧ match pos with
  | Position.main _ (.prop _) _ | Position.main _ .bot _ | Position.main _ .top _ => False
  | Position.main v (.var x) r => match findFixOp? x φ with
      | some (op, body) => pos' = .main v (Formula.fixOp op x body) r
      | none => False
  | Position.main v (.neg ψ) r => ∃ u, M.le v u ∧ pos' = .main u ψ r.dual
  | Position.main v (.and ψ θ) r => pos' = .main v ψ r ∨ pos' = .main v θ r
  | Position.main v (.or ψ θ) r => pos' = .main v ψ r ∨ pos' = .main v θ r
  | Position.main v (.imp ψ θ) r => ∃ u, M.le v u ∧ pos' = .impAux u ψ θ r
  | Position.main v (.box ψ) r => ∃ u, M.le v u ∧ pos' = .boxAux u ψ r
  | Position.main v (.dia ψ) r => ∃ u, M.le v u ∧ pos' = .diaAux u ψ r
  | Position.main v (.mu _ ψ) r => pos' = .main v ψ r
  | Position.main v (.nu _ ψ) r => pos' = .main v ψ r
  | Position.diaAux v ψ r => ∃ u, (v, u) ∈ M.rel ∧ pos' = .main u ψ r
  | Position.boxAux v ψ r => ∃ u, (v, u) ∈ M.rel ∧ pos' = .main u ψ r
  | Position.impAux v ψ θ r => pos' = .main v ψ r.dual ∨ pos' = .main v θ r

/-- Characterization of `EvalStep` for cross-module rewriting. -/
lemma evalStep_iff {P : Type u} {V : Type v} (M : CKModel P) [DecidableEq V]
    (env : V → Set M.W) (φ : Formula P V) (pos pos' : Position P V M.W) :
    EvalStep M env φ pos pos' ↔
      pos.world ∉ M.fallible ∧ match pos with
      | .main _ (.prop _) _ | .main _ .bot _ | .main _ .top _ => False
      | .main v (.var x) r => match findFixOp? x φ with
          | some (op, body) => pos' = .main v (Formula.fixOp op x body) r
          | none => False
      | .main v (.neg ψ) r => ∃ u, M.le v u ∧ pos' = .main u ψ r.dual
      | .main v (.and ψ θ) r => pos' = .main v ψ r ∨ pos' = .main v θ r
      | .main v (.or ψ θ) r => pos' = .main v ψ r ∨ pos' = .main v θ r
      | .main v (.imp ψ θ) r => ∃ u, M.le v u ∧ pos' = .impAux u ψ θ r
      | .main v (.box ψ) r => ∃ u, M.le v u ∧ pos' = .boxAux u ψ r
      | .main v (.dia ψ) r => ∃ u, M.le v u ∧ pos' = .diaAux u ψ r
      | .main v (.mu _ ψ) r => pos' = .main v ψ r
      | .main v (.nu _ ψ) r => pos' = .main v ψ r
      | .diaAux v ψ r => ∃ u, (v, u) ∈ M.rel ∧ pos' = .main u ψ r
      | .boxAux v ψ r => ∃ u, (v, u) ∈ M.rel ∧ pos' = .main u ψ r
      | .impAux v ψ θ r => pos' = .main v ψ r.dual ∨ pos' = .main v θ r := Iff.rfl

/-- A position is terminal iff no evaluation-game step leaves it. -/
def IsTerminal {P : Type u} {V : Type v} (M : CKModel P) [DecidableEq V]
    (env : V → Set M.W) (φ : Formula P V) (pos : Position P V M.W) : Prop :=
  ∀ pos', ¬ EvalStep M env φ pos pos'

/-- Characterization of `IsTerminal` for cross-module rewriting. -/
lemma isTerminal_iff {P : Type u} {V : Type v} (M : CKModel P) [DecidableEq V]
    (env : V → Set M.W) (φ : Formula P V) (pos : Position P V M.W) :
    IsTerminal M env φ pos ↔ ∀ pos', ¬ EvalStep M env φ pos pos' := Iff.rfl

/-- Every position whose world is fallible is terminal. -/
lemma isTerminal_of_fallible {P : Type u} {V : Type v} {M : CKModel P} [DecidableEq V]
    {env : V → Set M.W} {φ : Formula P V} {pos : Position P V M.W}
    (h : pos.world ∈ M.fallible) : IsTerminal M env φ pos :=
  fun _ hstep ↦ hstep.1 h

/-- Every position whose world is fallible is owned by `refuter`. -/
lemma ownerRole_of_fallible {P : Type u} {V : Type v} (M : CKModel P) [DecidableEq V]
    (env : V → Set M.W) (φ : Formula P V) {pos : Position P V M.W}
    (h : pos.world ∈ M.fallible) : pos.ownerRole M env φ = .refuter := by
  simp only [Position.ownerRole]; split_ifs; rfl

/-- Characterization of `Position.ownerRole = .refuter` on non-fallible positions. -/
lemma ownerRole_eq_refuter_iff {P : Type u} {V : Type v} (M : CKModel P) [DecidableEq V]
    (env : V → Set M.W) (φ : Formula P V) {pos : Position P V M.W}
    (h : pos.world ∉ M.fallible) :
    pos.ownerRole M env φ = .refuter ↔
      match pos with
      | .main v (.prop p) _ => v ∈ M.val p
      | .main v (.var x) _ => match findFixOp? x φ with
          | some (.mu, _) => False
          | some (.nu, _) => True
          | none => v ∈ env x
      | .main _ .bot _ => False
      | .main _ .top _ => True
      | .main _ (.neg _) _ => True
      | .main _ (.and _ _) _ => True
      | .main _ (.or _ _) _ => False
      | .main _ (.imp _ _) _ => True
      | .main _ (.box _) _ => True
      | .main _ (.dia _) _ => True
      | .main _ (.mu _ _) _ => False
      | .main _ (.nu _ _) _ => True
      | .diaAux _ _ _ => False
      | .boxAux _ _ _ => True
      | .impAux _ _ _ _ => False := by
  classical
  simp only [Position.ownerRole, h, ↓reduceIte]
  cases pos with
  | main v ψ r =>
      cases ψ with
      | prop p => dsimp only; split_ifs <;> simp [*]
      | var x =>
          dsimp only
          cases findFixOp? x φ with
          | none => split_ifs <;> simp [*]
          | some p => rcases p with ⟨op, _⟩; cases op <;> simp
      | bot | top | neg _ | and _ _ | or _ _ | imp _ _ | box _ | dia _ | mu _ _ | nu _ _ =>
          dsimp only; simp
  | diaAux _ _ _ | boxAux _ _ _ | impAux _ _ _ _ => dsimp only; simp

/-- Every non-terminal position admits at least one valid `EvalStep` successor. -/
lemma exists_step_of_not_isTerminal {P : Type u} {V : Type v} {M : CKModel P} [DecidableEq V]
    {env : V → Set M.W} {φ : Formula P V} {pos : Position P V M.W}
    (h : ¬ IsTerminal M env φ pos) : ∃ pos', EvalStep M env φ pos pos' := by
  by_contra hnone; apply h; intro pos' hstep; exact hnone ⟨pos', hstep⟩

/-- Evaluation game $\mathcal{G}(M, w \models \varphi)$ parameterized by valuation `env`. -/
structure EvalGame (P : Type u) (V : Type v) : Type (max u v (w + 1)) where
  /-- Underlying bi-relational $\mathsf{CK}$-model. -/
  model : CKModel.{u, w} P
  /-- Variable valuation mapping free variables to sets of worlds. -/
  env : V → Set model.W
  /-- Initial world of the game. -/
  world : model.W
  /-- Formula evaluated by the game. -/
  formula : Formula P V

namespace EvalGame

/-- Initial verifier position `.main G.world G.formula .verifier` of `G`. -/
@[simp, grind =]
def startPos {P : Type u} {V : Type v} (G : EvalGame.{u, v, w} P V) : Position P V G.model.W :=
  .main G.world G.formula .verifier

/-- Single-step relation of the evaluation game `G`. -/
abbrev Step {P : Type u} {V : Type v} [DecidableEq V] (G : EvalGame.{u, v, w} P V) :
    Position P V G.model.W → Position P V G.model.W → Prop :=
  EvalStep G.model G.env G.formula

end EvalGame

/-! ### Fixed-Point Enumeration and Role Invariance -/

/-- Preorder list of fixed-point subformulas `(op, x, body)` in `φ` (outer binders first). -/
@[simp, grind =]
def fixOpsList {P : Type u} {V : Type v} : Formula P V → List (FixOp × V × Formula P V)
  | .prop _ | .var _ | .bot | .top => []
  | .neg ψ | .box ψ | .dia ψ => fixOpsList ψ
  | .and ψ θ | .or ψ θ | .imp ψ θ => fixOpsList ψ ++ fixOpsList θ
  | .mu x ψ => (.mu, x, ψ) :: fixOpsList ψ
  | .nu x ψ => (.nu, x, ψ) :: fixOpsList ψ

section FixOpsListLemmas

variable {P : Type u} {V : Type v}

lemma fixOpsList_map_var (φ : Formula P V) :
    (fixOpsList φ).map (fun p ↦ p.2.1) = φ.bindersList := by
  induction φ <;> simp [*]

lemma mem_fixOpsList_iff_mem_subformulas [DecidableEq P] [DecidableEq V]
    (φ : Formula P V) (op : FixOp) (x : V) (body : Formula P V) :
    (op, x, body) ∈ fixOpsList φ ↔ Formula.fixOp op x body ∈ φ.subformulas := by
  induction φ with
  | prop _ | var _ | bot | top => cases op <;> simp
  | neg _ ih | box _ ih | dia _ ih => cases op <;> simp [ih]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => cases op <;> simp [ih₁, ih₂]
  | mu _ _ ih | nu _ _ ih => cases op <;> simp [ih]

lemma fixOpsList_nodup [DecidableEq V] {φ : Formula P V} (hu : φ.UniqueBinders) :
    (fixOpsList φ).Nodup := by
  have hnodup : ((fixOpsList φ).map (fun p ↦ p.2.1)).Nodup := by
    rw [fixOpsList_map_var]; exact hu.nodup
  exact List.Nodup.of_map _ hnodup

lemma bin_binders_disjoint [DecidableEq V] {ψ₁ ψ₂ : Formula P V}
    (hnd : (ψ₁.bindersList ++ ψ₂.bindersList).Nodup) :
    ∀ a ∈ ψ₁.boundVars, ∀ b ∈ ψ₂.boundVars, a ≠ b := by
  have h : ψ₁.bindersList.Nodup ∧ ψ₂.bindersList.Nodup ∧
      ∀ a ∈ ψ₁.boundVars, ∀ b ∈ ψ₂.boundVars, a ≠ b := by
    simpa [List.nodup_append] using hnd
  exact h.2.2

lemma fix_not_mem_body_boundVars [DecidableEq V] {y : V} {ψ : Formula P V}
    (hnd : (y :: ψ.bindersList).Nodup) : y ∉ ψ.boundVars := by
  have h : y ∉ ψ.boundVars ∧ ψ.bindersList.Nodup := by
    simpa [List.nodup_cons] using hnd
  exact h.1

lemma fixOpsList_order [DecidableEq P] [DecidableEq V] {φ : Formula P V}
    (hu : φ.UniqueBinders) :
    ∀ ⦃i j : ℕ⦄ (hi : i < (fixOpsList φ).length) (hj : j < (fixOpsList φ).length), i < j →
      let p := (fixOpsList φ)[i]
      let q := (fixOpsList φ)[j]
      Formula.fixOp p.1 p.2.1 p.2.2 ∉ (Formula.fixOp q.1 q.2.1 q.2.2).subformulas := by
  induction φ with
  | prop _ | var _ | bot | top => intro i _ hi; simp at hi
  | neg ψ ih | box ψ ih | dia ψ ih => exact ih hu
  | and ψ₁ ψ₂ ih₁ ih₂ | or ψ₁ ψ₂ ih₁ ih₂ | imp ψ₁ ψ₂ ih₁ ih₂ =>
      intro i j hi hj hij
      have hu₁ : ψ₁.UniqueBinders := hu.subformula (by simp)
      have hu₂ : ψ₂.UniqueBinders := hu.subformula (by simp)
      simp only [fixOpsList, List.length_append] at hi hj
      by_cases hj₁ : j < (fixOpsList ψ₁).length
      · have hi₁ : i < (fixOpsList ψ₁).length := Nat.lt_trans hij hj₁
        simpa [fixOpsList, List.getElem_append_left hi₁, List.getElem_append_left hj₁] using
          ih₁ hu₁ hi₁ hj₁ hij
      · have hj₂ : j - (fixOpsList ψ₁).length < (fixOpsList ψ₂).length := by omega
        by_cases hi₁ : i < (fixOpsList ψ₁).length
        · simp only [fixOpsList, List.getElem_append_left hi₁,
            List.getElem_append_right (Nat.not_lt.mp hj₁)]
          set p := (fixOpsList ψ₁)[i]
          set q := (fixOpsList ψ₂)[j - (fixOpsList ψ₁).length]
          intro hmem
          have hp : (p.1, p.2.1, p.2.2) ∈ fixOpsList ψ₁ := List.getElem_mem hi₁
          have hq : (q.1, q.2.1, q.2.2) ∈ fixOpsList ψ₂ := List.getElem_mem hj₂
          have hmem₁ := (mem_fixOpsList_iff_mem_subformulas ψ₁ p.1 p.2.1 p.2.2).1 hp
          have hmem₂ := (mem_fixOpsList_iff_mem_subformulas ψ₂ q.1 q.2.1 q.2.2).1 hq
          have hmem' := Formula.mem_subformulas_trans hmem hmem₂
          have hx₁ : p.2.1 ∈ ψ₁.boundVars :=
            (Formula.mem_boundVars_iff_exists_fixOp ψ₁ p.2.1).2 ⟨p.1, p.2.2, hmem₁⟩
          have hx₂ : p.2.1 ∈ ψ₂.boundVars :=
            (Formula.mem_boundVars_iff_exists_fixOp ψ₂ p.2.1).2 ⟨p.1, p.2.2, hmem'⟩
          exact bin_binders_disjoint hu.nodup p.2.1 hx₁ p.2.1 hx₂ rfl
        · have hi₂ : i - (fixOpsList ψ₁).length < (fixOpsList ψ₂).length := by omega
          simpa [fixOpsList, List.getElem_append_right (Nat.not_lt.mp hi₁),
            List.getElem_append_right (Nat.not_lt.mp hj₁)] using
            ih₂ hu₂ hi₂ hj₂ (by omega)
  | mu y ψ ih | nu y ψ ih =>
      intro i j hi hj hij
      have hu' : ψ.UniqueBinders := hu.subformula (by simp)
      cases j with
      | zero => omega
      | succ j' =>
          have hj' : j' < (fixOpsList ψ).length := by simpa [fixOpsList] using hj
          cases i with
          | zero =>
              simp only [fixOpsList, List.getElem_cons_zero, List.getElem_cons_succ]
              set q := (fixOpsList ψ)[j']
              intro hmem
              have hq : (q.1, q.2.1, q.2.2) ∈ fixOpsList ψ := List.getElem_mem hj'
              have hmemq := (mem_fixOpsList_iff_mem_subformulas ψ q.1 q.2.1 q.2.2).1 hq
              have hmem' := Formula.mem_subformulas_trans hmem hmemq
              have hyψ : y ∈ ψ.boundVars :=
                (Formula.mem_boundVars_iff_exists_fixOp ψ y).2 ⟨_, _, hmem'⟩
              exact fix_not_mem_body_boundVars hu.nodup hyψ
          | succ i' =>
              have hi' : i' < (fixOpsList ψ).length := by simpa [fixOpsList] using hi
              simpa [fixOpsList] using ih hu' hi' hj' (Nat.succ_lt_succ_iff.mp hij)

end FixOpsListLemmas

/-- Syntactic polarity check: `true` iff `ξ` occurs inside `θ` at parity `flip` (`false` =
positive/`verifier`, `true` = negative/`refuter`). -/
@[simp, grind =]
def occursAtFlip {P : Type u} {V : Type v} [DecidableEq P] [DecidableEq V]
    (ξ : Formula P V) (flip : Bool) (θ : Formula P V) : Bool :=
  (decide (ξ = θ) && !flip) ||
    match θ with
    | .prop _ | .var _ | .bot | .top => false
    | .neg α => occursAtFlip ξ (!flip) α
    | .and α β | .or α β => occursAtFlip ξ flip α || occursAtFlip ξ flip β
    | .imp α β => occursAtFlip ξ (!flip) α || occursAtFlip ξ flip β
    | .box α | .dia α | .mu _ α | .nu _ α => occursAtFlip ξ flip α

section RoleInvariance

variable {P : Type u} {V : Type v} [DecidableEq P] [DecidableEq V]

lemma mem_subformulas_of_occursAtFlip {ξ θ : Formula P V} {flip : Bool}
    (h : occursAtFlip ξ flip θ = true) : ξ ∈ θ.subformulas := by
  induction θ generalizing flip with
  | prop _ | var _ | bot | top =>
      simp only [occursAtFlip, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq] at h
      simp [h.1]
  | neg _ ih | box _ ih | dia _ ih | mu _ _ ih | nu _ _ ih =>
      simp only [occursAtFlip, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨rfl, _⟩ | h; exacts [by simp, Finset.mem_insert_of_mem (ih h)]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
      simp only [occursAtFlip, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨rfl, _⟩ | h₁ | h₂
      · simp
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ih₁ h₁))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ih₂ h₂))

lemma var_mem_freeVars_of_mem_subformulas {x : V} {θ : Formula P V}
    (hmem : Formula.var x ∈ θ.subformulas) (hnb : x ∉ θ.boundVars) : x ∈ θ.freeVars := by
  induction θ with
  | prop _ | bot | top => simp at hmem
  | var y => simp_all
  | neg ψ ih | box ψ ih | dia ψ ih =>
      have h : Formula.var x ∈ ψ.subformulas := by simpa using hmem
      exact ih h hnb
  | and ψ₁ ψ₂ ih₁ ih₂ | or ψ₁ ψ₂ ih₁ ih₂ | imp ψ₁ ψ₂ ih₁ ih₂ =>
      have hnb' : x ∉ ψ₁.boundVars ∧ x ∉ ψ₂.boundVars := by simpa using hnb
      have h : Formula.var x ∈ ψ₁.subformulas ∨ Formula.var x ∈ ψ₂.subformulas := by
        simpa using hmem
      rcases h with h | h
      · exact Finset.mem_union_left _ (ih₁ h hnb'.1)
      · exact Finset.mem_union_right _ (ih₂ h hnb'.2)
  | mu y ψ ih | nu y ψ ih =>
      have hnb' : x ≠ y ∧ x ∉ ψ.boundVars := by simpa using hnb
      have h : Formula.var x ∈ ψ.subformulas := by simpa using hmem
      exact Finset.mem_erase.mpr ⟨hnb'.1, ih h hnb'.2⟩

lemma mem_subformulas_freeVars_bound_ancestor {x : V} {φ sub : Formula P V}
    (hu : φ.UniqueBinders) (hsub : sub ∈ φ.subformulas)
    (hxf : x ∈ sub.freeVars) (hxb : x ∈ φ.boundVars) :
    ∃ op body, findFixOp? x φ = some (op, body) ∧ sub ∈ body.subformulas := by
  have ⟨op, body, hmem⟩ := (Formula.mem_boundVars_iff_exists_fixOp φ x).1 hxb
  have hfind := (findFixOp?_eq_some_iff_of_uniqueBinders hu).2 hmem
  refine ⟨op, body, hfind, ?_⟩
  clear hfind
  induction φ with
  | prop _ | var _ | bot | top => simp at hxb
  | neg ψ ih =>
      have hsub' : sub = ψ.neg ∨ sub ∈ ψ.subformulas := by simpa using hsub
      have hmem' : Formula.fixOp op x body = ψ.neg ∨
          Formula.fixOp op x body ∈ ψ.subformulas := by simpa using hmem
      rcases hsub' with rfl | hsub'
      · exact absurd hxf (Finset.disjoint_left.1 hu.disjoint hxb)
      · rcases hmem' with hmem' | hmem'
        · cases op <;> cases hmem'
        · exact ih (hu.subformula (by simp)) hsub' hxb hmem'
  | box ψ ih =>
      have hsub' : sub = ψ.box ∨ sub ∈ ψ.subformulas := by simpa using hsub
      have hmem' : Formula.fixOp op x body = ψ.box ∨
          Formula.fixOp op x body ∈ ψ.subformulas := by simpa using hmem
      rcases hsub' with rfl | hsub'
      · exact absurd hxf (Finset.disjoint_left.1 hu.disjoint hxb)
      · rcases hmem' with hmem' | hmem'
        · cases op <;> cases hmem'
        · exact ih (hu.subformula (by simp)) hsub' hxb hmem'
  | dia ψ ih =>
      have hsub' : sub = ψ.dia ∨ sub ∈ ψ.subformulas := by simpa using hsub
      have hmem' : Formula.fixOp op x body = ψ.dia ∨
          Formula.fixOp op x body ∈ ψ.subformulas := by simpa using hmem
      rcases hsub' with rfl | hsub'
      · exact absurd hxf (Finset.disjoint_left.1 hu.disjoint hxb)
      · rcases hmem' with hmem' | hmem'
        · cases op <;> cases hmem'
        · exact ih (hu.subformula (by simp)) hsub' hxb hmem'
  | and α β ih₁ ih₂ | or α β ih₁ ih₂ | imp α β ih₁ ih₂ =>
      have hu₁ : α.UniqueBinders := hu.subformula (by simp)
      have hu₂ : β.UniqueBinders := hu.subformula (by simp)
      have hsub' : sub ∈ α.subformulas ∨ sub ∈ β.subformulas := by
        by_contra hnot
        simp only [not_or] at hnot
        exact absurd hxf (by
          first
          | exact (by simpa [hnot.1, hnot.2] using hsub : sub = α.and β) ▸
              (Finset.disjoint_left.1 hu.disjoint hxb)
          | exact (by simpa [hnot.1, hnot.2] using hsub : sub = α.or β) ▸
              (Finset.disjoint_left.1 hu.disjoint hxb)
          | exact (by simpa [hnot.1, hnot.2] using hsub : sub = α.imp β) ▸
              (Finset.disjoint_left.1 hu.disjoint hxb))
      have hmem' : Formula.fixOp op x body ∈ α.subformulas ∨
          Formula.fixOp op x body ∈ β.subformulas := by
        have hm := (mem_fixOpsList_iff_mem_subformulas _ op x body).2 hmem
        simpa [mem_fixOpsList_iff_mem_subformulas] using hm
      rcases hsub' with hsub' | hsub'
      · rcases hmem' with hmem' | hmem'
        · exact ih₁ hu₁ hsub'
            ((Formula.mem_boundVars_iff_exists_fixOp α x).2 ⟨op, body, hmem'⟩) hmem'
        · have hxβ : x ∈ β.boundVars :=
            (Formula.mem_boundVars_iff_exists_fixOp β x).2 ⟨op, body, hmem'⟩
          have hfx := Formula.freeVars_subset_of_mem_subformulas hsub' hxf
          simp only [Finset.mem_union] at hfx
          rcases hfx with hfx | hfx
          · exact absurd (by simp [hfx]) (Finset.disjoint_left.1 hu.disjoint hxb)
          · exact absurd rfl (bin_binders_disjoint hu.nodup x hfx x hxβ)
      · rcases hmem' with hmem' | hmem'
        · have hxα : x ∈ α.boundVars :=
            (Formula.mem_boundVars_iff_exists_fixOp α x).2 ⟨op, body, hmem'⟩
          have hfx := Formula.freeVars_subset_of_mem_subformulas hsub' hxf
          simp only [Finset.mem_union] at hfx
          rcases hfx with hfx | hfx
          · exact absurd (by simp [hfx]) (Finset.disjoint_left.1 hu.disjoint hxb)
          · exact absurd rfl (bin_binders_disjoint hu.nodup x hxα x hfx)
        · exact ih₂ hu₂ hsub'
            ((Formula.mem_boundVars_iff_exists_fixOp β x).2 ⟨op, body, hmem'⟩) hmem'
  | mu y α ih | nu y α ih =>
      have hsub' : sub ∈ α.subformulas := by
        by_contra hnot
        exact absurd hxf (by
          first
          | exact (by simpa [hnot] using hsub : sub = .mu y α) ▸
              (Finset.disjoint_left.1 hu.disjoint hxb)
          | exact (by simpa [hnot] using hsub : sub = .nu y α) ▸
              (Finset.disjoint_left.1 hu.disjoint hxb))
      have hm := (mem_fixOpsList_iff_mem_subformulas _ op x body).2 hmem
      by_cases hmem' : Formula.fixOp op x body ∈ α.subformulas
      · have hyx : y ≠ x := fun h ↦ by
          subst h
          exact fix_not_mem_body_boundVars hu.nodup
            ((Formula.mem_boundVars_iff_exists_fixOp α y).2 ⟨op, body, hmem'⟩)
        exact ih (hu.subformula (by simp)) hsub'
          ((Formula.mem_boundVars_iff_exists_fixOp α x).2 ⟨op, body, hmem'⟩) hmem'
      · have hm'' : (op = .mu ∧ x = y ∧ body = α) ∨ (op = .nu ∧ x = y ∧ body = α) := by
          simp only [fixOpsList, List.mem_cons, Prod.mk.injEq,
            mem_fixOpsList_iff_mem_subformulas, hmem', or_false] at hm
          first | exact Or.inl hm | exact Or.inr hm
        rcases hm'' with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> exact hsub'

private lemma occursAtFlip_self (ξ : Formula P V) : occursAtFlip ξ false ξ = true := by
  cases ξ <;> simp

private lemma occursAtFlip_trans {ξ ζ θ : Formula P V} {f₁ f₂ : Bool}
    (h₁ : occursAtFlip ξ f₁ ζ = true) (h₂ : occursAtFlip ζ f₂ θ = true) :
    occursAtFlip ξ (xor f₁ f₂) θ = true := by
  induction θ generalizing f₂ with
  | prop _ | var _ | bot | top =>
      simp only [occursAtFlip, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq] at h₂
      rcases h₂ with ⟨rfl, hf₂⟩
      have hf : f₂ = false := by cases f₂ <;> simp_all
      subst hf; simp only [Bool.xor_false]; exact h₁
  | neg _ ih =>
      simp only [occursAtFlip, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h₂
      rcases h₂ with ⟨rfl, hf₂⟩ | h₂
      · have hf : f₂ = false := by cases f₂ <;> simp_all
        subst hf; cases f₁ <;> simpa using h₁
      · simp only [occursAtFlip, Bool.or_eq_true]
        right; cases f₁ <;> cases f₂ <;> simpa using ih h₂
  | box _ ih | dia _ ih | mu _ _ ih | nu _ _ ih =>
      simp only [occursAtFlip, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h₂
      rcases h₂ with ⟨rfl, hf₂⟩ | h₂
      · have hf : f₂ = false := by cases f₂ <;> simp_all
        subst hf; cases f₁ <;> simpa using h₁
      · simp only [occursAtFlip, Bool.or_eq_true]; exact Or.inr (ih h₂)
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
      simp only [occursAtFlip, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h₂
      rcases h₂ with ⟨rfl, hf₂⟩ | h₂ | h₂
      · have hf : f₂ = false := by cases f₂ <;> simp_all
        subst hf; cases f₁ <;> simpa using h₁
      · simp only [occursAtFlip, Bool.or_eq_true]; exact Or.inr (Or.inl (ih₁ h₂))
      · simp only [occursAtFlip, Bool.or_eq_true]; exact Or.inr (Or.inr (ih₂ h₂))
  | imp _ _ ih₁ ih₂ =>
      simp only [occursAtFlip, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h₂
      rcases h₂ with ⟨rfl, hf₂⟩ | h₂ | h₂
      · have hf : f₂ = false := by cases f₂ <;> simp_all
        subst hf; cases f₁ <;> simpa using h₁
      · simp only [occursAtFlip, Bool.or_eq_true]
        exact Or.inr (Or.inl (by cases f₁ <;> cases f₂ <;> simpa using ih₁ h₂))
      · simp only [occursAtFlip, Bool.or_eq_true]; exact Or.inr (Or.inr (ih₂ h₂))

private lemma flip_eq_of_occursAtFlip_var {x : V} {α : Formula P V} :
    (∀ flip, OccursPos x α → x ∉ α.boundVars → occursAtFlip (.var x) flip α = true →
      flip = false) ∧
    (∀ flip, OccursNeg x α → x ∉ α.boundVars → occursAtFlip (.var x) flip α = true →
      flip = true) := by
  induction α with
  | prop _ | bot | top => simp
  | var y =>
      refine ⟨fun flip _ _ h ↦ ?_, fun flip hneg _ h ↦ ?_⟩
      · simp only [occursAtFlip, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq] at h
        cases flip <;> simp_all
      · simp only [occursAtFlip, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq] at h
        cases h.1; simp at hneg
  | neg β ih =>
      refine ⟨fun flip hp hnb h ↦ ?_, fun flip hn hnb h ↦ ?_⟩
      · have := ih.2 (!flip) hp hnb (by simpa using h); cases flip <;> simp_all
      · have := ih.1 (!flip) hn hnb (by simpa using h); cases flip <;> simp_all
  | box β ih | dia β ih =>
      exact ⟨fun flip hp hnb h ↦ ih.1 flip hp hnb (by simpa using h),
        fun flip hn hnb h ↦ ih.2 flip hn hnb (by simpa using h)⟩
  | and β γ ih₁ ih₂ | or β γ ih₁ ih₂ =>
      refine ⟨fun flip hp hnb h ↦ ?_, fun flip hn hnb h ↦ ?_⟩
      · have hnb' : x ∉ β.boundVars ∧ x ∉ γ.boundVars := by simpa using hnb
        simp only [occursPos_and, occursPos_or] at hp
        simp only [occursAtFlip, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨h1, _⟩ | h | h
        · cases h1
        · exact ih₁.1 flip hp.1 hnb'.1 h
        · exact ih₂.1 flip hp.2 hnb'.2 h
      · have hnb' : x ∉ β.boundVars ∧ x ∉ γ.boundVars := by simpa using hnb
        simp only [occursNeg_and, occursNeg_or] at hn
        simp only [occursAtFlip, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨h1, _⟩ | h | h
        · cases h1
        · exact ih₁.2 flip hn.1 hnb'.1 h
        · exact ih₂.2 flip hn.2 hnb'.2 h
  | imp β γ ih₁ ih₂ =>
      refine ⟨fun flip hp hnb h ↦ ?_, fun flip hn hnb h ↦ ?_⟩
      · have hnb' : x ∉ β.boundVars ∧ x ∉ γ.boundVars := by simpa using hnb
        simp only [occursPos_imp] at hp
        simp only [occursAtFlip, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨h1, _⟩ | h | h
        · cases h1
        · have := ih₁.2 (!flip) hp.1 hnb'.1 h; cases flip <;> simp_all
        · exact ih₂.1 flip hp.2 hnb'.2 h
      · have hnb' : x ∉ β.boundVars ∧ x ∉ γ.boundVars := by simpa using hnb
        simp only [occursNeg_imp] at hn
        simp only [occursAtFlip, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨h1, _⟩ | h | h
        · cases h1
        · have := ih₁.1 (!flip) hn.1 hnb'.1 h; cases flip <;> simp_all
        · exact ih₂.2 flip hn.2 hnb'.2 h
  | mu y β ih | nu y β ih =>
      refine ⟨fun flip hp hnb h ↦ ?_, fun flip hn hnb h ↦ ?_⟩
      · have hnb' : x ≠ y ∧ x ∉ β.boundVars := by simpa using hnb
        simp only [occursPos_mu, occursPos_nu] at hp
        simp only [occursAtFlip, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨h1, _⟩ | h
        · cases h1
        · exact ih.1 flip (hp.resolve_left (fun heq ↦ hnb'.1 heq.symm)) hnb'.2 h
      · have hnb' : x ≠ y ∧ x ∉ β.boundVars := by simpa using hnb
        simp only [occursNeg_mu, occursNeg_nu] at hn
        simp only [occursAtFlip, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨h1, _⟩ | h
        · cases h1
        · exact ih.2 flip (hn.resolve_left (fun heq ↦ hnb'.1 heq.symm)) hnb'.2 h

private lemma not_occursAtFlip_var_of_not_mem_boundVars {x : V} {θ : Formula P V} {flip : Bool}
    (hnb : x ∉ θ.boundVars) (hnf : x ∉ θ.freeVars) : occursAtFlip (.var x) flip θ = false := by
  cases h : occursAtFlip (.var x) flip θ with
  | false => rfl
  | true => exact absurd (var_mem_freeVars_of_mem_subformulas
      (mem_subformulas_of_occursAtFlip h) hnb) hnf

private lemma occursAtFlip_var_imp_fixOp {x : V} {θ body : Formula P V} {op : FixOp} {flip : Bool}
    (hwf : θ.IsWf) (hu : θ.UniqueBinders) (hfind : findFixOp? x θ = some (op, body))
    (hocc : occursAtFlip (.var x) flip θ = true) :
    occursAtFlip (Formula.fixOp op x body) flip θ = true := by
  induction θ generalizing flip with
  | prop _ | var _ | bot | top => simp at hfind
  | neg ψ ih | box ψ ih | dia ψ ih =>
      have hwf' : ψ.IsWf := by simpa using hwf
      have hu' : ψ.UniqueBinders := hu.subformula (by simp)
      simp only [findFixOp?] at hfind
      simp only [occursAtFlip, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hocc ⊢
      rcases hocc with ⟨h1, _⟩ | hocc
      · cases h1
      · exact Or.inr (ih hwf' hu' hfind hocc)
  | and α β ih₁ ih₂ | or α β ih₁ ih₂ | imp α β ih₁ ih₂ =>
      have hwf' : α.IsWf ∧ β.IsWf := by simpa using hwf
      have hu₁ : α.UniqueBinders := hu.subformula (by simp)
      have hu₂ : β.UniqueBinders := hu.subformula (by simp)
      have hu_disj : Disjoint (α.boundVars ∪ β.boundVars) (α.freeVars ∪ β.freeVars) := hu.disjoint
      simp only [findFixOp?] at hfind
      simp only [occursAtFlip, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hocc ⊢
      rcases hocc with ⟨h1, _⟩ | hocc₁ | hocc₂
      · cases h1
      · cases h₁ : findFixOp? x α with
        | some p =>
            rw [h₁] at hfind; simp only [Option.some_or, Option.some.injEq] at hfind
            subst hfind; exact Or.inr (Or.inl (ih₁ hwf'.1 hu₁ h₁ hocc₁))
        | none =>
            rw [h₁] at hfind; simp only [Option.none_or] at hfind
            have hxβ : x ∈ β.boundVars :=
              (Formula.mem_boundVars_iff_exists_fixOp β x).2
                ⟨op, body, fixOp_mem_subformulas_of_findFixOp? hfind⟩
            have hnbα : x ∉ α.boundVars := fun h ↦ by
              obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (findFixOp?_isSome_of_mem_boundVars h)
              rw [hq] at h₁; cases h₁
            have hnfα : x ∉ α.freeVars := fun h ↦
              Finset.disjoint_left.1 hu_disj
                (Finset.mem_union_right _ hxβ) (Finset.mem_union_left _ h)
            simp [not_occursAtFlip_var_of_not_mem_boundVars hnbα hnfα] at hocc₁
      · cases h₁ : findFixOp? x α with
        | some p =>
            rw [h₁] at hfind; simp only [Option.some_or, Option.some.injEq] at hfind
            subst hfind
            have hxα : x ∈ α.boundVars :=
              (Formula.mem_boundVars_iff_exists_fixOp α x).2
                ⟨op, body, fixOp_mem_subformulas_of_findFixOp? h₁⟩
            have hnbβ : x ∉ β.boundVars := fun h ↦
              bin_binders_disjoint hu.nodup x hxα x h rfl
            have hnfβ : x ∉ β.freeVars := fun h ↦
              Finset.disjoint_left.1 hu_disj
                (Finset.mem_union_left _ hxα) (Finset.mem_union_right _ h)
            simp [not_occursAtFlip_var_of_not_mem_boundVars hnbβ hnfβ] at hocc₂
        | none =>
            rw [h₁] at hfind; simp only [Option.none_or] at hfind
            exact Or.inr (Or.inr (ih₂ hwf'.2 hu₂ hfind hocc₂))
  | mu y α ih | nu y α ih =>
      have hwf' : OccursPos y α ∧ α.IsWf := by simpa using hwf
      have hu' : α.UniqueBinders := hu.subformula (by simp)
      simp only [findFixOp?] at hfind
      by_cases hy : y = x
      · subst hy; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hfind
        rcases hfind with ⟨rfl, rfl⟩
        have hnd : y ∉ α.boundVars := fix_not_mem_body_boundVars hu.nodup
        simp only [occursAtFlip, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hocc
        have hf : flip = false := by
          rcases hocc with ⟨h1, _⟩ | hocc
          · cases h1
          · exact flip_eq_of_occursAtFlip_var.1 flip hwf'.1 hnd hocc
        subst hf; simp
      · simp only [hy, ↓reduceIte] at hfind
        simp only [occursAtFlip, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hocc ⊢
        rcases hocc with ⟨h1, _⟩ | hocc
        · cases h1
        · exact Or.inr (ih hwf'.2 hu' hfind hocc)

private lemma occursAtFlip_fixOp_unique {op : FixOp} {x : V} {body θ : Formula P V}
    {f₁ f₂ : Bool} (hu : θ.UniqueBinders)
    (h₁ : occursAtFlip (Formula.fixOp op x body) f₁ θ = true)
    (h₂ : occursAtFlip (Formula.fixOp op x body) f₂ θ = true) : f₁ = f₂ := by
  induction θ generalizing f₁ f₂ with
  | prop _ | var _ | bot | top =>
      simp only [occursAtFlip, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq] at h₁
      cases op <;> cases h₁.1
  | neg ψ ih | box ψ ih | dia ψ ih =>
      have hu' : ψ.UniqueBinders := hu.subformula (by simp)
      simp only [occursAtFlip, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂
      rcases h₁ with ⟨h1, _⟩ | h₁
      · cases op <;> cases h1
      · rcases h₂ with ⟨h2, _⟩ | h₂
        · cases op <;> cases h2
        · have := ih hu' h₁ h₂; cases f₁ <;> cases f₂ <;> simp_all
  | and α β ih₁ ih₂ | or α β ih₁ ih₂ | imp α β ih₁ ih₂ =>
      have hu₁ : α.UniqueBinders := hu.subformula (by simp)
      have hu₂ : β.UniqueBinders := hu.subformula (by simp)
      simp only [occursAtFlip, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂
      rcases h₁ with ⟨h1, _⟩ | h₁ | h₁
      · cases op <;> cases h1
      · rcases h₂ with ⟨h2, _⟩ | h₂ | h₂
        · cases op <;> cases h2
        · have := ih₁ hu₁ h₁ h₂; cases f₁ <;> cases f₂ <;> simp_all
        · have hx₁ : x ∈ α.boundVars := (Formula.mem_boundVars_iff_exists_fixOp α x).2
            ⟨op, body, mem_subformulas_of_occursAtFlip h₁⟩
          have hx₂ : x ∈ β.boundVars := (Formula.mem_boundVars_iff_exists_fixOp β x).2
            ⟨op, body, mem_subformulas_of_occursAtFlip h₂⟩
          exact absurd rfl (bin_binders_disjoint hu.nodup x hx₁ x hx₂)
      · rcases h₂ with ⟨h2, _⟩ | h₂ | h₂
        · cases op <;> cases h2
        · have hx₁ : x ∈ β.boundVars := (Formula.mem_boundVars_iff_exists_fixOp β x).2
            ⟨op, body, mem_subformulas_of_occursAtFlip h₁⟩
          have hx₂ : x ∈ α.boundVars := (Formula.mem_boundVars_iff_exists_fixOp α x).2
            ⟨op, body, mem_subformulas_of_occursAtFlip h₂⟩
          exact absurd rfl (bin_binders_disjoint hu.nodup x hx₂ x hx₁)
        · exact ih₂ hu₂ h₁ h₂
  | mu y α ih | nu y α ih =>
      have hu' : α.UniqueBinders := hu.subformula (by simp)
      simp only [occursAtFlip, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂
      rcases h₁ with ⟨h1, hf₁⟩ | h₁
      · rcases h₂ with ⟨h2, hf₂⟩ | h₂
        · cases f₁ <;> cases f₂ <;> simp_all
        · have hyx : y = x := by cases op <;> cases h1; rfl
          subst hyx
          have hxα : y ∈ α.boundVars := (Formula.mem_boundVars_iff_exists_fixOp α y).2
            ⟨op, body, mem_subformulas_of_occursAtFlip h₂⟩
          exact absurd hxα (fix_not_mem_body_boundVars hu.nodup)
      · rcases h₂ with ⟨h2, _⟩ | h₂
        · have hyx : y = x := by cases op <;> cases h2; rfl
          subst hyx
          have hxα : y ∈ α.boundVars := (Formula.mem_boundVars_iff_exists_fixOp α y).2
            ⟨op, body, mem_subformulas_of_occursAtFlip h₁⟩
          exact absurd hxα (fix_not_mem_body_boundVars hu.nodup)
        · exact ih hu' h₁ h₂

private lemma evalStep_preserves_occursAtFlip {M : CKModel P} {env : V → Set M.W}
    {φ : Formula P V} (hwf : φ.IsWf) (hu : φ.UniqueBinders)
    {pos pos' : Position P V M.W}
    (hocc : occursAtFlip pos.formula (pos.role == .refuter) φ = true)
    (hstep : EvalStep M env φ pos pos') :
    occursAtFlip pos'.formula (pos'.role == .refuter) φ = true := by
  obtain ⟨_, h⟩ := hstep
  cases pos with
  | main v ψ r =>
      cases ψ with
      | prop _ | bot | top => cases h
      | var x =>
          dsimp only at h
          cases hfind : findFixOp? x φ with
          | none => rw [hfind] at h; cases h
          | some p =>
              rw [hfind] at h; subst h
              exact occursAtFlip_var_imp_fixOp hwf hu hfind hocc
      | neg α =>
          rcases h with ⟨u, _, rfl⟩
          have h' : occursAtFlip α true α.neg = true := by simp [occursAtFlip_self]
          cases r <;> exact occursAtFlip_trans h' hocc
      | and α β =>
          rcases h with rfl | rfl
          · simpa using occursAtFlip_trans (ξ := α) (ζ := α.and β) (f₁ := false)
              (by simp [occursAtFlip_self]) hocc
          · simpa using occursAtFlip_trans (ξ := β) (ζ := α.and β) (f₁ := false)
              (by simp [occursAtFlip_self]) hocc
      | or α β =>
          rcases h with rfl | rfl
          · simpa using occursAtFlip_trans (ξ := α) (ζ := α.or β) (f₁ := false)
              (by simp [occursAtFlip_self]) hocc
          · simpa using occursAtFlip_trans (ξ := β) (ζ := α.or β) (f₁ := false)
              (by simp [occursAtFlip_self]) hocc
      | imp α β => rcases h with ⟨u, _, rfl⟩; exact hocc
      | box α | dia α => rcases h with ⟨u, _, rfl⟩; exact hocc
      | mu x α =>
          subst h
          simpa using occursAtFlip_trans (ξ := α) (ζ := .mu x α) (f₁ := false)
            (by simp [occursAtFlip_self]) hocc
      | nu x α =>
          subst h
          simpa using occursAtFlip_trans (ξ := α) (ζ := .nu x α) (f₁ := false)
            (by simp [occursAtFlip_self]) hocc
  | diaAux v ψ r =>
      rcases h with ⟨u, _, rfl⟩
      simpa using occursAtFlip_trans (ξ := ψ) (ζ := ψ.dia) (f₁ := false)
        (by simp [occursAtFlip_self]) hocc
  | boxAux v ψ r =>
      rcases h with ⟨u, _, rfl⟩
      simpa using occursAtFlip_trans (ξ := ψ) (ζ := ψ.box) (f₁ := false)
        (by simp [occursAtFlip_self]) hocc
  | impAux v ψ θ r =>
      rcases h with rfl | rfl
      · have h' : occursAtFlip ψ true (ψ.imp θ) = true := by simp [occursAtFlip_self]
        cases r <;> exact occursAtFlip_trans h' hocc
      · simpa using occursAtFlip_trans (ξ := θ) (ζ := ψ.imp θ) (f₁ := false)
          (by simp [occursAtFlip_self]) hocc

private lemma reachable_occursAtFlip {M : CKModel P} {env : V → Set M.W}
    {φ : Formula P V} (hwf : φ.IsWf) (hu : φ.UniqueBinders) {w : M.W}
    {pos : Position P V M.W}
    (hreach : Relation.ReflTransGen (EvalStep M env φ) (.main w φ .verifier) pos) :
    occursAtFlip pos.formula (pos.role == .refuter) φ = true := by
  induction hreach with
  | refl =>
      simp only [Position.formula, Position.role]
      change occursAtFlip φ false φ = true
      exact occursAtFlip_self φ
  | tail _ hstep ih => exact evalStep_preserves_occursAtFlip hwf hu ih hstep

end RoleInvariance

/-- Unique role held by player `P1` whenever the fixed-point subformula `fixOp op x body` is
reached from the initial verifier position of `φ`. -/
def fixReachRole {P : Type u} {V : Type v} [DecidableEq P] [DecidableEq V]
    (φ : Formula P V) (op : FixOp) (x : V) (body : Formula P V) : Role :=
  if occursAtFlip (Formula.fixOp op x body) false φ then .verifier else .refuter

/-- Ownership of a fixed-point subformula `fixOp op x body` in `φ` (`P1` iff `(verifier, nu)`
or `(refuter, mu)`). -/
def fixOwnedByP1 {P : Type u} {V : Type v} [DecidableEq P] [DecidableEq V]
    (φ : Formula P V) (op : FixOp) (x : V) (body : Formula P V) : Bool :=
  (fixReachRole φ op x body == .verifier && op == .nu) ||
    (fixReachRole φ op x body == .refuter && op == .mu)

/-- Player owning the fixed-point subformula `fixOp op x body` in `φ`. -/
def fixOwner {P : Type u} {V : Type v} [DecidableEq P] [DecidableEq V]
    (φ : Formula P V) (op : FixOp) (x : V) (body : Formula P V) : Player :=
  if fixOwnedByP1 φ op x body then .P1 else .P2

/-- Unfolding lemma for `fixOwner` in terms of `fixOwnedByP1`. -/
lemma fixOwner_def {P : Type u} {V : Type v} [DecidableEq P] [DecidableEq V]
    (φ : Formula P V) (op : FixOp) (x : V) (body : Formula P V) :
    fixOwner φ op x body = if fixOwnedByP1 φ op x body then .P1 else .P2 := rfl

/-- Unfolding lemma for `fixOwnedByP1`. -/
lemma fixOwnedByP1_def {P : Type u} {V : Type v} [DecidableEq P] [DecidableEq V]
    (φ : Formula P V) (op : FixOp) (x : V) (body : Formula P V) :
    fixOwnedByP1 φ op x body =
      ((fixReachRole φ op x body == .verifier && op == .nu) ||
        (fixReachRole φ op x body == .refuter && op == .mu)) := rfl

/-- Reachable role invariance: if a main position `.main v (fixOp op x body) r` is reachable
from `.main w φ .verifier`, then `r = fixReachRole φ op x body`. -/
theorem reachable_role_eq_fixReachRole {P : Type u} {V : Type v} {M : CKModel P}
    [DecidableEq P] [DecidableEq V] {env : V → Set M.W} {φ : Formula P V}
    (hwf : φ.IsWf) (hu : φ.UniqueBinders) {w v : M.W} {op : FixOp} {x : V}
    {body : Formula P V} {r : Role}
    (hreach : Relation.ReflTransGen (EvalStep M env φ)
      (.main w φ .verifier) (.main v (Formula.fixOp op x body) r)) :
    r = fixReachRole φ op x body := by
  have hocc := reachable_occursAtFlip hwf hu hreach
  simp only [Position.formula, Position.role] at hocc
  simp only [fixReachRole]
  split_ifs with hv
  · have := occursAtFlip_fixOp_unique hu hocc hv
    cases r <;> simp_all
  · have hnot : (r == .refuter) = true := by
      cases r with
      | verifier => exact absurd hocc hv
      | refuter => rfl
    cases r <;> simp_all

/-- Role invariance for fixed-point subformulas across any two valid reachable plays from
`.main w φ .verifier`. -/
theorem prop_role_invariant {P : Type u} {V : Type v} {M : CKModel P}
    [DecidableEq V] {env : V → Set M.W} {φ : Formula P V}
    (hwf : φ.IsWf) (hu : φ.UniqueBinders) {w v₁ v₂ : M.W} {op : FixOp} {x : V}
    {body : Formula P V} {r₁ r₂ : Role}
    (h₁ : Relation.ReflTransGen (EvalStep M env φ)
      (.main w φ .verifier) (.main v₁ (Formula.fixOp op x body) r₁))
    (h₂ : Relation.ReflTransGen (EvalStep M env φ)
      (.main w φ .verifier) (.main v₂ (Formula.fixOp op x body) r₂)) :
    r₁ = r₂ := by
  classical
  exact (reachable_role_eq_fixReachRole hwf hu h₁).trans
    (reachable_role_eq_fixReachRole hwf hu h₂).symm

/-- Role invariance specialized to well-named formulas. -/
theorem prop_role_invariant_of_isWellNamed {P : Type u} {V : Type v} {M : CKModel P}
    [DecidableEq V] {env : V → Set M.W} {φ : Formula P V}
    (hwn : φ.IsWellNamed) {w v₁ v₂ : M.W} {op : FixOp} {x : V}
    {body : Formula P V} {r₁ r₂ : Role}
    (h₁ : Relation.ReflTransGen (EvalStep M env φ)
      (.main w φ .verifier) (.main v₁ (Formula.fixOp op x body) r₁))
    (h₂ : Relation.ReflTransGen (EvalStep M env φ)
      (.main w φ .verifier) (.main v₂ (Formula.fixOp op x body) r₂)) :
    r₁ = r₂ :=
  prop_role_invariant hwn.isWf hwn.uniqueBinders h₁ h₂

end Papers.arxiv_2308_16697
