module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runming Li, Harrison Grodin, Robert Harper,
   "A Verified Cost Analysis of Joinable Red-Black Trees", arXiv:2309.11056,
   https://arxiv.org/abs/2309.11056. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Order.Defs.PartialOrder

/-!
# Cost Model and Ordered Sequence Signature (`arXiv:2309.11056`, §1)

This module formalizes the sequential-and-parallel work/span cost model of **calf**
(Niu et al. 2022, §6) used in Runming Li, Harrison Grodin, and Robert Harper,
*A Verified Cost Analysis of Joinable Red-Black Trees* (`arXiv:2309.11056`, §1.2),
built directly on top of `Cslib.Algorithms.Lean.TimeM`, together with the call-by-push-value
ordered sequence signature (`fig:seq-sig` and `fig:seq-sig-cbpv`).

## Main definitions

- `Papers.arxiv_2309_11056.WorkSpan`: pair `(work, span) : ℕ × ℕ` with sequential addition,
  parallel composition (`work₁ + work₂`, `max span₁ span₂`), and componentwise partial order.
- `Papers.arxiv_2309_11056.CostM`: cost-instrumented computation monad
  `Cslib.Algorithms.Lean.TimeM WorkSpan`.
- `Papers.arxiv_2309_11056.step` and `Papers.arxiv_2309_11056.parComp`: cost annotation
  and parallel composition primitives.
- `Papers.arxiv_2309_11056.IsBounded`: cost upper-bound predicate corresponding to
  `isBounded(A; e; c)` in **calf**.
- `Papers.arxiv_2309_11056.OrderedSeq`: signature for ordered sequences (`fig:seq-sig-cbpv`).
-/

public section

namespace Papers.arxiv_2309_11056

open Cslib.Algorithms.Lean

/-- A sequential-and-parallel cost pair `(work, span)` of natural numbers, following the
**calf** parallel cost model (Niu et al. 2022, §6; `arXiv:2309.11056`, §1.2). -/
@[ext]
structure WorkSpan where
  /-- Sequential work (total number of steps). -/
  work : ℕ
  /-- Parallel span (critical-path length of steps). -/
  span : ℕ
  deriving DecidableEq, Repr

namespace WorkSpan

/-- Zero cost `(0, 0)`. -/
instance instZero : Zero WorkSpan where
  zero := ⟨0, 0⟩

/-- Sequential composition of costs adds both work and span. -/
instance instAdd : Add WorkSpan where
  add c₁ c₂ := ⟨c₁.work + c₂.work, c₁.span + c₂.span⟩

/-- Parallel composition of costs adds work and takes the maximum of spans. -/
@[expose]
def par (c₁ c₂ : WorkSpan) : WorkSpan :=
  ⟨c₁.work + c₂.work, max c₁.span c₂.span⟩

/-- Uniform step cost `⟨c, c⟩` charging `c` units of both sequential work and parallel span,
corresponding to `step c` in `arXiv:2309.11056`, §1.2. -/
@[expose]
def stepCost (c : ℕ) : WorkSpan :=
  ⟨c, c⟩

/-- Componentwise partial order on `WorkSpan`: `c₁ ≤ c₂` iff both work and span are bounded. -/
instance instLE : LE WorkSpan where
  le c₁ c₂ := c₁.work ≤ c₂.work ∧ c₁.span ≤ c₂.span

/-- Strict componentwise order derived from `≤`. -/
instance instLT : LT WorkSpan where
  lt c₁ c₂ := c₁ ≤ c₂ ∧ ¬ c₂ ≤ c₁

instance instDecidableLE (c₁ c₂ : WorkSpan) : Decidable (c₁ ≤ c₂) :=
  inferInstanceAs (Decidable (c₁.work ≤ c₂.work ∧ c₁.span ≤ c₂.span))

@[simp] theorem zero_work : (0 : WorkSpan).work = 0 := rfl
@[simp] theorem zero_span : (0 : WorkSpan).span = 0 := rfl
@[simp] theorem add_work (c₁ c₂ : WorkSpan) : (c₁ + c₂).work = c₁.work + c₂.work := rfl
@[simp] theorem add_span (c₁ c₂ : WorkSpan) : (c₁ + c₂).span = c₁.span + c₂.span := rfl
@[simp] theorem par_work (c₁ c₂ : WorkSpan) : (c₁.par c₂).work = c₁.work + c₂.work := rfl
@[simp] theorem par_span (c₁ c₂ : WorkSpan) : (c₁.par c₂).span = max c₁.span c₂.span := rfl
@[simp] theorem stepCost_work (c : ℕ) : (stepCost c).work = c := rfl
@[simp] theorem stepCost_span (c : ℕ) : (stepCost c).span = c := rfl

/-- Characterization of the componentwise order on `WorkSpan`. -/
theorem le_iff (c₁ c₂ : WorkSpan) : c₁ ≤ c₂ ↔ c₁.work ≤ c₂.work ∧ c₁.span ≤ c₂.span :=
  Iff.rfl

/-- `WorkSpan` forms a commutative additive monoid under sequential composition. -/
instance instAddCommMonoid : AddCommMonoid WorkSpan where
  add_assoc a b c := by ext <;> simp [Nat.add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [Nat.add_comm]
  nsmul := nsmulRec

/-- `WorkSpan` forms a partial order under componentwise comparison. -/
instance instPartialOrder : PartialOrder WorkSpan where
  le_refl c := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨le_trans h₁.1 h₂.1, le_trans h₁.2 h₂.2⟩
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h₁ h₂ := by
    ext
    · exact le_antisymm h₁.1 h₂.1
    · exact le_antisymm h₁.2 h₂.2

/-- Monotonicity of `stepCost`. -/
@[gcongr]
theorem stepCost_mono {a b : ℕ} (h : a ≤ b) : stepCost a ≤ stepCost b :=
  ⟨h, h⟩

/-- `stepCost 0 = 0`. -/
@[simp]
theorem stepCost_zero : stepCost 0 = 0 := rfl

/-- `stepCost` is additive. -/
@[simp]
theorem stepCost_add (a b : ℕ) : stepCost a + stepCost b = stepCost (a + b) := rfl

/-- Sequential addition on `WorkSpan` is monotone in both arguments. -/
@[gcongr]
theorem add_le_add {a₁ a₂ b₁ b₂ : WorkSpan} (h₁ : a₁ ≤ a₂) (h₂ : b₁ ≤ b₂) :
    a₁ + b₁ ≤ a₂ + b₂ :=
  ⟨Nat.add_le_add h₁.1 h₂.1, Nat.add_le_add h₁.2 h₂.2⟩

/-- Parallel composition on `WorkSpan` is monotone in both arguments. -/
@[gcongr]
theorem par_le_par {a₁ a₂ b₁ b₂ : WorkSpan} (h₁ : a₁ ≤ a₂) (h₂ : b₁ ≤ b₂) :
    a₁.par b₁ ≤ a₂.par b₂ :=
  ⟨Nat.add_le_add h₁.1 h₂.1, max_le_max h₁.2 h₂.2⟩

end WorkSpan

/-- Cost-instrumented computations in the sequential-and-parallel cost model, defined via
`Cslib.Algorithms.Lean.TimeM` over `WorkSpan`. Models the free computation type `F(α)` of
**calf** (`arXiv:2309.11056`, §1.2). -/
abbrev CostM (α : Type*) := TimeM WorkSpan α

/-- Annotates a computation with `c` units of sequential and parallel cost (`step c`). -/
@[expose]
def step (c : ℕ) : CostM PUnit :=
  TimeM.tick (WorkSpan.stepCost c)

@[simp] theorem ret_step (c : ℕ) : (step c).ret = () := rfl
@[simp] theorem time_step (c : ℕ) : (step c).time = WorkSpan.stepCost c := rfl

/-- Parallel composition `e₁ ∥ e₂` of two cost-instrumented computations: returns the pair of
results, summing sequential work and taking the maximum of parallel spans. -/
@[expose]
def parComp {α β : Type*} (m₁ : CostM α) (m₂ : CostM β) : CostM (α × β) :=
  ⟨(m₁.ret, m₂.ret), m₁.time.par m₂.time⟩

@[simp] theorem ret_parComp {α β : Type*} (m₁ : CostM α) (m₂ : CostM β) :
    (parComp m₁ m₂).ret = (m₁.ret, m₂.ret) := rfl

@[simp] theorem time_parComp {α β : Type*} (m₁ : CostM α) (m₂ : CostM β) :
    (parComp m₁ m₂).time = m₁.time.par m₂.time := rfl

/-- Cost upper-bound predicate `IsBounded e c`, corresponding to `isBounded(A; e; c)` in
**calf** (`arXiv:2309.11056`, §3): both the sequential work and parallel span of `e` are
bounded by `c`. -/
@[expose]
def IsBounded {α : Type*} (e : CostM α) (c : WorkSpan) : Prop :=
  e.time ≤ c

/-- Unfolding characterization of `IsBounded` into work and span bounds. -/
theorem isBounded_iff {α : Type*} (e : CostM α) (c : WorkSpan) :
    IsBounded e c ↔ e.time.work ≤ c.work ∧ e.time.span ≤ c.span :=
  Iff.rfl

/-- Relaxing a cost upper bound to a larger bound. -/
theorem IsBounded.mono {α : Type*} {e : CostM α} {c₁ c₂ : WorkSpan}
    (he : IsBounded e c₁) (h : c₁ ≤ c₂) : IsBounded e c₂ :=
  le_trans he h

/-- A pure computation has zero cost and is bounded by any `WorkSpan`. -/
theorem isBounded_pure {α : Type*} (a : α) (c : WorkSpan) :
    IsBounded (pure a : CostM α) c := by
  exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- `step k` is bounded by `WorkSpan.stepCost k`. -/
theorem isBounded_step (k : ℕ) : IsBounded (step k) (WorkSpan.stepCost k) :=
  le_rfl

/-- Sequential composition (`bind`) adds upper bounds. -/
theorem isBounded_bind.{u} {α β : Type u} {m : CostM α} {f : α → CostM β} {c₁ c₂ : WorkSpan}
    (hm : IsBounded m c₁) (hf : IsBounded (f m.ret) c₂) :
    IsBounded (m >>= f) (c₁ + c₂) := by
  change m.time + (f m.ret).time ≤ c₁ + c₂
  exact WorkSpan.add_le_add hm hf

/-- Parallel composition (`parComp`) combines upper bounds via `WorkSpan.par`. -/
theorem isBounded_parComp {α β : Type*} {m₁ : CostM α} {m₂ : CostM β} {c₁ c₂ : WorkSpan}
    (h₁ : IsBounded m₁ c₁) (h₂ : IsBounded m₂ c₂) :
    IsBounded (parComp m₁ m₂) (c₁.par c₂) :=
  WorkSpan.par_le_par h₁ h₂

/-- Mapping a pure function over a computation preserves its cost bound. -/
theorem isBounded_map.{u} {α β : Type u} (f : α → β) {m : CostM α} {c : WorkSpan}
    (hm : IsBounded m c) : IsBounded (f <$> m) c :=
  hm

/-- Signature for ordered sequences containing elements of type `α` in the call-by-push-value
cost-aware setting (`arXiv:2309.11056`, `fig:seq-sig` and `fig:seq-sig-cbpv`). -/
structure OrderedSeq.{u, v} (α : Type u) where
  /-- Carrier type of sequences storing elements of type `α`. -/
  Carrier : Type u
  /-- Empty sequence constructor (`empty`). -/
  empty : Carrier
  /-- Join constructor combining two sequences with a middle element (`join`). -/
  join : Carrier → α → Carrier → CostM Carrier
  /-- Recursor over sequences (`rec_ρ`) into a target computation type `ρ`. -/
  recSeq : ∀ {ρ : Type v}, ρ → (Carrier → ρ → α → Carrier → ρ → ρ) → Carrier → ρ

end Papers.arxiv_2309_11056
