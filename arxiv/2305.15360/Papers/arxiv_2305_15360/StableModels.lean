module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Lifschitz, "On Program Completion,
   with an Application to the Sum and Product Puzzle", arXiv:2305.15360,
   https://arxiv.org/abs/2305.15360. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Papers.arxiv_2305_15360.FandinnoCompletion
import Cslib.Foundations.Relation.Termination
import Mathlib.Data.List.Dedup

/-!
# Abstract Gringo Stable Models, Tightness, and Lemmas 1–2

This module formalizes the Abstract Gringo stable-model semantics for regular programs (Section 2.1,
following Gebser et al. 2015 and Truszczynski 2012), the positive predicate dependency graph and
tightness (Section 3.4), and unconditionally proves Lemmas 1 and 2 (Section 5.1, citing Fandinno
et al. 2020, Theorems 1 and 2) of Vladimir Lifschitz, *On Program Completion, with an Application
to the Sum and Product Puzzle* (`arXiv:2305.15360`) under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2305_15360.InfFormula`, `InfFormula.Satisfies`, `InfFormula.reduct`,
  `InfFormula.IsStableModel`: infinitary propositional formulas and Ferraris–Truszczynski stable
  models.
* `Papers.arxiv_2305_15360.evalRegularTerm`, `evalRegularArg`, `evalRegularArgs`,
  `evalRegularComparison`, `tauProgram`, `IsStableModel`: Abstract Gringo grounding $\tau(\Pi)$
  and stable models of regular programs.
* `Papers.arxiv_2305_15360.posDepEdge`, `IsTight`: positive predicate dependency graph and
  tightness via `Relation.Acyclic`.

## Main results

* `Papers.arxiv_2305_15360.lemma1`: every stable model $S$ of a regular
  program $\Pi$ satisfies $S^\uparrow \models \mathrm{COMP}(\Pi)$.
* `Papers.arxiv_2305_15360.lemma2`: for any tight regular program $\Pi$ and
  any subset $S$ of its Herbrand base, $S$ is a stable model of $\Pi$ iff
  $S^\uparrow \models \mathrm{COMP}(\Pi)$.
-/

public section

namespace Papers.arxiv_2305_15360

universe u

/-! ### Infinitary Propositional Formulas and Ferraris–Truszczynski Reduct -/

/-- Infinitary propositional formulas over an atom type `Atom` (Truszczynski 2012; Gebser et al.
2015). -/
inductive InfFormula (Atom : Type u) : Type (u + 1)
  | atom : Atom → InfFormula Atom
  | bot : InfFormula Atom
  | top : InfFormula Atom
  | conj : InfFormula Atom → InfFormula Atom → InfFormula Atom
  | disj : InfFormula Atom → InfFormula Atom → InfFormula Atom
  | imp : InfFormula Atom → InfFormula Atom → InfFormula Atom
  | iAnd : {ι : Type u} → (ι → InfFormula Atom) → InfFormula Atom

/-- Propositional negation `¬ F` encoded as `F → ⊥`. -/
@[expose]
def InfFormula.neg {Atom : Type u} (F : InfFormula Atom) : InfFormula Atom :=
  .imp F .bot

/-- Classical satisfaction of an infinitary propositional formula by a set of atoms `X`. -/
@[expose]
def InfFormula.Satisfies {Atom : Type u} (X : Set Atom) : InfFormula Atom → Prop
  | .atom a => a ∈ X
  | .bot => False
  | .top => True
  | .conj F G => F.Satisfies X ∧ G.Satisfies X
  | .disj F G => F.Satisfies X ∨ G.Satisfies X
  | .imp F G => F.Satisfies X → G.Satisfies X
  | .iAnd f => ∀ i, (f i).Satisfies X

/-- The Ferraris–Truszczynski reduct $F^S$ of an infinitary propositional formula $F$ with respect
to an interpretation $S$. -/
noncomputable def InfFormula.reduct {Atom : Type u} (S : Set Atom) :
    InfFormula Atom → InfFormula Atom
  | .atom a =>
    @ite _ (a ∈ S) (Classical.propDecidable _) (.atom a) .bot
  | .bot => .bot
  | .top => .top
  | .conj F G =>
    @ite _ ((InfFormula.conj F G).Satisfies S) (Classical.propDecidable _)
      (.conj (F.reduct S) (G.reduct S)) .bot
  | .disj F G =>
    @ite _ ((InfFormula.disj F G).Satisfies S) (Classical.propDecidable _)
      (.disj (F.reduct S) (G.reduct S)) .bot
  | .imp F G =>
    @ite _ ((InfFormula.imp F G).Satisfies S) (Classical.propDecidable _)
      (.imp (F.reduct S) (G.reduct S)) .bot
  | .iAnd f =>
    @ite _ ((InfFormula.iAnd f).Satisfies S) (Classical.propDecidable _)
      (.iAnd fun i => (f i).reduct S) .bot

/-- An interpretation `S` satisfies its own reduct $F^S$ iff it satisfies $F$. -/
theorem InfFormula.reduct_satisfies_self {Atom : Type u} (S : Set Atom) (F : InfFormula Atom) :
    (F.reduct S).Satisfies S ↔ F.Satisfies S := by
  induction F with
  | atom a =>
    unfold InfFormula.reduct
    split
    · exact Iff.rfl
    · simp only [InfFormula.Satisfies, false_iff]
      assumption
  | bot => exact Iff.rfl
  | top => exact Iff.rfl
  | conj F G ihF ihG =>
    unfold InfFormula.reduct
    split
    · simp only [InfFormula.Satisfies, ihF, ihG]
    · rename_i h
      simp only [InfFormula.Satisfies, false_iff]
      exact h
  | disj F G ihF ihG =>
    unfold InfFormula.reduct
    split
    · simp only [InfFormula.Satisfies, ihF, ihG]
    · rename_i h
      simp only [InfFormula.Satisfies, false_iff]
      exact h
  | imp F G ihF ihG =>
    unfold InfFormula.reduct
    split
    · simp only [InfFormula.Satisfies, ihF, ihG]
    · rename_i h
      simp only [InfFormula.Satisfies, false_iff]
      exact h
  | iAnd f ih =>
    unfold InfFormula.reduct
    split
    · simp only [InfFormula.Satisfies, ih]
    · rename_i h
      simp only [InfFormula.Satisfies, false_iff]
      exact h

/-- Satisfaction of `if P then ⊤ else ⊥` as an infinitary formula equals `P`. -/
theorem InfFormula.ite_top_bot_satisfies_iff {Atom : Type u} {S : Set Atom} (P : Prop) :
    (@ite _ P (Classical.propDecidable _) (InfFormula.top : InfFormula Atom) .bot).Satisfies S ↔
      P := by
  split
  · rename_i h; exact ⟨fun _ => h, fun _ => trivial⟩
  · rename_i h; exact ⟨False.elim, fun hp => h hp⟩

private theorem InfFormula.reduct_atom_of_mem {Atom : Type u} {S : Set Atom} {a : Atom}
    (h : a ∈ S) : (InfFormula.atom a).reduct S = .atom a := by
  simp only [InfFormula.reduct, h, ↓reduceIte]

private theorem InfFormula.reduct_disj_of_sat {Atom : Type u} {S : Set Atom}
    {F G : InfFormula Atom} (h : (InfFormula.disj F G).Satisfies S) :
    (InfFormula.disj F G).reduct S = .disj (F.reduct S) (G.reduct S) := by
  rw [InfFormula.reduct]
  split
  · rfl
  · exact absurd h ‹_›

private theorem InfFormula.reduct_imp_of_sat {Atom : Type u} {S : Set Atom}
    {F G : InfFormula Atom} (h : (InfFormula.imp F G).Satisfies S) :
    (InfFormula.imp F G).reduct S = .imp (F.reduct S) (G.reduct S) := by
  rw [InfFormula.reduct]
  split
  · rfl
  · exact absurd h ‹_›

private theorem InfFormula.reduct_iAnd_of_sat {Atom : Type u} {S : Set Atom}
    {ι : Type u} {f : ι → InfFormula Atom} (h : (InfFormula.iAnd f).Satisfies S) :
    (InfFormula.iAnd f).reduct S = .iAnd fun i => (f i).reduct S := by
  rw [InfFormula.reduct]
  split
  · rfl
  · exact absurd h ‹_›

/-- `S` is a stable model of an infinitary propositional formula `F` iff `S` is a
$\subseteq$-minimal model of the reduct $F^S$. -/
@[expose]
def InfFormula.IsStableModel {Atom : Type u} (F : InfFormula Atom) (S : Set Atom) : Prop :=
  F.Satisfies S ∧ ∀ X : Set Atom, X ⊆ S → (F.reduct S).Satisfies X → X = S

/-- Satisfaction of the reduct of a negation `(¬ F)^S` at any interpretation `X`. -/
theorem InfFormula.reduct_neg_satisfies_iff {Atom : Type u} {S X : Set Atom}
    (F : InfFormula Atom) :
    (F.neg.reduct S).Satisfies X ↔ ¬ F.Satisfies S := by
  have hmono : ∀ (G : InfFormula Atom), (G.reduct S).Satisfies X → G.Satisfies S := by
    intro G
    cases G with
    | atom a =>
      unfold InfFormula.reduct
      split
      · intro _; assumption
      · intro h; cases h
    | bot => intro h; cases h
    | top => intro _; trivial
    | conj A B =>
      unfold InfFormula.reduct
      split
      · intro _; assumption
      · intro h; cases h
    | disj A B =>
      unfold InfFormula.reduct
      split
      · intro _; assumption
      · intro h; cases h
    | imp A B =>
      unfold InfFormula.reduct
      split
      · intro _; assumption
      · intro h; cases h
    | iAnd f =>
      unfold InfFormula.reduct
      split
      · intro _; assumption
      · intro h; cases h
  unfold InfFormula.neg InfFormula.reduct
  split
  · rename_i h
    simp only [InfFormula.Satisfies] at h ⊢
    exact ⟨fun _ => h, fun _ hFX => h (hmono F hFX)⟩
  · rename_i h
    simp only [InfFormula.Satisfies] at h ⊢
    exact ⟨False.elim, fun hnot => h hnot⟩

/-! ### Abstract Gringo Grounding and Stable Models for Regular Programs -/

/-- Evaluate a regular term under a ground substitution `θ` into an optional precomputed term
(representing the singleton or empty set `[tθ]` in Abstract Gringo). -/
@[expose]
def evalRegularTerm {Sym : Type u} (θ : GenVar → PrecomputedTerm Sym) :
    RegularTerm → Option (PrecomputedTerm Sym)
  | .num n => some (.num n)
  | .var x => some (θ x)
  | .binOp op t₁ t₂ =>
    match evalRegularTerm θ t₁, evalRegularTerm θ t₂ with
    | some (.num m), some (.num n) => some (.num (op.eval m n))
    | _, _ => none

/-- Evaluate a regular argument under a ground substitution `θ`. -/
@[expose]
def evalRegularArg {Sym : Type u} (θ : GenVar → PrecomputedTerm Sym) :
    RegularArg Sym → Option (PrecomputedTerm Sym)
  | .sym c => some (.sym c)
  | .term t => evalRegularTerm θ t

/-- Evaluate a list of regular arguments under a ground substitution `θ`. -/
@[expose]
def evalRegularArgs {Sym : Type u} (θ : GenVar → PrecomputedTerm Sym) :
    List (RegularArg Sym) → Option (List (PrecomputedTerm Sym))
  | [] => some []
  | a :: as =>
    match evalRegularArg θ a, evalRegularArgs θ as with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- Length preservation for `evalRegularArgs`. -/
theorem evalRegularArgs_length {Sym : Type u} {θ : GenVar → PrecomputedTerm Sym}
    {ts : List (RegularArg Sym)} {vs : List (PrecomputedTerm Sym)}
    (h : evalRegularArgs θ ts = some vs) : vs.length = ts.length := by
  induction ts generalizing vs with
  | nil =>
    simp only [evalRegularArgs, Option.some.injEq] at h
    subst h; rfl
  | cons a as ih =>
    simp only [evalRegularArgs] at h
    cases ha : evalRegularArg θ a with
    | none => simp [ha] at h
    | some v =>
      cases has : evalRegularArgs θ as with
      | none => simp [ha, has] at h
      | some ws =>
        simp only [ha, has, Option.some.injEq] at h
        subst h
        simp [ih has]

/-- Evaluate a regular comparison under a ground substitution `θ` (Abstract Gringo semantics). -/
@[expose]
def evalRegularComparison {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)]
    (θ : GenVar → PrecomputedTerm Sym) : RegularComparison Sym → Prop
  | .cmp op a₁ a₂ =>
    ∃ v₁ v₂, evalRegularArg θ a₁ = some v₁ ∧ evalRegularArg θ a₂ = some v₂ ∧ op.eval v₁ v₂
  | .interval t₁ t₂ t₃ =>
    ∃ (k m n : ℤ),
      evalRegularTerm θ t₁ = some (.num k) ∧
      evalRegularTerm θ t₂ = some (.num m) ∧
      evalRegularTerm θ t₃ = some (.num n) ∧
      m ≤ k ∧ k ≤ n

/-- Abstract Gringo translation $\tau$ of a ground body element into an infinitary formula. -/
noncomputable def tauBodyElem {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)]
    (θ : GenVar → PrecomputedTerm Sym) : BodyElem Sym → InfFormula (GroundAtom Sym)
  | .posAtom a =>
    match evalRegularArgs θ a.args with
    | some vs => .atom ⟨a.pred, vs⟩
    | none => .bot
  | .negAtom a =>
    match evalRegularArgs θ a.args with
    | some vs => InfFormula.neg (.atom ⟨a.pred, vs⟩)
    | none => .bot
  | .comp c =>
    @ite _ (evalRegularComparison θ c) (Classical.propDecidable _) .top .bot

/-- Abstract Gringo translation $\tau$ of a ground rule body. -/
noncomputable def tauBody {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)]
    (θ : GenVar → PrecomputedTerm Sym) : List (BodyElem Sym) → InfFormula (GroundAtom Sym)
  | [] => .top
  | b :: bs => .conj (tauBodyElem θ b) (tauBody θ bs)

/-- Abstract Gringo translation $\tau$ of a ground rule head (Gebser et al. 2015, Section 3.2). -/
@[expose]
def tauHead {Sym : Type u} (θ : GenVar → PrecomputedTerm Sym) :
    RuleHead Sym → InfFormula (GroundAtom Sym)
  | .basic a =>
    match evalRegularArgs θ a.args with
    | some vs => .atom ⟨a.pred, vs⟩
    | none => .top
  | .choice a =>
    match evalRegularArgs θ a.args with
    | some vs => .disj (.atom ⟨a.pred, vs⟩) (InfFormula.neg (.atom ⟨a.pred, vs⟩))
    | none => .top
  | .constraint => .bot

/-- Abstract Gringo translation $\tau(R\theta)$ of a ground instance of a regular rule `R`. -/
noncomputable def tauRule {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)]
    (θ : GenVar → PrecomputedTerm Sym) (R : RegularRule Sym) : InfFormula (GroundAtom Sym) :=
  .imp (tauBody θ R.body) (tauHead θ R.head)

/-- Abstract Gringo translation $\tau(\Pi)$ of a regular program $\Pi$. -/
noncomputable def tauProgram {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)]
    (prog : RegularProgram Sym) : InfFormula (GroundAtom Sym) :=
  .iAnd fun idx : ULift.{u} (Fin prog.length) =>
    .iAnd fun θ : GenVar → PrecomputedTerm Sym =>
      tauRule θ (prog.get idx.down)

/-- A subset `S` of the Herbrand base of `prog` is a stable model of `prog` in the sense of
Abstract Gringo (Section 2.1). -/
@[expose]
def IsStableModel {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)]
    (prog : RegularProgram Sym) (S : Set (GroundAtom Sym)) : Prop :=
  S ⊆ prog.herbrandBase ∧ (tauProgram prog).IsStableModel S

/-! ### Positive Predicate Dependency Graph and Tightness (Section 3.4) -/

/-- Directed edge `p/n → q/m` in the positive predicate dependency graph of `prog` (Section 3.4):
some rule of `prog` has basic or choice head predicate `p/n` and positive body atom `q/m`. -/
@[expose]
def posDepEdge {Sym : Type u} (prog : RegularProgram Sym) (p q : PredSym Sym) : Prop :=
  ∃ R ∈ prog, R.headPredSym = some p ∧ ∃ a : RegularAtom Sym,
    BodyElem.posAtom a ∈ R.body ∧ a.predSym = q

/-- A regular program is tight iff its positive predicate dependency graph is acyclic
(Section 3.4), using `Cslib`'s `Relation.Acyclic`. -/
@[expose]
def IsTight {Sym : Type u} (prog : RegularProgram Sym) : Prop :=
  Relation.Acyclic (posDepEdge prog)

private theorem exists_lt_eq_of_mem_list {α : Type u} :
    ∀ (L : List α) (f : ℕ → α), (∀ n, f n ∈ L) → ∃ i j : ℕ, i < j ∧ f i = f j
  | [], f, hf => nomatch hf 0
  | a :: L, f, hf => by
    classical
    by_cases hinf : ∃ i j : ℕ, i < j ∧ f i = a ∧ f j = a
    · rcases hinf with ⟨i, j, hij, hi, hj⟩
      exact ⟨i, j, hij, hi.trans hj.symm⟩
    · push Not at hinf
      by_cases h1 : ∃ i : ℕ, f i = a
      · rcases h1 with ⟨i₀, hi₀⟩
        have hgt : ∀ n : ℕ, f (i₀ + 1 + n) ∈ L := fun n => by
          rcases List.mem_cons.mp (hf (i₀ + 1 + n)) with heq | hmem
          · exact absurd heq (hinf i₀ (i₀ + 1 + n) (by omega) hi₀)
          · exact hmem
        rcases exists_lt_eq_of_mem_list L (fun n => f (i₀ + 1 + n)) hgt with ⟨i, j, hij, heq⟩
        exact ⟨i₀ + 1 + i, i₀ + 1 + j, by omega, heq⟩
      · push Not at h1
        have hL : ∀ n, f n ∈ L := fun n => by
          rcases List.mem_cons.mp (hf n) with heq | hmem
          · exact absurd heq (h1 n)
          · exact hmem
        exact exists_lt_eq_of_mem_list L f hL

private theorem transGen_of_chain {α : Type u} {r : α → α → Prop} {f : ℕ → α}
    (hf : ∀ n, r (f n) (f (n + 1))) {i j : ℕ} (hij : i < j) :
    Relation.TransGen r (f i) (f j) := by
  induction j, hij using Nat.le_induction with
  | base => exact Relation.TransGen.single (hf i)
  | succ k _ ih => exact Relation.TransGen.tail ih (hf k)

/-- For any tight regular program, the positive predicate dependency relation is terminating
(`WellFounded (fun q p => posDepEdge prog p q)`). -/
theorem isTight_terminating {Sym : Type u} {prog : RegularProgram Sym} (htight : IsTight prog) :
    Relation.Terminating (posDepEdge prog) := by
  rw [Relation.Terminating.iff_isEmpty_chain]
  refine ⟨fun ⟨f, hf⟩ => ?_⟩
  have hmem : ∀ n, f n ∈ prog.predSyms := fun n => by
    rcases hf n with ⟨R, hR, hhead, _⟩
    refine RegularProgram.mem_predSyms_iff.mpr ⟨R, hR, RegularRule.mem_predSyms_iff.mpr (Or.inl ?_)⟩
    cases hRh : R.head with
    | basic a =>
      rw [RegularRule.headPredSym_eq_basic hRh, Option.some.injEq] at hhead
      rw [← hhead]; simp
    | choice a =>
      rw [RegularRule.headPredSym_eq_choice hRh, Option.some.injEq] at hhead
      rw [← hhead]; simp
    | constraint =>
      rw [RegularRule.headPredSym_eq_constraint hRh] at hhead
      cases hhead
  rcases exists_lt_eq_of_mem_list prog.predSyms f hmem with ⟨i, j, hij, heq⟩
  have htr : Relation.TransGen (posDepEdge prog) (f i) (f j) := transGen_of_chain hf hij
  rw [← heq] at htr
  exact htight.irrefl (f i) htr

/-! ### Bridging `tauProgram` and `COMP(prog)` in $S^\uparrow$ -/

/-- `ValRel` in the Herbrand interpretation $S^\uparrow$ agrees exactly with `evalRegularTerm`. -/
theorem valRel_herbrand_iff {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)]
    {S : Set (GroundAtom Sym)} (ρ : Valuation (herbrandStructure S))
    (t : RegularTerm) (g : (herbrandStructure S).Gen) :
    ValRel (herbrandStructure S) ρ t g ↔ evalRegularTerm ρ.gen t = some g := by
  induction t generalizing g with
  | num n =>
    change g = PrecomputedTerm.num n ↔ some (PrecomputedTerm.num n) = some g
    exact ⟨fun h => congrArg some h.symm, fun h => (Option.some.inj h).symm⟩
  | var x =>
    change g = ρ.gen x ↔ some (ρ.gen x) = some g
    exact ⟨fun h => congrArg some h.symm, fun h => (Option.some.inj h).symm⟩
  | binOp op t₁ t₂ ih₁ ih₂ =>
    change (∃ a₁ a₂ : ℤ, g = PrecomputedTerm.num (op.eval a₁ a₂) ∧
        ValRel (herbrandStructure S) ρ t₁ (.num a₁) ∧
        ValRel (herbrandStructure S) ρ t₂ (.num a₂)) ↔
      evalRegularTerm ρ.gen (.binOp op t₁ t₂) = some g
    simp only [evalRegularTerm]
    constructor
    · rintro ⟨a₁, a₂, hEq, h1, h2⟩
      rw [(ih₁ (.num a₁)).mp h1, (ih₂ (.num a₂)).mp h2]
      exact congrArg some hEq.symm
    · intro h
      cases h1 : evalRegularTerm ρ.gen t₁ with
      | none => simp [h1] at h
      | some v₁ =>
        cases v₁ with
        | sym _ => simp [h1] at h
        | num m₁ =>
          cases h2 : evalRegularTerm ρ.gen t₂ with
          | none => simp [h1, h2] at h
          | some v₂ =>
            cases v₂ with
            | sym _ => simp [h1, h2] at h
            | num m₂ =>
              rw [h1, h2] at h
              exact ⟨m₁, m₂, (Option.some.inj h).symm,
                (ih₁ (.num m₁)).mpr h1, (ih₂ (.num m₂)).mpr h2⟩

/-- `ValArgRel` in $S^\uparrow$ agrees exactly with `evalRegularArg`. -/
theorem valArgRel_herbrand_iff {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)]
    {S : Set (GroundAtom Sym)} (ρ : Valuation (herbrandStructure S))
    (a : RegularArg Sym) (g : (herbrandStructure S).Gen) :
    ValArgRel (herbrandStructure S) ρ a g ↔ evalRegularArg ρ.gen a = some g := by
  cases a with
  | sym c =>
    change g = PrecomputedTerm.sym c ↔ some (PrecomputedTerm.sym c) = some g
    exact ⟨fun h => congrArg some h.symm, fun h => (Option.some.inj h).symm⟩
  | term t => exact valRel_herbrand_iff ρ t g

/-- `valArgs` in $S^\uparrow$ agrees with `evalRegularArgs`. -/
theorem satisfies_valArgs_herbrand_iff {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)]
    {S : Set (GroundAtom Sym)} (ρ : Valuation (herbrandStructure S))
    {ts : List (RegularArg Sym)} {zs : List GenVar} (hlen : zs.length = ts.length) :
    Satisfies (herbrandStructure S) ρ (valArgs 0 ts (zs.map GenTerm.var)) ↔
      evalRegularArgs ρ.gen ts = some (zs.map ρ.gen) := by
  induction ts generalizing zs with
  | nil =>
    cases zs with
    | nil =>
      change True ↔ some ([] : List (PrecomputedTerm Sym)) = some []
      exact ⟨fun _ => rfl, fun _ => trivial⟩
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases zs with
    | nil => simp at hlen
    | cons z zs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.map_cons, valArgs_cons_cons, satisfies_conj,
        satisfies_valArg_iff (by simp), valArgRel_herbrand_iff, evalGenTerm_var]
      simp only [evalRegularArgs]
      rw [ih hlen]
      constructor
      · rintro ⟨ha, has⟩
        rw [ha, has]
        rfl
      · intro h
        cases ha : evalRegularArg ρ.gen a with
        | none => simp [ha] at h
        | some v =>
          cases has : evalRegularArgs ρ.gen as with
          | none => simp [ha, has] at h
          | some vs =>
            rw [ha, has] at h
            have hcons : v :: vs = ρ.gen z :: List.map ρ.gen zs := Option.some.inj h
            cases hcons
            exact ⟨rfl, rfl⟩

private theorem evalRegularTerm_congr {Sym : Type u} {θ₁ θ₂ : GenVar → PrecomputedTerm Sym}
    {t : RegularTerm} (h : ∀ x ∈ t.vars, θ₁ x = θ₂ x) :
    evalRegularTerm θ₁ t = evalRegularTerm θ₂ t := by
  induction t with
  | num _ => rfl
  | var x => exact congrArg some (h x (by simp))
  | binOp op t₁ t₂ ih₁ ih₂ =>
    simp only [evalRegularTerm]
    rw [ih₁ (fun x hx => h x (by simp [hx])), ih₂ (fun x hx => h x (by simp [hx]))]

private theorem evalRegularArg_congr {Sym : Type u} {θ₁ θ₂ : GenVar → PrecomputedTerm Sym}
    {a : RegularArg Sym} (h : ∀ x ∈ a.vars, θ₁ x = θ₂ x) :
    evalRegularArg θ₁ a = evalRegularArg θ₂ a := by
  cases a with
  | sym _ => rfl
  | term t => exact evalRegularTerm_congr h

private theorem evalRegularArgs_congr {Sym : Type u} {θ₁ θ₂ : GenVar → PrecomputedTerm Sym}
    {ts : List (RegularArg Sym)} (h : ∀ a ∈ ts, ∀ x ∈ a.vars, θ₁ x = θ₂ x) :
    evalRegularArgs θ₁ ts = evalRegularArgs θ₂ ts := by
  induction ts with
  | nil => rfl
  | cons a as ih =>
    simp only [evalRegularArgs]
    rw [evalRegularArg_congr (h a (by simp)), ih (fun b hb => h b (by simp [hb]))]

private theorem tauBody_congr_satisfies {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)]
    {S : Set (GroundAtom Sym)} {θ₁ θ₂ : GenVar → PrecomputedTerm Sym}
    {bs : List (BodyElem Sym)} (hbs : ∀ b ∈ bs, ∀ x ∈ b.vars, θ₁ x = θ₂ x) :
    (tauBody θ₁ bs).Satisfies S ↔ (tauBody θ₂ bs).Satisfies S := by
  induction bs with
  | nil => exact Iff.rfl
  | cons b bs ih =>
    simp only [tauBody, InfFormula.Satisfies]
    refine and_congr ?_ (ih fun b' hb' => hbs b' (by simp [hb']))
    have hbvars : ∀ x ∈ b.vars, θ₁ x = θ₂ x := hbs b (by simp)
    cases b with
    | posAtom a =>
      have hargs : evalRegularArgs θ₁ a.args = evalRegularArgs θ₂ a.args :=
        evalRegularArgs_congr fun arg harg x hx =>
          hbvars x (RegularAtom.mem_vars_iff.mpr ⟨arg, harg, hx⟩)
      simp [tauBodyElem, hargs]
    | negAtom a =>
      have hargs : evalRegularArgs θ₁ a.args = evalRegularArgs θ₂ a.args :=
        evalRegularArgs_congr fun arg harg x hx =>
          hbvars x (RegularAtom.mem_vars_iff.mpr ⟨arg, harg, hx⟩)
      simp [tauBodyElem, hargs]
    | comp c =>
      cases c with
      | cmp op a₁ a₂ =>
        have h1 : evalRegularArg θ₁ a₁ = evalRegularArg θ₂ a₁ :=
          evalRegularArg_congr fun x hx => hbvars x (by simp [hx])
        have h2 : evalRegularArg θ₁ a₂ = evalRegularArg θ₂ a₂ :=
          evalRegularArg_congr fun x hx => hbvars x (by simp [hx])
        simp only [tauBodyElem]
        rw [InfFormula.ite_top_bot_satisfies_iff, InfFormula.ite_top_bot_satisfies_iff]
        simp only [evalRegularComparison, h1, h2]
      | interval t₁ t₂ t₃ =>
        have h1 : evalRegularTerm θ₁ t₁ = evalRegularTerm θ₂ t₁ :=
          evalRegularTerm_congr fun x hx => hbvars x (by simp [hx])
        have h2 : evalRegularTerm θ₁ t₂ = evalRegularTerm θ₂ t₂ :=
          evalRegularTerm_congr fun x hx => hbvars x (by simp [hx])
        have h3 : evalRegularTerm θ₁ t₃ = evalRegularTerm θ₂ t₃ :=
          evalRegularTerm_congr fun x hx => hbvars x (by simp [hx])
        simp only [tauBodyElem]
        rw [InfFormula.ite_top_bot_satisfies_iff, InfFormula.ite_top_bot_satisfies_iff]
        simp only [evalRegularComparison, h1, h2, h3]

/-- In $S^\uparrow$, `tauBBodyElem b` holds under `ρ` iff `tauBodyElem ρ.gen b` is satisfied by `S`.
-/
theorem satisfies_tauBBodyElem_herbrand_iff {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)]
    [IsPrecomputedOrder Sym] {S : Set (GroundAtom Sym)}
    (ρ : Valuation (herbrandStructure S)) (b : BodyElem Sym) :
    Satisfies (herbrandStructure S) ρ (tauBBodyElem b) ↔ (tauBodyElem ρ.gen b).Satisfies S := by
  cases b with
  | posAtom a =>
    rw [tauBBodyElem_posAtom_eq]
    simp only [satisfies_existsGens_iff, satisfies_conj, satisfies_atom]
    set zs := genVarBlock (freshGenVarIdx a.vars) a.args.length
    have hlen : zs.length = a.args.length := length_genVarBlock _ _
    have hnodup : zs.Nodup := nodup_genVarBlock _ _
    have hfresh : ∀ z ∈ zs, z ∉ a.vars := fun z hz => not_mem_of_mem_genVarBlock_fresh hz
    have hcongr : ∀ vs : List (PrecomputedTerm Sym),
        evalRegularArgs (ρ.updateGens zs vs).gen a.args = evalRegularArgs ρ.gen a.args := by
      intro vs
      refine evalRegularArgs_congr fun arg harg x hx => ?_
      have hxa : x ∈ a.vars := RegularAtom.mem_vars_iff.mpr ⟨arg, harg, hx⟩
      exact Valuation.updateGens_of_not_mem ρ vs (fun h => hfresh x h hxa)
    constructor
    · rintro ⟨vs, hvs, hval, hatom⟩
      rw [satisfies_valArgs_herbrand_iff _ hlen, hcongr vs,
        Valuation.map_updateGens_eq ρ hnodup hvs] at hval
      have hmap : (zs.map GenTerm.var).map (evalGenTerm (herbrandStructure S) (ρ.updateGens zs vs))
          = vs := by
        rw [List.map_map]
        exact Valuation.map_updateGens_eq ρ hnodup hvs
      rw [hmap] at hatom
      simp only [tauBodyElem, hval, InfFormula.Satisfies]
      exact hatom
    · intro hsat
      simp only [tauBodyElem] at hsat
      cases hev : evalRegularArgs ρ.gen a.args with
      | none => simp [hev, InfFormula.Satisfies] at hsat
      | some vs =>
        simp only [hev, InfFormula.Satisfies] at hsat
        have hvslen : vs.length = zs.length := (evalRegularArgs_length hev).trans hlen.symm
        refine ⟨vs, hvslen, ?_, ?_⟩
        · rw [satisfies_valArgs_herbrand_iff _ hlen, hcongr vs,
            Valuation.map_updateGens_eq ρ hnodup hvslen]
          exact hev
        · have hmap :
              (zs.map GenTerm.var).map (evalGenTerm (herbrandStructure S) (ρ.updateGens zs vs)) =
                vs := by
            rw [List.map_map]
            exact Valuation.map_updateGens_eq ρ hnodup hvslen
          rw [hmap]
          exact hsat
  | negAtom a =>
    rw [tauBBodyElem_negAtom_eq]
    simp only [satisfies_existsGens_iff, satisfies_conj, satisfies_neg, satisfies_atom]
    set zs := genVarBlock (freshGenVarIdx a.vars) a.args.length
    have hlen : zs.length = a.args.length := length_genVarBlock _ _
    have hnodup : zs.Nodup := nodup_genVarBlock _ _
    have hfresh : ∀ z ∈ zs, z ∉ a.vars := fun z hz => not_mem_of_mem_genVarBlock_fresh hz
    have hcongr : ∀ vs : List (PrecomputedTerm Sym),
        evalRegularArgs (ρ.updateGens zs vs).gen a.args = evalRegularArgs ρ.gen a.args := by
      intro vs
      refine evalRegularArgs_congr fun arg harg x hx => ?_
      have hxa : x ∈ a.vars := RegularAtom.mem_vars_iff.mpr ⟨arg, harg, hx⟩
      exact Valuation.updateGens_of_not_mem ρ vs (fun h => hfresh x h hxa)
    constructor
    · rintro ⟨vs, hvs, hval, hnot⟩
      rw [satisfies_valArgs_herbrand_iff _ hlen, hcongr vs,
        Valuation.map_updateGens_eq ρ hnodup hvs] at hval
      have hmap : (zs.map GenTerm.var).map (evalGenTerm (herbrandStructure S) (ρ.updateGens zs vs))
          = vs := by
        rw [List.map_map]
        exact Valuation.map_updateGens_eq ρ hnodup hvs
      rw [hmap] at hnot
      simp only [tauBodyElem, hval, InfFormula.neg, InfFormula.Satisfies]
      exact hnot
    · intro hsat
      simp only [tauBodyElem] at hsat
      cases hev : evalRegularArgs ρ.gen a.args with
      | none => simp [hev, InfFormula.Satisfies] at hsat
      | some vs =>
        simp only [hev, InfFormula.neg, InfFormula.Satisfies] at hsat
        have hvslen : vs.length = zs.length := (evalRegularArgs_length hev).trans hlen.symm
        refine ⟨vs, hvslen, ?_, ?_⟩
        · rw [satisfies_valArgs_herbrand_iff _ hlen, hcongr vs,
            Valuation.map_updateGens_eq ρ hnodup hvslen]
          exact hev
        · have hmap :
              (zs.map GenTerm.var).map (evalGenTerm (herbrandStructure S) (ρ.updateGens zs vs)) =
                vs := by
            rw [List.map_map]
            exact Valuation.map_updateGens_eq ρ hnodup hvslen
          rw [hmap]
          exact hsat
  | comp c =>
    cases c with
    | cmp op a₁ a₂ =>
      rw [tauBBodyElem_cmp_eq]
      simp only [satisfies_existsGen, satisfies_conj, tauBodyElem]
      set base := freshGenVarIdx (a₁.vars ++ a₂.vars)
      have hz1fresh : (⟨base⟩ : GenVar) ∉ a₁.vars ++ a₂.vars :=
        not_mem_of_freshGenVarIdx_le (le_refl _)
      have hz2fresh : (⟨base + 1⟩ : GenVar) ∉ a₁.vars ++ a₂.vars :=
        not_mem_of_freshGenVarIdx_le (Nat.le_succ _)
      have hne : (⟨base⟩ : GenVar) ≠ ⟨base + 1⟩ := fun h => by
        have := congrArg GenVar.idx h; dsimp at this; omega
      have hcmp : ∀ v₁ v₂ : (herbrandStructure S).Gen,
          Satisfies (herbrandStructure S)
              ((ρ.updateGen ⟨base⟩ v₁).updateGen ⟨base + 1⟩ v₂)
              (Formula.ofCmpOp op (.var ⟨base⟩) (.var ⟨base + 1⟩)) ↔
            op.eval (α := PrecomputedTerm Sym) v₁ v₂ := by
        intro v₁ v₂
        have hv1 : evalGenTerm (herbrandStructure S)
            ((ρ.updateGen ⟨base⟩ v₁).updateGen ⟨base + 1⟩ v₂) (.var ⟨base⟩) = v₁ := by
          rw [evalGenTerm_var, Valuation.updateGen_of_ne _ hne, Valuation.updateGen_self]
        have hv2 : evalGenTerm (herbrandStructure S)
            ((ρ.updateGen ⟨base⟩ v₁).updateGen ⟨base + 1⟩ v₂) (.var ⟨base + 1⟩) = v₂ := by
          rw [evalGenTerm_var, Valuation.updateGen_self]
        cases op with
        | eq => rw [Formula.ofCmpOp_eq, satisfies_eq, hv1, hv2]; rfl
        | ne => rw [Formula.ofCmpOp_ne, satisfies_cmp, hv1, hv2]; rfl
        | lt => rw [Formula.ofCmpOp_lt, satisfies_cmp, hv1, hv2]; rfl
        | gt => rw [Formula.ofCmpOp_gt, satisfies_cmp, hv1, hv2]; rfl
        | le => rw [Formula.ofCmpOp_le, satisfies_cmp, hv1, hv2]; rfl
        | ge => rw [Formula.ofCmpOp_ge, satisfies_cmp, hv1, hv2]; rfl
      have hcongr1 : ∀ v₁ v₂ : (herbrandStructure S).Gen,
          evalRegularArg ((ρ.updateGen ⟨base⟩ v₁).updateGen ⟨base + 1⟩ v₂).gen a₁ =
            evalRegularArg ρ.gen a₁ := fun v₁ v₂ => by
        refine evalRegularArg_congr fun x hx => ?_
        have h1 : x ≠ ⟨base⟩ := fun h => hz1fresh (h ▸ List.mem_append_left _ hx)
        have h2 : x ≠ ⟨base + 1⟩ := fun h => hz2fresh (h ▸ List.mem_append_left _ hx)
        rw [Valuation.updateGen_of_ne _ h2, Valuation.updateGen_of_ne _ h1]
      have hcongr2 : ∀ v₁ v₂ : (herbrandStructure S).Gen,
          evalRegularArg ((ρ.updateGen ⟨base⟩ v₁).updateGen ⟨base + 1⟩ v₂).gen a₂ =
            evalRegularArg ρ.gen a₂ := fun v₁ v₂ => by
        refine evalRegularArg_congr fun x hx => ?_
        have h1 : x ≠ ⟨base⟩ := fun h => hz1fresh (h ▸ List.mem_append_right _ hx)
        have h2 : x ≠ ⟨base + 1⟩ := fun h => hz2fresh (h ▸ List.mem_append_right _ hx)
        rw [Valuation.updateGen_of_ne _ h2, Valuation.updateGen_of_ne _ h1]
      have hite :
          (@ite _ (evalRegularComparison ρ.gen (.cmp op a₁ a₂)) (Classical.propDecidable _)
              (InfFormula.top : InfFormula (GroundAtom Sym)) .bot).Satisfies S ↔
            evalRegularComparison ρ.gen (.cmp op a₁ a₂) := by
        split <;> simp [InfFormula.Satisfies, *]
      rw [hite]
      simp only [evalRegularComparison]
      refine exists_congr fun v₁ => exists_congr fun v₂ => ?_
      rw [satisfies_valArg_iff (by simp), satisfies_valArg_iff (by simp),
        valArgRel_herbrand_iff, valArgRel_herbrand_iff, hcongr1 v₁ v₂, hcongr2 v₁ v₂, hcmp v₁ v₂]
      simp only [evalGenTerm_var, Valuation.updateGen_of_ne _ hne, Valuation.updateGen_self,
        and_assoc]
      exact Iff.rfl
    | interval t₁ t₂ t₃ =>
      rw [tauBBodyElem_interval_eq]
      simp only [satisfies_existsGen, satisfies_conj, satisfies_eq, tauBodyElem]
      set base := freshGenVarIdx (t₁.vars ++ t₂.vars ++ t₃.vars)
      have hz1fresh : (⟨base⟩ : GenVar) ∉ t₁.vars ++ t₂.vars ++ t₃.vars :=
        not_mem_of_freshGenVarIdx_le (le_refl _)
      have hz2fresh : (⟨base + 1⟩ : GenVar) ∉ t₁.vars ++ t₂.vars ++ t₃.vars :=
        not_mem_of_freshGenVarIdx_le (Nat.le_succ _)
      have hne : (⟨base⟩ : GenVar) ≠ ⟨base + 1⟩ := fun h => by
        have := congrArg GenVar.idx h; dsimp at this; omega
      have hcongr1 : ∀ v₁ v₂ : (herbrandStructure S).Gen,
          evalRegularTerm ((ρ.updateGen ⟨base⟩ v₁).updateGen ⟨base + 1⟩ v₂).gen t₁ =
            evalRegularTerm ρ.gen t₁ := fun v₁ v₂ => by
        refine evalRegularTerm_congr fun x hx => ?_
        have h1 : x ≠ ⟨base⟩ := fun h =>
          hz1fresh (h ▸ List.mem_append_left _ (List.mem_append_left _ hx))
        have h2 : x ≠ ⟨base + 1⟩ := fun h =>
          hz2fresh (h ▸ List.mem_append_left _ (List.mem_append_left _ hx))
        rw [Valuation.updateGen_of_ne _ h2, Valuation.updateGen_of_ne _ h1]
      have hcongr2 : ∀ v₁ v₂ : (herbrandStructure S).Gen,
          evalRegularTerm ((ρ.updateGen ⟨base⟩ v₁).updateGen ⟨base + 1⟩ v₂).gen t₂ =
            evalRegularTerm ρ.gen t₂ := fun v₁ v₂ => by
        refine evalRegularTerm_congr fun x hx => ?_
        have h1 : x ≠ ⟨base⟩ := fun h =>
          hz1fresh (h ▸ List.mem_append_left _ (List.mem_append_right _ hx))
        have h2 : x ≠ ⟨base + 1⟩ := fun h =>
          hz2fresh (h ▸ List.mem_append_left _ (List.mem_append_right _ hx))
        rw [Valuation.updateGen_of_ne _ h2, Valuation.updateGen_of_ne _ h1]
      have hcongr3 : ∀ v₁ v₂ : (herbrandStructure S).Gen,
          evalRegularTerm ((ρ.updateGen ⟨base⟩ v₁).updateGen ⟨base + 1⟩ v₂).gen t₃ =
            evalRegularTerm ρ.gen t₃ := fun v₁ v₂ => by
        refine evalRegularTerm_congr fun x hx => ?_
        have h1 : x ≠ ⟨base⟩ := fun h => hz1fresh (h ▸ List.mem_append_right _ hx)
        have h2 : x ≠ ⟨base + 1⟩ := fun h => hz2fresh (h ▸ List.mem_append_right _ hx)
        rw [Valuation.updateGen_of_ne _ h2, Valuation.updateGen_of_ne _ h1]
      have hite :
          (@ite _ (evalRegularComparison ρ.gen (.interval t₁ t₂ t₃)) (Classical.propDecidable _)
              (InfFormula.top : InfFormula (GroundAtom Sym)) .bot).Satisfies S ↔
            evalRegularComparison ρ.gen (.interval t₁ t₂ t₃) := by
        split <;> simp [InfFormula.Satisfies, *]
      rw [hite]
      simp only [evalRegularComparison]
      constructor
      · rintro ⟨v₁, v₂, ht1, hint, hv12⟩
        rw [satisfies_valTerm_iff (by simp), valRel_herbrand_iff, hcongr1] at ht1
        rw [satisfies_valInterval_iff (by simp)] at hint
        rcases hint with ⟨m, n, k, ht2, ht3, hmk, hkn, hv2k⟩
        rw [valRel_herbrand_iff, hcongr2] at ht2
        rw [valRel_herbrand_iff, hcongr3] at ht3
        simp only [evalGenTerm_var, Valuation.updateGen_of_ne _ hne,
          Valuation.updateGen_self] at ht1 hv2k hv12
        rw [hv12, hv2k] at ht1
        exact ⟨k, m, n, ht1, ht2, ht3,
          (IsPrecomputedOrder.num_le_num_iff m k).mp hmk,
          (IsPrecomputedOrder.num_le_num_iff k n).mp hkn⟩
      · rintro ⟨k, m, n, ht1, ht2, ht3, hmk, hkn⟩
        let vk : (herbrandStructure S).Gen := .num k
        let mk : (herbrandStructure S).IntDom := m
        let nk : (herbrandStructure S).IntDom := n
        let kk : (herbrandStructure S).IntDom := k
        refine ⟨vk, vk, ?_, ?_, ?_⟩
        · rw [satisfies_valTerm_iff (by simp), valRel_herbrand_iff, hcongr1, evalGenTerm_var,
            Valuation.updateGen_of_ne _ hne, Valuation.updateGen_self]
          exact ht1
        · rw [satisfies_valInterval_iff (by simp)]
          refine ⟨mk, nk, kk, ?_, ?_, ?_, ?_, ?_⟩
          · rw [valRel_herbrand_iff, hcongr2]; exact ht2
          · rw [valRel_herbrand_iff, hcongr3]; exact ht3
          · exact (IsPrecomputedOrder.num_le_num_iff m k).mpr hmk
          · exact (IsPrecomputedOrder.num_le_num_iff k n).mpr hkn
          · rw [evalGenTerm_var, Valuation.updateGen_self]; rfl
        · rw [evalGenTerm_var, evalGenTerm_var, Valuation.updateGen_of_ne _ hne,
            Valuation.updateGen_self, Valuation.updateGen_self]

/-- In $S^\uparrow$, `tauBBody body` holds under `ρ` iff `tauBody ρ.gen body` is satisfied by `S`.
-/
theorem satisfies_tauBBody_herbrand_iff {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)]
    [IsPrecomputedOrder Sym] {S : Set (GroundAtom Sym)}
    (ρ : Valuation (herbrandStructure S)) (body : List (BodyElem Sym)) :
    Satisfies (herbrandStructure S) ρ (tauBBody body) ↔ (tauBody ρ.gen body).Satisfies S := by
  induction body with
  | nil => simp [tauBody, InfFormula.Satisfies]
  | cons b bs ih =>
    rw [tauBBody_cons, satisfies_conj]
    simp only [tauBody, InfFormula.Satisfies]
    exact and_congr (satisfies_tauBBodyElem_herbrand_iff ρ b) ih

/-! ### Reduct Characterization for Regular Bodies and Rules -/

private theorem tauBodyElem_reduct_satisfies_iff {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)]
    {S X : Set (GroundAtom Sym)} (θ : GenVar → PrecomputedTerm Sym) (b : BodyElem Sym) :
    ((tauBodyElem θ b).reduct S).Satisfies X ↔
      (tauBodyElem θ b).Satisfies S ∧
      ∀ a : RegularAtom Sym, b = .posAtom a →
        ∀ vs, evalRegularArgs θ a.args = some vs → (⟨a.pred, vs⟩ : GroundAtom Sym) ∈ X := by
  cases b with
  | posAtom a =>
    simp only [tauBodyElem]
    cases hev : evalRegularArgs θ a.args with
    | none => simp [InfFormula.reduct, InfFormula.Satisfies]
    | some vs =>
      simp only [InfFormula.reduct]
      split
      · rename_i hmem
        simp only [InfFormula.Satisfies, BodyElem.posAtom.injEq]
        constructor
        · intro hx
          refine ⟨hmem, fun a' ha' vs' hvs' => ?_⟩
          subst ha'
          rw [hev, Option.some.injEq] at hvs'
          subst hvs'
          exact hx
        · rintro ⟨_, hall⟩
          exact hall a rfl vs hev
      · rename_i hnot
        simp only [InfFormula.Satisfies, false_iff, not_and]
        intro hmem _
        exact hnot hmem
  | negAtom a =>
    simp only [tauBodyElem]
    cases hev : evalRegularArgs θ a.args with
    | none => simp [InfFormula.reduct, InfFormula.Satisfies]
    | some vs =>
      rw [InfFormula.reduct_neg_satisfies_iff]
      simp [InfFormula.neg, InfFormula.Satisfies]
  | comp c =>
    simp only [tauBodyElem]
    split
    · simp [InfFormula.reduct, InfFormula.Satisfies]
    · simp [InfFormula.reduct, InfFormula.Satisfies]

/-- Satisfaction characterization for the reduct of a ground rule body. -/
theorem tauBody_reduct_satisfies_iff {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)]
    {S X : Set (GroundAtom Sym)} (θ : GenVar → PrecomputedTerm Sym)
    (body : List (BodyElem Sym)) :
    ((tauBody θ body).reduct S).Satisfies X ↔
      (tauBody θ body).Satisfies S ∧
      ∀ a : RegularAtom Sym, BodyElem.posAtom a ∈ body →
        ∀ vs, evalRegularArgs θ a.args = some vs → (⟨a.pred, vs⟩ : GroundAtom Sym) ∈ X := by
  induction body with
  | nil => simp [tauBody, InfFormula.reduct, InfFormula.Satisfies]
  | cons b bs ih =>
    simp only [tauBody]
    unfold InfFormula.reduct
    split
    · rename_i hsat
      simp only [InfFormula.Satisfies] at hsat ⊢
      rw [tauBodyElem_reduct_satisfies_iff, ih]
      constructor
      · rintro ⟨⟨_, hb⟩, ⟨_, hbs⟩⟩
        refine ⟨hsat, fun a ha vs hvs => ?_⟩
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact hb a rfl vs hvs
        · exact hbs a hmem vs hvs
      · rintro ⟨_, hall⟩
        refine ⟨⟨hsat.1, fun a ha vs hvs => ?_⟩, ⟨hsat.2, fun a ha vs hvs => ?_⟩⟩
        · subst ha; exact hall a (by simp) vs hvs
        · exact hall a (by simp [ha]) vs hvs
    · rename_i hnsat
      simp only [InfFormula.Satisfies, false_iff, not_and]
      intro hsat _
      exact hnsat hsat

/-- Satisfaction characterization for the reduct of a ground regular rule. -/
theorem tauRule_reduct_satisfies_iff {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)]
    {S X : Set (GroundAtom Sym)} (θ : GenVar → PrecomputedTerm Sym)
    (R : RegularRule Sym) (hSrule : (tauRule θ R).Satisfies S) :
    ((tauRule θ R).reduct S).Satisfies X ↔
      match R.head with
      | .basic a =>
        ∀ vs, evalRegularArgs θ a.args = some vs →
          ((tauBody θ R.body).reduct S).Satisfies X → (⟨a.pred, vs⟩ : GroundAtom Sym) ∈ X
      | .choice a =>
        ∀ vs, evalRegularArgs θ a.args = some vs → (⟨a.pred, vs⟩ : GroundAtom Sym) ∈ S →
          ((tauBody θ R.body).reduct S).Satisfies X → (⟨a.pred, vs⟩ : GroundAtom Sym) ∈ X
      | .constraint => True := by
  simp only [tauRule] at hSrule ⊢
  rw [InfFormula.reduct_imp_of_sat hSrule]
  simp only [InfFormula.Satisfies]
  cases hRh : R.head with
  | constraint =>
    simp only [hRh, tauHead, InfFormula.Satisfies] at hSrule
    simp only [tauHead, InfFormula.reduct, InfFormula.Satisfies, iff_true]
    intro hbodyX
    exact hSrule ((tauBody_reduct_satisfies_iff θ R.body).mp hbodyX).1
  | basic a =>
    simp only [tauHead]
    cases hev : evalRegularArgs θ a.args with
    | none => simp [InfFormula.reduct, InfFormula.Satisfies]
    | some vs =>
      by_cases hmem : (⟨a.pred, vs⟩ : GroundAtom Sym) ∈ S
      · rw [InfFormula.reduct_atom_of_mem hmem]
        simp only [InfFormula.Satisfies]
        constructor
        · intro h vs' hvs' hbodyX
          rw [Option.some.injEq] at hvs'
          subst hvs'
          exact h hbodyX
        · intro h hbodyX
          exact h vs rfl hbodyX
      · have hbot : (InfFormula.atom (⟨a.pred, vs⟩ : GroundAtom Sym)).reduct S = .bot := by
          unfold InfFormula.reduct
          split
          · exact absurd ‹_› hmem
          · rfl
        rw [hbot]
        simp only [hRh, tauHead, hev, InfFormula.Satisfies] at hSrule
        simp only [InfFormula.Satisfies]
        constructor
        · intro _ vs' hvs' hbodyX
          rw [Option.some.injEq] at hvs'
          subst hvs'
          exact absurd (hSrule ((tauBody_reduct_satisfies_iff θ R.body).mp hbodyX).1) hmem
        · intro _ hbodyX
          exact absurd (hSrule ((tauBody_reduct_satisfies_iff θ R.body).mp hbodyX).1) hmem
  | choice a =>
    simp only [tauHead]
    cases hev : evalRegularArgs θ a.args with
    | none => simp [InfFormula.reduct, InfFormula.Satisfies]
    | some vs =>
      have hchoiceS :
          (InfFormula.disj (.atom ⟨a.pred, vs⟩) (InfFormula.neg (.atom ⟨a.pred, vs⟩))).Satisfies S
          := by
        simp only [InfFormula.Satisfies, InfFormula.neg]
        exact em _
      rw [InfFormula.reduct_disj_of_sat hchoiceS]
      simp only [InfFormula.Satisfies]
      rw [InfFormula.reduct_neg_satisfies_iff]
      by_cases hmem : (⟨a.pred, vs⟩ : GroundAtom Sym) ∈ S
      · rw [InfFormula.reduct_atom_of_mem hmem]
        simp only [InfFormula.Satisfies, hmem, not_true_eq_false, or_false]
        constructor
        · intro h vs' hvs' _ hbodyX
          rw [Option.some.injEq] at hvs'
          subst hvs'
          exact h hbodyX
        · intro h hbodyX
          exact h vs rfl hmem hbodyX
      · simp only [InfFormula.Satisfies, hmem, not_false_eq_true, or_true, imp_true_iff, true_iff]
        intro vs' hvs' hmem'
        rw [Option.some.injEq] at hvs'
        subst hvs'
        exact absurd hmem' hmem

/-- Satisfaction characterization for `tauRule θ R`. -/
theorem tauRule_satisfies_iff {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)]
    (θ : GenVar → PrecomputedTerm Sym) (R : RegularRule Sym) (S : Set (GroundAtom Sym)) :
    (tauRule θ R).Satisfies S ↔
      ((tauBody θ R.body).Satisfies S → (tauHead θ R.head).Satisfies S) := Iff.rfl

/-- Empty ground body is always satisfied. -/
theorem tauBody_nil_satisfies {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)]
    (θ : GenVar → PrecomputedTerm Sym) (S : Set (GroundAtom Sym)) :
    (tauBody θ []).Satisfies S := trivial

/-- Satisfaction characterization for a cons ground body. -/
theorem tauBody_cons_satisfies_iff {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)]
    (θ : GenVar → PrecomputedTerm Sym) (b : BodyElem Sym) (bs : List (BodyElem Sym))
    (S : Set (GroundAtom Sym)) :
    (tauBody θ (b :: bs)).Satisfies S ↔
      (tauBodyElem θ b).Satisfies S ∧ (tauBody θ bs).Satisfies S := Iff.rfl

/-- Satisfaction characterization for a positive body atom under `tauBodyElem`. -/
theorem tauBodyElem_posAtom_satisfies_iff {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)]
    (θ : GenVar → PrecomputedTerm Sym) (a : RegularAtom Sym) (S : Set (GroundAtom Sym)) :
    (tauBodyElem θ (.posAtom a)).Satisfies S ↔
      ∃ vs, evalRegularArgs θ a.args = some vs ∧ (⟨a.pred, vs⟩ : GroundAtom Sym) ∈ S := by
  simp only [tauBodyElem]
  cases hev : evalRegularArgs θ a.args with
  | none => simp [InfFormula.Satisfies]
  | some vs => simp [InfFormula.Satisfies]

/-- Satisfaction characterization for a negated body atom under `tauBodyElem`. -/
theorem tauBodyElem_negAtom_satisfies_iff {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)]
    (θ : GenVar → PrecomputedTerm Sym) (a : RegularAtom Sym) (S : Set (GroundAtom Sym)) :
    (tauBodyElem θ (.negAtom a)).Satisfies S ↔
      ∃ vs, evalRegularArgs θ a.args = some vs ∧ (⟨a.pred, vs⟩ : GroundAtom Sym) ∉ S := by
  simp only [tauBodyElem]
  cases hev : evalRegularArgs θ a.args with
  | none => simp [InfFormula.Satisfies]
  | some vs => simp [InfFormula.neg, InfFormula.Satisfies]

/-- Satisfaction characterization for a comparison body element under `tauBodyElem`. -/
theorem tauBodyElem_comp_satisfies_iff {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)]
    (θ : GenVar → PrecomputedTerm Sym) (c : RegularComparison Sym) (S : Set (GroundAtom Sym)) :
    (tauBodyElem θ (.comp c)).Satisfies S ↔ evalRegularComparison θ c := by
  simp only [tauBodyElem]
  exact InfFormula.ite_top_bot_satisfies_iff _

/-- Satisfaction characterization for `tauProgram prog`. -/
theorem tauProgram_satisfies_iff {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)]
    (prog : RegularProgram Sym) (S : Set (GroundAtom Sym)) :
    (tauProgram prog).Satisfies S ↔
      ∀ R ∈ prog, ∀ θ : GenVar → PrecomputedTerm Sym, (tauRule θ R).Satisfies S := by
  simp only [tauProgram, InfFormula.Satisfies]
  constructor
  · intro h R hR θ
    rcases List.get_of_mem hR with ⟨idx, rfl⟩
    exact h ⟨idx⟩ θ
  · intro h idx θ
    exact h (prog.get idx.down) (List.get_mem _ _) θ

/-- Satisfaction characterization for the reduct of `tauProgram prog`. -/
theorem tauProgram_reduct_satisfies_iff {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)]
    {prog : RegularProgram Sym} {S X : Set (GroundAtom Sym)}
    (hS : (tauProgram prog).Satisfies S) :
    ((tauProgram prog).reduct S).Satisfies X ↔
      ∀ R ∈ prog, ∀ θ : GenVar → PrecomputedTerm Sym, ((tauRule θ R).reduct S).Satisfies X := by
  simp only [tauProgram] at hS ⊢
  rw [InfFormula.reduct_iAnd_of_sat hS]
  simp only [InfFormula.Satisfies] at hS ⊢
  constructor
  · intro h R hR θ
    rcases List.get_of_mem hR with ⟨idx, rfl⟩
    have hi := h ⟨idx⟩
    have hSi : (InfFormula.iAnd fun θ' : GenVar → PrecomputedTerm Sym =>
        tauRule θ' (prog.get idx)).Satisfies S := hS ⟨idx⟩
    rw [InfFormula.reduct_iAnd_of_sat hSi] at hi
    exact hi θ
  · intro h idx
    have hSi : (InfFormula.iAnd fun θ' : GenVar → PrecomputedTerm Sym =>
        tauRule θ' (prog.get idx.down)).Satisfies S := hS idx
    rw [InfFormula.reduct_iAnd_of_sat hSi]
    intro θ
    exact h (prog.get idx.down) (List.get_mem _ _) θ

/-- Factored single-rule characterization of `∃ R.vars, fandinnoRuleFormula R V` in $S^\uparrow$. -/
private theorem satisfies_fandinnoRule_herbrand_iff {Sym : Type u}
    [LinearOrder (PrecomputedTerm Sym)] [IsPrecomputedOrder Sym]
    {prog : RegularProgram Sym} {ps : PredSym Sym} {S : Set (GroundAtom Sym)}
    {R : RegularRule Sym} (hR : R ∈ prog.definitionOf ps)
    (ρ : Valuation (herbrandStructure S)) (vs : List (herbrandStructure S).Gen)
    (hvs : vs.length = ps.arity) :
    let V := genVarBlock (freshGenVarIdx prog.vars) ps.arity
    Satisfies (herbrandStructure S) (ρ.updateGens V vs)
        (Formula.existsGens R.vars (fandinnoRuleFormula R V)) ↔
      ∃ θ : GenVar → PrecomputedTerm Sym,
        (tauBody θ R.body).Satisfies S ∧
        match R.head with
        | .basic a => evalRegularArgs θ a.args = some vs
        | .choice a => evalRegularArgs θ a.args = some vs ∧ (⟨a.pred, vs⟩ : GroundAtom Sym) ∈ S
        | .constraint => False := by
  intro V
  rcases RegularProgram.mem_definitionOf_iff.mp hR with ⟨hRprog, hRhead⟩
  have hVlen : V.length = ps.arity := length_genVarBlock _ _
  have hVnodup : V.Nodup := nodup_genVarBlock _ _
  have hVdisj : ∀ v ∈ V, v ∉ R.vars := fun v hv hvR =>
    not_mem_of_mem_genVarBlock_fresh hv (RegularProgram.mem_vars_iff.mpr ⟨R, hRprog, hvR⟩)
  rw [satisfies_existsGens_iff]
  constructor
  · rintro ⟨gs, _, hrule⟩
    refine ⟨((ρ.updateGens V vs).updateGens R.vars gs).gen, ?_⟩
    have hVmap : V.map ((ρ.updateGens V vs).updateGens R.vars gs).gen = vs := by
      rw [Valuation.updateGens_comm_of_disjoint (M := herbrandStructure S) ρ vs gs hVdisj]
      exact Valuation.map_updateGens_eq _ hVnodup (hvs.trans hVlen.symm)
    cases hRh : R.head with
    | constraint =>
      rw [fandinnoRuleFormula_constraint hRh, satisfies_falsum] at hrule
      exact hrule.elim
    | basic a =>
      have halen : V.length = a.args.length := by
        rw [RegularRule.headPredSym_eq_basic hRh, Option.some.injEq] at hRhead
        rw [hVlen, ← hRhead]; rfl
      rw [fandinnoRuleFormula_basic hRh, satisfies_conj, satisfies_tauBBody_herbrand_iff,
        satisfies_valArgs_herbrand_iff _ halen, hVmap] at hrule
      exact hrule
    | choice a =>
      have halen : V.length = a.args.length := by
        rw [RegularRule.headPredSym_eq_choice hRh, Option.some.injEq] at hRhead
        rw [hVlen, ← hRhead]; rfl
      rw [fandinnoRuleFormula_choice hRh, satisfies_conj, satisfies_conj, satisfies_atom,
        satisfies_tauBBody_herbrand_iff, satisfies_valArgs_herbrand_iff _ halen, hVmap] at hrule
      have hVeval2 :
          (V.map GenTerm.var).map
              (evalGenTerm (herbrandStructure S) ((ρ.updateGens V vs).updateGens R.vars gs)) =
            vs := by
        rw [List.map_map]; exact hVmap
      rw [hVeval2] at hrule
      exact ⟨hrule.1.1, hrule.1.2, hrule.2⟩
  · rintro ⟨θ, hbody, hhead⟩
    let θ' : GenVar → (herbrandStructure S).Gen := θ
    refine ⟨R.vars.map θ', List.length_map θ', ?_⟩
    let ρ' := (ρ.updateGens V vs).updateGens R.vars (R.vars.map θ')
    have hVmap : V.map ρ'.gen = vs := by
      dsimp only [ρ']
      rw [Valuation.updateGens_comm_of_disjoint (M := herbrandStructure S) ρ vs (R.vars.map θ')
        hVdisj]
      exact Valuation.map_updateGens_eq _ hVnodup (hvs.trans hVlen.symm)
    have hagree : ∀ x ∈ R.vars, ρ'.gen x = θ x := fun x hx =>
      Valuation.updateGens_map_apply (ρ.updateGens V vs) θ' hx
    have hbody' : (tauBody ρ'.gen R.body).Satisfies S :=
      (tauBody_congr_satisfies fun b hb x hx =>
        hagree x (RegularRule.mem_vars_iff.mpr (Or.inr ⟨b, hb, hx⟩))).mpr hbody
    cases hRh : R.head with
    | constraint => simp [hRh] at hhead
    | basic a =>
      simp only [hRh] at hhead
      have halen : V.length = a.args.length := by
        rw [RegularRule.headPredSym_eq_basic hRh, Option.some.injEq] at hRhead
        rw [hVlen, ← hRhead]; rfl
      have hargs : evalRegularArgs ρ'.gen a.args = evalRegularArgs θ a.args :=
        evalRegularArgs_congr fun arg harg x hx =>
          hagree x (RegularRule.mem_vars_iff.mpr
            (Or.inl (by rw [hRh]; exact RegularAtom.mem_vars_iff.mpr ⟨arg, harg, hx⟩)))
      rw [fandinnoRuleFormula_basic hRh, satisfies_conj, satisfies_tauBBody_herbrand_iff,
        satisfies_valArgs_herbrand_iff _ halen, hVmap, hargs]
      exact ⟨hbody', hhead⟩
    | choice a =>
      simp only [hRh] at hhead
      have halen : V.length = a.args.length := by
        rw [RegularRule.headPredSym_eq_choice hRh, Option.some.injEq] at hRhead
        rw [hVlen, ← hRhead]; rfl
      have hargs : evalRegularArgs ρ'.gen a.args = evalRegularArgs θ a.args :=
        evalRegularArgs_congr fun arg harg x hx =>
          hagree x (RegularRule.mem_vars_iff.mpr
            (Or.inl (by rw [hRh]; exact RegularAtom.mem_vars_iff.mpr ⟨arg, harg, hx⟩)))
      have hVeval2 : (V.map GenTerm.var).map (evalGenTerm (herbrandStructure S) ρ') = vs := by
        rw [List.map_map]; exact hVmap
      rw [fandinnoRuleFormula_choice hRh, satisfies_conj, satisfies_conj, satisfies_atom,
        satisfies_tauBBody_herbrand_iff, satisfies_valArgs_herbrand_iff _ halen, hVmap, hargs,
        hVeval2]
      exact ⟨⟨hbody', hhead.1⟩, hhead.2⟩

/-- Helper: semantic characterization of `fandinnoCompletedDef prog ps` in $S^\uparrow$. -/
private theorem satisfies_fandinnoCompletedDef_herbrand_iff {Sym : Type u}
    [LinearOrder (PrecomputedTerm Sym)] [IsPrecomputedOrder Sym]
    (prog : RegularProgram Sym) (ps : PredSym Sym) (S : Set (GroundAtom Sym)) :
    SatisfiesAll (herbrandStructure S) (fandinnoCompletedDef prog ps) ↔
      ∀ vs : List (PrecomputedTerm Sym), vs.length = ps.arity →
        ((⟨ps.name, vs⟩ : GroundAtom Sym) ∈ S ↔
          ∃ R ∈ prog.definitionOf ps, ∃ θ : GenVar → PrecomputedTerm Sym,
            (tauBody θ R.body).Satisfies S ∧
            match R.head with
            | .basic a => evalRegularArgs θ a.args = some vs
            | .choice a => evalRegularArgs θ a.args = some vs ∧ (⟨a.pred, vs⟩ : GroundAtom Sym) ∈ S
            | .constraint => False) := by
  set V := genVarBlock (freshGenVarIdx prog.vars) ps.arity
  have hVlen : V.length = ps.arity := length_genVarBlock _ _
  have hVnodup : V.Nodup := nodup_genVarBlock _ _
  constructor
  · intro h vs hvs
    let ρ0 : Valuation (herbrandStructure S) := ⟨fun _ => .num 0, fun _ => (0 : ℤ)⟩
    have h1 := (satisfies_fandinnoCompletedDefOf_iff.mp (satisfies_fandinnoCompletedDef_iff.mp
      (h ρ0))) vs (hvs.trans hVlen.symm)
    have hVeval :
        (V.map GenTerm.var).map (evalGenTerm (herbrandStructure S) (ρ0.updateGens V vs)) = vs := by
      rw [List.map_map]
      exact Valuation.map_updateGens_eq ρ0 hVnodup (hvs.trans hVlen.symm)
    rw [hVeval] at h1
    refine Iff.trans h1 ?_
    exact exists_congr fun R => and_congr_right fun hR =>
      satisfies_fandinnoRule_herbrand_iff hR ρ0 vs hvs
  · intro hall ρ
    rw [satisfies_fandinnoCompletedDef_iff, satisfies_fandinnoCompletedDefOf_iff]
    intro vs hvs
    have hVeval :
        (V.map GenTerm.var).map (evalGenTerm (herbrandStructure S) (ρ.updateGens V vs)) = vs := by
      rw [List.map_map]
      exact Valuation.map_updateGens_eq ρ hVnodup hvs
    rw [hVeval]
    refine Iff.trans (hall vs (hvs.trans hVlen)) ?_
    exact exists_congr fun R => and_congr_right fun hR =>
      (satisfies_fandinnoRule_herbrand_iff hR ρ vs (hvs.trans hVlen)).symm

private theorem tauProgram_satisfies_of_comp {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)]
    [IsPrecomputedOrder Sym] {prog : RegularProgram Sym} {S : Set (GroundAtom Sym)}
    (hcomp : SatisfiesTheory (herbrandStructure S) (comp prog)) :
    (tauProgram prog).Satisfies S := by
  rw [tauProgram_satisfies_iff]
  intro R hR θ
  simp only [tauRule, InfFormula.Satisfies]
  cases hRh : R.head with
  | constraint =>
    simp only [tauHead, InfFormula.Satisfies]
    intro hbody
    have hc : (Formula.neg (tauBBody R.body)).universalClosure ∈ comp prog :=
      mem_comp_iff.mpr (Or.inr ⟨R, hR, hRh, rfl⟩)
    let ρ0 : Valuation (herbrandStructure S) := ⟨θ, fun _ => (0 : ℤ)⟩
    have hsat := satisfies_universalClosure_iff.mp (hcomp _ hc ρ0) ρ0
    simp only [Satisfies] at hsat
    rw [satisfies_tauBBody_herbrand_iff] at hsat
    exact hsat hbody
  | basic a =>
    simp only [tauHead]
    cases hev : evalRegularArgs θ a.args with
    | none => intro _; trivial
    | some vs =>
      simp only [InfFormula.Satisfies]
      intro hbody
      have hps : a.predSym ∈ prog.predSyms :=
        RegularProgram.mem_predSyms_iff.mpr ⟨R, hR, RegularRule.mem_predSyms_iff.mpr
          (Or.inl (by simp [hRh]))⟩
      have hcd := hcomp (fandinnoCompletedDef prog a.predSym)
        (mem_comp_iff.mpr (Or.inl ⟨a.predSym, hps, rfl⟩))
      rw [satisfies_fandinnoCompletedDef_herbrand_iff] at hcd
      have hRdef : R ∈ prog.definitionOf a.predSym :=
        RegularProgram.mem_definitionOf_iff.mpr ⟨hR, RegularRule.headPredSym_eq_basic hRh⟩
      exact (hcd vs (evalRegularArgs_length hev)).mpr ⟨R, hRdef, θ, hbody, by simp [hRh, hev]⟩
  | choice a =>
    simp only [tauHead]
    cases evalRegularArgs θ a.args with
    | none => intro _; trivial
    | some vs =>
      intro _
      simp only [InfFormula.Satisfies, InfFormula.neg]
      exact em _

/-! ### Lemma 1 and Lemma 2 (Section 5.1; Fandinno et al. 2020, Theorems 1–2) -/

/-- **Lemma 1** (`\label{lem1}`, Section 5.1; Fandinno et al. 2020, Theorem 1):
For any regular program $\Pi$ and any stable model $S$ of $\Pi$ (a subset of its Herbrand base),
$S^\uparrow$ satisfies $\mathrm{COMP}(\Pi)$. -/
theorem lemma1 {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)] [IsPrecomputedOrder Sym]
    (prog : RegularProgram Sym) (S : Set (GroundAtom Sym)) (hstable : IsStableModel prog S) :
    SatisfiesTheory (herbrandStructure S) (comp prog) := by
  rcases hstable with ⟨_, hSsat, hSmin⟩
  have hSrules := (tauProgram_satisfies_iff prog S).mp hSsat
  intro φ hφ
  rcases mem_comp_iff.mp hφ with ⟨ps, _, rfl⟩ | ⟨R, hR, hRhead, rfl⟩
  · rw [satisfies_fandinnoCompletedDef_herbrand_iff]
    intro vs hvs
    constructor
    · intro haS
      classical
      by_contra hnosupp
      push Not at hnosupp
      let a0 : GroundAtom Sym := ⟨ps.name, vs⟩
      let X : Set (GroundAtom Sym) := S \ {a0}
      have hXS : X ⊆ S := Set.sdiff_subset
      have hXsat : ((tauProgram prog).reduct S).Satisfies X := by
        rw [tauProgram_reduct_satisfies_iff hSsat]
        intro R hR θ
        have hSR := hSrules R hR θ
        rw [tauRule_reduct_satisfies_iff θ R hSR]
        cases hRh : R.head with
        | constraint => trivial
        | basic a =>
          intro ws hws hbodyX
          have hbodyS : (tauBody θ R.body).Satisfies S :=
            ((tauBody_reduct_satisfies_iff θ R.body).mp hbodyX).1
          have hmemS : (⟨a.pred, ws⟩ : GroundAtom Sym) ∈ S := by
            simp only [tauRule, hRh, tauHead, hws, InfFormula.Satisfies] at hSR
            exact hSR hbodyS
          refine ⟨hmemS, ?_⟩
          intro heq
          simp only [Set.mem_singleton_iff] at heq
          have hpred : a.pred = ps.name := congrArg GroundAtom.pred heq
          have hargs : ws = vs := congrArg GroundAtom.args heq
          have harity : a.args.length = ps.arity := by
            rw [← evalRegularArgs_length hws, hargs, hvs]
          have hRdef : R ∈ prog.definitionOf ps := by
            rw [RegularProgram.mem_definitionOf_iff]
            refine ⟨hR, ?_⟩
            rw [RegularRule.headPredSym_eq_basic hRh, Option.some.injEq]
            exact PredSym.ext hpred harity
          have hcontra := hnosupp R hRdef θ hbodyS
          simp only [hRh] at hcontra
          exact hcontra (hargs ▸ hws)
        | choice a =>
          intro ws hws hmemS hbodyX
          have hbodyS : (tauBody θ R.body).Satisfies S :=
            ((tauBody_reduct_satisfies_iff θ R.body).mp hbodyX).1
          refine ⟨hmemS, ?_⟩
          intro heq
          simp only [Set.mem_singleton_iff] at heq
          have hpred : a.pred = ps.name := congrArg GroundAtom.pred heq
          have hargs : ws = vs := congrArg GroundAtom.args heq
          have harity : a.args.length = ps.arity := by
            rw [← evalRegularArgs_length hws, hargs, hvs]
          have hRdef : R ∈ prog.definitionOf ps := by
            rw [RegularProgram.mem_definitionOf_iff]
            refine ⟨hR, ?_⟩
            rw [RegularRule.headPredSym_eq_choice hRh, Option.some.injEq]
            exact PredSym.ext hpred harity
          have hcontra := hnosupp R hRdef θ hbodyS
          simp only [hRh] at hcontra
          exact hcontra ⟨hargs ▸ hws, hargs ▸ hmemS⟩
      have hXeq := hSmin X hXS hXsat
      have haX : a0 ∈ X := hXeq.symm ▸ haS
      exact haX.2 rfl
    · rintro ⟨R, hR, θ, hbody, hhead⟩
      rcases RegularProgram.mem_definitionOf_iff.mp hR with ⟨hRprog, hRhead⟩
      have hSR := hSrules R hRprog θ
      cases hRh : R.head with
      | constraint => simp [hRh] at hhead
      | basic a =>
        simp only [hRh] at hhead
        have hpred : a.pred = ps.name := by
          rw [RegularRule.headPredSym_eq_basic hRh, Option.some.injEq] at hRhead
          exact congrArg PredSym.name hRhead
        simp only [tauRule, hRh, tauHead, hhead, InfFormula.Satisfies] at hSR
        rw [← hpred]
        exact hSR hbody
      | choice a =>
        simp only [hRh] at hhead
        have hpred : a.pred = ps.name := by
          rw [RegularRule.headPredSym_eq_choice hRh, Option.some.injEq] at hRhead
          exact congrArg PredSym.name hRhead
        rw [← hpred]
        exact hhead.2
  · intro ρ
    rw [satisfies_universalClosure_iff]
    intro ρ'
    simp only [Satisfies]
    rw [satisfies_tauBBody_herbrand_iff]
    have hSR := hSrules R hR ρ'.gen
    simp only [tauRule, hRhead, tauHead, InfFormula.Satisfies] at hSR
    exact hSR

/-- **Lemma 2** (`\label{lem2}`, Section 5.1; Fandinno et al. 2020, Theorem 2):
For any tight regular program $\Pi$ and any subset $S$ of its Herbrand base, $S$ is a stable model
of $\Pi$ iff $S^\uparrow$ satisfies $\mathrm{COMP}(\Pi)$. -/
theorem lemma2 {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)] [IsPrecomputedOrder Sym]
    (prog : RegularProgram Sym) (htight : IsTight prog)
    (S : Set (GroundAtom Sym)) (hS : S ⊆ prog.herbrandBase) :
    IsStableModel prog S ↔ SatisfiesTheory (herbrandStructure S) (comp prog) := by
  constructor
  · exact lemma1 prog S
  · intro hcomp
    have hSsat : (tauProgram prog).Satisfies S := tauProgram_satisfies_of_comp hcomp
    refine ⟨hS, hSsat, ?_⟩
    intro X hXS hXred
    have hSrules := (tauProgram_satisfies_iff prog S).mp hSsat
    have hXrules := (tauProgram_reduct_satisfies_iff hSsat).mp hXred
    have hwf : WellFounded (fun q p => posDepEdge prog p q) := isTight_terminating htight
    have hsub : ∀ ps : PredSym Sym,
        ∀ a : GroundAtom Sym, a.predSym = ps → a ∈ S → a ∈ X := by
      intro ps
      refine WellFounded.induction
        (C := fun ps => ∀ a : GroundAtom Sym, a.predSym = ps → a ∈ S → a ∈ X) hwf ps ?_
      intro ps ih a haps haS
      have hps : ps ∈ prog.predSyms := haps ▸ hS haS
      have hcd := hcomp (fandinnoCompletedDef prog ps) (mem_comp_iff.mpr (Or.inl ⟨ps, hps, rfl⟩))
      rw [satisfies_fandinnoCompletedDef_herbrand_iff] at hcd
      have hpred : a.pred = ps.name := congrArg PredSym.name haps
      have halen : a.args.length = ps.arity := congrArg PredSym.arity haps
      have haS' : (⟨ps.name, a.args⟩ : GroundAtom Sym) ∈ S := by
        cases a with
        | mk p args =>
          dsimp at hpred
          subst hpred
          exact haS
      rcases (hcd a.args halen).mp haS' with ⟨R, hRdef, θ, hbodyS, hhead⟩
      rcases RegularProgram.mem_definitionOf_iff.mp hRdef with ⟨hRprog, hRhead⟩
      have hbodyX : ((tauBody θ R.body).reduct S).Satisfies X := by
        rw [tauBody_reduct_satisfies_iff]
        refine ⟨hbodyS, fun b hb vs hvs => ?_⟩
        have hedge : posDepEdge prog ps b.predSym := ⟨R, hRprog, hRhead, b, hb, rfl⟩
        have hbS : (⟨b.pred, vs⟩ : GroundAtom Sym) ∈ S := by
          have hmemBody : ∀ (bs : List (BodyElem Sym)),
              (tauBody θ bs).Satisfies S → BodyElem.posAtom b ∈ bs →
              (⟨b.pred, vs⟩ : GroundAtom Sym) ∈ S := by
            intro bs hsat hmem
            induction bs with
            | nil => cases hmem
            | cons e es ihes =>
              simp only [tauBody, InfFormula.Satisfies] at hsat
              rcases List.mem_cons.mp hmem with rfl | hrest
              · simp only [tauBodyElem, hvs, InfFormula.Satisfies] at hsat
                exact hsat.1
              · exact ihes hsat.2 hrest
          exact hmemBody R.body hbodyS hb
        exact ih b.predSym hedge ⟨b.pred, vs⟩
          (PredSym.ext rfl (evalRegularArgs_length hvs)) hbS
      have hXR := hXrules R hRprog θ
      rw [tauRule_reduct_satisfies_iff θ R (hSrules R hRprog θ)] at hXR
      cases hRh : R.head with
      | constraint => simp [hRh] at hhead
      | basic headAtom =>
        simp only [hRh] at hhead hXR
        have hres := hXR a.args hhead hbodyX
        have hname : headAtom.pred = a.pred := by
          rw [RegularRule.headPredSym_eq_basic hRh, Option.some.injEq] at hRhead
          exact (congrArg PredSym.name hRhead).trans hpred.symm
        cases a with
        | mk p args =>
          dsimp at hname
          rw [← hname]
          exact hres
      | choice headAtom =>
        simp only [hRh] at hhead hXR
        have hres := hXR a.args hhead.1 hhead.2 hbodyX
        have hname : headAtom.pred = a.pred := by
          rw [RegularRule.headPredSym_eq_choice hRh, Option.some.injEq] at hRhead
          exact (congrArg PredSym.name hRhead).trans hpred.symm
        cases a with
        | mk p args =>
          dsimp at hname
          rw [← hname]
          exact hres
    exact Set.Subset.antisymm hXS fun a haS => hsub a.predSym a rfl haS

/-! ### Constructor API Lemmas for Ground Evaluation and Infinitary Satisfaction -/

@[simp] theorem evalRegularTerm_num {Sym : Type u} (θ : GenVar → PrecomputedTerm Sym) (n : ℤ) :
    evalRegularTerm θ (.num n) = some (.num n) := rfl
@[simp] theorem evalRegularTerm_var {Sym : Type u} (θ : GenVar → PrecomputedTerm Sym) (x : GenVar) :
    evalRegularTerm θ (.var x) = some (θ x) := rfl
@[simp] theorem evalRegularTerm_binOp {Sym : Type u} (θ : GenVar → PrecomputedTerm Sym)
    (op : ArithOp) (t₁ t₂ : RegularTerm) :
    evalRegularTerm θ (.binOp op t₁ t₂) =
      match evalRegularTerm θ t₁, evalRegularTerm θ t₂ with
      | some (.num m), some (.num n) => some (.num (op.eval m n))
      | _, _ => none := rfl

@[simp] theorem evalRegularArg_sym {Sym : Type u} (θ : GenVar → PrecomputedTerm Sym) (c : Sym) :
    evalRegularArg θ (.sym c) = some (.sym c) := rfl
@[simp] theorem evalRegularArg_term {Sym : Type u} (θ : GenVar → PrecomputedTerm Sym)
    (t : RegularTerm) :
    evalRegularArg θ (.term t) = evalRegularTerm θ t := rfl

@[simp] theorem evalRegularArgs_nil {Sym : Type u} (θ : GenVar → PrecomputedTerm Sym) :
    evalRegularArgs θ [] = some [] := rfl
@[simp] theorem evalRegularArgs_cons {Sym : Type u} (θ : GenVar → PrecomputedTerm Sym)
    (a : RegularArg Sym) (ts : List (RegularArg Sym)) :
    evalRegularArgs θ (a :: ts) =
      match evalRegularArg θ a, evalRegularArgs θ ts with
      | some v, some vs => some (v :: vs)
      | _, _ => none := rfl

@[simp] theorem tauHead_basic {Sym : Type u} (θ : GenVar → PrecomputedTerm Sym)
    (a : RegularAtom Sym) :
    tauHead θ (.basic a) =
      match evalRegularArgs θ a.args with
      | some vs => .atom ⟨a.pred, vs⟩
      | none => .top := rfl
@[simp] theorem tauHead_choice {Sym : Type u} (θ : GenVar → PrecomputedTerm Sym)
    (a : RegularAtom Sym) :
    tauHead θ (.choice a) =
      match evalRegularArgs θ a.args with
      | some vs => .disj (.atom ⟨a.pred, vs⟩) (.neg (.atom ⟨a.pred, vs⟩))
      | none => .top := rfl
@[simp] theorem tauHead_constraint {Sym : Type u} (θ : GenVar → PrecomputedTerm Sym) :
    tauHead θ .constraint = .bot := rfl

@[simp] theorem InfFormula.satisfies_atom {α : Type u} (S : Set α) (a : α) :
    (InfFormula.atom a).Satisfies S ↔ a ∈ S := Iff.rfl
@[simp] theorem InfFormula.satisfies_top {α : Type u} (S : Set α) :
    (InfFormula.top : InfFormula α).Satisfies S ↔ True := Iff.rfl
@[simp] theorem InfFormula.satisfies_bot {α : Type u} (S : Set α) :
    (InfFormula.bot : InfFormula α).Satisfies S ↔ False := Iff.rfl
theorem InfFormula.satisfies_conj {α : Type u} (S : Set α) (φ ψ : InfFormula α) :
    (φ.conj ψ).Satisfies S ↔ φ.Satisfies S ∧ ψ.Satisfies S := Iff.rfl
theorem InfFormula.satisfies_disj {α : Type u} (S : Set α) (φ ψ : InfFormula α) :
    (φ.disj ψ).Satisfies S ↔ φ.Satisfies S ∨ ψ.Satisfies S := Iff.rfl
theorem InfFormula.satisfies_imp {α : Type u} (S : Set α) (φ ψ : InfFormula α) :
    (φ.imp ψ).Satisfies S ↔ (φ.Satisfies S → ψ.Satisfies S) := Iff.rfl
@[simp] theorem InfFormula.satisfies_neg {α : Type u} (S : Set α) (φ : InfFormula α) :
    φ.neg.Satisfies S ↔ ¬ φ.Satisfies S := Iff.rfl

end Papers.arxiv_2305_15360
