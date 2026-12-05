module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takahiro Yamada, "Wright's Strict
   Finitistic Logic in the Classical Metatheory: The Propositional Case", arXiv:2301.12070 (v1),
   https://arxiv.org/abs/2301.12070, DOI: https://doi.org/10.1007/s10992-022-09698-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Intuitionistic.Lindenbaum
public import Mathlib.Data.Finset.Image

import Mathlib.Data.Set.Finite.Basic

/-!
# Strict Finitistic Propositional Syntax, Numerals, and Stable Fragment

Formalization of the two languages $\mathcal{L}_{\mathbf{SF}}$ (`SFForm`) and
$\mathcal{L}_{\mathcal{S}}$ (`ClForm`) from Yamada (2023), together with natural-number denoting
expressions (`NDE`), closed arithmetical equations (`ArithEq`), finite variable extraction
(`varFinset`), substitutions into closed formulas (`ClForm.subst`), and the uniform syntactic
stable fragment (`IsST`) covering both $\mathrm{ST} \subseteq \mathrm{Form}$ and
$\mathrm{ClST} \subseteq \mathrm{ClForm}$.

## Main declarations

- `Papers.arxiv_2301_12070.SFForm`: propositional formulas over `ℕ` ($\mathcal{L}_{\mathbf{SF}}$).
- `Papers.arxiv_2301_12070.NDE`, `Papers.arxiv_2301_12070.NDE.denote`,
  `Papers.arxiv_2301_12070.NDE.size`: natural-number denoting expressions with denotation and
  positive structural size.
- `Papers.arxiv_2301_12070.ArithEq`, `Papers.arxiv_2301_12070.ArithEq.Holds`: closed equations
  between `NDE`s and their truth predicate in `ℕ`.
- `Papers.arxiv_2301_12070.ClForm`, `Papers.arxiv_2301_12070.ClForm.subst`: closed
  arithmetical formulas ($\mathcal{L}_{\mathcal{S}}$) and variable substitutions
  $\mathbb{N} \to \mathrm{Eq}$.
- `Papers.arxiv_2301_12070.varFinset`, `Papers.arxiv_2301_12070.mem_varFinset_iff`,
  `Papers.arxiv_2301_12070.varFinset_map`, `Papers.arxiv_2301_12070.varSet_finite`: finite
  variable support API for `IntFormula`.
- `Papers.arxiv_2301_12070.IsST`, `Papers.arxiv_2301_12070.isST_map_iff`: uniform inductive
  characterization of the stable syntactic fragment ($\mathrm{ST}$ and $\mathrm{ClST}$).

## Source correspondence

- `SF_Prop_26Dec2022.tex`:
  `SFForm`, `NDE`, `NDE.denote`, `ArithEq`, `ArithEq.Holds`, `ClForm`, and the abbreviation
  $\neg A := A \to \bot$ via `IntFormula.neg`.
- `SF_Prop_26Dec2022.tex`:
  `IsST` (covering both $\mathrm{ClST}$ and $\mathrm{ST}$), `varFinset`, and `ClForm.subst`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_12070

section VarFinset

variable {P : Type*} {Q : Type*}

/-- Finite set of propositional variables occurring in `φ : IntFormula P`. -/
def varFinset [DecidableEq P] : IntFormula P → Finset P
  | .var p => {p}
  | .bot => ∅
  | .and φ ψ | .or φ ψ | .imp φ ψ => varFinset φ ∪ varFinset ψ

/-- Variable finset of an atomic variable `var p` is `{p}`. -/
@[simp, grind =] lemma varFinset_var [DecidableEq P] (p : P) :
    varFinset (IntFormula.var p) = {p} := rfl

/-- Variable finset of falsum `bot` is `∅`. -/
@[simp, grind =] lemma varFinset_bot [DecidableEq P] :
    varFinset (IntFormula.bot : IntFormula P) = ∅ := rfl

/-- Variable finset of a conjunction is the union of the conjunct variable finsets. -/
@[simp, grind =] lemma varFinset_and [DecidableEq P] (φ ψ : IntFormula P) :
    varFinset (φ.and ψ) = varFinset φ ∪ varFinset ψ := rfl

/-- Variable finset of a disjunction is the union of the disjunct variable finsets. -/
@[simp, grind =] lemma varFinset_or [DecidableEq P] (φ ψ : IntFormula P) :
    varFinset (φ.or ψ) = varFinset φ ∪ varFinset ψ := rfl

/-- Variable finset of an implication is the union of the component variable finsets. -/
@[simp, grind =] lemma varFinset_imp [DecidableEq P] (φ ψ : IntFormula P) :
    varFinset (φ.imp ψ) = varFinset φ ∪ varFinset ψ := rfl

/-- Variable finset of syntactic verum `top` is `∅`. -/
@[simp, grind =] lemma varFinset_top [DecidableEq P] :
    varFinset (IntFormula.top : IntFormula P) = ∅ := by
  simp [IntFormula.top_def]

/-- Variable finset of syntactic negation `φ.neg` equals `varFinset φ`. -/
@[simp, grind =] lemma varFinset_neg [DecidableEq P] (φ : IntFormula P) :
    varFinset φ.neg = varFinset φ := by
  simp [IntFormula.neg_def]

/-- Variable finset of syntactic bi-implication `φ.biimp ψ` is `varFinset φ ∪ varFinset ψ`. -/
@[simp, grind =] lemma varFinset_biimp [DecidableEq P] (φ ψ : IntFormula P) :
    varFinset (φ.biimp ψ) = varFinset φ ∪ varFinset ψ := by
  simp [IntFormula.biimp_def, Finset.union_comm]

/-- Membership in `varFinset φ` coincides with membership in `φ.varSet`. -/
@[simp, grind =] theorem mem_varFinset_iff [DecidableEq P] {φ : IntFormula P} {p : P} :
    p ∈ varFinset φ ↔ p ∈ φ.varSet := by
  induction φ <;> simp [*]

/-- Coercion of `varFinset φ` to `Set P` coincides with `φ.varSet`. -/
@[simp, grind =] theorem coe_varFinset [DecidableEq P] (φ : IntFormula P) :
    (varFinset φ : Set P) = φ.varSet := by
  ext p
  simp

/-- Variable finset of a mapped formula `φ.map f` is `(varFinset φ).image f`. -/
@[simp, grind =] theorem varFinset_map [DecidableEq P] [DecidableEq Q] (f : P → Q)
    (φ : IntFormula P) : varFinset (φ.map f) = (varFinset φ).image f := by
  induction φ <;> simp [Finset.image_union, *]

/-- Variable set of a mapped formula `φ.map f` is `f '' φ.varSet`. -/
theorem varSet_map (f : P → Q) (φ : IntFormula P) :
    (φ.map f).varSet = f '' φ.varSet := by
  induction φ <;> simp [Set.image_union, *]

/-- Every formula `φ : IntFormula P` mentions only finitely many variables. -/
theorem varSet_finite (φ : IntFormula P) : φ.varSet.Finite := by
  induction φ with
  | var p => exact Set.finite_singleton p
  | bot => exact Set.finite_empty
  | and _ _ ihφ ihψ | or _ _ ihφ ihψ | imp _ _ ihφ ihψ =>
    simp [ihφ, ihψ]

/-- Variable renaming `φ.map` depends only on the values of `f` on `φ.varSet`. -/
theorem map_congr {f g : P → Q} {φ : IntFormula P} (h : ∀ p ∈ φ.varSet, f p = g p) :
    φ.map f = φ.map g := by
  induction φ with
  | var p => simp [h p (Set.mem_singleton p)]
  | bot => rfl
  | and _ _ ihφ ihψ | or _ _ ihφ ihψ | imp _ _ ihφ ihψ =>
    simp [ihφ fun p hp ↦ h p (Set.mem_union_left _ hp),
      ihψ fun p hp ↦ h p (Set.mem_union_right _ hp)]

end VarFinset

/-- Propositional formulas of the language $\mathcal{L}_{\mathbf{SF}}$ over `ℕ`. -/
abbrev SFForm : Type := IntFormula ℕ

/-- Natural-number denoting expressions ($\mathrm{NDE}$s): closed arithmetic terms built from
`zero`, `succ`, `add`, and `mul`. -/
inductive NDE : Type where
  /-- Constant zero term $\overline{0}$. -/
  | zero : NDE
  /-- Successor term $S(x)$. -/
  | succ (x : NDE) : NDE
  /-- Addition term $x + y$. -/
  | add (x y : NDE) : NDE
  /-- Multiplication term $x \cdot y$. -/
  | mul (x y : NDE) : NDE
  deriving DecidableEq

namespace NDE

/-- Canonical inhabited instance on `NDE` via `NDE.zero`. -/
instance instInhabited : Inhabited NDE := ⟨.zero⟩

/-- Standard natural-number denotation $\llbracket x \rrbracket \in \mathbb{N}$ of an `NDE`. -/
def denote : NDE → ℕ
  | .zero => 0
  | .succ x => x.denote + 1
  | .add x y => x.denote + y.denote
  | .mul x y => x.denote * y.denote

/-- Definitional unfolding of `NDE.denote`. -/
lemma denote_def (x : NDE) :
    x.denote =
      match x with
      | .zero => 0
      | .succ a => a.denote + 1
      | .add a b => a.denote + b.denote
      | .mul a b => a.denote * b.denote := by
  cases x <;> rfl

/-- Denotation of `NDE.zero` is `0`. -/
@[simp, grind =] lemma denote_zero : NDE.zero.denote = 0 := rfl

/-- Denotation of `NDE.succ x` is `x.denote + 1`. -/
@[simp, grind =] lemma denote_succ (x : NDE) : (NDE.succ x).denote = x.denote + 1 := rfl

/-- Denotation of `NDE.add x y` is `x.denote + y.denote`. -/
@[simp, grind =] lemma denote_add (x y : NDE) :
    (NDE.add x y).denote = x.denote + y.denote := rfl

/-- Denotation of `NDE.mul x y` is `x.denote * y.denote`. -/
@[simp, grind =] lemma denote_mul (x y : NDE) :
    (NDE.mul x y).denote = x.denote * y.denote := rfl

/-- Structural AST size of an `NDE` (`≥ 1` for every term). -/
def size : NDE → ℕ
  | .zero => 1
  | .succ x => x.size + 1
  | .add x y => x.size + y.size + 1
  | .mul x y => x.size + y.size + 1

/-- Definitional unfolding of `NDE.size`. -/
lemma size_def (x : NDE) :
    x.size =
      match x with
      | .zero => 1
      | .succ a => a.size + 1
      | .add a b => a.size + b.size + 1
      | .mul a b => a.size + b.size + 1 := by
  cases x <;> rfl

/-- Structural size of `NDE.zero` is `1`. -/
@[simp, grind =] lemma size_zero : NDE.zero.size = 1 := rfl

/-- Structural size of `NDE.succ x` is `x.size + 1`. -/
@[simp, grind =] lemma size_succ (x : NDE) : (NDE.succ x).size = x.size + 1 := rfl

/-- Structural size of `NDE.add x y` is `x.size + y.size + 1`. -/
@[simp, grind =] lemma size_add (x y : NDE) : (NDE.add x y).size = x.size + y.size + 1 := rfl

/-- Structural size of `NDE.mul x y` is `x.size + y.size + 1`. -/
@[simp, grind =] lemma size_mul (x y : NDE) : (NDE.mul x y).size = x.size + y.size + 1 := rfl

/-- Every `NDE` has strictly positive structural size. -/
theorem size_pos (x : NDE) : 0 < x.size := by
  cases x <;> simp

/-- Canonical numeral embedding `ℕ → NDE` iterating `NDE.succ` from `NDE.zero`. -/
def ofNat : ℕ → NDE
  | 0 => .zero
  | n + 1 => .succ (ofNat n)

/-- Definitional unfolding of `NDE.ofNat` at `0`. -/
@[simp, grind =] lemma ofNat_zero : ofNat 0 = .zero := rfl

/-- Definitional unfolding of `NDE.ofNat` at `n + 1`. -/
@[simp, grind =] lemma ofNat_succ (n : ℕ) : ofNat (n + 1) = .succ (ofNat n) := rfl

/-- Denotation of the canonical numeral `NDE.ofNat n` equals `n`. -/
@[simp, grind =] theorem denote_ofNat (n : ℕ) : (ofNat n).denote = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

end NDE

/-- Closed equations `x = y` between natural-number denoting expressions ($\mathrm{Eq}$). -/
@[ext] structure ArithEq : Type where
  /-- Left-hand term of the equation. -/
  lhs : NDE
  /-- Right-hand term of the equation. -/
  rhs : NDE
  deriving DecidableEq

namespace ArithEq

/-- Canonical inhabited instance on `ArithEq` via $\overline{0} = \overline{0}$. -/
instance instInhabited : Inhabited ArithEq := ⟨⟨.zero, .zero⟩⟩

/-- Classical arithmetical truth of an equation `p : ArithEq` in `ℕ`. -/
def Holds (p : ArithEq) : Prop := p.lhs.denote = p.rhs.denote

/-- Definitional unfolding of `ArithEq.Holds`. -/
lemma holds_def (p : ArithEq) : p.Holds = (p.lhs.denote = p.rhs.denote) := rfl

/-- Characterization of `ArithEq.Holds p` as equality of natural-number denotations. -/
@[simp, grind =] lemma holds_iff {p : ArithEq} : p.Holds ↔ p.lhs.denote = p.rhs.denote := Iff.rfl

/-- Decidability of `ArithEq.Holds` via equality of natural-number denotations. -/
instance instDecidablePredHolds : DecidablePred Holds :=
  fun p ↦ inferInstanceAs (Decidable (p.lhs.denote = p.rhs.denote))

/-- Witness of a true closed equation: $\overline{0} = \overline{0}$. -/
theorem holds_zero_zero : (ArithEq.mk .zero .zero).Holds := rfl

/-- Witness of a true closed compound equation: $\overline{0} + \overline{0} = \overline{0}$. -/
theorem holds_add_zero_zero : (ArithEq.mk (.add .zero .zero) .zero).Holds := rfl

/-- Witness of a false closed equation: $\overline{0} \neq S(\overline{0})$. -/
theorem not_holds_zero_succ_zero : ¬ (ArithEq.mk .zero (.succ .zero)).Holds := by
  simp

end ArithEq

/-- Closed arithmetical formulas of the language $\mathcal{L}_{\mathcal{S}}$
($\mathrm{ClForm}$). -/
abbrev ClForm : Type := IntFormula ArithEq

namespace ClForm

/-- Simultaneous substitution of closed equations `σ : ℕ → ArithEq` into `A : SFForm`. -/
def subst (σ : ℕ → ArithEq) (A : SFForm) : ClForm := A.map σ

/-- Definitional unfolding of `ClForm.subst`. -/
lemma subst_def (σ : ℕ → ArithEq) (A : SFForm) : subst σ A = A.map σ := rfl

/-- Substitution `ClForm.subst σ A` coincides with `IntFormula.map σ A`. -/
theorem subst_eq_map (σ : ℕ → ArithEq) (A : SFForm) : subst σ A = A.map σ := rfl

@[simp, grind =] lemma subst_var (σ : ℕ → ArithEq) (n : ℕ) :
    subst σ (.var n) = .var (σ n) := rfl

@[simp, grind =] lemma subst_bot (σ : ℕ → ArithEq) :
    subst σ .bot = .bot := rfl

@[simp, grind =] lemma subst_and (σ : ℕ → ArithEq) (A B : SFForm) :
    subst σ (A.and B) = (subst σ A).and (subst σ B) := rfl

@[simp, grind =] lemma subst_or (σ : ℕ → ArithEq) (A B : SFForm) :
    subst σ (A.or B) = (subst σ A).or (subst σ B) := rfl

@[simp, grind =] lemma subst_imp (σ : ℕ → ArithEq) (A B : SFForm) :
    subst σ (A.imp B) = (subst σ A).imp (subst σ B) := rfl

@[simp, grind =] lemma subst_neg (σ : ℕ → ArithEq) (A : SFForm) :
    subst σ A.neg = (subst σ A).neg := rfl

@[simp, grind =] lemma subst_top (σ : ℕ → ArithEq) :
    subst σ .top = .top := rfl

@[simp, grind =] lemma subst_biimp (σ : ℕ → ArithEq) (A B : SFForm) :
    subst σ (A.biimp B) = (subst σ A).biimp (subst σ B) := rfl

@[simp, grind =] theorem varFinset_subst (σ : ℕ → ArithEq) (A : SFForm) :
    varFinset (subst σ A) = (varFinset A).image σ :=
  varFinset_map σ A

/-- Substitution `ClForm.subst σ A` depends only on the values of `σ` on `varFinset A`. -/
theorem subst_congr {σ₁ σ₂ : ℕ → ArithEq} {A : SFForm}
    (h : ∀ n ∈ varFinset A, σ₁ n = σ₂ n) : subst σ₁ A = subst σ₂ A :=
  map_congr fun n hn ↦ h n (mem_varFinset_iff.mpr hn)

end ClForm

/-- Uniform syntactic stable fragment (`IsST`), generated from `⊥` and arbitrary implications
`A → B` and closed under conjunction and disjunction. Covers both $\mathrm{ST} \subseteq
\mathrm{Form}$ (`P = ℕ`) and $\mathrm{ClST} \subseteq \mathrm{ClForm}$ (`P = ArithEq`). -/
inductive IsST {P : Type*} : IntFormula P → Prop where
  /-- Falsum `⊥` belongs to `IsST`. -/
  | bot : IsST .bot
  /-- Every implication `A → B` belongs to `IsST`. -/
  | imp (A B : IntFormula P) : IsST (A.imp B)
  /-- `IsST` is closed under conjunction. -/
  | and {A B : IntFormula P} : IsST A → IsST B → IsST (A.and B)
  /-- `IsST` is closed under disjunction. -/
  | or {A B : IntFormula P} : IsST A → IsST B → IsST (A.or B)

/-- Syntactic falsum `.bot` belongs to `IsST`. -/
@[simp] theorem isST_bot {P : Type*} : IsST (.bot : IntFormula P) := IsST.bot

/-- Every implication `A.imp B` belongs to `IsST`. -/
@[simp] theorem isST_imp {P : Type*} (A B : IntFormula P) : IsST (A.imp B) := IsST.imp A B

/-- Atomic variables never belong to `IsST`. -/
@[simp] theorem isST_not_var {P : Type*} (p : P) : ¬ IsST (IntFormula.var p) := by
  rintro ⟨⟩

/-- A conjunction belongs to `IsST` iff both conjuncts belong to `IsST`. -/
@[simp, grind =] theorem isST_and_iff {P : Type*} {A B : IntFormula P} :
    IsST (A.and B) ↔ IsST A ∧ IsST B :=
  ⟨fun h ↦ by cases h with | and hA hB => exact ⟨hA, hB⟩, fun ⟨hA, hB⟩ ↦ .and hA hB⟩

/-- A disjunction belongs to `IsST` iff both disjuncts belong to `IsST`. -/
@[simp, grind =] theorem isST_or_iff {P : Type*} {A B : IntFormula P} :
    IsST (A.or B) ↔ IsST A ∧ IsST B :=
  ⟨fun h ↦ by cases h with | or hA hB => exact ⟨hA, hB⟩, fun ⟨hA, hB⟩ ↦ .or hA hB⟩

/-- Every syntactic negation `A.neg` belongs to `IsST`. -/
@[simp] theorem isST_neg {P : Type*} (A : IntFormula P) : IsST A.neg :=
  IsST.imp A .bot

/-- Syntactic verum `.top` belongs to `IsST`. -/
@[simp] theorem isST_top {P : Type*} : IsST (.top : IntFormula P) :=
  IsST.imp .bot .bot

/-- Every syntactic bi-implication `A.biimp B` belongs to `IsST`. -/
@[simp] theorem isST_biimp {P : Type*} (A B : IntFormula P) : IsST (A.biimp B) :=
  .and (.imp A B) (.imp B A)

/-- Variable renaming preserves and reflects `IsST`. -/
@[simp, grind =] theorem isST_map_iff {P Q : Type*} (f : P → Q) {A : IntFormula P} :
    IsST (A.map f) ↔ IsST A := by
  induction A <;> simp [*]

/-- Substitution into `ClForm` preserves and reflects `IsST`. -/
@[simp, grind =] theorem isST_subst_iff (σ : ℕ → ArithEq) {A : SFForm} :
    IsST (ClForm.subst σ A) ↔ IsST A :=
  isST_map_iff σ

/-- Recursive decision procedure for membership in `IsST`. -/
instance instDecidablePredIsST {P : Type*} : DecidablePred (@IsST P)
  | .var p => isFalse (isST_not_var p)
  | .bot => isTrue .bot
  | .imp A B => isTrue (.imp A B)
  | .and A B =>
    match instDecidablePredIsST A, instDecidablePredIsST B with
    | isTrue hA, isTrue hB => isTrue (.and hA hB)
    | isFalse hA, _ => isFalse fun h ↦ hA (isST_and_iff.mp h).1
    | _, isFalse hB => isFalse fun h ↦ hB (isST_and_iff.mp h).2
  | .or A B =>
    match instDecidablePredIsST A, instDecidablePredIsST B with
    | isTrue hA, isTrue hB => isTrue (.or hA hB)
    | isFalse hA, _ => isFalse fun h ↦ hA (isST_or_iff.mp h).1
    | _, isFalse hB => isFalse fun h ↦ hB (isST_or_iff.mp h).2

/-- Positive `IsST` witness in `SFForm`: `¬ p₀ ∧ (p₁ → p₂)` is in $\mathrm{ST}$. -/
theorem isST_sf_witness :
    IsST (((IntFormula.var 0 : SFForm).neg).and
      ((IntFormula.var 1 : SFForm).imp (IntFormula.var 2))) := by
  simp

/-- Negative `IsST` witness in `SFForm`: `p₀ ∨ ⊥` is not in $\mathrm{ST}$. -/
theorem not_isST_sf_witness :
    ¬ IsST ((IntFormula.var 0 : SFForm).or .bot) := by
  simp

/-- Positive `IsST` witness in `ClForm`: `¬(\overline{0} = \overline{0}) ∨ \bot`
is in $\mathrm{ClST}$. -/
theorem isST_cl_witness :
    IsST (((IntFormula.var (ArithEq.mk .zero .zero) : ClForm).neg).or .bot) := by
  simp

/-- Negative `IsST` witness in `ClForm`: atomic equation $\overline{0} = \overline{0}$
is not in $\mathrm{ClST}$. -/
theorem not_isST_cl_witness :
    ¬ IsST (IntFormula.var (ArithEq.mk .zero .zero) : ClForm) := by
  simp

end Papers.arxiv_2301_12070
