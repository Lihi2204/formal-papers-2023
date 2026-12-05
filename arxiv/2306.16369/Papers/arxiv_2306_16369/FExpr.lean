module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Amy, "Complete Equational Theories
   for the Sum-Over-Paths with Unbalanced Amplitudes", arXiv:2306.16369,
   https://arxiv.org/abs/2306.16369, DOI: https://doi.org/10.4204/EPTCS.384.8. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Defs
public import Papers.arxiv_2306_16369.RExpr

import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Card

/-!
# Multiplicative Amplitude Expressions (`ℱ`-Expressions) and Normalization

Formalizes the `ℱ`-expression sublanguage of the multiplicative fragment
(`arXiv:2306.16369`, Section 4, Definition `eq:unbalanced` at `main.tex:529-536`),
the equational theory `FExprEquiv` (`fig:feqs`, `main.tex:540-563`), and
`ℱ`-expression normalization (Proposition `prop:fexp`, `main.tex:580-585`).

## Main definitions

- `Papers.arxiv_2306_16369.FExpr`: syntax of multiplicative amplitude
  expressions `a ::= α ∈ R | a^f | a₁ a₂` (without symbolic ring addition).
- `Papers.arxiv_2306_16369.FExpr.toRExpr`: canonical embedding into `RExpr R`.
- `Papers.arxiv_2306_16369.FExpr.normalForm`: normal form over `m` variables.
- `Papers.arxiv_2306_16369.FExprEquiv`: equational theory of `ℱ`-expressions
  (`fig:feqs`, omitting the unguarded `a^{-2}` rule which fails at `a = 0`).

## Main results

- `Papers.arxiv_2306_16369.FExprEquiv.sound`: soundness of `FExprEquiv`.
- `Papers.arxiv_2306_16369.FExprEquiv.pow_xor_split`: derivability of
  `a^{f₁ ⊕ f₂} ≡ a^{f₁ · ¬ f₂} · a^{¬ f₁ · f₂}` for all `a` (including `0`).
- `Papers.arxiv_2306_16369.FExprEquiv.const_pow_xor_of_ne_zero`: derivability
  of the guarded `fig:feqs` rule `α^{f₁ ⊕ f₂} ≡ α^{f₁} α^{f₂} (α⁻²)^{f₁·f₂}`
  for every nonzero field element `α ≠ 0`.
- `Papers.arxiv_2306_16369.fexpr_normalization`: Proposition 4.2 (`prop:fexp`).
- `Papers.arxiv_2306_16369.FExprEquiv.complete`: completeness of `FExprEquiv`.
- `Papers.arxiv_2306_16369.literal_fexpr_xor_pow_rule_unsound`: counterexample
  to the unguarded `fig:feqs` rule at `main.tex:557` when `a = 0`.
-/

public section

namespace Papers.arxiv_2306_16369

/-- Syntax of multiplicative amplitude expressions (`ℱ`-expressions, `main.tex:532`):
`a ::= α ∈ R | a^f | a₁ a₂`. -/
inductive FExpr (R : Type*) : Type _ where
  /-- Scalar constant `α ∈ R`. -/
  | const : R → FExpr R
  /-- Boolean power `a^f` (`a^0 := 1`, `a^1 := a`, including `0^0 := 1`). -/
  | pow : FExpr R → BoolExpr → FExpr R
  /-- Product `a₁ · a₂`. -/
  | mul : FExpr R → FExpr R → FExpr R

namespace FExpr

/-- Product of a list of `ℱ`-expressions (empty product is `1`). -/
def listMul {R : Type*} [One R] : List (FExpr R) → FExpr R
  | [] => .const 1
  | [a] => a
  | a :: as => .mul a (listMul as)

/-- Free Boolean variables occurring in an `ℱ`-expression (`FV(a)`). -/
def fv {R : Type*} : FExpr R → Finset ℕ
  | .const _ => ∅
  | .pow a f => a.fv ∪ f.fv
  | .mul a₁ a₂ => a₁.fv ∪ a₂.fv

/-- Evaluate an `ℱ`-expression under a Boolean variable assignment `env : ℕ → Bool`. -/
def eval {R : Type*} [CommRing R] (env : ℕ → Bool) : FExpr R → R
  | .const α => α
  | .pow a f => if f.eval env then a.eval env else 1
  | .mul a₁ a₂ => a₁.eval env * a₂.eval env

/-- Substitute a Boolean expression `g` for every occurrence of variable `x` in `a`. -/
def subst {R : Type*} : FExpr R → ℕ → BoolExpr → FExpr R
  | .const α, _, _ => .const α
  | .pow a f, x, g => .pow (a.subst x g) (f.subst x g)
  | .mul a₁ a₂, x, g => .mul (a₁.subst x g) (a₂.subst x g)

/-- Canonical embedding of an `ℱ`-expression into an `ℛ`-expression. -/
def toRExpr {R : Type*} : FExpr R → RExpr R
  | .const α => .const α
  | .pow a f => .pow a.toRExpr f
  | .mul a₁ a₂ => .mul a₁.toRExpr a₂.toRExpr

/-- Normal form of an `ℱ`-expression over `m` variables `vars : Fin m → ℕ`
(`main.tex:538, 580-582`). -/
def normalForm {R : Type*} [One R] :
    {m : ℕ} → (Fin m → ℕ) → ((Fin m → Bool) → R) → FExpr R
  | 0, _, coeff => .const (coeff Fin.elim0)
  | m + 1, vars, coeff =>
      listMul ((allBitstrings (m + 1)).map fun b =>
        .pow (.const (coeff b)) (BoolExpr.bitEq vars b))

/-- Predicate asserting that `a` is in `ℱ`-expression normal form over `vars`. -/
def IsNormalForm {R : Type*} [One R] {m : ℕ} (vars : Fin m → ℕ) (a : FExpr R) : Prop :=
  ∃ coeff : (Fin m → Bool) → R, a = normalForm vars coeff

@[simp] theorem fv_const {R : Type*} (α : R) : fv (.const α) = ∅ := by rfl
@[simp] theorem fv_pow {R : Type*} (a : FExpr R) (f : BoolExpr) :
    fv (.pow a f) = a.fv ∪ f.fv := by rfl
@[simp] theorem fv_mul {R : Type*} (a₁ a₂ : FExpr R) :
    fv (.mul a₁ a₂) = a₁.fv ∪ a₂.fv := by rfl

@[simp] theorem eval_const {R : Type*} [CommRing R] (env : ℕ → Bool) (α : R) :
    eval env (.const α) = α := by rfl

@[simp] theorem eval_pow {R : Type*} [CommRing R] (env : ℕ → Bool) (a : FExpr R) (f : BoolExpr) :
    eval env (.pow a f) = if f.eval env then a.eval env else 1 := by rfl

@[simp] theorem eval_mul {R : Type*} [CommRing R] (env : ℕ → Bool) (a₁ a₂ : FExpr R) :
    eval env (.mul a₁ a₂) = a₁.eval env * a₂.eval env := by rfl

@[simp] theorem subst_const {R : Type*} (α : R) (x : ℕ) (g : BoolExpr) :
    subst (.const α) x g = .const α := by rfl

@[simp] theorem subst_pow {R : Type*} (a : FExpr R) (f : BoolExpr) (x : ℕ) (g : BoolExpr) :
    subst (.pow a f) x g = .pow (a.subst x g) (f.subst x g) := by rfl

@[simp] theorem subst_mul {R : Type*} (a₁ a₂ : FExpr R) (x : ℕ) (g : BoolExpr) :
    subst (.mul a₁ a₂) x g = .mul (a₁.subst x g) (a₂.subst x g) := by rfl

@[simp] theorem toRExpr_const {R : Type*} (α : R) :
    (FExpr.const α).toRExpr = .const α := by rfl

@[simp] theorem toRExpr_pow {R : Type*} (a : FExpr R) (f : BoolExpr) :
    (FExpr.pow a f).toRExpr = .pow a.toRExpr f := by rfl

@[simp] theorem toRExpr_mul {R : Type*} (a₁ a₂ : FExpr R) :
    (FExpr.mul a₁ a₂).toRExpr = .mul a₁.toRExpr a₂.toRExpr := by rfl

@[simp] theorem fv_toRExpr {R : Type*} (a : FExpr R) : a.toRExpr.fv = a.fv := by
  induction a with
  | const α => simp
  | pow a f ih => simp [ih]
  | mul a₁ a₂ ih₁ ih₂ => simp [ih₁, ih₂]

@[simp] theorem eval_toRExpr {R : Type*} [CommRing R] (env : ℕ → Bool) (a : FExpr R) :
    a.toRExpr.eval env = a.eval env := by
  induction a with
  | const α => simp
  | pow a f ih => simp [ih]
  | mul a₁ a₂ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Evaluation of `FExpr` depends only on its free variables. -/
theorem eval_congr {R : Type*} [CommRing R] {env₁ env₂ : ℕ → Bool} {a : FExpr R}
    (h : ∀ x ∈ a.fv, env₁ x = env₂ x) : a.eval env₁ = a.eval env₂ := by
  rw [← eval_toRExpr, ← eval_toRExpr]
  exact RExpr.eval_congr fun x hx => h x (by rwa [fv_toRExpr] at hx)

/-- Updating a variable not free in `a` does not change `a.eval`. -/
theorem eval_update_of_notMem {R : Type*} [CommRing R] {env : ℕ → Bool} {a : FExpr R} {x : ℕ}
    (hx : x ∉ a.fv) (b : Bool) : a.eval (Function.update env x b) = a.eval env :=
  eval_congr fun _ hy => Function.update_of_ne (by rintro rfl; exact hx hy) _ _

/-- Substitution commutes with evaluation on `FExpr`. -/
theorem eval_subst {R : Type*} [CommRing R] (env : ℕ → Bool) (x : ℕ) (g : BoolExpr)
    (a : FExpr R) : (a.subst x g).eval env = a.eval (Function.update env x (g.eval env)) := by
  induction a with
  | const α => rfl
  | pow a f ih => simp [ih, BoolExpr.eval_subst]
  | mul a₁ a₂ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Substituting for a variable not free in `a` is a no-op. -/
theorem subst_of_notMem {R : Type*} {x : ℕ} {a : FExpr R} (hx : x ∉ a.fv) (g : BoolExpr) :
    a.subst x g = a := by
  induction a with
  | const α => rfl
  | pow a f ih =>
    simp only [fv_pow, Finset.mem_union, not_or] at hx
    simp [ih hx.1, BoolExpr.subst_of_notMem hx.2]
  | mul a₁ a₂ ih₁ ih₂ =>
    simp only [fv_mul, Finset.mem_union, not_or] at hx
    simp [ih₁ hx.1, ih₂ hx.2]

/-- Free variables after substitution lie in `(a.fv.erase x) ∪ g.fv`. -/
theorem fv_subst_subset {R : Type*} (x : ℕ) (g : BoolExpr) (a : FExpr R) :
    (a.subst x g).fv ⊆ (a.fv.erase x) ∪ g.fv := by
  induction a with
  | const α => simp
  | pow a f ih =>
    intro z hz
    simp only [subst_pow, fv_pow, Finset.mem_union] at hz
    rcases hz with h1 | h2
    · have := ih h1
      simp only [fv_pow, Finset.mem_union, Finset.mem_erase] at this ⊢
      tauto
    · have := BoolExpr.fv_subst_subset x g f h2
      simp only [fv_pow, Finset.mem_union, Finset.mem_erase] at this ⊢
      tauto
  | mul a₁ a₂ ih₁ ih₂ =>
    intro z hz
    simp only [subst_mul, fv_mul, Finset.mem_union] at hz
    rcases hz with h1 | h2
    · have := ih₁ h1
      simp only [fv_mul, Finset.mem_union, Finset.mem_erase] at this ⊢
      tauto
    · have := ih₂ h2
      simp only [fv_mul, Finset.mem_union, Finset.mem_erase] at this ⊢
      tauto

/-- Evaluation of `listMul` is the list product of evaluations. -/
theorem eval_listMul {R : Type*} [CommRing R] (env : ℕ → Bool) (as : List (FExpr R)) :
    (listMul as).eval env = (as.map (eval env)).prod := by
  induction as with
  | nil => simp [listMul]
  | cons a as ih =>
    cases as with
    | nil => simp [listMul]
    | cons a' as' =>
      simp only [listMul, eval_mul, List.map_cons, List.prod_cons]
      rw [ih]
      simp

/-- Free variables of `listMul as` lie in any superset of the element free variables. -/
theorem fv_listMul_subset {R : Type*} [One R] {as : List (FExpr R)} {s : Finset ℕ}
    (h : ∀ a ∈ as, a.fv ⊆ s) : (listMul as).fv ⊆ s := by
  induction as with
  | nil => simp [listMul]
  | cons a as ih =>
    cases as with
    | nil => exact h a (by simp)
    | cons a' as' =>
      intro x hx
      simp only [listMul, fv_mul, Finset.mem_union] at hx
      rcases hx with h1 | h2
      · exact h a (by simp) h1
      · exact ih (fun y hy => h y (by simp [hy])) h2

/-- Free variables of `normalForm vars coeff` lie in `Finset.univ.image vars`. -/
theorem fv_normalForm_subset {R : Type*} [One R] {m : ℕ} (vars : Fin m → ℕ)
    (coeff : (Fin m → Bool) → R) :
    (normalForm vars coeff).fv ⊆ Finset.univ.image vars := by
  cases m with
  | zero => simp [normalForm]
  | succ m =>
    apply fv_listMul_subset
    intro a ha
    simp only [List.mem_map] at ha
    rcases ha with ⟨b, _, rfl⟩
    simp only [fv_pow, fv_const, Finset.empty_union]
    exact BoolExpr.fv_bitEq_subset vars b

/-- `toRExpr` maps `FExpr.listMul` to `RExpr.listMul`. -/
theorem toRExpr_listMul {R : Type*} [One R] (as : List (FExpr R)) :
    (listMul as).toRExpr = RExpr.listMul (as.map toRExpr) := by
  induction as with
  | nil => simp [listMul]
  | cons a as ih =>
    cases as with
    | nil => simp [listMul]
    | cons a' as' =>
      simp only [listMul, toRExpr_mul, List.map_cons, RExpr.listMul_cons_cons]
      rw [← List.map_cons, ← ih]

/-- `toRExpr` maps `FExpr.normalForm` identically to `RExpr.normalForm` (`main.tex:538`). -/
theorem toRExpr_normalForm {R : Type*} [One R] {m : ℕ} (vars : Fin m → ℕ)
    (coeff : (Fin m → Bool) → R) :
    (normalForm vars coeff).toRExpr = RExpr.normalForm vars coeff := by
  cases m with
  | zero => simp [normalForm]
  | succ m =>
    rw [normalForm, toRExpr_listMul, List.map_map, RExpr.normalForm_succ]
    rfl

/-- Evaluating `normalForm vars coeff` at `env` yields `coeff (env ∘ vars)`. -/
@[simp] theorem eval_normalForm {R : Type*} [CommRing R] {m : ℕ} (vars : Fin m → ℕ)
    (coeff : (Fin m → Bool) → R) (env : ℕ → Bool) :
    (normalForm vars coeff).eval env = coeff (fun i => env (vars i)) := by
  rw [← eval_toRExpr, toRExpr_normalForm, RExpr.eval_normalForm]

end FExpr

/-- Equational theory of `ℱ`-expressions (`fig:feqs`, `main.tex:540-563`) over any
commutative ring `R` (and in particular any field `F`). The unguarded `a^{-2}`
XOR-power rule of `main.tex:557` (which is unsound at `a = 0`) is omitted; both the
general sound splitting `a^{f₁ ⊕ f₂} ≡ a^{f₁ · ¬ f₂} · a^{¬ f₁ · f₂}` and the
guarded nonzero-scalar rule `α^{f₁ ⊕ f₂} ≡ α^{f₁} α^{f₂} (α⁻²)^{f₁·f₂}` (`α ≠ 0`)
are derivable from the rules below. -/
inductive FExprEquiv {R : Type*} [CommRing R] : FExpr R → FExpr R → Prop where
  /-- Reflexivity. -/
  | refl (a : FExpr R) : FExprEquiv a a
  /-- Symmetry. -/
  | symm {a₁ a₂ : FExpr R} : FExprEquiv a₁ a₂ → FExprEquiv a₂ a₁
  /-- Transitivity. -/
  | trans {a₁ a₂ a₃ : FExpr R} : FExprEquiv a₁ a₂ → FExprEquiv a₂ a₃ → FExprEquiv a₁ a₃
  /-- Congruence for multiplication. -/
  | mul_congr {a₁ a₂ b₁ b₂ : FExpr R} :
      FExprEquiv a₁ a₂ → FExprEquiv b₁ b₂ → FExprEquiv (.mul a₁ b₁) (.mul a₂ b₂)
  /-- Congruence for Boolean powers. -/
  | pow_congr {a₁ a₂ : FExpr R} {f₁ f₂ : BoolExpr} :
      FExprEquiv a₁ a₂ → BoolEquiv f₁ f₂ → FExprEquiv (.pow a₁ f₁) (.pow a₂ f₂)
  /-- Scalar multiplication evaluation on constants (`main.tex:607`). -/
  | const_mul (α β : R) : FExprEquiv (.mul (.const α) (.const β)) (.const (α * β))
  /-- `(a₁ · a₂) · a₃ ≡ a₁ · (a₂ · a₃)`. -/
  | mul_assoc (a₁ a₂ a₃ : FExpr R) :
      FExprEquiv (.mul (.mul a₁ a₂) a₃) (.mul a₁ (.mul a₂ a₃))
  /-- `a₁ · a₂ ≡ a₂ · a₁`. -/
  | mul_comm (a₁ a₂ : FExpr R) : FExprEquiv (.mul a₁ a₂) (.mul a₂ a₁)
  /-- `a · 1 ≡ a`. -/
  | mul_one (a : FExpr R) : FExprEquiv (.mul a (.const 1)) a
  /-- `a^0 ≡ 1`. -/
  | pow_zero (a : FExpr R) : FExprEquiv (.pow a .zero) (.const 1)
  /-- `1^f ≡ 1`. -/
  | one_pow (f : BoolExpr) : FExprEquiv (.pow (.const 1) f) (.const 1)
  /-- `a^1 ≡ a`. -/
  | pow_one (a : FExpr R) : FExprEquiv (.pow a .one) a
  /-- `a^f · a^{¬ f} ≡ a`. -/
  | pow_compl (a : FExpr R) (f : BoolExpr) :
      FExprEquiv (.mul (.pow a f) (.pow a f.neg)) a
  /-- `a^{f₁ · f₂} ≡ (a^{f₁})^{f₂}`. -/
  | pow_mul (a : FExpr R) (f₁ f₂ : BoolExpr) :
      FExprEquiv (.pow a (.mul f₁ f₂)) (.pow (.pow a f₁) f₂)
  /-- `a₁^f · a₂^f ≡ (a₁ · a₂)^f`. -/
  | mul_pow (a₁ a₂ : FExpr R) (f : BoolExpr) :
      FExprEquiv (.mul (.pow a₁ f) (.pow a₂ f)) (.pow (.mul a₁ a₂) f)

namespace FExprEquiv

/-- Soundness of `FExprEquiv` over any commutative ring `R`. -/
theorem sound {R : Type*} [CommRing R] {a₁ a₂ : FExpr R} (h : FExprEquiv a₁ a₂)
    (env : ℕ → Bool) : a₁.eval env = a₂.eval env := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | mul_congr _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | pow_congr _ hf ih => simp [ih, hf.sound env]
  | const_mul α β => rfl
  | mul_assoc a₁ a₂ a₃ => simp [_root_.mul_assoc]
  | mul_comm a₁ a₂ => simp [_root_.mul_comm]
  | mul_one a => simp
  | pow_zero a => simp
  | one_pow f => simp
  | pow_one a => simp
  | pow_compl a f =>
    simp only [FExpr.eval_mul, FExpr.eval_pow, BoolExpr.eval_neg]
    cases f.eval env <;> simp
  | pow_mul a f₁ f₂ =>
    simp only [FExpr.eval_pow, BoolExpr.eval_mul]
    cases f₁.eval env <;> cases f₂.eval env <;> simp
  | mul_pow a₁ a₂ f =>
    simp only [FExpr.eval_mul, FExpr.eval_pow]
    cases f.eval env <;> simp

/-- `1 · a ≡ a`. -/
theorem one_mul {R : Type*} [CommRing R] (a : FExpr R) :
    FExprEquiv (.mul (.const 1) a) a :=
  trans (mul_comm (.const 1) a) (mul_one a)

/-- Sound XOR-power splitting derivable in `FExprEquiv` for ALL `a` (including `0`):
`a^{f₁ ⊕ f₂} ≡ a^{f₁ · ¬ f₂} · a^{¬ f₁ · f₂}`. -/
theorem pow_xor_split {R : Type*} [CommRing R] (a : FExpr R) (f₁ f₂ : BoolExpr) :
    FExprEquiv (.pow a (.xor f₁ f₂))
      (.mul (.pow a (.mul f₁ f₂.neg)) (.pow a (.mul f₁.neg f₂))) := by
  have hb₁ : BoolEquiv (.mul (.xor f₁ f₂) f₁) (.mul f₁ f₂.neg) := by
    apply BoolEquiv.complete
    intro env
    simp only [BoolExpr.eval_mul, BoolExpr.eval_xor, BoolExpr.eval_neg]
    cases f₁.eval env <;> cases f₂.eval env <;> rfl
  have hb₂ : BoolEquiv (.mul (.xor f₁ f₂) f₁.neg) (.mul f₁.neg f₂) := by
    apply BoolEquiv.complete
    intro env
    simp only [BoolExpr.eval_mul, BoolExpr.eval_xor, BoolExpr.eval_neg]
    cases f₁.eval env <;> cases f₂.eval env <;> rfl
  have h1 : FExprEquiv (.pow a (.xor f₁ f₂))
      (.mul (.pow (.pow a (.xor f₁ f₂)) f₁) (.pow (.pow a (.xor f₁ f₂)) f₁.neg)) :=
    symm (pow_compl (.pow a (.xor f₁ f₂)) f₁)
  have h2 := mul_congr
    (trans (symm (pow_mul a (.xor f₁ f₂) f₁)) (pow_congr (refl a) hb₁))
    (trans (symm (pow_mul a (.xor f₁ f₂) f₁.neg)) (pow_congr (refl a) hb₂))
  exact trans h1 h2

/-- `listMul (as₁ ++ as₂) ≡ listMul as₁ · listMul as₂`. -/
theorem listMul_append {R : Type*} [CommRing R] (as₁ as₂ : List (FExpr R)) :
    FExprEquiv (FExpr.listMul (as₁ ++ as₂)) (.mul (FExpr.listMul as₁) (FExpr.listMul as₂)) := by
  induction as₁ with
  | nil => exact symm (one_mul _)
  | cons a as ih =>
    cases as with
    | nil =>
      cases as₂ with
      | nil => exact symm (mul_one a)
      | cons b bs => exact refl _
    | cons a' as' =>
      simp only [List.cons_append, FExpr.listMul]
      exact trans (mul_congr (refl a) ih) (symm (mul_assoc _ _ _))

/-- `(listMul as)^f ≡ listMul (as.map (· ^ f))`. -/
theorem listMul_pow {R : Type*} [CommRing R] (as : List (FExpr R)) (f : BoolExpr) :
    FExprEquiv (.pow (FExpr.listMul as) f) (FExpr.listMul (as.map fun a => .pow a f)) := by
  induction as with
  | nil => exact one_pow f
  | cons a as ih =>
    cases as with
    | nil => exact refl _
    | cons a' as' =>
      simp only [FExpr.listMul, List.map_cons]
      exact trans (symm (mul_pow a (FExpr.listMul (a' :: as')) f)) (mul_congr (refl _) ih)

/-- Congruence on `listMul` for pointwise-equivalent mapped lists. -/
theorem listMul_map_congr {R α : Type*} [CommRing R] (l : List α) (f g : α → FExpr R)
    (h : ∀ a ∈ l, FExprEquiv (f a) (g a)) :
    FExprEquiv (FExpr.listMul (l.map f)) (FExpr.listMul (l.map g)) := by
  induction l with
  | nil => exact refl _
  | cons a as ih =>
    cases as with
    | nil => exact h a (by simp)
    | cons a' as' =>
      simp only [List.map_cons, FExpr.listMul]
      exact mul_congr (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

/-- Substitution absorption under a positive variable exponent:
`a^x ≡ (a[x := 1])^x`. -/
theorem pow_var_subst {R : Type*} [CommRing R] (x : ℕ) (a : FExpr R) :
    FExprEquiv (.pow a (.var x)) (.pow (a.subst x .one) (.var x)) := by
  induction a with
  | const α => exact refl _
  | mul a₁ a₂ ih₁ ih₂ =>
    simp only [FExpr.subst_mul]
    exact trans (symm (mul_pow a₁ a₂ (.var x))) <|
      trans (mul_congr ih₁ ih₂) (mul_pow _ _ (.var x))
  | pow a₀ f ih =>
    simp only [FExpr.subst_pow]
    have h1 := symm (pow_mul a₀ f (.var x))
    have h2 := pow_congr (refl a₀) (BoolEquiv.mul_var_subst x f)
    have h3 := pow_congr (refl a₀) (BoolEquiv.mul_comm (f.subst x .one) (.var x))
    have h4 := pow_mul a₀ (.var x) (f.subst x .one)
    have h5 := pow_congr ih (BoolEquiv.refl (f.subst x .one))
    have h6 := symm (pow_mul (a₀.subst x .one) (.var x) (f.subst x .one))
    have h7 := pow_congr (refl (a₀.subst x .one)) (BoolEquiv.mul_comm (.var x) (f.subst x .one))
    have h8 := pow_mul (a₀.subst x .one) (f.subst x .one) (.var x)
    exact trans h1 (trans h2 (trans h3 (trans h4 (trans h5 (trans h6 (trans h7 h8))))))

/-- Substitution absorption under a negated variable exponent:
`a^{¬ x} ≡ (a[x := 0])^{¬ x}`. -/
theorem pow_neg_var_subst {R : Type*} [CommRing R] (x : ℕ) (a : FExpr R) :
    FExprEquiv (.pow a (BoolExpr.var x).neg) (.pow (a.subst x .zero) (BoolExpr.var x).neg) := by
  let nx := (BoolExpr.var x).neg
  change FExprEquiv (.pow a nx) (.pow (a.subst x .zero) nx)
  induction a with
  | const α => exact refl _
  | mul a₁ a₂ ih₁ ih₂ =>
    simp only [FExpr.subst_mul]
    exact trans (symm (mul_pow a₁ a₂ nx)) <|
      trans (mul_congr ih₁ ih₂) (mul_pow _ _ nx)
  | pow a₀ f ih =>
    simp only [FExpr.subst_pow]
    have h1 := symm (pow_mul a₀ f nx)
    have h2 := pow_congr (refl a₀) (BoolEquiv.mul_neg_var_subst x f)
    have h3 := pow_congr (refl a₀) (BoolEquiv.mul_comm (f.subst x .zero) nx)
    have h4 := pow_mul a₀ nx (f.subst x .zero)
    have h5 := pow_congr ih (BoolEquiv.refl (f.subst x .zero))
    have h6 := symm (pow_mul (a₀.subst x .zero) nx (f.subst x .zero))
    have h7 := pow_congr (refl (a₀.subst x .zero)) (BoolEquiv.mul_comm nx (f.subst x .zero))
    have h8 := pow_mul (a₀.subst x .zero) (f.subst x .zero) nx
    exact trans h1 (trans h2 (trans h3 (trans h4 (trans h5 (trans h6 (trans h7 h8))))))

/-- Every closed `ℱ`-expression is `FExprEquiv` to its evaluated constant. -/
theorem closed_eq_const {R : Type*} [CommRing R] {a : FExpr R} (ha : a.fv = ∅)
    (env : ℕ → Bool) : FExprEquiv a (.const (a.eval env)) := by
  induction a with
  | const α => exact refl _
  | mul a₁ a₂ ih₁ ih₂ =>
    simp only [FExpr.fv_mul, Finset.union_eq_empty] at ha
    exact trans (mul_congr (ih₁ ha.1) (ih₂ ha.2)) (const_mul _ _)
  | pow a₀ f ih =>
    simp only [FExpr.fv_pow, Finset.union_eq_empty] at ha
    have hf := BoolEquiv.closed_eq_ofBool ha.2 env
    simp only [FExpr.eval_pow]
    cases hfe : f.eval env <;> rw [hfe] at hf
    · exact trans (pow_congr (refl a₀) hf) (pow_zero a₀)
    · exact trans (pow_congr (refl a₀) hf) (trans (pow_one a₀) (ih ha.1))

/-- Factoring an `(m + 1)`-variable `ℱ`-normal form by the last variable `x_m`. -/
theorem normalForm_snoc {R : Type*} [CommRing R] {m : ℕ} (vars : Fin (m + 1) → ℕ)
    (coeff : (Fin (m + 1) → Bool) → R) :
    FExprEquiv (FExpr.normalForm vars coeff)
      (.mul
        (.pow (FExpr.normalForm (vars ∘ Fin.castSucc) (fun b => coeff (Fin.snoc b false)))
          (BoolExpr.var (vars (Fin.last m))).neg)
        (.pow (FExpr.normalForm (vars ∘ Fin.castSucc) (fun b => coeff (Fin.snoc b true)))
          (.var (vars (Fin.last m))))) := by
  cases m with
  | zero =>
    simp only [FExpr.normalForm, allBitstrings_succ, allBitstrings_zero, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append, FExpr.listMul]
    have h0 : BoolEquiv (BoolExpr.bitEq vars (Fin.snoc Fin.elim0 false))
        (BoolExpr.var (vars (Fin.last 0))).neg := by
      apply BoolEquiv.complete
      intro env
      simp only [BoolExpr.eval_bitEq, BoolExpr.eval_neg, BoolExpr.eval_var]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.not_eq_true']
      refine ⟨fun h => ?_, fun h i => ?_⟩
      · have h' := h (Fin.last 0)
        rwa [Fin.snoc_last] at h'
      · cases i using Fin.lastCases with
        | last => rw [Fin.snoc_last]; exact h
        | cast j => exact Fin.elim0 j
    have h1 : BoolEquiv (BoolExpr.bitEq vars (Fin.snoc Fin.elim0 true))
        (.var (vars (Fin.last 0))) := by
      apply BoolEquiv.complete
      intro env
      simp only [BoolExpr.eval_bitEq, BoolExpr.eval_var]
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      refine ⟨fun h => ?_, fun h i => ?_⟩
      · have h' := h (Fin.last 0)
        rwa [Fin.snoc_last] at h'
      · cases i using Fin.lastCases with
        | last => rw [Fin.snoc_last]; exact h
        | cast j => exact Fin.elim0 j
    exact mul_congr (pow_congr (refl _) h0) (pow_congr (refl _) h1)
  | succ m =>
    have hnf : FExpr.normalForm vars coeff =
        FExpr.listMul
          (((allBitstrings (m + 1)).map fun b =>
              FExpr.pow (.const (coeff (Fin.snoc b false)))
                (BoolExpr.bitEq vars (Fin.snoc b false))) ++
           ((allBitstrings (m + 1)).map fun b =>
              FExpr.pow (.const (coeff (Fin.snoc b true)))
                (BoolExpr.bitEq vars (Fin.snoc b true)))) := by
      simp only [FExpr.normalForm, allBitstrings_succ, List.map_append, List.map_map]
      rfl
    rw [hnf]
    refine trans (listMul_append _ _) (mul_congr ?_ ?_)
    · refine trans ?_ (symm (listMul_pow _ _))
      dsimp only [FExpr.normalForm]
      rw [List.map_map]
      exact listMul_map_congr (allBitstrings (m + 1)) _ _ fun b _ =>
        trans (pow_congr (refl _) (BoolEquiv.bitEq_snoc_false vars b)) (pow_mul _ _ _)
    · refine trans ?_ (symm (listMul_pow _ _))
      dsimp only [FExpr.normalForm]
      rw [List.map_map]
      exact listMul_map_congr (allBitstrings (m + 1)) _ _ fun b _ =>
        trans (pow_congr (refl _) (BoolEquiv.bitEq_snoc_true vars b)) (pow_mul _ _ _)

/-- **Proposition 4.2 (`prop:fexp`, `main.tex:580-585`)**:
Over any commutative ring `R` (and in particular any field `F`), every
`ℱ`-expression `a` whose free variables lie among `m` distinct variables
`vars : Fin m → ℕ` can be brought into normal form over `vars` using `FExprEquiv`. -/
theorem fexpr_normalization {R : Type*} [CommRing R] {m : ℕ} (vars : Fin m → ℕ)
    (hvars : Function.Injective vars) (a : FExpr R)
    (ha : a.fv ⊆ Finset.univ.image vars) :
    ∃ coeff : (Fin m → Bool) → R, FExprEquiv a (FExpr.normalForm vars coeff) := by
  induction m generalizing a with
  | zero =>
    have ha0 : a.fv = ∅ := by simpa using ha
    refine ⟨fun _ => a.eval (fun _ => false), ?_⟩
    simpa [FExpr.normalForm] using closed_eq_const ha0 (fun _ => false)
  | succ m ih =>
    let x := vars (Fin.last m)
    let vars' : Fin m → ℕ := vars ∘ Fin.castSucc
    have hvars' : Function.Injective vars' := hvars.comp (Fin.castSucc_injective m)
    have hsub (c : BoolExpr) (hc : c.fv = ∅) :
        (a.subst x c).fv ⊆ Finset.univ.image vars' := by
      intro z hz
      have hmem := FExpr.fv_subst_subset x c a hz
      simp only [hc, Finset.union_empty, Finset.mem_erase] at hmem
      have himg := ha hmem.2
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at himg ⊢
      rcases himg with ⟨i, hi⟩
      cases i using Fin.lastCases with
      | last => exact (hmem.1 hi.symm).elim
      | cast j => exact ⟨j, hi⟩
    rcases ih vars' hvars' (a.subst x .zero) (hsub .zero BoolExpr.fv_zero) with ⟨c₀, h₀⟩
    rcases ih vars' hvars' (a.subst x .one) (hsub .one BoolExpr.fv_one) with ⟨c₁, h₁⟩
    let coeff : (Fin (m + 1) → Bool) → R := fun b =>
      if b (Fin.last m) then c₁ (b ∘ Fin.castSucc) else c₀ (b ∘ Fin.castSucc)
    have hc₀ : (fun b : Fin m → Bool => coeff (Fin.snoc b false)) = c₀ := by
      funext b
      simp only [coeff, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte]
      congr 1; funext j; simp
    have hc₁ : (fun b : Fin m → Bool => coeff (Fin.snoc b true)) = c₁ := by
      funext b
      simp only [coeff, Fin.snoc_last, ↓reduceIte]
      congr 1; funext j; simp
    refine ⟨coeff, ?_⟩
    have hsplit : FExprEquiv a (.mul (.pow a (BoolExpr.var x).neg) (.pow a (.var x))) :=
      trans (symm (pow_compl a (.var x))) (mul_comm _ _)
    have hstep : FExprEquiv (.mul (.pow a (BoolExpr.var x).neg) (.pow a (.var x)))
        (.mul (.pow (FExpr.normalForm vars' c₀) (BoolExpr.var x).neg)
              (.pow (FExpr.normalForm vars' c₁) (.var x))) :=
      mul_congr
        (trans (pow_neg_var_subst x a) (pow_congr h₀ (BoolEquiv.refl _)))
        (trans (pow_var_subst x a) (pow_congr h₁ (BoolEquiv.refl _)))
    have hsnoc := normalForm_snoc vars coeff
    rw [hc₀, hc₁] at hsnoc
    exact trans hsplit (trans hstep (symm hsnoc))

/-- Completeness of `FExprEquiv`: any two semantically equal `ℱ`-expressions are
provably `FExprEquiv`. -/
theorem complete {R : Type*} [CommRing R] {a₁ a₂ : FExpr R}
    (h : ∀ env, a₁.eval env = a₂.eval env) : FExprEquiv a₁ a₂ := by
  let s : Finset ℕ := a₁.fv ∪ a₂.fv
  let e : Fin s.card ≃ {x // x ∈ s} := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let vars : Fin s.card → ℕ := fun i => (e i).val
  have hvars : Function.Injective vars := fun i j hij =>
    e.injective (Subtype.ext hij)
  have hs_img : s ⊆ Finset.univ.image vars := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨e.symm ⟨x, hx⟩, ?_⟩
    simp [vars]
  rcases fexpr_normalization vars hvars a₁ (Finset.subset_union_left.trans hs_img) with ⟨c₁, hc₁⟩
  rcases fexpr_normalization vars hvars a₂ (Finset.subset_union_right.trans hs_img) with ⟨c₂, hc₂⟩
  have hceq : c₁ = c₂ := by
    classical
    funext b
    let env : ℕ → Bool := fun v =>
      if hv : v ∈ s then b (e.symm ⟨v, hv⟩) else false
    have henv : (fun i => env (vars i)) = b := by
      funext i
      have hi : vars i ∈ s := (e i).property
      simp only [env, hi, ↓reduceDIte]
      have : (⟨vars i, hi⟩ : {x // x ∈ s}) = e i := Subtype.ext rfl
      rw [this, Equiv.symm_apply_apply]
    have h1 := hc₁.sound env
    have h2 := hc₂.sound env
    rw [FExpr.eval_normalForm, henv] at h1 h2
    rw [← h1, h env, h2]
  rw [hceq] at hc₁
  exact trans hc₁ (symm hc₂)

/-- The guarded `fig:feqs` rule `α^{f₁ ⊕ f₂} ≡ α^{f₁} · α^{f₂} · (α⁻²)^{f₁ · f₂}`
holds and is derivable in `FExprEquiv` whenever `α ≠ 0` in a field `F`. -/
theorem const_pow_xor_of_ne_zero {F : Type*} [Field F] {α : F} (hα : α ≠ 0)
    (f₁ f₂ : BoolExpr) :
    FExprEquiv (.pow (.const α) (.xor f₁ f₂))
      (.mul (.mul (.pow (.const α) f₁) (.pow (.const α) f₂))
        (.pow (.const (α⁻¹ * α⁻¹)) (.mul f₁ f₂))) := by
  apply complete
  intro env
  simp only [FExpr.eval_pow, FExpr.eval_const, FExpr.eval_mul, BoolExpr.eval_xor,
    BoolExpr.eval_mul]
  cases f₁.eval env <;> cases f₂.eval env
  · simp
  · simp
  · simp
  · simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte, Bool.and_self]
    calc
      (1 : F) = (α * α⁻¹) * (α * α⁻¹) := by simp [mul_inv_cancel₀ hα]
      _ = α * α * (α⁻¹ * α⁻¹) := by rw [_root_.mul_assoc, mul_left_comm α⁻¹, ← _root_.mul_assoc]

end FExprEquiv

/-- Counterexample to the unguarded `fig:feqs` rule `a^{f₁ ⊕ f₂} ≡ a^{f₁} a^{f₂} (a⁻²)^{f₁·f₂}`
(`main.tex:557`): in every field `F`, at `a = 0` and `f₁ = f₂ = 1`, the LHS evaluates to `0^0 = 1`,
while the RHS evaluates to `0` for EVERY choice of `c ∈ F` (including `0⁻² = 0`). -/
theorem literal_fexpr_xor_pow_rule_unsound {F : Type*} [Field F] (c : F) (env : ℕ → Bool) :
    (FExpr.pow (.const (0 : F)) (.xor .one .one)).eval env ≠
      (FExpr.mul (.mul (.pow (.const (0 : F)) .one) (.pow (.const (0 : F)) .one))
        (.pow (.const c) (.mul .one .one))).eval env := by
  simp

end Papers.arxiv_2306_16369
