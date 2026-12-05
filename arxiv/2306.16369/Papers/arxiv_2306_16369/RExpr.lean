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

public import Mathlib.Algebra.Ring.Defs
public import Papers.arxiv_2306_16369.BoolExpr

import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Ring Amplitude Expressions (`ℛ`-Expressions) and Normalization

Formalizes the `ℛ`-expression sublanguage of unbalanced sum-over-paths
(`arXiv:2306.16369`, Definition `eq:unbalanced`, `main.tex:331`), its normal
forms (Definition `def:nf`, `main.tex:490-495`), the equational theory
`RExprEquiv` (`fig:reqs`, `main.tex:445-470`), and `ℛ`-expression
normalization (Proposition `prop:rexp`, `main.tex:497-499`, Appendix A
`main.tex:653-706`).

## Main definitions

- `Papers.arxiv_2306_16369.RExpr`: syntax of `ℛ`-expressions over a
  commutative ring `R` (`α ∈ R`, `r^f`, `r₁ * r₂`, `r₁ + r₂`).
- `Papers.arxiv_2306_16369.RExpr.normalForm`: normal form of an
  `ℛ`-expression over `m` variables (`def:nf`).
- `Papers.arxiv_2306_16369.RExprEquiv`: equational theory of
  `ℛ`-expressions (`fig:reqs`) with the two sound repairs
  `r^{f₁ ⊕ f₂} ≡ r^{f₁} + r^{f₂} - (2r - 1)^{f₁·f₂}` and
  `r₁^f + r₂^f ≡ (r₁ + r₂)^f + 0^f`.

## Main results

- `Papers.arxiv_2306_16369.RExprEquiv.sound`: soundness of `RExprEquiv`
  over any commutative ring `R`.
- `Papers.arxiv_2306_16369.rexpr_normalization`: Proposition `prop:rexp`
  (`main.tex:497-499`, `main.tex:653-706`).
- `Papers.arxiv_2306_16369.RExprEquiv.complete`: completeness of
  `RExprEquiv` over any commutative ring `R`.
- `Papers.arxiv_2306_16369.literal_xor_pow_rule_unsound` and
  `Papers.arxiv_2306_16369.literal_add_pow_rule_unsound`: counterexamples
  to the two literal `fig:reqs` typos at `main.tex:462` and `main.tex:466`.
-/

public section

namespace Papers.arxiv_2306_16369

/-- Syntax of `ℛ`-expressions over a commutative ring `R` (`main.tex:331`):
`r ::= α ∈ R | r^f | r₁ r₂ | r₁ + r₂`. -/
inductive RExpr (R : Type*) : Type _ where
  /-- Ring constant `α ∈ R`. -/
  | const : R → RExpr R
  /-- Boolean power `r^f` (`r^0 := 1`, `r^1 := r`, including `0^0 := 1`). -/
  | pow : RExpr R → BoolExpr → RExpr R
  /-- Product `r₁ · r₂`. -/
  | mul : RExpr R → RExpr R → RExpr R
  /-- Sum `r₁ + r₂`. -/
  | add : RExpr R → RExpr R → RExpr R

namespace RExpr

/-- Negation `-r := (-1) · r` in `RExpr R`. -/
@[expose] def neg {R : Type*} [Ring R] (r : RExpr R) : RExpr R :=
  .mul (.const (-1)) r

/-- Subtraction `r₁ - r₂ := r₁ + (-1) · r₂` in `RExpr R`. -/
@[expose] def sub {R : Type*} [Ring R] (r₁ r₂ : RExpr R) : RExpr R :=
  .add r₁ (neg r₂)

/-- Product of a list of `ℛ`-expressions (empty product is `1`). -/
def listMul {R : Type*} [One R] : List (RExpr R) → RExpr R
  | [] => .const 1
  | [r] => r
  | r :: rs => .mul r (listMul rs)

/-- Free Boolean variables occurring in an `ℛ`-expression (`FV(r)`). -/
def fv {R : Type*} : RExpr R → Finset ℕ
  | .const _ => ∅
  | .pow r f => r.fv ∪ f.fv
  | .mul r₁ r₂ => r₁.fv ∪ r₂.fv
  | .add r₁ r₂ => r₁.fv ∪ r₂.fv

/-- Evaluate an `ℛ`-expression under a Boolean variable assignment `env : ℕ → Bool`
(`0^0 := 1`, `r^0 := 1`, `r^1 := r`, `main.tex:320-323`). -/
def eval {R : Type*} [CommRing R] (env : ℕ → Bool) : RExpr R → R
  | .const α => α
  | .pow r f => if f.eval env then r.eval env else 1
  | .mul r₁ r₂ => r₁.eval env * r₂.eval env
  | .add r₁ r₂ => r₁.eval env + r₂.eval env

/-- Substitute a Boolean expression `g` for every occurrence of variable `x` in `r`. -/
def subst {R : Type*} : RExpr R → ℕ → BoolExpr → RExpr R
  | .const α, _, _ => .const α
  | .pow r f, x, g => .pow (r.subst x g) (f.subst x g)
  | .mul r₁ r₂, x, g => .mul (r₁.subst x g) (r₂.subst x g)
  | .add r₁ r₂, x, g => .add (r₁.subst x g) (r₂.subst x g)

/-- Normal form of an `ℛ`-expression over `m` variables `vars : Fin m → ℕ` with
amplitudes `coeff : (Fin m → Bool) → R` (Definition `def:nf`, `main.tex:490-495`):
for `m = 0` it is the constant `α`, and for `m ≥ 1` it is the product
`∏_{b ∈ ℤ₂^m} (coeff b)^{b = vars}` ordered by `allBitstrings m`. -/
def normalForm {R : Type*} [One R] :
    {m : ℕ} → (Fin m → ℕ) → ((Fin m → Bool) → R) → RExpr R
  | 0, _, coeff => .const (coeff Fin.elim0)
  | m + 1, vars, coeff =>
      listMul ((allBitstrings (m + 1)).map fun b =>
        .pow (.const (coeff b)) (BoolExpr.bitEq vars b))

/-- Predicate asserting that `r` is in `ℛ`-expression normal form over `vars`
(Definition `def:nf`, `main.tex:490-495`). -/
def IsNormalForm {R : Type*} [One R] {m : ℕ} (vars : Fin m → ℕ) (r : RExpr R) : Prop :=
  ∃ coeff : (Fin m → Bool) → R, r = normalForm vars coeff

@[simp] theorem fv_const {R : Type*} (α : R) : fv (.const α) = ∅ := by rfl
@[simp] theorem fv_pow {R : Type*} (r : RExpr R) (f : BoolExpr) :
    fv (.pow r f) = r.fv ∪ f.fv := by rfl
@[simp] theorem fv_mul {R : Type*} (r₁ r₂ : RExpr R) :
    fv (.mul r₁ r₂) = r₁.fv ∪ r₂.fv := by rfl
@[simp] theorem fv_add {R : Type*} (r₁ r₂ : RExpr R) :
    fv (.add r₁ r₂) = r₁.fv ∪ r₂.fv := by rfl

@[simp] theorem fv_neg {R : Type*} [CommRing R] (r : RExpr R) :
    r.neg.fv = r.fv := by
  simp [neg]

@[simp] theorem fv_sub {R : Type*} [CommRing R] (r₁ r₂ : RExpr R) :
    (r₁.sub r₂).fv = r₁.fv ∪ r₂.fv := by
  simp [sub]

@[simp] theorem eval_const {R : Type*} [CommRing R] (env : ℕ → Bool) (α : R) :
    eval env (.const α) = α := by rfl

@[simp] theorem eval_pow {R : Type*} [CommRing R] (env : ℕ → Bool) (r : RExpr R) (f : BoolExpr) :
    eval env (.pow r f) = if f.eval env then r.eval env else 1 := by rfl

@[simp] theorem eval_mul {R : Type*} [CommRing R] (env : ℕ → Bool) (r₁ r₂ : RExpr R) :
    eval env (.mul r₁ r₂) = r₁.eval env * r₂.eval env := by rfl

@[simp] theorem eval_add {R : Type*} [CommRing R] (env : ℕ → Bool) (r₁ r₂ : RExpr R) :
    eval env (.add r₁ r₂) = r₁.eval env + r₂.eval env := by rfl

@[simp] theorem eval_neg {R : Type*} [CommRing R] (env : ℕ → Bool) (r : RExpr R) :
    eval env r.neg = -(r.eval env) := by
  simp [neg]

@[simp] theorem eval_sub {R : Type*} [CommRing R] (env : ℕ → Bool) (r₁ r₂ : RExpr R) :
    eval env (r₁.sub r₂) = r₁.eval env - r₂.eval env := by
  simp [sub, sub_eq_add_neg]

@[simp] theorem subst_const {R : Type*} (α : R) (x : ℕ) (g : BoolExpr) :
    subst (.const α) x g = .const α := by rfl

@[simp] theorem subst_pow {R : Type*} (r : RExpr R) (f : BoolExpr) (x : ℕ) (g : BoolExpr) :
    subst (.pow r f) x g = .pow (r.subst x g) (f.subst x g) := by rfl

@[simp] theorem subst_mul {R : Type*} (r₁ r₂ : RExpr R) (x : ℕ) (g : BoolExpr) :
    subst (.mul r₁ r₂) x g = .mul (r₁.subst x g) (r₂.subst x g) := by rfl

@[simp] theorem subst_add {R : Type*} (r₁ r₂ : RExpr R) (x : ℕ) (g : BoolExpr) :
    subst (.add r₁ r₂) x g = .add (r₁.subst x g) (r₂.subst x g) := by rfl

/-- Evaluation of `RExpr` depends only on the values of its free variables. -/
theorem eval_congr {R : Type*} [CommRing R] {env₁ env₂ : ℕ → Bool} {r : RExpr R}
    (h : ∀ x ∈ r.fv, env₁ x = env₂ x) : r.eval env₁ = r.eval env₂ := by
  induction r with
  | const α => rfl
  | pow r f ih =>
    simp only [eval_pow]
    rw [BoolExpr.eval_congr (fun x hx => h x (by simp [hx])),
      ih (fun x hx => h x (by simp [hx]))]
  | mul r₁ r₂ ih₁ ih₂ =>
    simp only [eval_mul]
    rw [ih₁ (fun x hx => h x (by simp [hx])), ih₂ (fun x hx => h x (by simp [hx]))]
  | add r₁ r₂ ih₁ ih₂ =>
    simp only [eval_add]
    rw [ih₁ (fun x hx => h x (by simp [hx])), ih₂ (fun x hx => h x (by simp [hx]))]

/-- Updating a variable not free in `r` does not change `r.eval`. -/
theorem eval_update_of_notMem {R : Type*} [CommRing R] {env : ℕ → Bool} {r : RExpr R} {x : ℕ}
    (hx : x ∉ r.fv) (b : Bool) : r.eval (Function.update env x b) = r.eval env :=
  eval_congr fun _ hy => Function.update_of_ne (by rintro rfl; exact hx hy) _ _

/-- Substitution commutes with evaluation on `RExpr`. -/
theorem eval_subst {R : Type*} [CommRing R] (env : ℕ → Bool) (x : ℕ) (g : BoolExpr)
    (r : RExpr R) : (r.subst x g).eval env = r.eval (Function.update env x (g.eval env)) := by
  induction r with
  | const α => rfl
  | pow r f ih => simp [ih, BoolExpr.eval_subst]
  | mul r₁ r₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | add r₁ r₂ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Substituting for a variable not free in `r` is a no-op. -/
theorem subst_of_notMem {R : Type*} {x : ℕ} {r : RExpr R} (hx : x ∉ r.fv) (g : BoolExpr) :
    r.subst x g = r := by
  induction r with
  | const α => rfl
  | pow r f ih =>
    simp only [fv_pow, Finset.mem_union, not_or] at hx
    simp [ih hx.1, BoolExpr.subst_of_notMem hx.2]
  | mul r₁ r₂ ih₁ ih₂ =>
    simp only [fv_mul, Finset.mem_union, not_or] at hx
    simp [ih₁ hx.1, ih₂ hx.2]
  | add r₁ r₂ ih₁ ih₂ =>
    simp only [fv_add, Finset.mem_union, not_or] at hx
    simp [ih₁ hx.1, ih₂ hx.2]

/-- Free variables after substitution are contained in `(r.fv.erase x) ∪ g.fv`. -/
theorem fv_subst_subset {R : Type*} (x : ℕ) (g : BoolExpr) (r : RExpr R) :
    (r.subst x g).fv ⊆ (r.fv.erase x) ∪ g.fv := by
  induction r with
  | const α => simp
  | pow r f ih =>
    intro z hz
    simp only [subst_pow, fv_pow, Finset.mem_union] at hz
    rcases hz with h1 | h2
    · have := ih h1
      simp only [fv_pow, Finset.mem_union, Finset.mem_erase] at this ⊢
      tauto
    · have := BoolExpr.fv_subst_subset x g f h2
      simp only [fv_pow, Finset.mem_union, Finset.mem_erase] at this ⊢
      tauto
  | mul r₁ r₂ ih₁ ih₂ =>
    intro z hz
    simp only [subst_mul, fv_mul, Finset.mem_union] at hz
    rcases hz with h1 | h2
    · have := ih₁ h1
      simp only [fv_mul, Finset.mem_union, Finset.mem_erase] at this ⊢
      tauto
    · have := ih₂ h2
      simp only [fv_mul, Finset.mem_union, Finset.mem_erase] at this ⊢
      tauto
  | add r₁ r₂ ih₁ ih₂ =>
    intro z hz
    simp only [subst_add, fv_add, Finset.mem_union] at hz
    rcases hz with h1 | h2
    · have := ih₁ h1
      simp only [fv_add, Finset.mem_union, Finset.mem_erase] at this ⊢
      tauto
    · have := ih₂ h2
      simp only [fv_add, Finset.mem_union, Finset.mem_erase] at this ⊢
      tauto

/-- Renaming `x ↦ y` (with `y ∉ r.fv`) followed by `y ↦ x` recovers `r`. -/
theorem subst_var_cancel {R : Type*} {x y : ℕ} {r : RExpr R} (hy : y ∉ r.fv) :
    (r.subst x (.var y)).subst y (.var x) = r := by
  induction r with
  | const α => rfl
  | pow r f ih =>
    simp only [fv_pow, Finset.mem_union, not_or] at hy
    simp [ih hy.1, BoolExpr.subst_var_cancel hy.2]
  | mul r₁ r₂ ih₁ ih₂ =>
    simp only [fv_mul, Finset.mem_union, not_or] at hy
    simp [ih₁ hy.1, ih₂ hy.2]
  | add r₁ r₂ ih₁ ih₂ =>
    simp only [fv_add, Finset.mem_union, not_or] at hy
    simp [ih₁ hy.1, ih₂ hy.2]

@[simp] theorem listMul_nil {R : Type*} [One R] :
    listMul ([] : List (RExpr R)) = .const 1 := by rfl

@[simp] theorem listMul_singleton {R : Type*} [One R] (r : RExpr R) :
    listMul [r] = r := by rfl

@[simp] theorem listMul_cons_cons {R : Type*} [One R] (r₁ r₂ : RExpr R) (rs : List (RExpr R)) :
    listMul (r₁ :: r₂ :: rs) = .mul r₁ (listMul (r₂ :: rs)) := by rfl

@[simp] theorem normalForm_zero {R : Type*} [One R] (vars : Fin 0 → ℕ)
    (coeff : (Fin 0 → Bool) → R) :
    normalForm vars coeff = .const (coeff Fin.elim0) := by rfl

theorem normalForm_succ {R : Type*} [One R] {m : ℕ} (vars : Fin (m + 1) → ℕ)
    (coeff : (Fin (m + 1) → Bool) → R) :
    normalForm vars coeff =
      listMul ((allBitstrings (m + 1)).map fun b =>
        .pow (.const (coeff b)) (BoolExpr.bitEq vars b)) := by rfl

/-- Evaluation of `listMul` is the list product of evaluations. -/
theorem eval_listMul {R : Type*} [CommRing R] (env : ℕ → Bool) (rs : List (RExpr R)) :
    (listMul rs).eval env = (rs.map (eval env)).prod := by
  induction rs with
  | nil => simp [listMul]
  | cons r rs ih =>
    cases rs with
    | nil => simp [listMul]
    | cons r' rs' =>
      simp only [listMul, eval_mul, List.map_cons, List.prod_cons]
      rw [ih]
      simp

/-- Free variables of `listMul rs` are contained in the union of free variables of elements. -/
theorem fv_listMul_subset {R : Type*} [One R] {rs : List (RExpr R)} {s : Finset ℕ}
    (h : ∀ r ∈ rs, r.fv ⊆ s) : (listMul rs).fv ⊆ s := by
  induction rs with
  | nil => simp [listMul]
  | cons r rs ih =>
    cases rs with
    | nil => exact h r (by simp)
    | cons r' rs' =>
      intro x hx
      simp only [listMul, fv_mul, Finset.mem_union] at hx
      rcases hx with h1 | h2
      · exact h r (by simp) h1
      · exact ih (fun y hy => h y (by simp [hy])) h2

/-- Free variables of `normalForm vars coeff` lie in `Finset.univ.image vars`. -/
theorem fv_normalForm_subset {R : Type*} [One R] {m : ℕ} (vars : Fin m → ℕ)
    (coeff : (Fin m → Bool) → R) :
    (normalForm vars coeff).fv ⊆ Finset.univ.image vars := by
  cases m with
  | zero => simp [normalForm]
  | succ m =>
    apply fv_listMul_subset
    intro r hr
    simp only [List.mem_map] at hr
    rcases hr with ⟨b, _, rfl⟩
    simp only [fv_pow, fv_const, Finset.empty_union]
    exact BoolExpr.fv_bitEq_subset vars b

/-- Evaluating `normalForm vars coeff` at `env` yields `coeff (env ∘ vars)`. -/
@[simp] theorem eval_normalForm {R : Type*} [CommRing R] {m : ℕ} (vars : Fin m → ℕ)
    (coeff : (Fin m → Bool) → R) (env : ℕ → Bool) :
    (normalForm vars coeff).eval env = coeff (fun i => env (vars i)) := by
  cases m with
  | zero =>
    simp only [normalForm, eval_const]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ m =>
    rw [normalForm, eval_listMul, List.map_map]
    have hprod : ∀ (l : List (Fin (m + 1) → Bool)), l.Nodup →
        (l.map fun b => eval env (.pow (.const (coeff b)) (BoolExpr.bitEq vars b))).prod =
          if (fun i => env (vars i)) ∈ l then coeff (fun i => env (vars i)) else 1 := by
      intro l hnd
      induction l with
      | nil => simp
      | cons b bs ih =>
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.prod_cons, ih hnd.2]
        simp only [eval_pow, eval_const, BoolExpr.eval_bitEq]
        by_cases hEq : (fun i => env (vars i)) = b
        · have hdecide : decide (∀ i, env (vars i) = b i) = true := by
            rw [decide_eq_true_iff]
            intro i
            exact congrFun hEq i
          simp [hdecide, hEq, hnd.1]
        · have hdecide : decide (∀ i, env (vars i) = b i) = false := by
            rw [decide_eq_false_iff_not]
            intro hall
            exact hEq (funext hall)
          simp [hdecide, hEq]
    change ((allBitstrings (m + 1)).map fun b =>
      eval env (.pow (.const (coeff b)) (BoolExpr.bitEq vars b))).prod = _
    rw [hprod (allBitstrings (m + 1)) (nodup_allBitstrings (m + 1))]
    simp [mem_allBitstrings]

end RExpr

/-- Equational theory of `ℛ`-expressions (`fig:reqs`, `main.tex:445-470`) over a
commutative ring `R`, incorporating the two sharp soundness repairs:
- `pow_xor`: `r^{f₁ ⊕ f₂} ≡ r^{f₁} + r^{f₂} - (2r - 1)^{f₁·f₂}` (repaired from `main.tex:462`),
- `pow_add`: `r₁^f + r₂^f ≡ (r₁ + r₂)^f + 0^f` (repaired from `main.tex:466`). -/
inductive RExprEquiv {R : Type*} [CommRing R] : RExpr R → RExpr R → Prop where
  /-- Reflexivity. -/
  | refl (r : RExpr R) : RExprEquiv r r
  /-- Symmetry. -/
  | symm {r₁ r₂ : RExpr R} : RExprEquiv r₁ r₂ → RExprEquiv r₂ r₁
  /-- Transitivity. -/
  | trans {r₁ r₂ r₃ : RExpr R} : RExprEquiv r₁ r₂ → RExprEquiv r₂ r₃ → RExprEquiv r₁ r₃
  /-- Congruence for multiplication. -/
  | mul_congr {r₁ r₂ s₁ s₂ : RExpr R} :
      RExprEquiv r₁ r₂ → RExprEquiv s₁ s₂ → RExprEquiv (.mul r₁ s₁) (.mul r₂ s₂)
  /-- Congruence for addition. -/
  | add_congr {r₁ r₂ s₁ s₂ : RExpr R} :
      RExprEquiv r₁ r₂ → RExprEquiv s₁ s₂ → RExprEquiv (.add r₁ s₁) (.add r₂ s₂)
  /-- Congruence for Boolean powers (in both base and exponent). -/
  | pow_congr {r₁ r₂ : RExpr R} {f₁ f₂ : BoolExpr} :
      RExprEquiv r₁ r₂ → BoolEquiv f₁ f₂ → RExprEquiv (.pow r₁ f₁) (.pow r₂ f₂)
  /-- Ring evaluation for constant addition (`main.tex:687`). -/
  | const_add (α β : R) : RExprEquiv (.add (.const α) (.const β)) (.const (α + β))
  /-- Ring evaluation for constant multiplication (`main.tex:673`). -/
  | const_mul (α β : R) : RExprEquiv (.mul (.const α) (.const β)) (.const (α * β))
  /-- `(r₁ + r₂) + r₃ ≡ r₁ + (r₂ + r₃)`. -/
  | add_assoc (r₁ r₂ r₃ : RExpr R) :
      RExprEquiv (.add (.add r₁ r₂) r₃) (.add r₁ (.add r₂ r₃))
  /-- `r₁ + r₂ ≡ r₂ + r₁`. -/
  | add_comm (r₁ r₂ : RExpr R) : RExprEquiv (.add r₁ r₂) (.add r₂ r₁)
  /-- `r + 0 ≡ r`. -/
  | add_zero (r : RExpr R) : RExprEquiv (.add r (.const 0)) r
  /-- `r - r ≡ 0`. -/
  | sub_self (r : RExpr R) : RExprEquiv (r.sub r) (.const 0)
  /-- `(r₁ · r₂) · r₃ ≡ r₁ · (r₂ · r₃)`. -/
  | mul_assoc (r₁ r₂ r₃ : RExpr R) :
      RExprEquiv (.mul (.mul r₁ r₂) r₃) (.mul r₁ (.mul r₂ r₃))
  /-- `r₁ · r₂ ≡ r₂ · r₁`. -/
  | mul_comm (r₁ r₂ : RExpr R) : RExprEquiv (.mul r₁ r₂) (.mul r₂ r₁)
  /-- `r · 1 ≡ r`. -/
  | mul_one (r : RExpr R) : RExprEquiv (.mul r (.const 1)) r
  /-- `r₁ · (r₂ + r₃) ≡ r₁ · r₂ + r₁ · r₃`. -/
  | mul_add (r₁ r₂ r₃ : RExpr R) :
      RExprEquiv (.mul r₁ (.add r₂ r₃)) (.add (.mul r₁ r₂) (.mul r₁ r₃))
  /-- `r^0 ≡ 1`. -/
  | pow_zero (r : RExpr R) : RExprEquiv (.pow r .zero) (.const 1)
  /-- `1^f ≡ 1`. -/
  | one_pow (f : BoolExpr) : RExprEquiv (.pow (.const 1) f) (.const 1)
  /-- `r^1 ≡ r`. -/
  | pow_one (r : RExpr R) : RExprEquiv (.pow r .one) r
  /-- `r^f · r^{¬ f} ≡ r`. -/
  | pow_compl (r : RExpr R) (f : BoolExpr) :
      RExprEquiv (.mul (.pow r f) (.pow r f.neg)) r
  /-- Repaired XOR-power rule (`main.tex:462`):
  `r^{f₁ ⊕ f₂} ≡ r^{f₁} + r^{f₂} - (2r - 1)^{f₁·f₂}`. -/
  | pow_xor (r : RExpr R) (f₁ f₂ : BoolExpr) :
      RExprEquiv (.pow r (.xor f₁ f₂))
        ((RExpr.add (.pow r f₁) (.pow r f₂)).sub
          (.pow ((RExpr.mul (.const 2) r).sub (.const 1)) (.mul f₁ f₂)))
  /-- `r^{f₁ · f₂} ≡ (r^{f₁})^{f₂}`. -/
  | pow_mul (r : RExpr R) (f₁ f₂ : BoolExpr) :
      RExprEquiv (.pow r (.mul f₁ f₂)) (.pow (.pow r f₁) f₂)
  /-- `r₁^f · r₂^f ≡ (r₁ · r₂)^f`. -/
  | mul_pow (r₁ r₂ : RExpr R) (f : BoolExpr) :
      RExprEquiv (.mul (.pow r₁ f) (.pow r₂ f)) (.pow (.mul r₁ r₂) f)
  /-- `r₁^f · r₂^{¬ f} ≡ r₁^f + r₂^{¬ f} - 1`. -/
  | pow_mul_compl (r₁ r₂ : RExpr R) (f : BoolExpr) :
      RExprEquiv (.mul (.pow r₁ f) (.pow r₂ f.neg))
        ((RExpr.add (.pow r₁ f) (.pow r₂ f.neg)).sub (.const 1))
  /-- Repaired sum-of-powers rule (`main.tex:466`):
  `r₁^f + r₂^f ≡ (r₁ + r₂)^f + 0^f`. -/
  | add_pow (r₁ r₂ : RExpr R) (f : BoolExpr) :
      RExprEquiv (.add (.pow r₁ f) (.pow r₂ f))
        (.add (.pow (.add r₁ r₂) f) (.pow (.const 0) f))

namespace RExprEquiv

/-- Soundness of `RExprEquiv` over any commutative ring `R`. -/
theorem sound {R : Type*} [CommRing R] {r₁ r₂ : RExpr R} (h : RExprEquiv r₁ r₂)
    (env : ℕ → Bool) : r₁.eval env = r₂.eval env := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | mul_congr _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | add_congr _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | pow_congr _ hf ih => simp [ih, hf.sound env]
  | const_add α β => rfl
  | const_mul α β => rfl
  | add_assoc r₁ r₂ r₃ => simp [ _root_.add_assoc ]
  | add_comm r₁ r₂ => simp [_root_.add_comm]
  | add_zero r => simp
  | sub_self r => simp
  | mul_assoc r₁ r₂ r₃ => simp [_root_.mul_assoc]
  | mul_comm r₁ r₂ => simp [_root_.mul_comm]
  | mul_one r => simp
  | mul_add r₁ r₂ r₃ => simp [_root_.mul_add]
  | pow_zero r => simp
  | one_pow f => simp
  | pow_one r => simp
  | pow_compl r f =>
    simp only [RExpr.eval_mul, RExpr.eval_pow, BoolExpr.eval_neg]
    cases f.eval env <;> simp
  | pow_xor r f₁ f₂ =>
    simp only [RExpr.eval_pow, BoolExpr.eval_xor, RExpr.eval_sub, RExpr.eval_add,
      RExpr.eval_mul, RExpr.eval_const, BoolExpr.eval_mul]
    cases f₁.eval env <;> cases f₂.eval env <;> simp
    ring
  | pow_mul r f₁ f₂ =>
    simp only [RExpr.eval_pow, BoolExpr.eval_mul]
    cases f₁.eval env <;> cases f₂.eval env <;> simp
  | mul_pow r₁ r₂ f =>
    simp only [RExpr.eval_mul, RExpr.eval_pow]
    cases f.eval env <;> simp
  | pow_mul_compl r₁ r₂ f =>
    simp only [RExpr.eval_mul, RExpr.eval_pow, BoolExpr.eval_neg, RExpr.eval_sub,
      RExpr.eval_add, RExpr.eval_const]
    cases f.eval env <;> simp
  | add_pow r₁ r₂ f =>
    simp only [RExpr.eval_add, RExpr.eval_pow, RExpr.eval_const]
    cases f.eval env <;> simp

/-- `0 + r ≡ r`. -/
theorem zero_add {R : Type*} [CommRing R] (r : RExpr R) :
    RExprEquiv (.add (.const 0) r) r :=
  trans (add_comm (.const 0) r) (add_zero r)

/-- `1 · r ≡ r`. -/
theorem one_mul {R : Type*} [CommRing R] (r : RExpr R) :
    RExprEquiv (.mul (.const 1) r) r :=
  trans (mul_comm (.const 1) r) (mul_one r)

/-- Right cancellation for addition: `r₁ + s ≡ r₂ + s → r₁ ≡ r₂`. -/
theorem add_right_cancel {R : Type*} [CommRing R] {r₁ r₂ s : RExpr R}
    (h : RExprEquiv (.add r₁ s) (.add r₂ s)) : RExprEquiv r₁ r₂ := by
  have h1 : RExprEquiv r₁ (.add (.add r₁ s) s.neg) :=
    trans (symm (add_zero r₁)) <|
      trans (add_congr (refl r₁) (symm (sub_self s))) <|
        symm (add_assoc r₁ s s.neg)
  have h2 : RExprEquiv (.add (.add r₂ s) s.neg) r₂ :=
    trans (add_assoc r₂ s s.neg) <|
      trans (add_congr (refl r₂) (sub_self s)) (add_zero r₂)
  exact trans h1 (trans (add_congr h (refl s.neg)) h2)

/-- `listMul (rs₁ ++ rs₂) ≡ listMul rs₁ · listMul rs₂`. -/
theorem listMul_append {R : Type*} [CommRing R] (rs₁ rs₂ : List (RExpr R)) :
    RExprEquiv (RExpr.listMul (rs₁ ++ rs₂)) (.mul (RExpr.listMul rs₁) (RExpr.listMul rs₂)) := by
  induction rs₁ with
  | nil => exact symm (one_mul _)
  | cons r rs ih =>
    cases rs with
    | nil =>
      cases rs₂ with
      | nil => exact symm (mul_one r)
      | cons s ss => exact refl _
    | cons r' rs' =>
      simp only [List.cons_append, RExpr.listMul]
      exact trans (mul_congr (refl r) ih) (symm (mul_assoc _ _ _))

/-- `(listMul rs)^f ≡ listMul (rs.map (· ^ f))`. -/
theorem listMul_pow {R : Type*} [CommRing R] (rs : List (RExpr R)) (f : BoolExpr) :
    RExprEquiv (.pow (RExpr.listMul rs) f) (RExpr.listMul (rs.map fun r => .pow r f)) := by
  induction rs with
  | nil => exact one_pow f
  | cons r rs ih =>
    cases rs with
    | nil => exact refl _
    | cons r' rs' =>
      simp only [RExpr.listMul, List.map_cons]
      exact trans (symm (mul_pow r (RExpr.listMul (r' :: rs')) f)) (mul_congr (refl _) ih)

/-- Congruence on `listMul` for pointwise-equivalent mapped lists. -/
theorem listMul_map_congr {R α : Type*} [CommRing R] (l : List α) (f g : α → RExpr R)
    (h : ∀ a ∈ l, RExprEquiv (f a) (g a)) :
    RExprEquiv (RExpr.listMul (l.map f)) (RExpr.listMul (l.map g)) := by
  induction l with
  | nil => exact refl _
  | cons a as ih =>
    cases as with
    | nil => exact h a (by simp)
    | cons a' as' =>
      simp only [List.map_cons, RExpr.listMul]
      exact mul_congr (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

/-- Substitution absorption under a positive variable exponent:
`r^x ≡ (r[x := 1])^x`. -/
theorem pow_var_subst {R : Type*} [CommRing R] (x : ℕ) (r : RExpr R) :
    RExprEquiv (.pow r (.var x)) (.pow (r.subst x .one) (.var x)) := by
  induction r with
  | const α => exact refl _
  | mul r₁ r₂ ih₁ ih₂ =>
    simp only [RExpr.subst_mul]
    exact trans (symm (mul_pow r₁ r₂ (.var x))) <|
      trans (mul_congr ih₁ ih₂) (mul_pow _ _ (.var x))
  | add r₁ r₂ ih₁ ih₂ =>
    simp only [RExpr.subst_add]
    apply add_right_cancel (s := .pow (.const 0) (.var x))
    exact trans (symm (add_pow r₁ r₂ (.var x))) <|
      trans (add_congr ih₁ ih₂) (add_pow _ _ (.var x))
  | pow r₀ f ih =>
    simp only [RExpr.subst_pow]
    have h1 := symm (pow_mul r₀ f (.var x))
    have h2 := pow_congr (refl r₀) (BoolEquiv.mul_var_subst x f)
    have h3 := pow_congr (refl r₀) (BoolEquiv.mul_comm (f.subst x .one) (.var x))
    have h4 := pow_mul r₀ (.var x) (f.subst x .one)
    have h5 := pow_congr ih (BoolEquiv.refl (f.subst x .one))
    have h6 := symm (pow_mul (r₀.subst x .one) (.var x) (f.subst x .one))
    have h7 := pow_congr (refl (r₀.subst x .one)) (BoolEquiv.mul_comm (.var x) (f.subst x .one))
    have h8 := pow_mul (r₀.subst x .one) (f.subst x .one) (.var x)
    exact trans h1 (trans h2 (trans h3 (trans h4 (trans h5 (trans h6 (trans h7 h8))))))

/-- Substitution absorption under a negated variable exponent:
`r^{¬ x} ≡ (r[x := 0])^{¬ x}`. -/
theorem pow_neg_var_subst {R : Type*} [CommRing R] (x : ℕ) (r : RExpr R) :
    RExprEquiv (.pow r (BoolExpr.var x).neg) (.pow (r.subst x .zero) (BoolExpr.var x).neg) := by
  let nx := (BoolExpr.var x).neg
  change RExprEquiv (.pow r nx) (.pow (r.subst x .zero) nx)
  induction r with
  | const α => exact refl _
  | mul r₁ r₂ ih₁ ih₂ =>
    simp only [RExpr.subst_mul]
    exact trans (symm (mul_pow r₁ r₂ nx)) <|
      trans (mul_congr ih₁ ih₂) (mul_pow _ _ nx)
  | add r₁ r₂ ih₁ ih₂ =>
    simp only [RExpr.subst_add]
    apply add_right_cancel (s := .pow (.const 0) nx)
    exact trans (symm (add_pow r₁ r₂ nx)) <|
      trans (add_congr ih₁ ih₂) (add_pow _ _ nx)
  | pow r₀ f ih =>
    simp only [RExpr.subst_pow]
    have h1 := symm (pow_mul r₀ f nx)
    have h2 := pow_congr (refl r₀) (BoolEquiv.mul_neg_var_subst x f)
    have h3 := pow_congr (refl r₀) (BoolEquiv.mul_comm (f.subst x .zero) nx)
    have h4 := pow_mul r₀ nx (f.subst x .zero)
    have h5 := pow_congr ih (BoolEquiv.refl (f.subst x .zero))
    have h6 := symm (pow_mul (r₀.subst x .zero) nx (f.subst x .zero))
    have h7 := pow_congr (refl (r₀.subst x .zero)) (BoolEquiv.mul_comm nx (f.subst x .zero))
    have h8 := pow_mul (r₀.subst x .zero) (f.subst x .zero) nx
    exact trans h1 (trans h2 (trans h3 (trans h4 (trans h5 (trans h6 (trans h7 h8))))))

/-- Every closed `ℛ`-expression is `RExprEquiv` to its evaluated constant. -/
theorem closed_eq_const {R : Type*} [CommRing R] {r : RExpr R} (hr : r.fv = ∅)
    (env : ℕ → Bool) : RExprEquiv r (.const (r.eval env)) := by
  induction r with
  | const α => exact refl _
  | mul r₁ r₂ ih₁ ih₂ =>
    simp only [RExpr.fv_mul, Finset.union_eq_empty] at hr
    exact trans (mul_congr (ih₁ hr.1) (ih₂ hr.2)) (const_mul _ _)
  | add r₁ r₂ ih₁ ih₂ =>
    simp only [RExpr.fv_add, Finset.union_eq_empty] at hr
    exact trans (add_congr (ih₁ hr.1) (ih₂ hr.2)) (const_add _ _)
  | pow r₀ f ih =>
    simp only [RExpr.fv_pow, Finset.union_eq_empty] at hr
    have hf := BoolEquiv.closed_eq_ofBool hr.2 env
    simp only [RExpr.eval_pow]
    cases hfe : f.eval env <;> rw [hfe] at hf
    · exact trans (pow_congr (refl r₀) hf) (pow_zero r₀)
    · exact trans (pow_congr (refl r₀) hf) (trans (pow_one r₀) (ih hr.1))

/-- Factoring an `(m + 1)`-variable normal form by the last variable `x_m`:
`normalForm vars coeff ≡ (normalForm vars' c₀)^{¬ x_m} · (normalForm vars' c₁)^{x_m}`. -/
theorem normalForm_snoc {R : Type*} [CommRing R] {m : ℕ} (vars : Fin (m + 1) → ℕ)
    (coeff : (Fin (m + 1) → Bool) → R) :
    RExprEquiv (RExpr.normalForm vars coeff)
      (.mul
        (.pow (RExpr.normalForm (vars ∘ Fin.castSucc) (fun b => coeff (Fin.snoc b false)))
          (BoolExpr.var (vars (Fin.last m))).neg)
        (.pow (RExpr.normalForm (vars ∘ Fin.castSucc) (fun b => coeff (Fin.snoc b true)))
          (.var (vars (Fin.last m))))) := by
  cases m with
  | zero =>
    simp only [RExpr.normalForm, allBitstrings_succ, allBitstrings_zero, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append, RExpr.listMul]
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
    have hnf : RExpr.normalForm vars coeff =
        RExpr.listMul
          (((allBitstrings (m + 1)).map fun b =>
              RExpr.pow (.const (coeff (Fin.snoc b false)))
                (BoolExpr.bitEq vars (Fin.snoc b false))) ++
           ((allBitstrings (m + 1)).map fun b =>
              RExpr.pow (.const (coeff (Fin.snoc b true)))
                (BoolExpr.bitEq vars (Fin.snoc b true)))) := by
      simp only [RExpr.normalForm, allBitstrings_succ, List.map_append, List.map_map]
      rfl
    rw [hnf]
    refine trans (listMul_append _ _) (mul_congr ?_ ?_)
    · refine trans ?_ (symm (listMul_pow _ _))
      dsimp only [RExpr.normalForm]
      rw [List.map_map]
      exact listMul_map_congr (allBitstrings (m + 1)) _ _ fun b _ =>
        trans (pow_congr (refl _) (BoolEquiv.bitEq_snoc_false vars b)) (pow_mul _ _ _)
    · refine trans ?_ (symm (listMul_pow _ _))
      dsimp only [RExpr.normalForm]
      rw [List.map_map]
      exact listMul_map_congr (allBitstrings (m + 1)) _ _ fun b _ =>
        trans (pow_congr (refl _) (BoolEquiv.bitEq_snoc_true vars b)) (pow_mul _ _ _)

/-- **Proposition 3.10 (`prop:rexp`, `main.tex:497-499`, Appendix A `main.tex:653-706`)**:
Over any commutative ring `R`, every `ℛ`-expression `r` whose free variables lie
among `m` distinct variables `vars : Fin m → ℕ` can be brought into normal form
over `vars` using `RExprEquiv`. -/
theorem rexpr_normalization {R : Type*} [CommRing R] {m : ℕ} (vars : Fin m → ℕ)
    (hvars : Function.Injective vars) (r : RExpr R)
    (hr : r.fv ⊆ Finset.univ.image vars) :
    ∃ coeff : (Fin m → Bool) → R, RExprEquiv r (RExpr.normalForm vars coeff) := by
  induction m generalizing r with
  | zero =>
    have hr0 : r.fv = ∅ := by
      simpa using hr
    refine ⟨fun _ => r.eval (fun _ => false), ?_⟩
    simpa [RExpr.normalForm] using closed_eq_const hr0 (fun _ => false)
  | succ m ih =>
    let x := vars (Fin.last m)
    let vars' : Fin m → ℕ := vars ∘ Fin.castSucc
    have hvars' : Function.Injective vars' := hvars.comp (Fin.castSucc_injective m)
    have hsub (c : BoolExpr) (hc : c.fv = ∅) :
        (r.subst x c).fv ⊆ Finset.univ.image vars' := by
      intro z hz
      have hmem := RExpr.fv_subst_subset x c r hz
      simp only [hc, Finset.union_empty, Finset.mem_erase] at hmem
      have himg := hr hmem.2
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at himg ⊢
      rcases himg with ⟨i, hi⟩
      cases i using Fin.lastCases with
      | last => exact (hmem.1 hi.symm).elim
      | cast j => exact ⟨j, hi⟩
    rcases ih vars' hvars' (r.subst x .zero) (hsub .zero BoolExpr.fv_zero) with ⟨c₀, h₀⟩
    rcases ih vars' hvars' (r.subst x .one) (hsub .one BoolExpr.fv_one) with ⟨c₁, h₁⟩
    let coeff : (Fin (m + 1) → Bool) → R := fun b =>
      if b (Fin.last m) then c₁ (b ∘ Fin.castSucc) else c₀ (b ∘ Fin.castSucc)
    have hc₀ : (fun b : Fin m → Bool => coeff (Fin.snoc b false)) = c₀ := by
      funext b
      simp only [coeff, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte]
      congr 1
      funext j
      simp
    have hc₁ : (fun b : Fin m → Bool => coeff (Fin.snoc b true)) = c₁ := by
      funext b
      simp only [coeff, Fin.snoc_last, ↓reduceIte]
      congr 1
      funext j
      simp
    refine ⟨coeff, ?_⟩
    have hsplit : RExprEquiv r (.mul (.pow r (BoolExpr.var x).neg) (.pow r (.var x))) :=
      trans (symm (pow_compl r (.var x))) (mul_comm _ _)
    have hstep : RExprEquiv (.mul (.pow r (BoolExpr.var x).neg) (.pow r (.var x)))
        (.mul (.pow (RExpr.normalForm vars' c₀) (BoolExpr.var x).neg)
              (.pow (RExpr.normalForm vars' c₁) (.var x))) :=
      mul_congr
        (trans (pow_neg_var_subst x r) (pow_congr h₀ (BoolEquiv.refl _)))
        (trans (pow_var_subst x r) (pow_congr h₁ (BoolEquiv.refl _)))
    have hsnoc := normalForm_snoc vars coeff
    rw [hc₀, hc₁] at hsnoc
    exact trans hsplit (trans hstep (symm hsnoc))

/-- Completeness of `RExprEquiv`: any two `ℛ`-expressions with identical evaluations
over a commutative ring `R` are provably `RExprEquiv`. -/
theorem complete {R : Type*} [CommRing R] {r₁ r₂ : RExpr R}
    (h : ∀ env, r₁.eval env = r₂.eval env) : RExprEquiv r₁ r₂ := by
  let s : Finset ℕ := r₁.fv ∪ r₂.fv
  let e : Fin s.card ≃ {x // x ∈ s} := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let vars : Fin s.card → ℕ := fun i => (e i).val
  have hvars : Function.Injective vars := fun i j hij =>
    e.injective (Subtype.ext hij)
  have hs_img : s ⊆ Finset.univ.image vars := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨e.symm ⟨x, hx⟩, ?_⟩
    simp [vars]
  rcases rexpr_normalization vars hvars r₁ (Finset.subset_union_left.trans hs_img) with ⟨c₁, hc₁⟩
  rcases rexpr_normalization vars hvars r₂ (Finset.subset_union_right.trans hs_img) with ⟨c₂, hc₂⟩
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
    rw [RExpr.eval_normalForm, henv] at h1 h2
    rw [← h1, h env, h2]
  rw [hceq] at hc₁
  exact trans hc₁ (symm hc₂)

/-- Substitution preserves `RExprEquiv`. -/
theorem subst_congr {R : Type*} [CommRing R] {r₁ r₂ : RExpr R} (h : RExprEquiv r₁ r₂)
    (x : ℕ) (g : BoolExpr) : RExprEquiv (r₁.subst x g) (r₂.subst x g) :=
  complete fun env => by
    rw [RExpr.eval_subst, RExpr.eval_subst, h.sound]

end RExprEquiv

/-- Counterexample to the literal `fig:reqs` XOR-power rule at `main.tex:462`
(`r^{f₁ ⊕ f₂} ≡ r^{f₁} + r^{f₂} - (2r)^{f₁ · f₂}`): in every nontrivial
commutative ring `R`, evaluating at `f₁ = 1`, `f₂ = 1` gives LHS `= 1` and
RHS `= 0`, contradicting `1 ≠ 0`. -/
theorem literal_xor_pow_rule_unsound {R : Type*} [CommRing R] [Nontrivial R]
    (r : RExpr R) (env : ℕ → Bool) :
    (RExpr.pow r (.xor .one .one)).eval env ≠
      ((RExpr.add (.pow r .one) (.pow r .one)).sub
        (.pow (.mul (.const 2) r) (.mul .one .one))).eval env := by
  simp only [RExpr.eval_pow, BoolExpr.eval_xor, BoolExpr.eval_one, Bool.xor_self,
    Bool.false_eq_true, ↓reduceIte, RExpr.eval_sub, RExpr.eval_add, BoolExpr.eval_mul,
    Bool.and_self, RExpr.eval_mul, RExpr.eval_const]
  have hrhs : r.eval env + r.eval env - 2 * r.eval env = 0 := by ring
  rw [hrhs]
  exact one_ne_zero

/-- Counterexample to the literal `fig:reqs` sum-of-powers rule at `main.tex:466`
(`r₁^f + r₂^f ≡ (r₁ + r₂)^f + 0^{¬ f}`): in every nontrivial commutative ring
`R`, evaluating at `f = 0` gives LHS `= 2` and RHS `= 1`, differing by `1 ≠ 0`. -/
theorem literal_add_pow_rule_unsound {R : Type*} [CommRing R] [Nontrivial R]
    (r₁ r₂ : RExpr R) (env : ℕ → Bool) :
    (RExpr.add (.pow r₁ .zero) (.pow r₂ .zero)).eval env ≠
      (RExpr.add (.pow (.add r₁ r₂) .zero) (.pow (.const 0) BoolExpr.zero.neg)).eval env := by
  simp only [RExpr.eval_add, RExpr.eval_pow, BoolExpr.eval_zero, Bool.false_eq_true,
    ↓reduceIte, BoolExpr.eval_neg, Bool.not_false, RExpr.eval_const, add_zero]
  intro h
  have h10 : (1 : R) = 0 := by
    have := congrArg (fun t => t - 1) h
    simp only [add_sub_cancel_right, sub_self] at this
    exact this
  exact one_ne_zero h10

end Papers.arxiv_2306_16369
