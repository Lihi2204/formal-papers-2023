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
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.FinRange

import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Ring

/-!
# Boolean Expressions, Lifting, and Boolean Ring Equational Theory

Formalizes the Boolean-expression sublanguage of unbalanced sum-over-paths
(`arXiv:2306.16369`, Definition `eq:unbalanced`, `main.tex:330`), the lifting
homomorphism into an arbitrary commutative ring (`main.tex:181-185`), bitwise
equality (`main.tex:341-343`), canonical bitstring enumerations, and the
commutative Boolean ring equational theory (`fig:beqs`, `main.tex:414-442`).

## Main definitions

- `Papers.arxiv_2306_16369.BoolExpr`: syntax of Boolean expressions over
  variables `ℕ` with `0`, `1`, variables, multiplication, and XOR.
- `Papers.arxiv_2306_16369.BoolExpr.eval`: Boolean denotation in `Bool`.
- `Papers.arxiv_2306_16369.BoolExpr.lift`: lifting `BoolExpr` into a
  commutative ring `R` via `0 ↦ 0`, `1 ↦ 1`, `f · g ↦ f̄ · ḡ`,
  `f ⊕ g ↦ f̄ + ḡ - 2 f̄ ḡ`.
- `Papers.arxiv_2306_16369.BoolExpr.bitEq`: bitwise equality
  `∏ᵢ (xᵢ ⊕ ¬ bᵢ)` between variables and a bitstring `b : Fin m → Bool`.
- `Papers.arxiv_2306_16369.BoolEquiv`: equational theory of commutative
  Boolean rings (`fig:beqs`).
- `Papers.arxiv_2306_16369.allBitstrings`: canonical duplicate-free
  enumeration of `Fin m → Bool`.

## Main results

- `Papers.arxiv_2306_16369.BoolExpr.lift_eq_eval`: lifting agrees with
  embedding Boolean evaluation into `R`.
- `Papers.arxiv_2306_16369.BoolEquiv.sound`: soundness of `BoolEquiv`.
- `Papers.arxiv_2306_16369.BoolEquiv.mul_var_subst`:
  `f · x ≡ f[x := 1] · x` and `f · ¬x ≡ f[x := 0] · ¬x`.
- `Papers.arxiv_2306_16369.BoolEquiv.complete`: completeness of `BoolEquiv`
  for semantically equal Boolean expressions.
-/

public section

namespace Papers.arxiv_2306_16369

/-- Syntax of Boolean expressions over variable names in `ℕ` (`main.tex:330`). -/
inductive BoolExpr : Type where
  /-- Constant `0` (`false`). -/
  | zero : BoolExpr
  /-- Constant `1` (`true`). -/
  | one : BoolExpr
  /-- Variable `x : ℕ`. -/
  | var : ℕ → BoolExpr
  /-- Boolean conjunction (multiplication in `ℤ₂`). -/
  | mul : BoolExpr → BoolExpr → BoolExpr
  /-- Boolean exclusive-or (addition in `ℤ₂`). -/
  | xor : BoolExpr → BoolExpr → BoolExpr
  deriving DecidableEq, Repr

namespace BoolExpr

/-- Boolean negation `¬ f := 1 ⊕ f` (`main.tex:330`). -/
@[expose] def neg (f : BoolExpr) : BoolExpr :=
  .xor .one f

/-- Constant Boolean expression from `Bool`. -/
@[expose] def ofBool (b : Bool) : BoolExpr :=
  if b then .one else .zero

/-- Free variables occurring in a Boolean expression (`FV(f)`). -/
def fv : BoolExpr → Finset ℕ
  | .zero => ∅
  | .one => ∅
  | .var x => {x}
  | .mul f g => f.fv ∪ g.fv
  | .xor f g => f.fv ∪ g.fv

/-- Evaluate a Boolean expression under a variable assignment `env : ℕ → Bool`. -/
def eval (env : ℕ → Bool) : BoolExpr → Bool
  | .zero => false
  | .one => true
  | .var x => env x
  | .mul f g => f.eval env && g.eval env
  | .xor f g => Bool.xor (f.eval env) (g.eval env)

/-- Substitute `g` for every occurrence of variable `x` in a Boolean expression. -/
def subst : BoolExpr → ℕ → BoolExpr → BoolExpr
  | .zero, _, _ => .zero
  | .one, _, _ => .one
  | .var y, x, g => if y = x then g else .var y
  | .mul f₁ f₂, x, g => .mul (f₁.subst x g) (f₂.subst x g)
  | .xor f₁ f₂, x, g => .xor (f₁.subst x g) (f₂.subst x g)

/-- Lifting a Boolean expression into an arbitrary commutative ring `R`
(`main.tex:181-185`): `0 ↦ 0`, `1 ↦ 1`, `f · g ↦ f̄ · ḡ`,
`f ⊕ g ↦ f̄ + ḡ - 2 f̄ ḡ`. -/
def lift {R : Type*} [CommRing R] (env : ℕ → Bool) : BoolExpr → R
  | .zero => 0
  | .one => 1
  | .var x => if env x then 1 else 0
  | .mul f g => f.lift env * g.lift env
  | .xor f g => f.lift env + g.lift env - 2 * (f.lift env * g.lift env)

/-- Product of a list of Boolean expressions (empty product is `1`). -/
def listMul : List BoolExpr → BoolExpr
  | [] => .one
  | [f] => f
  | f :: fs => .mul f (listMul fs)

/-- Bitwise equality `x⃗ = b⃗ := ∏ᵢ (xᵢ ⊕ ¬ bᵢ)` (`main.tex:341-343`). -/
def bitEq : {m : ℕ} → (Fin m → ℕ) → (Fin m → Bool) → BoolExpr
  | 0, _, _ => .one
  | m + 1, vars, b =>
      let tail := xor (var (vars (Fin.last m))) (neg (ofBool (b (Fin.last m))))
      if m = 0 then tail
      else .mul (bitEq (vars ∘ Fin.castSucc) (b ∘ Fin.castSucc)) tail

@[simp] theorem fv_zero : fv .zero = ∅ := by rfl
@[simp] theorem fv_one : fv .one = ∅ := by rfl
@[simp] theorem fv_var (x : ℕ) : fv (.var x) = {x} := by rfl
@[simp] theorem fv_mul (f g : BoolExpr) : fv (.mul f g) = f.fv ∪ g.fv := by rfl
@[simp] theorem fv_xor (f g : BoolExpr) : fv (.xor f g) = f.fv ∪ g.fv := by rfl

@[simp] theorem fv_neg (f : BoolExpr) : f.neg.fv = f.fv := by
  simp [neg]

@[simp] theorem fv_ofBool (b : Bool) : (ofBool b).fv = ∅ := by
  cases b <;> rfl

@[simp] theorem eval_zero (env : ℕ → Bool) : eval env .zero = false := by rfl
@[simp] theorem eval_one (env : ℕ → Bool) : eval env .one = true := by rfl
@[simp] theorem eval_var (env : ℕ → Bool) (x : ℕ) : eval env (.var x) = env x := by rfl

@[simp] theorem eval_mul (env : ℕ → Bool) (f g : BoolExpr) :
    eval env (.mul f g) = (f.eval env && g.eval env) := by rfl

@[simp] theorem eval_xor (env : ℕ → Bool) (f g : BoolExpr) :
    eval env (.xor f g) = Bool.xor (f.eval env) (g.eval env) := by rfl

@[simp] theorem eval_neg (env : ℕ → Bool) (f : BoolExpr) :
    eval env f.neg = !(f.eval env) := by
  simp only [neg, eval_xor, eval_one]
  cases f.eval env <;> rfl

@[simp] theorem eval_ofBool (env : ℕ → Bool) (b : Bool) :
    eval env (ofBool b) = b := by
  cases b <;> rfl

@[simp] theorem subst_zero (x : ℕ) (g : BoolExpr) : subst .zero x g = .zero := by rfl
@[simp] theorem subst_one (x : ℕ) (g : BoolExpr) : subst .one x g = .one := by rfl

@[simp] theorem subst_var_self (x : ℕ) (g : BoolExpr) : subst (.var x) x g = g := by
  simp [subst]

@[simp] theorem subst_var_ne {x y : ℕ} (h : y ≠ x) (g : BoolExpr) :
    subst (.var y) x g = .var y := by
  simp [subst, h]

@[simp] theorem subst_mul (x : ℕ) (g f₁ f₂ : BoolExpr) :
    subst (.mul f₁ f₂) x g = .mul (f₁.subst x g) (f₂.subst x g) := by rfl

@[simp] theorem subst_xor (x : ℕ) (g f₁ f₂ : BoolExpr) :
    subst (.xor f₁ f₂) x g = .xor (f₁.subst x g) (f₂.subst x g) := by rfl

@[simp] theorem subst_neg (x : ℕ) (g f : BoolExpr) :
    f.neg.subst x g = (f.subst x g).neg := by rfl

/-- Evaluation depends only on the values of free variables. -/
theorem eval_congr {env₁ env₂ : ℕ → Bool} {f : BoolExpr}
    (h : ∀ x ∈ f.fv, env₁ x = env₂ x) : f.eval env₁ = f.eval env₂ := by
  induction f with
  | zero => rfl
  | one => rfl
  | var x => exact h x (by simp)
  | mul f₁ f₂ ih₁ ih₂ =>
    simp only [eval_mul]
    rw [ih₁ (fun x hx => h x (by simp [hx])), ih₂ (fun x hx => h x (by simp [hx]))]
  | xor f₁ f₂ ih₁ ih₂ =>
    simp only [eval_xor]
    rw [ih₁ (fun x hx => h x (by simp [hx])), ih₂ (fun x hx => h x (by simp [hx]))]

/-- Updating a variable not free in `f` does not change `f.eval`. -/
theorem eval_update_of_notMem {env : ℕ → Bool} {f : BoolExpr} {x : ℕ} (hx : x ∉ f.fv)
    (b : Bool) : f.eval (Function.update env x b) = f.eval env :=
  eval_congr fun _ hy => Function.update_of_ne (by rintro rfl; exact hx hy) _ _

/-- Substitution commutes with evaluation. -/
theorem eval_subst (env : ℕ → Bool) (x : ℕ) (g f : BoolExpr) :
    (f.subst x g).eval env = f.eval (Function.update env x (g.eval env)) := by
  induction f with
  | zero => rfl
  | one => rfl
  | var y =>
    by_cases h : y = x
    · subst h; simp
    · simp [subst, h]
  | mul f₁ f₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | xor f₁ f₂ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Substituting for a variable not free in `f` is a no-op. -/
theorem subst_of_notMem {x : ℕ} {f : BoolExpr} (hx : x ∉ f.fv) (g : BoolExpr) :
    f.subst x g = f := by
  induction f with
  | zero => rfl
  | one => rfl
  | var y =>
    have hne : y ≠ x := fun h => hx (by simp [h])
    simp [hne]
  | mul f₁ f₂ ih₁ ih₂ =>
    simp only [fv_mul, Finset.mem_union, not_or] at hx
    simp [ih₁ hx.1, ih₂ hx.2]
  | xor f₁ f₂ ih₁ ih₂ =>
    simp only [fv_xor, Finset.mem_union, not_or] at hx
    simp [ih₁ hx.1, ih₂ hx.2]

/-- Free variables after substitution are contained in `(f.fv.erase x) ∪ g.fv`. -/
theorem fv_subst_subset (x : ℕ) (g f : BoolExpr) :
    (f.subst x g).fv ⊆ (f.fv.erase x) ∪ g.fv := by
  induction f with
  | zero => simp
  | one => simp
  | var y =>
    by_cases h : y = x
    · subst h; simp
    · intro z hz
      simp only [subst_var_ne h, fv_var, Finset.mem_singleton] at hz
      subst hz
      simp [h]
  | mul f₁ f₂ ih₁ ih₂ =>
    intro z hz
    simp only [subst_mul, fv_mul, Finset.mem_union] at hz
    rcases hz with h1 | h2
    · have := ih₁ h1
      simp only [fv_mul, Finset.mem_union, Finset.mem_erase] at this ⊢
      tauto
    · have := ih₂ h2
      simp only [fv_mul, Finset.mem_union, Finset.mem_erase] at this ⊢
      tauto
  | xor f₁ f₂ ih₁ ih₂ =>
    intro z hz
    simp only [subst_xor, fv_xor, Finset.mem_union] at hz
    rcases hz with h1 | h2
    · have := ih₁ h1
      simp only [fv_xor, Finset.mem_union, Finset.mem_erase] at this ⊢
      tauto
    · have := ih₂ h2
      simp only [fv_xor, Finset.mem_union, Finset.mem_erase] at this ⊢
      tauto

/-- After substituting a closed expression for `x`, `x` is no longer free. -/
theorem notMem_fv_subst_of_notMem {x : ℕ} {g f : BoolExpr} (hg : x ∉ g.fv) :
    x ∉ (f.subst x g).fv := by
  intro hx
  have := fv_subst_subset x g f hx
  simp [hg] at this

/-- Substituting `x ↦ g` removes `x` and adds no variables outside `g.fv`. -/
theorem subst_subst_of_notMem {x y : ℕ} {f g₁ g₂ : BoolExpr} (hxy : x ≠ y)
    (hx : x ∉ g₂.fv) (hy : y ∉ g₁.fv) :
    (f.subst x g₁).subst y g₂ = (f.subst y g₂).subst x g₁ := by
  induction f with
  | zero => rfl
  | one => rfl
  | var z =>
    by_cases hzx : z = x
    · subst hzx
      simp [hxy, subst_of_notMem hy]
    · by_cases hzy : z = y
      · subst hzy
        simp [hxy.symm, subst_of_notMem hx]
      · simp [hzx, hzy]
  | mul f₁ f₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | xor f₁ f₂ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Renaming a variable `x ↦ y` when `y ∉ f.fv` and then `y ↦ x` recovers `f`. -/
theorem subst_var_cancel {x y : ℕ} {f : BoolExpr} (hy : y ∉ f.fv) :
    (f.subst x (.var y)).subst y (.var x) = f := by
  induction f with
  | zero => rfl
  | one => rfl
  | var z =>
    by_cases hzx : z = x
    · subst hzx; simp
    · have hzy : z ≠ y := fun h => hy (by simp [h])
      simp [hzx, hzy]
  | mul f₁ f₂ ih₁ ih₂ =>
    simp only [fv_mul, Finset.mem_union, not_or] at hy
    simp [ih₁ hy.1, ih₂ hy.2]
  | xor f₁ f₂ ih₁ ih₂ =>
    simp only [fv_xor, Finset.mem_union, not_or] at hy
    simp [ih₁ hy.1, ih₂ hy.2]

/-- Lifting `f` into a commutative ring `R` agrees with embedding `f.eval env` into `R`
(`main.tex:181-185`). -/
theorem lift_eq_eval {R : Type*} [CommRing R] (env : ℕ → Bool) (f : BoolExpr) :
    (f.lift env : R) = if f.eval env then 1 else 0 := by
  induction f with
  | zero => simp [lift]
  | one => simp [lift]
  | var x => rfl
  | mul f g ihf ihg =>
    simp only [lift, ihf, ihg, eval_mul]
    cases f.eval env <;> cases g.eval env <;> simp
  | xor f g ihf ihg =>
    simp only [lift, ihf, ihg, eval_xor]
    cases f.eval env <;> cases g.eval env <;> simp
    ring

@[simp] theorem eval_bitEq {m : ℕ} (vars : Fin m → ℕ) (b : Fin m → Bool) (env : ℕ → Bool) :
    (bitEq vars b).eval env = decide (∀ i : Fin m, env (vars i) = b i) := by
  induction m with
  | zero => simp [bitEq]
  | succ m ih =>
    cases m with
    | zero =>
      simp only [bitEq, ↓reduceIte, eval_xor, eval_var, eval_neg, eval_ofBool]
      have hfin : (∀ i : Fin 1, env (vars i) = b i) ↔ env (vars 0) = b 0 :=
        ⟨fun h => h 0, fun h i => by rw [Subsingleton.elim i 0]; exact h⟩
      rw [Bool.eq_iff_iff, decide_eq_true_iff, hfin]
      change (Bool.xor (env (vars 0)) (!(b 0)) = true) ↔ env (vars 0) = b 0
      cases env (vars 0) <;> cases b 0 <;> decide
    | succ m =>
      rw [bitEq]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, eval_mul, ih,
        eval_xor, eval_var, eval_neg, eval_ofBool]
      rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
      constructor
      · rintro ⟨hhead, hlast⟩ i
        refine Fin.lastCases ?_ (fun j => hhead j) i
        cases h1 : env (vars (Fin.last (m + 1))) <;> cases h2 : b (Fin.last (m + 1)) <;>
          simp_all
      · intro hall
        refine ⟨fun j => hall j.castSucc, ?_⟩
        have hlast := hall (Fin.last (m + 1))
        cases h1 : env (vars (Fin.last (m + 1))) <;> cases h2 : b (Fin.last (m + 1)) <;>
          simp_all

/-- Free variables of `bitEq vars b` lie in the image of `vars`. -/
theorem fv_bitEq_subset {m : ℕ} (vars : Fin m → ℕ) (b : Fin m → Bool) :
    (bitEq vars b).fv ⊆ Finset.univ.image vars := by
  induction m with
  | zero => simp [bitEq]
  | succ m ih =>
    cases m with
    | zero =>
      intro x hx
      simp only [bitEq, ↓reduceIte, fv_xor, fv_var, fv_neg, fv_ofBool, Finset.union_empty,
        Finset.mem_singleton] at hx
      subst hx
      exact Finset.mem_image_of_mem vars (Finset.mem_univ _)
    | succ m =>
      intro x hx
      simp only [bitEq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, fv_mul,
        fv_xor, fv_var, fv_neg, fv_ofBool, Finset.union_empty, Finset.mem_union,
        Finset.mem_singleton] at hx
      rcases hx with h1 | h2
      · have hmem := ih (vars ∘ Fin.castSucc) (b ∘ Fin.castSucc) h1
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply] at hmem ⊢
        rcases hmem with ⟨j, rfl⟩
        exact ⟨j.castSucc, rfl⟩
      · subst h2
        exact Finset.mem_image_of_mem vars (Finset.mem_univ _)

/-- Substituting a variable not in the image of `vars` leaves `bitEq vars b` unchanged. -/
theorem subst_bitEq_of_notMem {m : ℕ} {vars : Fin m → ℕ} {b : Fin m → Bool} {x : ℕ}
    (hx : ∀ i, vars i ≠ x) (g : BoolExpr) :
    (bitEq vars b).subst x g = bitEq vars b := by
  apply subst_of_notMem
  intro hmem
  have := fv_bitEq_subset vars b hmem
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at this
  rcases this with ⟨i, hi⟩
  exact hx i hi

end BoolExpr

/-- Canonical duplicate-free list of all `2^m` bitstrings `Fin m → Bool`, ordered with
`Fin.snoc · false` before `Fin.snoc · true` (matching `main.tex:666, 676`). -/
def allBitstrings : (m : ℕ) → List (Fin m → Bool)
  | 0 => [Fin.elim0]
  | m + 1 =>
      (allBitstrings m).map (fun b => Fin.snoc b false) ++
      (allBitstrings m).map (fun b => Fin.snoc b true)

@[simp] theorem allBitstrings_zero : allBitstrings 0 = [Fin.elim0] := by rfl

theorem allBitstrings_succ (m : ℕ) :
    allBitstrings (m + 1) =
      (allBitstrings m).map (fun b => Fin.snoc b false) ++
      (allBitstrings m).map (fun b => Fin.snoc b true) := by rfl

/-- `allBitstrings m` is never empty. -/
theorem allBitstrings_ne_nil (m : ℕ) : allBitstrings m ≠ [] := by
  induction m with
  | zero => simp [allBitstrings]
  | succ m ih =>
    simp only [allBitstrings_succ, ne_eq, List.append_eq_nil_iff, List.map_eq_nil_iff, not_and]
    intro h
    exact (ih h).elim

/-- Every bitstring `b : Fin m → Bool` appears in `allBitstrings m`. -/
theorem mem_allBitstrings {m : ℕ} (b : Fin m → Bool) : b ∈ allBitstrings m := by
  induction m with
  | zero =>
    simp only [allBitstrings_zero, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ m ih =>
    rw [allBitstrings_succ, List.mem_append, List.mem_map, List.mem_map]
    have hsnoc : Fin.snoc (b ∘ Fin.castSucc) (b (Fin.last m)) = b := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp
    cases hlast : b (Fin.last m)
    · left
      exact ⟨b ∘ Fin.castSucc, ih _, hlast ▸ hsnoc⟩
    · right
      exact ⟨b ∘ Fin.castSucc, ih _, hlast ▸ hsnoc⟩

/-- `allBitstrings m` has no duplicate entries. -/
theorem nodup_allBitstrings (m : ℕ) : (allBitstrings m).Nodup := by
  induction m with
  | zero => simp [allBitstrings]
  | succ m ih =>
    rw [allBitstrings_succ, List.nodup_append]
    have hinj (c : Bool) :
        Function.Injective (fun b : Fin m → Bool => (Fin.snoc b c : Fin (m + 1) → Bool)) := by
      intro b₁ b₂ h
      funext i
      have := congrFun h i.castSucc
      simpa using this
    refine ⟨ih.map (hinj false), ih.map (hinj true), ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_map] at hx hy
    rcases hx with ⟨b₁, _, rfl⟩
    rcases hy with ⟨b₂, _, rfl⟩
    have := congrFun hxy (Fin.last m)
    simp at this

/-- `allBitstrings m` has length `2^m`. -/
theorem length_allBitstrings (m : ℕ) : (allBitstrings m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [allBitstrings_succ, ih, pow_succ, mul_two]

/-- Equational theory of Boolean expressions (`fig:beqs`, `main.tex:414-442`),
generated by the 9 commutative Boolean ring axioms and congruences. -/
inductive BoolEquiv : BoolExpr → BoolExpr → Prop where
  /-- Reflexivity. -/
  | refl (f : BoolExpr) : BoolEquiv f f
  /-- Symmetry. -/
  | symm {f g : BoolExpr} : BoolEquiv f g → BoolEquiv g f
  /-- Transitivity. -/
  | trans {f g h : BoolExpr} : BoolEquiv f g → BoolEquiv g h → BoolEquiv f h
  /-- Congruence for multiplication. -/
  | mul_congr {f₁ f₂ g₁ g₂ : BoolExpr} :
      BoolEquiv f₁ f₂ → BoolEquiv g₁ g₂ → BoolEquiv (.mul f₁ g₁) (.mul f₂ g₂)
  /-- Congruence for exclusive-or. -/
  | xor_congr {f₁ f₂ g₁ g₂ : BoolExpr} :
      BoolEquiv f₁ f₂ → BoolEquiv g₁ g₂ → BoolEquiv (.xor f₁ g₁) (.xor f₂ g₂)
  /-- `f ⊕ 0 ≡ f`. -/
  | xor_zero (f : BoolExpr) : BoolEquiv (.xor f .zero) f
  /-- `f ⊕ f ≡ 0`. -/
  | xor_self (f : BoolExpr) : BoolEquiv (.xor f f) .zero
  /-- `(f₁ ⊕ f₂) ⊕ f₃ ≡ f₁ ⊕ (f₂ ⊕ f₃)`. -/
  | xor_assoc (f₁ f₂ f₃ : BoolExpr) :
      BoolEquiv (.xor (.xor f₁ f₂) f₃) (.xor f₁ (.xor f₂ f₃))
  /-- `f₁ ⊕ f₂ ≡ f₂ ⊕ f₁`. -/
  | xor_comm (f₁ f₂ : BoolExpr) : BoolEquiv (.xor f₁ f₂) (.xor f₂ f₁)
  /-- `f · 1 ≡ f`. -/
  | mul_one (f : BoolExpr) : BoolEquiv (.mul f .one) f
  /-- `f · f ≡ f`. -/
  | mul_self (f : BoolExpr) : BoolEquiv (.mul f f) f
  /-- `(f₁ · f₂) · f₃ ≡ f₁ · (f₂ · f₃)`. -/
  | mul_assoc (f₁ f₂ f₃ : BoolExpr) :
      BoolEquiv (.mul (.mul f₁ f₂) f₃) (.mul f₁ (.mul f₂ f₃))
  /-- `f₁ · f₂ ≡ f₂ · f₁`. -/
  | mul_comm (f₁ f₂ : BoolExpr) : BoolEquiv (.mul f₁ f₂) (.mul f₂ f₁)
  /-- `f₁ · (f₂ ⊕ f₃) ≡ f₁ · f₂ ⊕ f₁ · f₃`. -/
  | mul_xor_distrib (f₁ f₂ f₃ : BoolExpr) :
      BoolEquiv (.mul f₁ (.xor f₂ f₃)) (.xor (.mul f₁ f₂) (.mul f₁ f₃))

namespace BoolEquiv

/-- Soundness of `BoolEquiv`: equivalent Boolean expressions have identical evaluations. -/
theorem sound {f g : BoolExpr} (h : BoolEquiv f g) (env : ℕ → Bool) :
    f.eval env = g.eval env := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | mul_congr _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | xor_congr _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | xor_zero f => simp only [BoolExpr.eval_xor, BoolExpr.eval_zero]; cases f.eval env <;> rfl
  | xor_self f => simp only [BoolExpr.eval_xor, BoolExpr.eval_zero]; cases f.eval env <;> rfl
  | xor_assoc f₁ f₂ f₃ =>
    simp only [BoolExpr.eval_xor]
    cases f₁.eval env <;> cases f₂.eval env <;> cases f₃.eval env <;> rfl
  | xor_comm f₁ f₂ =>
    simp only [BoolExpr.eval_xor]
    cases f₁.eval env <;> cases f₂.eval env <;> rfl
  | mul_one f => simp only [BoolExpr.eval_mul, BoolExpr.eval_one]; cases f.eval env <;> rfl
  | mul_self f => simp only [BoolExpr.eval_mul]; cases f.eval env <;> rfl
  | mul_assoc f₁ f₂ f₃ =>
    simp only [BoolExpr.eval_mul]
    cases f₁.eval env <;> cases f₂.eval env <;> cases f₃.eval env <;> rfl
  | mul_comm f₁ f₂ =>
    simp only [BoolExpr.eval_mul]
    cases f₁.eval env <;> cases f₂.eval env <;> rfl
  | mul_xor_distrib f₁ f₂ f₃ =>
    simp only [BoolExpr.eval_mul, BoolExpr.eval_xor]
    cases f₁.eval env <;> cases f₂.eval env <;> cases f₃.eval env <;> rfl

/-- `0 ⊕ f ≡ f`. -/
theorem zero_xor (f : BoolExpr) : BoolEquiv (.xor .zero f) f :=
  trans (xor_comm .zero f) (xor_zero f)

/-- `1 · f ≡ f`. -/
theorem one_mul (f : BoolExpr) : BoolEquiv (.mul .one f) f :=
  trans (mul_comm .one f) (mul_one f)

/-- `(f₁ ⊕ f₂) · f₃ ≡ f₁ · f₃ ⊕ f₂ · f₃`. -/
theorem xor_mul_distrib (f₁ f₂ f₃ : BoolExpr) :
    BoolEquiv (.mul (.xor f₁ f₂) f₃) (.xor (.mul f₁ f₃) (.mul f₂ f₃)) :=
  trans (mul_comm _ _) <|
    trans (mul_xor_distrib _ _ _) <|
      xor_congr (mul_comm _ _) (mul_comm _ _)

/-- `f · 0 ≡ 0`. -/
theorem mul_zero (f : BoolExpr) : BoolEquiv (.mul f .zero) .zero :=
  trans (mul_congr (refl f) (symm (xor_self .zero))) <|
    trans (mul_xor_distrib f .zero .zero) (xor_self (.mul f .zero))

/-- `0 · f ≡ 0`. -/
theorem zero_mul (f : BoolExpr) : BoolEquiv (.mul .zero f) .zero :=
  trans (mul_comm .zero f) (mul_zero f)

/-- Congruence for negation. -/
theorem neg_congr {f g : BoolExpr} (h : BoolEquiv f g) : BoolEquiv f.neg g.neg :=
  xor_congr (refl .one) h

/-- `¬ 0 ≡ 1`. -/
theorem neg_zero : BoolEquiv (BoolExpr.zero.neg) .one :=
  xor_zero .one

/-- `¬ 1 ≡ 0`. -/
theorem neg_one : BoolEquiv (BoolExpr.one.neg) .zero :=
  xor_self .one

/-- `¬ (¬ f) ≡ f`. -/
theorem neg_neg (f : BoolExpr) : BoolEquiv f.neg.neg f :=
  trans (symm (xor_assoc .one .one f)) <|
    trans (xor_congr (xor_self .one) (refl f)) (zero_xor f)

/-- `f · ¬ f ≡ 0`. -/
theorem mul_neg_self (f : BoolExpr) : BoolEquiv (.mul f f.neg) .zero :=
  trans (mul_xor_distrib f .one f) <|
    trans (xor_congr (mul_one f) (mul_self f)) (xor_self f)

/-- `¬ f · f ≡ 0`. -/
theorem neg_mul_self (f : BoolExpr) : BoolEquiv (.mul f.neg f) .zero :=
  trans (mul_comm _ _) (mul_neg_self f)

/-- `f ⊕ ¬ f ≡ 1`. -/
theorem xor_neg_self (f : BoolExpr) : BoolEquiv (.xor f f.neg) .one :=
  trans (xor_comm f (.xor .one f)) <|
    trans (xor_assoc .one f f) <|
      trans (xor_congr (refl .one) (xor_self f)) (xor_zero .one)

/-- `f ⊕ ¬ 0 ≡ ¬ f`. -/
theorem xor_neg_zero (f : BoolExpr) : BoolEquiv (.xor f BoolExpr.zero.neg) f.neg :=
  trans (xor_congr (refl f) neg_zero) (xor_comm f .one)

/-- `f ⊕ ¬ 1 ≡ f`. -/
theorem xor_neg_one (f : BoolExpr) : BoolEquiv (.xor f BoolExpr.one.neg) f :=
  trans (xor_congr (refl f) neg_one) (xor_zero f)

/-- `f · x ≡ f[x := 1] · x` in `BoolEquiv`. -/
theorem mul_var_subst (x : ℕ) (f : BoolExpr) :
    BoolEquiv (.mul f (.var x)) (.mul (f.subst x .one) (.var x)) := by
  induction f with
  | zero => exact refl _
  | one => exact refl _
  | var y =>
    by_cases h : y = x
    · subst h
      simp only [BoolExpr.subst_var_self]
      exact trans (mul_self (.var y)) (symm (one_mul (.var y)))
    · simp only [BoolExpr.subst_var_ne h]
      exact refl _
  | mul f₁ f₂ ih₁ ih₂ =>
    simp only [BoolExpr.subst_mul]
    have h1 : BoolEquiv (.mul (.mul f₁ f₂) (.var x))
        (.mul (.mul f₁ (.var x)) (.mul f₂ (.var x))) := by
      have step1 := mul_congr (refl (.mul f₁ f₂)) (symm (mul_self (.var x)))
      have step2 := mul_assoc f₁ f₂ (.mul (.var x) (.var x))
      have step3 := mul_congr (refl f₁) (symm (mul_assoc f₂ (.var x) (.var x)))
      have step4 := mul_congr (refl f₁) (mul_congr (mul_comm f₂ (.var x)) (refl (.var x)))
      have step5 := mul_congr (refl f₁) (mul_assoc (.var x) f₂ (.var x))
      have step6 := symm (mul_assoc f₁ (.var x) (.mul f₂ (.var x)))
      exact trans step1 (trans step2 (trans step3 (trans step4 (trans step5 step6))))
    have h2 : BoolEquiv (.mul (.mul (f₁.subst x .one) (.var x)) (.mul (f₂.subst x .one) (.var x)))
        (.mul (.mul (f₁.subst x .one) (f₂.subst x .one)) (.var x)) := by
      have s1 := mul_assoc (f₁.subst x .one) (.var x) (.mul (f₂.subst x .one) (.var x))
      have s2 := mul_congr (refl (f₁.subst x .one))
        (symm (mul_assoc (.var x) (f₂.subst x .one) (.var x)))
      have s3 := mul_congr (refl (f₁.subst x .one))
        (mul_congr (mul_comm (.var x) (f₂.subst x .one)) (refl (.var x)))
      have s4 := mul_congr (refl (f₁.subst x .one))
        (mul_assoc (f₂.subst x .one) (.var x) (.var x))
      have s5 := mul_congr (refl (f₁.subst x .one))
        (mul_congr (refl (f₂.subst x .one)) (mul_self (.var x)))
      have s6 := symm (mul_assoc (f₁.subst x .one) (f₂.subst x .one) (.var x))
      exact trans s1 (trans s2 (trans s3 (trans s4 (trans s5 s6))))
    exact trans h1 (trans (mul_congr ih₁ ih₂) h2)
  | xor f₁ f₂ ih₁ ih₂ =>
    simp only [BoolExpr.subst_xor]
    exact trans (xor_mul_distrib f₁ f₂ (.var x)) <|
      trans (xor_congr ih₁ ih₂) (symm (xor_mul_distrib _ _ _))

/-- `f · ¬ x ≡ f[x := 0] · ¬ x` in `BoolEquiv`. -/
theorem mul_neg_var_subst (x : ℕ) (f : BoolExpr) :
    BoolEquiv (.mul f (BoolExpr.var x).neg) (.mul (f.subst x .zero) (BoolExpr.var x).neg) := by
  let nx := (BoolExpr.var x).neg
  change BoolEquiv (.mul f nx) (.mul (f.subst x .zero) nx)
  induction f with
  | zero => exact refl _
  | one => exact refl _
  | var y =>
    by_cases h : y = x
    · subst h
      simp only [BoolExpr.subst_var_self]
      exact trans (mul_neg_self (.var y)) (symm (zero_mul nx))
    · simp only [BoolExpr.subst_var_ne h]
      exact refl _
  | mul f₁ f₂ ih₁ ih₂ =>
    simp only [BoolExpr.subst_mul]
    have h1 : BoolEquiv (.mul (.mul f₁ f₂) nx)
        (.mul (.mul f₁ nx) (.mul f₂ nx)) := by
      have step1 := mul_congr (refl (.mul f₁ f₂)) (symm (mul_self nx))
      have step2 := mul_assoc f₁ f₂ (.mul nx nx)
      have step3 := mul_congr (refl f₁) (symm (mul_assoc f₂ nx nx))
      have step4 := mul_congr (refl f₁) (mul_congr (mul_comm f₂ nx) (refl nx))
      have step5 := mul_congr (refl f₁) (mul_assoc nx f₂ nx)
      have step6 := symm (mul_assoc f₁ nx (.mul f₂ nx))
      exact trans step1 (trans step2 (trans step3 (trans step4 (trans step5 step6))))
    have h2 : BoolEquiv
        (.mul (.mul (f₁.subst x .zero) nx) (.mul (f₂.subst x .zero) nx))
        (.mul (.mul (f₁.subst x .zero) (f₂.subst x .zero)) nx) := by
      have s1 := mul_assoc (f₁.subst x .zero) nx (.mul (f₂.subst x .zero) nx)
      have s2 := mul_congr (refl (f₁.subst x .zero))
        (symm (mul_assoc nx (f₂.subst x .zero) nx))
      have s3 := mul_congr (refl (f₁.subst x .zero))
        (mul_congr (mul_comm nx (f₂.subst x .zero)) (refl nx))
      have s4 := mul_congr (refl (f₁.subst x .zero))
        (mul_assoc (f₂.subst x .zero) nx nx)
      have s5 := mul_congr (refl (f₁.subst x .zero))
        (mul_congr (refl (f₂.subst x .zero)) (mul_self nx))
      have s6 := symm (mul_assoc (f₁.subst x .zero) (f₂.subst x .zero) nx)
      exact trans s1 (trans s2 (trans s3 (trans s4 (trans s5 s6))))
    exact trans h1 (trans (mul_congr ih₁ ih₂) h2)
  | xor f₁ f₂ ih₁ ih₂ =>
    simp only [BoolExpr.subst_xor]
    exact trans (xor_mul_distrib f₁ f₂ nx) <|
      trans (xor_congr ih₁ ih₂) (symm (xor_mul_distrib _ _ _))

/-- Shannon expansion in `BoolEquiv`: `f ≡ f[x := 0] · ¬ x ⊕ f[x := 1] · x`. -/
theorem shannon (x : ℕ) (f : BoolExpr) :
    BoolEquiv f (.xor (.mul (f.subst x .zero) (BoolExpr.var x).neg)
      (.mul (f.subst x .one) (.var x))) := by
  have h1 : BoolEquiv f (.mul f (.xor (BoolExpr.var x).neg (.var x))) :=
    trans (symm (mul_one f)) <|
      mul_congr (refl f) (symm (trans (xor_comm _ _) (xor_neg_self (.var x))))
  exact trans h1 <|
    trans (mul_xor_distrib f (BoolExpr.var x).neg (.var x)) <|
      xor_congr (mul_neg_var_subst x f) (mul_var_subst x f)

/-- A closed Boolean expression is `BoolEquiv` to `ofBool (f.eval env)`. -/
theorem closed_eq_ofBool {f : BoolExpr} (hf : f.fv = ∅) (env : ℕ → Bool) :
    BoolEquiv f (BoolExpr.ofBool (f.eval env)) := by
  induction f with
  | zero => exact refl .zero
  | one => exact refl .one
  | var x => simp at hf
  | mul f₁ f₂ ih₁ ih₂ =>
    simp only [BoolExpr.fv_mul, Finset.union_eq_empty] at hf
    have h1 := ih₁ hf.1
    have h2 := ih₂ hf.2
    simp only [BoolExpr.eval_mul]
    cases h₁ : f₁.eval env <;> cases h₂ : f₂.eval env <;>
      rw [h₁] at h1 <;> rw [h₂] at h2
    · exact trans (mul_congr h1 h2) (mul_zero .zero)
    · exact trans (mul_congr h1 h2) (mul_one .zero)
    · exact trans (mul_congr h1 h2) (mul_zero .one)
    · exact trans (mul_congr h1 h2) (mul_one .one)
  | xor f₁ f₂ ih₁ ih₂ =>
    simp only [BoolExpr.fv_xor, Finset.union_eq_empty] at hf
    have h1 := ih₁ hf.1
    have h2 := ih₂ hf.2
    simp only [BoolExpr.eval_xor]
    cases h₁ : f₁.eval env <;> cases h₂ : f₂.eval env <;>
      rw [h₁] at h1 <;> rw [h₂] at h2
    · exact trans (xor_congr h1 h2) (xor_zero .zero)
    · exact trans (xor_congr h1 h2) (zero_xor .one)
    · exact trans (xor_congr h1 h2) (xor_zero .one)
    · exact trans (xor_congr h1 h2) (xor_self .one)

/-- Completeness of `BoolEquiv`: semantically equal Boolean expressions are provably
equivalent in the Boolean ring equational theory (`fig:beqs`). -/
theorem complete {f g : BoolExpr} (h : ∀ env, f.eval env = g.eval env) : BoolEquiv f g := by
  suffices ∀ (s : Finset ℕ) (f g : BoolExpr),
      f.fv ⊆ s → g.fv ⊆ s → (∀ env, f.eval env = g.eval env) → BoolEquiv f g by
    exact this (f.fv ∪ g.fv) f g Finset.subset_union_left Finset.subset_union_right h
  intro s
  induction s using Finset.induction with
  | empty =>
    intro f g hf hg hev
    have hf' : f.fv = ∅ := Finset.subset_empty.mp hf
    have hg' : g.fv = ∅ := Finset.subset_empty.mp hg
    have h0 := hev (fun _ => false)
    exact trans (closed_eq_ofBool hf' (fun _ => false))
      (h0 ▸ symm (closed_eq_ofBool hg' (fun _ => false)))
  | @insert x s hx ih =>
    intro f g hf hg hev
    have hsub (e : BoolExpr) (he : e.fv ⊆ insert x s) (c : BoolExpr) (hc : c.fv = ∅) :
        (e.subst x c).fv ⊆ s := by
      intro z hz
      have hmem := BoolExpr.fv_subst_subset x c e hz
      simp only [hc, Finset.union_empty, Finset.mem_erase] at hmem
      have := he hmem.2
      exact (Finset.mem_insert.mp this).resolve_left hmem.1
    have h0 : BoolEquiv (f.subst x .zero) (g.subst x .zero) :=
      ih _ _ (hsub f hf .zero BoolExpr.fv_zero) (hsub g hg .zero BoolExpr.fv_zero) fun env => by
        rw [BoolExpr.eval_subst, BoolExpr.eval_subst, hev]
    have h1 : BoolEquiv (f.subst x .one) (g.subst x .one) :=
      ih _ _ (hsub f hf .one BoolExpr.fv_one) (hsub g hg .one BoolExpr.fv_one) fun env => by
        rw [BoolExpr.eval_subst, BoolExpr.eval_subst, hev]
    exact trans (shannon x f) <|
      trans (xor_congr (mul_congr h0 (refl _)) (mul_congr h1 (refl _))) <|
        symm (shannon x g)

/-- Substitution preserves `BoolEquiv`. -/
theorem subst_congr {f g : BoolExpr} (h : BoolEquiv f g) (x : ℕ) (e : BoolExpr) :
    BoolEquiv (f.subst x e) (g.subst x e) :=
  complete fun env => by
    rw [BoolExpr.eval_subst, BoolExpr.eval_subst, h.sound]

/-- Splitting `bitEq` at the last coordinate (`b_last = false`). -/
theorem bitEq_snoc_false {m : ℕ} (vars : Fin (m + 1) → ℕ) (b : Fin m → Bool) :
    BoolEquiv (BoolExpr.bitEq vars (Fin.snoc b false))
      (.mul (BoolExpr.bitEq (vars ∘ Fin.castSucc) b) (BoolExpr.var (vars (Fin.last m))).neg) := by
  apply complete
  intro env
  simp only [BoolExpr.eval_bitEq, BoolExpr.eval_mul, BoolExpr.eval_neg, BoolExpr.eval_var]
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
    Bool.not_eq_true']
  constructor
  · intro hall
    refine ⟨fun j => ?_, ?_⟩
    · simpa using hall j.castSucc
    · simpa using hall (Fin.last m)
  · rintro ⟨hhead, hlast⟩ i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hlast
    · simpa using hhead j

/-- Splitting `bitEq` at the last coordinate (`b_last = true`). -/
theorem bitEq_snoc_true {m : ℕ} (vars : Fin (m + 1) → ℕ) (b : Fin m → Bool) :
    BoolEquiv (BoolExpr.bitEq vars (Fin.snoc b true))
      (.mul (BoolExpr.bitEq (vars ∘ Fin.castSucc) b) (.var (vars (Fin.last m)))) := by
  apply complete
  intro env
  simp only [BoolExpr.eval_bitEq, BoolExpr.eval_mul, BoolExpr.eval_var]
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
  constructor
  · intro hall
    refine ⟨fun j => ?_, ?_⟩
    · simpa using hall j.castSucc
    · simpa using hall (Fin.last m)
  · rintro ⟨hhead, hlast⟩ i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hlast
    · simpa using hhead j

end BoolEquiv

end Papers.arxiv_2306_16369
