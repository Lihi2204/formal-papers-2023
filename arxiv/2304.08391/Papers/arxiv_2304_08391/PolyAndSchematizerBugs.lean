module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Carneiro, "Reimplementing Mizar in
   Rust", arXiv:2304.08391, https://arxiv.org/abs/2304.08391. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Papers.arxiv_2304_08391.Syntax

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Mizar Soundness Bugs: Exhibits 1 and 2 (Polynomial Overflow & Schematizer Negation)

This module formalizes Sections 5.1 and 5.2 of Mario Carneiro, *Reimplementing Mizar in Rust*
(`arXiv:2304.08391`, `main.tex:451-501`):

1. **Exhibit 1 — Polynomial arithmetic overflow (`main.tex:451-483`)**:
   - The `x-ordered` attribute (`x < a`) and 32-step repeated squaring sequence `x_k = x^(2^k)`
     proving `x_1 < x_32 * x_1` whenever `1 < x`.
   - Exact 32-bit signed integer (`Int32`) exponent arithmetic modeling Mizar's polynomial
     equalizer (`main.tex:478-480`), proving `e_30 = 2^30`, `e_31 = -2^31 = Int32.minValue`,
     `e_32 = 0`, and `e_32 + e_1 = e_1`, which forces the buggy equalizer to equate
     `x_32 * x_1 = x_1` (step **C**, `main.tex:467`) and derive `False`.
   - Soundness of unbounded multivariate polynomials (`MvPolynomial` and `AddMonoidAlgebra` over
     `ι →₀ ℤ`), which distinguish `x_32 * x_1` from `x_1`.
2. **Exhibit 2 — Negation in the schematizer (`main.tex:484-501`)**:
   - The valid scheme `Foo{P[set,set]} : P[1,1] implies P[1,1]`.
   - The buggy schematizer ignoring predicate polarity (`P := R` instead of `P := ±R`), which
     accepts `1 = 1 implies 1 <> 1` from `Foo` and derives `False`.
   - The repaired polarity-preserving schematizer, proved sound in general and shown to reject
     the exploit.

## Main definitions

- `Papers.arxiv_2304_08391.isOrdered`, `repeatedSquare`, `MonomialExpr`,
  `MonomialExpr.expInt32`, `MonomialExpr.toMvPoly`, `MonomialExpr.toLaurent`.
- `Papers.arxiv_2304_08391.SchemeFormula`, `buggySchematize`, `soundSchematize`,
  `schemeFoo`, `exhibit2Target`.

## Main results

- `Papers.arxiv_2304_08391.exhibit1_ordered_chain`: `1 < x → x_1 < x_32 * x_1`
  (`main.tex:457-482`).
- `Papers.arxiv_2304_08391.exhibit1_int32_overflow_milestones` and
  `exhibit1_buggyPolyEqualizer_unsound`: exact `Int32` overflow exploit deriving `False`
  (`main.tex:467-483`).
- `Papers.arxiv_2304_08391.exhibit1_mvPoly_sound` and `exhibit1_laurent_sound`: soundness of
  unbounded polynomial evaluation.
- `Papers.arxiv_2304_08391.exhibit2_buggySchematizer_unsound`: polarity-ignoring schematizer
  derives `False` from `Foo` (`main.tex:487-501`).
- `Papers.arxiv_2304_08391.exhibit2_soundSchematizer_sound` and
  `exhibit2_soundSchematizer_rejects`: soundness of polarity-preserving schematization.
-/

public section

namespace Papers.arxiv_2304_08391

universe u

/-! ### Exhibit 1: Polynomial arithmetic overflow (`main.tex:451-483`) -/

/-- The custom Mizar adjective `a is x-ordered`, defined as `x < a` (`main.tex:453`). -/
public def isOrdered (x a : ℕ) : Prop :=
  x < a

/-- Repeated squaring sequence `x₀ = x`, `x_{k+1} = x_k * x_k` (`main.tex:460-466`). -/
public def repeatedSquare (x : ℕ) : ℕ → ℕ
  | 0 => x
  | k + 1 => repeatedSquare x k * repeatedSquare x k

/-- Closed form of repeated squaring: `repeatedSquare x k = x ^ (2 ^ k)` (`main.tex:480`). -/
public theorem repeatedSquare_eq_pow (x k : ℕ) :
    repeatedSquare x k = x ^ (2 ^ k) := by
  induction k with
  | zero => simp [repeatedSquare]
  | succ m ih =>
    simp only [repeatedSquare, ih, pow_succ, mul_two, pow_add]

/-- Mizar library lemma `XREAL_1:155` (`main.tex:462`, `main.tex:472`):
`0 < a ∧ 1 < b → a < a * b`. -/
private theorem xreal1_155 {a b : ℕ} (ha : 0 < a) (hb : 1 < b) : a < a * b := by
  nlinarith

/-- Attribute inference propagation (`main.tex:482`): if `1 < x₁` and `x₁ < a`, then
`x₁ < a * a`. -/
public theorem isOrdered_mul_self {x₁ a : ℕ} (hx₁ : 1 < x₁) (ha : isOrdered x₁ a) :
    isOrdered x₁ (a * a) := by
  unfold isOrdered at ha ⊢
  have ha_pos : 0 < a := by omega
  have ha_gt1 : 1 < a := by omega
  exact lt_trans ha (xreal1_155 ha_pos ha_gt1)

/-- Full ordering chain of Exhibit 1 (`main.tex:457-482`):
starting from any `x` with `x is 1-ordered` (`1 < x`), we have:
1. `x₁ = x * x` is both `1-ordered` (`1 < x₁`) and `0-ordered` (`0 < x₁`),
2. every `x_k` for `k ≥ 2` is `x₁-ordered` (`x₁ < x_k`),
3. in particular `x₁ < x₃₂`, hence `x₁ < x₃₂ * x₁` (so `x₃₂ * x₁ ≠ x₁`). -/
public theorem exhibit1_ordered_chain {x : ℕ} (hx : isOrdered 1 x) :
    let x₁ := repeatedSquare x 1
    let x₃₂ := repeatedSquare x 32
    isOrdered 1 x₁ ∧ isOrdered 0 x₁ ∧
      (∀ k ≥ 2, isOrdered x₁ (repeatedSquare x k)) ∧
      x₁ < x₃₂ * x₁ := by
  intro x₁ x₃₂
  unfold isOrdered at hx
  have hx₁_gt1 : 1 < x₁ := by
    change 1 < x * x
    nlinarith
  have hx₁_pos : 0 < x₁ := by omega
  have hchain : ∀ k ≥ 2, isOrdered x₁ (repeatedSquare x k) := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction m with
    | zero =>
      change x₁ < x₁ * x₁
      exact xreal1_155 hx₁_pos hx₁_gt1
    | succ j ih =>
      have hprev : isOrdered x₁ (repeatedSquare x (2 + j)) := ih (by omega)
      change isOrdered x₁ (repeatedSquare x (2 + j) * repeatedSquare x (2 + j))
      exact isOrdered_mul_self hx₁_gt1 hprev
  have hx₃₂_ord : isOrdered x₁ x₃₂ := hchain 32 (by omega)
  have hx₃₂_gt1 : 1 < x₃₂ := lt_trans hx₁_gt1 hx₃₂_ord
  have hlt : x₁ < x₃₂ * x₁ := by
    rw [mul_comm]
    exact xreal1_155 hx₁_pos hx₃₂_gt1
  exact ⟨hx₁_gt1, hx₁_pos, hchain, hlt⟩

/-- Multiplicative monomial expression trees built from base variables, `1`, and multiplication
(`main.tex:478`). -/
public inductive MonomialExpr (ι : Type*) : Type _
  | one : MonomialExpr ι
  | var (i : ι) : MonomialExpr ι
  | mul (e₁ e₂ : MonomialExpr ι) : MonomialExpr ι
  deriving DecidableEq, Repr

/-- Repeated squaring expression `e₀ = e`, `e_{k+1} = e_k * e_k` (`main.tex:460-466`). -/
@[expose]
public def squareExpr {ι : Type*} (e : MonomialExpr ι) : ℕ → MonomialExpr ι
  | 0 => e
  | k + 1 => .mul (squareExpr e k) (squareExpr e k)

/-- Standard multiplicative evaluation of a `MonomialExpr` in any commutative monoid. -/
@[expose]
public def MonomialExpr.eval {ι R : Type*} [CommMonoid R] (v : ι → R) : MonomialExpr ι → R
  | .one => 1
  | .var i => v i
  | .mul e₁ e₂ => e₁.eval v * e₂.eval v

/-- Evaluating `squareExpr e k` in `ℕ` equals `repeatedSquare (e.eval v) k`. -/
public theorem eval_squareExpr_nat {ι : Type*} (v : ι → ℕ) (e : MonomialExpr ι) (k : ℕ) :
    (squareExpr e k).eval v = repeatedSquare (e.eval v) k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [squareExpr, MonomialExpr.eval, repeatedSquare, ih]

/-- Buggy Mizar polynomial equalizer exponent map (`main.tex:478`): represents monomial exponents
as unchecked signed 32-bit integers (`Int32`) wrapping modulo `2^32`. -/
@[expose]
public def MonomialExpr.expInt32 {ι : Type*} [DecidableEq ι] : MonomialExpr ι → ι → Int32
  | .one, _ => 0
  | .var i, j => if j = i then 1 else 0
  | .mul e₁ e₂, j => e₁.expInt32 j + e₂.expInt32 j

/-- True unbounded multivariate polynomial representation via Mathlib's `MvPolynomial ι ℕ`. -/
public noncomputable def MonomialExpr.toMvPoly {ι : Type*} :
    MonomialExpr ι → MvPolynomial ι ℕ
  | .one => 1
  | .var i => MvPolynomial.X i
  | .mul e₁ e₂ => e₁.toMvPoly * e₂.toMvPoly

/-- True unbounded integer-exponent vector `ι →₀ ℤ` for Laurent monomials
`∑ cᵢ ∏ x_{i,j}^{n_{i,j}}` (`main.tex:478`). -/
public noncomputable def MonomialExpr.expInt {ι : Type*} : MonomialExpr ι → (ι →₀ ℤ)
  | .one => 0
  | .var i => Finsupp.single i 1
  | .mul e₁ e₂ => e₁.expInt + e₂.expInt

/-- Embedding of `MonomialExpr` into Mathlib's Laurent polynomial algebra
`AddMonoidAlgebra R (ι →₀ ℤ)` (`main.tex:478`). -/
public noncomputable def MonomialExpr.toLaurent {ι R : Type*} [Semiring R]
    (e : MonomialExpr ι) : AddMonoidAlgebra R (ι →₀ ℤ) :=
  AddMonoidAlgebra.single e.expInt 1

/-- Linear-time signed 32-bit exponent recurrence `e₀ = 1`, `e_{k+1} = e_k + e_k` (`Int32`)
modeling repeated squaring in Mizar's polynomial equalizer (`main.tex:480`). -/
@[expose]
public def expInt32Rec : ℕ → Int32
  | 0 => 1
  | k + 1 => expInt32Rec k + expInt32Rec k

/-- Repeated squaring of variable `0` computes `expInt32Rec k` at variable `0` and `0` elsewhere. -/
public theorem expInt32_squareExpr_var0 (k : ℕ) (j : ℕ) :
    (squareExpr (.var (0 : ℕ)) k).expInt32 j = if j = 0 then expInt32Rec k else 0 := by
  induction k with
  | zero => simp [squareExpr, MonomialExpr.expInt32, expInt32Rec]
  | succ m ih =>
    simp only [squareExpr, MonomialExpr.expInt32, ih, expInt32Rec]
    split <;> simp

/-- Exact `Int32` exponent overflow milestones of Exhibit 1 (`main.tex:480`):
- `x₁` has exponent `2`,
- `x₃₀` has exponent `2^30 = 1073741824`,
- `x₃₁` overflows signed 32-bit range to `Int32.minValue = -2^31`,
- `x₃₂` overflows to `0`,
- `x₃₂ * x₁` has exponent `0 + 2 = 2`, colliding with `x₁` (key step **C**, `main.tex:467`)! -/
public theorem exhibit1_int32_overflow_milestones :
    let xExpr : MonomialExpr ℕ := .var 0
    let x₁Expr := squareExpr xExpr 1
    let x₃₀Expr := squareExpr xExpr 30
    let x₃₁Expr := squareExpr xExpr 31
    let x₃₂Expr := squareExpr xExpr 32
    x₁Expr.expInt32 0 = 2 ∧
      x₃₀Expr.expInt32 0 = 1073741824 ∧
      x₃₁Expr.expInt32 0 = Int32.minValue ∧
      x₃₂Expr.expInt32 0 = 0 ∧
      (MonomialExpr.mul x₃₂Expr x₁Expr).expInt32 = x₁Expr.expInt32 := by
  intro xExpr x₁Expr x₃₀Expr x₃₁Expr x₃₂Expr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [expInt32_squareExpr_var0]; decide
  · rw [expInt32_squareExpr_var0]; decide
  · rw [expInt32_squareExpr_var0]; decide
  · rw [expInt32_squareExpr_var0]; decide
  · funext j
    simp only [x₃₂Expr, x₁Expr, xExpr, MonomialExpr.expInt32, expInt32_squareExpr_var0]
    by_cases hj : j = 0
    · subst hj
      decide
    · simp [hj]

private theorem exhibit1_buggyPolyEqualizer_unsound_of_gt_one {x : ℕ} (hx : isOrdered 1 x) :
    ¬ (∀ e₁ e₂ : MonomialExpr ℕ, e₁.expInt32 = e₂.expInt32 →
        ∀ v : ℕ → ℕ, e₁.eval v = e₂.eval v) := by
  intro hbug
  let xExpr : MonomialExpr ℕ := .var 0
  let x₁Expr := squareExpr xExpr 1
  let x₃₂Expr := squareExpr xExpr 32
  have hcol : (MonomialExpr.mul x₃₂Expr x₁Expr).expInt32 = x₁Expr.expInt32 :=
    exhibit1_int32_overflow_milestones.2.2.2.2
  have hstepC : (MonomialExpr.mul x₃₂Expr x₁Expr).eval (fun _ ↦ x) =
      x₁Expr.eval (fun _ ↦ x) :=
    hbug _ _ hcol (fun _ ↦ x)
  have hord := (exhibit1_ordered_chain hx).2.2.2
  simp only [MonomialExpr.eval, x₃₂Expr, x₁Expr, eval_squareExpr_nat, xExpr] at hstepC
  exact (ne_of_lt hord) hstepC.symm

/-- **Exhibit 1 soundness bug (`main.tex:451-483`)**:
assuming Mizar's unchecked `Int32`-exponent polynomial equality rule
(`e₁.expInt32 = e₂.expInt32 → e₁.eval v = e₂.eval v`) derives `False`. -/
public theorem exhibit1_buggyPolyEqualizer_unsound :
    ¬ (∀ e₁ e₂ : MonomialExpr ℕ, e₁.expInt32 = e₂.expInt32 →
        ∀ v : ℕ → ℕ, e₁.eval v = e₂.eval v) :=
  exhibit1_buggyPolyEqualizer_unsound_of_gt_one (x := 2) (by unfold isOrdered; omega)

/-- Soundness of the repaired unbounded polynomial equalizer (`MvPolynomial ι ℕ`):
evaluation of `e.toMvPoly` in any commutative semiring `R` equals `e.eval v`. -/
public theorem eval_toMvPoly {ι R : Type*} [CommSemiring R] (v : ι → R) (e : MonomialExpr ι) :
    MvPolynomial.eval₂ (Nat.castRingHom R) v e.toMvPoly = e.eval v := by
  induction e with
  | one => simp [MonomialExpr.toMvPoly, MonomialExpr.eval]
  | var i => simp [MonomialExpr.toMvPoly, MonomialExpr.eval]
  | mul e₁ e₂ ih1 ih2 =>
    simp [MonomialExpr.toMvPoly, MonomialExpr.eval, ih1, ih2]

/-- Soundness of unbounded `MvPolynomial` equality: equal polynomials evaluate identically under
every valuation `v`. -/
public theorem exhibit1_mvPoly_sound {ι R : Type*} [CommSemiring R]
    {e₁ e₂ : MonomialExpr ι} (heq : e₁.toMvPoly = e₂.toMvPoly) (v : ι → R) :
    e₁.eval v = e₂.eval v := by
  rw [← eval_toMvPoly v e₁, ← eval_toMvPoly v e₂, heq]

/-- Soundness of unbounded Laurent polynomial (`AddMonoidAlgebra R (ι →₀ ℤ)`) equality on
unit-valued variables: equal Laurent monomials have identical integer exponent vectors and
evaluate identically under every unit valuation. -/
public theorem exhibit1_laurent_sound {ι R : Type*} [CommRing R] [Nontrivial R]
    {e₁ e₂ : MonomialExpr ι}
    (heq : (e₁.toLaurent : AddMonoidAlgebra R (ι →₀ ℤ)) = e₂.toLaurent)
    (v : ι → Rˣ) :
    e₁.eval (fun i ↦ (v i : R)) = e₂.eval (fun i ↦ (v i : R)) := by
  classical
  have hexp : e₁.expInt = e₂.expInt := by
    by_contra hne
    have hcoeff := congrArg (fun p : AddMonoidAlgebra R (ι →₀ ℤ) ↦ p.coeff e₁.expInt) heq
    simp only [MonomialExpr.toLaurent, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      Ne.symm hne, ↓reduceIte] at hcoeff
    exact one_ne_zero hcoeff
  have heval : ∀ e : MonomialExpr ι,
      e.eval (fun i ↦ (v i : R)) = (Finsupp.prod e.expInt (fun i k ↦ v i ^ k) : Rˣ) := by
    intro e
    induction e with
    | one =>
      simp [MonomialExpr.eval, MonomialExpr.expInt]
    | var i =>
      simp [MonomialExpr.eval, MonomialExpr.expInt]
    | mul a b iha ihb =>
      simp only [MonomialExpr.eval, MonomialExpr.expInt, iha, ihb, ← Units.val_mul]
      congr 1
      rw [Finsupp.prod_add_index (fun _ _ ↦ zpow_zero _) (fun _ _ _ _ ↦ zpow_add _ _ _)]
  rw [heval e₁, heval e₂, hexp]

private theorem exhibit1_toMvPoly_ne_of_gt_one {x : ℕ} (hx : isOrdered 1 x) :
    let xExpr : MonomialExpr ℕ := .var 0
    (MonomialExpr.mul (squareExpr xExpr 32) (squareExpr xExpr 1)).toMvPoly ≠
      (squareExpr xExpr 1).toMvPoly := by
  intro xExpr heq
  have hval := exhibit1_mvPoly_sound heq (fun _ : ℕ ↦ x)
  have hord := (exhibit1_ordered_chain hx).2.2.2
  simp only [MonomialExpr.eval, eval_squareExpr_nat, xExpr] at hval
  exact (ne_of_lt hord) hval.symm

/-- In unbounded `ℤ`-exponent arithmetic, `x₃₂ * x₁` has exponent `2^32 + 2 ≠ 2`, so the
repaired equalizer rejects step **C** (`main.tex:480`). -/
public theorem exhibit1_unbounded_separates :
    let xExpr : MonomialExpr ℕ := .var 0
    (MonomialExpr.mul (squareExpr xExpr 32) (squareExpr xExpr 1)).expInt 0 = 2 ^ 32 + 2 ∧
      (squareExpr xExpr 1).expInt 0 = 2 ∧
      (MonomialExpr.mul (squareExpr xExpr 32) (squareExpr xExpr 1)).toMvPoly ≠
        (squareExpr xExpr 1).toMvPoly := by
  intro xExpr
  have hexp : ∀ k, (squareExpr xExpr k).expInt 0 = 2 ^ k := by
    intro k
    induction k with
    | zero => simp [squareExpr, xExpr, MonomialExpr.expInt]
    | succ m ih =>
      simp only [squareExpr, MonomialExpr.expInt, Finsupp.add_apply, ih, pow_succ]
      omega
  refine ⟨?_, ?_, exhibit1_toMvPoly_ne_of_gt_one (x := 2) (by unfold isOrdered; omega)⟩
  · simp [MonomialExpr.expInt, hexp]
  · simp [hexp]

/-! ### Exhibit 2: Negation in the schematizer (`main.tex:484-501`) -/

/-- Scheme formulas with signed scheme predicate atoms `±P(t₁, ..., tₙ)`, implication, and
conjunction (`main.tex:484-501`). -/
public inductive SchemeFormula : Type
  | schemePred (positive : Bool) (pid : ℕ) (args : List Term) : SchemeFormula
  | imp (lhs rhs : SchemeFormula) : SchemeFormula
  | and (lhs rhs : SchemeFormula) : SchemeFormula

/-- Evaluate a `SchemeFormula` in `CoreModel U` given an interpretation `σ` for scheme
predicates. -/
public noncomputable def evalSchemeFormula {U : Type u} (M : CoreModel U) (ρ : Env U)
    (σ : ℕ → List U → Prop) : SchemeFormula → Prop
  | .schemePred true pid args => σ pid (evalTerms M ρ args)
  | .schemePred false pid args => ¬ σ pid (evalTerms M ρ args)
  | .imp a b => evalSchemeFormula M ρ σ a → evalSchemeFormula M ρ σ b
  | .and a b => evalSchemeFormula M ρ σ a ∧ evalSchemeFormula M ρ σ b

/-- Extract a signed regular predicate `(polarity, R, args)` from a target core `Formula`
(`main.tex:500`). -/
@[expose]
public def asSignedRegularPred : Formula → Option (Bool × ℕ × List Term)
  | .pred .regular rid args => some (true, rid, args)
  | .neg (.pred .regular rid args) => some (false, rid, args)
  | _ => none

/-- Extract the two sides of a desugared implication `mkImp A B = ¬(A ∧ ¬B)` (`main.tex:271`). -/
@[expose]
public def asDesugaredImp : Formula → Option (Formula × Formula)
  | .neg (.conj [a, b]) => some (a, mkNeg b)
  | _ => none

/-- Buggy Mizar schematizer matcher (`main.tex:500`): when matching `P(t⃗)` against `±R(t⃗')`,
assigns `P := R` and **ignores the polarity `±`**! -/
public noncomputable def buggyMatch (assign : ℕ → Option ℕ) :
    SchemeFormula → Formula → Option (ℕ → Option ℕ)
  | .schemePred _ pid sArgs, target => by
    classical
    exact match asSignedRegularPred target with
      | some (_, rid, tArgs) =>
        if sArgs = tArgs then
          match assign pid with
          | none => some (fun j ↦ if j = pid then some rid else assign j)
          | some rid' => if rid' = rid then some assign else none
        else none
      | none => none
  | .imp a b, target =>
    match asDesugaredImp target with
    | some (ta, tb) =>
      match buggyMatch assign a ta with
      | some assign' => buggyMatch assign' b tb
      | none => none
    | none => none
  | .and a b, .conj [ta, tb] =>
    match buggyMatch assign a ta with
    | some assign' => buggyMatch assign' b tb
    | none => none
  | .and _ _, _ => none

/-- Repaired polarity-aware schematizer matcher (`main.tex:500`): when matching `±₁ P(t⃗)` against
`±₂ R(t⃗')`, records `P := (±₁ == ±₂, R)` and enforces consistent polarity on every occurrence of
`P`. -/
public noncomputable def soundMatch (assign : ℕ → Option (Bool × ℕ)) :
    SchemeFormula → Formula → Option (ℕ → Option (Bool × ℕ))
  | .schemePred spos pid sArgs, target => by
    classical
    exact match asSignedRegularPred target with
      | some (tpos, rid, tArgs) =>
        if sArgs = tArgs then
          let pol := (spos == tpos)
          match assign pid with
          | none => some (fun j ↦ if j = pid then some (pol, rid) else assign j)
          | some (pol', rid') => if pol' = pol ∧ rid' = rid then some assign else none
        else none
      | none => none
  | .imp a b, target =>
    match asDesugaredImp target with
    | some (ta, tb) =>
      match soundMatch assign a ta with
      | some assign' => soundMatch assign' b tb
      | none => none
    | none => none
  | .and a b, .conj [ta, tb] =>
    match soundMatch assign a ta with
    | some assign' => soundMatch assign' b tb
    | none => none
  | .and _ _, _ => none

/-- The scheme `Foo{P[set,set]} : P[1,1] implies P[1,1]` from Exhibit 2 (`main.tex:490`). -/
@[expose]
public def schemeFoo : SchemeFormula :=
  .imp (.schemePred true 0 [.numeral 1, .numeral 1])
    (.schemePred true 0 [.numeral 1, .numeral 1])

/-- The target formula `1 = 1 implies 1 <> 1` from Exhibit 2 (`main.tex:495`), where predicate
`0` denotes equality `=`. -/
@[expose]
public def exhibit2Target : Formula :=
  mkImp (.pred .regular 0 [.numeral 1, .numeral 1])
    (.neg (.pred .regular 0 [.numeral 1, .numeral 1]))

/-- Scheme `Foo` is universally valid for every model, environment, and predicate interpretation
(`main.tex:490-491`). -/
public theorem schemeFoo_valid {U : Type u} (M : CoreModel U) (ρ : Env U)
    (σ : ℕ → List U → Prop) :
    evalSchemeFormula M ρ σ schemeFoo := by
  intro h
  exact h

/-- The buggy schematizer accepts `1 = 1 implies 1 <> 1` as an instance of `Foo`
(`main.tex:495`, `main.tex:500`). -/
public theorem buggyMatch_accepts_exhibit2 :
    (buggyMatch (fun _ ↦ none) schemeFoo exhibit2Target).isSome = true := by
  rw [exhibit2Target, mkImp_pred_neg_pred]
  simp [buggyMatch, schemeFoo, asDesugaredImp, asSignedRegularPred]

/-- **Exhibit 2 soundness bug (`main.tex:484-501`)**:
assuming the buggy polarity-ignoring schematizer rule derives `False` in `zfCoreModel`
(via `Foo` instantiating to `1 = 1 implies 1 <> 1` together with `1 = 1`). -/
public theorem exhibit2_buggySchematizer_unsound :
    ¬ (∀ (ψ : SchemeFormula) (φ : Formula),
        (∀ σ, evalSchemeFormula zfCoreModel zfEmptyEnv σ ψ) →
        (buggyMatch (fun _ ↦ none) ψ φ).isSome = true →
        evalFormula zfCoreModel zfEmptyEnv φ) := by
  intro hbug
  have himp : evalFormula zfCoreModel zfEmptyEnv exhibit2Target :=
    hbug schemeFoo exhibit2Target (schemeFoo_valid zfCoreModel zfEmptyEnv)
      buggyMatch_accepts_exhibit2
  rw [exhibit2Target, evalFormula_mkImp] at himp
  have heq : evalFormula zfCoreModel zfEmptyEnv (.pred .regular 0 [.numeral 1, .numeral 1]) := by
    simp
  have hne := himp heq
  rw [evalFormula_neg] at hne
  exact hne heq

/-- Partial assignment extension relation: `a₂` agrees with `a₁` everywhere `a₁` is defined. -/
private def AssignExtends (a₁ a₂ : ℕ → Option (Bool × ℕ)) : Prop :=
  ∀ pid v, a₁ pid = some v → a₂ pid = some v

private theorem assignExtends_refl (a : ℕ → Option (Bool × ℕ)) : AssignExtends a a :=
  fun _ _ h ↦ h

private theorem assignExtends_trans {a₁ a₂ a₃ : ℕ → Option (Bool × ℕ)}
    (h12 : AssignExtends a₁ a₂) (h23 : AssignExtends a₂ a₃) : AssignExtends a₁ a₃ :=
  fun pid v h ↦ h23 pid v (h12 pid v h)

/-- Convert a sound schematizer assignment into a predicate interpretation in `CoreModel U`. -/
private def interpOfSoundAssign {U : Type u} (M : CoreModel U)
    (a : ℕ → Option (Bool × ℕ)) : ℕ → List U → Prop :=
  fun pid args ↦
    match a pid with
    | some (true, rid) => M.predInterp .regular rid args
    | some (false, rid) => ¬ M.predInterp .regular rid args
    | none => False

private theorem soundMatch_extends_and_equiv {U : Type u} (M : CoreModel U) (ρ : Env U) :
    ∀ (ψ : SchemeFormula) (φ : Formula) (a₀ a₁ : ℕ → Option (Bool × ℕ)),
      soundMatch a₀ ψ φ = some a₁ →
      AssignExtends a₀ a₁ ∧
        ∀ a₂, AssignExtends a₁ a₂ →
          (evalSchemeFormula M ρ (interpOfSoundAssign M a₂) ψ ↔ evalFormula M ρ φ)
  | .schemePred spos pid sArgs, φ, a₀, a₁, hmatch => by
    unfold soundMatch at hmatch
    cases hpred : asSignedRegularPred φ with
    | none => simp [hpred] at hmatch
    | some val =>
      rcases val with ⟨tpos, rid, tArgs⟩
      simp only [hpred] at hmatch
      by_cases hargs : sArgs = tArgs
      · subst hargs
        simp only [ite_true] at hmatch
        cases ha0 : a₀ pid with
        | none =>
          simp only [ha0, Option.some.injEq] at hmatch
          subst hmatch
          refine ⟨?_, ?_⟩
          · intro j v hj
            by_cases hjp : j = pid
            · subst hjp
              simp [ha0] at hj
            · simp [hjp, hj]
          · intro a₂ hext
            have hpid : a₂ pid = some (spos == tpos, rid) := by
              apply hext
              simp
            cases φ with
            | pred k r ts =>
              cases k with
              | scheme => simp [asSignedRegularPred] at hpred
              | regular =>
                simp only [asSignedRegularPred, Option.some.injEq, Prod.mk.injEq] at hpred
                rcases hpred with ⟨rfl, rfl, rfl⟩
                cases spos <;> simp [evalSchemeFormula, interpOfSoundAssign, hpid]
            | neg inner =>
              cases inner with
              | pred k r ts =>
                cases k with
                | scheme => simp [asSignedRegularPred] at hpred
                | regular =>
                  simp only [asSignedRegularPred, Option.some.injEq, Prod.mk.injEq] at hpred
                  rcases hpred with ⟨rfl, rfl, rfl⟩
                  cases spos <;> simp [evalSchemeFormula, interpOfSoundAssign, hpid]
              | top | neg _ | conj _ | flexConj _ _ _ | forall_ _ _ | privPred _ _ _
                | isAttr _ _ | qual _ _ => simp [asSignedRegularPred] at hpred
            | top | conj _ | flexConj _ _ _ | forall_ _ _ | privPred _ _ _
              | isAttr _ _ | qual _ _ => simp [asSignedRegularPred] at hpred
        | some p =>
          rcases p with ⟨pol', rid'⟩
          simp only [ha0] at hmatch
          split at hmatch
          · rename_i hcond
            rcases hcond with ⟨rfl, rfl⟩
            simp only [Option.some.injEq] at hmatch
            subst hmatch
            refine ⟨assignExtends_refl a₀, ?_⟩
            intro a₂ hext
            have hpid : a₂ pid = some (spos == tpos, rid') := hext pid _ ha0
            cases φ with
            | pred k r ts =>
              cases k with
              | scheme => simp [asSignedRegularPred] at hpred
              | regular =>
                simp only [asSignedRegularPred, Option.some.injEq, Prod.mk.injEq] at hpred
                rcases hpred with ⟨rfl, rfl, rfl⟩
                cases spos <;> simp [evalSchemeFormula, interpOfSoundAssign, hpid]
            | neg inner =>
              cases inner with
              | pred k r ts =>
                cases k with
                | scheme => simp [asSignedRegularPred] at hpred
                | regular =>
                  simp only [asSignedRegularPred, Option.some.injEq, Prod.mk.injEq] at hpred
                  rcases hpred with ⟨rfl, rfl, rfl⟩
                  cases spos <;> simp [evalSchemeFormula, interpOfSoundAssign, hpid]
              | top | neg _ | conj _ | flexConj _ _ _ | forall_ _ _ | privPred _ _ _
                | isAttr _ _ | qual _ _ => simp [asSignedRegularPred] at hpred
            | top | conj _ | flexConj _ _ _ | forall_ _ _ | privPred _ _ _
              | isAttr _ _ | qual _ _ => simp [asSignedRegularPred] at hpred
          · simp at hmatch
      · simp [hargs] at hmatch
  | .imp a b, φ, a₀, a₁, hmatch => by
    unfold soundMatch at hmatch
    cases himp : asDesugaredImp φ with
    | none => simp [himp] at hmatch
    | some pair =>
      rcases pair with ⟨ta, tb⟩
      simp only [himp] at hmatch
      cases hm1 : soundMatch a₀ a ta with
      | none => simp [hm1] at hmatch
      | some a_mid =>
        simp only [hm1] at hmatch
        obtain ⟨hext1, heq1⟩ := soundMatch_extends_and_equiv M ρ a ta a₀ a_mid hm1
        obtain ⟨hext2, heq2⟩ := soundMatch_extends_and_equiv M ρ b tb a_mid a₁ hmatch
        refine ⟨assignExtends_trans hext1 hext2, ?_⟩
        intro a₂ hext
        have hφ : evalFormula M ρ φ ↔ (evalFormula M ρ ta → evalFormula M ρ tb) := by
          cases φ with
          | neg inner =>
            cases inner with
            | conj cs =>
              match cs with
              | [x, y] =>
                simp only [asDesugaredImp, Option.some.injEq, Prod.mk.injEq] at himp
                rcases himp with ⟨rfl, rfl⟩
                simp only [evalFormula_neg, evalFormula_conj, evalFormulas_cons, evalFormulas_nil,
                  and_true, evalFormula_mkNeg]
                tauto
              | [] | [_] | _ :: _ :: _ :: _ => simp [asDesugaredImp] at himp
            | top | neg _ | flexConj _ _ _ | forall_ _ _ | pred _ _ _ | privPred _ _ _
              | isAttr _ _ | qual _ _ => simp [asDesugaredImp] at himp
          | top | conj _ | flexConj _ _ _ | forall_ _ _ | pred _ _ _ | privPred _ _ _
            | isAttr _ _ | qual _ _ => simp [asDesugaredImp] at himp
        rw [hφ, evalSchemeFormula]
        exact imp_congr (heq1 a₂ (assignExtends_trans hext2 hext)) (heq2 a₂ hext)
  | .and a b, φ, a₀, a₁, hmatch => by
    cases φ with
    | conj cs =>
      match cs with
      | [ta, tb] =>
        unfold soundMatch at hmatch
        cases hm1 : soundMatch a₀ a ta with
        | none => simp [hm1] at hmatch
        | some a_mid =>
          simp only [hm1] at hmatch
          obtain ⟨hext1, heq1⟩ := soundMatch_extends_and_equiv M ρ a ta a₀ a_mid hm1
          obtain ⟨hext2, heq2⟩ := soundMatch_extends_and_equiv M ρ b tb a_mid a₁ hmatch
          refine ⟨assignExtends_trans hext1 hext2, ?_⟩
          intro a₂ hext
          simp only [evalSchemeFormula, evalFormula_conj, evalFormulas_cons, evalFormulas_nil,
            and_true]
          exact and_congr (heq1 a₂ (assignExtends_trans hext2 hext)) (heq2 a₂ hext)
      | [] | [_] | _ :: _ :: _ :: _ => simp [soundMatch] at hmatch
    | top | neg _ | flexConj _ _ _ | forall_ _ _ | pred _ _ _ | privPred _ _ _
      | isAttr _ _ | qual _ _ => simp [soundMatch] at hmatch

/-- **Soundness of the repaired polarity-aware schematizer (`main.tex:500`)**:
for any scheme `ψ` valid under all predicate interpretations and any target formula `φ` accepted
by `soundMatch`, `φ` holds in every model `M` and environment `ρ`. -/
public theorem exhibit2_soundSchematizer_sound {U : Type u} (M : CoreModel U) (ρ : Env U)
    {ψ : SchemeFormula} {φ : Formula} {assign : ℕ → Option (Bool × ℕ)}
    (hvalid : ∀ σ, evalSchemeFormula M ρ σ ψ)
    (hmatch : soundMatch (fun _ ↦ none) ψ φ = some assign) :
    evalFormula M ρ φ := by
  have ⟨_, heq⟩ := soundMatch_extends_and_equiv M ρ ψ φ (fun _ ↦ none) assign hmatch
  exact (heq assign (assignExtends_refl assign)).mp (hvalid (interpOfSoundAssign M assign))

/-- The repaired polarity-aware schematizer rejects Exhibit 2 (`1 = 1 implies 1 <> 1` from `Foo`)
(`main.tex:500`). -/
public theorem exhibit2_soundSchematizer_rejects :
    soundMatch (fun _ ↦ none) schemeFoo exhibit2Target = none := by
  rw [exhibit2Target, mkImp_pred_neg_pred]
  simp [soundMatch, schemeFoo, asDesugaredImp, asSignedRegularPred]

end Papers.arxiv_2304_08391
