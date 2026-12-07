module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Carneiro, "Reimplementing Mizar in
   Rust", arXiv:2304.08391v1, https://arxiv.org/abs/2304.08391. Original paper copyright (c) 2023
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
(`arXiv:2304.08391v1`, `main.tex:451-501`):

1. **Exhibit 1 — Polynomial arithmetic overflow (`main.tex:451-483`)**:
   - The `x-ordered` chain `1 < x → x_1 < x_32 * x_1` (`exhibit1_ordered_chain`).
   - Exact `Int32` exponent overflow (`e_30 = 2^30`, `e_31 = -2^31`, `e_32 = 0`,
     `e_32 + e_1 = e_1`), forcing both `MonomialExpr.expInt32` and the nonzero-exponent
     factor-list equalizer `buggyPoly` (`x₃₂ ≠ 1` yet `x₃₂ * x₁ = x₁`, `main.tex:480`) to derive
     `False` (`exhibit1_buggyPolyEqualizer_unsound`, `exhibit1_buggyFullPolyEqualizer_unsound`).
   - Soundness and separation for unbounded `MvPolynomial` and Laurent polynomial
     (`AddMonoidAlgebra ℤ (ι →₀ ℤ)`) semantics (`exhibit1_mvPoly_sound`, `exhibit1_laurent_sound`,
     `exhibit1_laurentPoly_sound`, `exhibit1_laurentPoly_separates`).
2. **Exhibit 2 — Negation in the schematizer (`main.tex:484-501`)**:
   - Valid scheme `Foo{P[set,set]} : P[1,1] implies P[1,1]`, polarity-ignoring matcher
     deriving `False` (`exhibit2_buggySchematizer_unsound`), and repaired polarity-preserving
     matcher proved sound for `SchemeFormula` (`exhibit2_soundSchematizer_sound`).
   - See `Papers/arxiv_2304_08391/CoreSchematizer.lean` for the extension to the full core
     `Syntax.Formula` and `Syntax.Term` grammar (`buggyMatchFormula`, `soundMatchFormula`).

## Main definitions & results

- `Papers.arxiv_2304_08391`: `isOrdered`, `repeatedSquare`, `MonomialExpr`, `PolyExpr`,
  `BuggyPoly`, `buggyPoly`, `SchemeFormula`, `buggyMatch`, `soundMatch`.
- `Papers.arxiv_2304_08391`: `exhibit1_ordered_chain`, `exhibit1_int32_overflow_milestones`,
  `exhibit1_buggyPolyEqualizer_unsound`, `exhibit1_buggyFullPolyEqualizer_unsound`,
  `exhibit1_laurentPoly_sound`, `exhibit1_laurentPoly_separates`,
  `exhibit2_buggySchematizer_unsound`, `exhibit2_soundSchematizer_sound`,
  `exhibit2_soundSchematizer_rejects`.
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
      (∀ k ≥ 2, isOrdered x₁ (repeatedSquare x k)) ∧ x₁ < x₃₂ * x₁ := by
  intro x₁ x₃₂; unfold isOrdered at hx
  have hx₁_gt1 : 1 < x₁ := by change 1 < x * x; nlinarith
  have hx₁_pos : 0 < x₁ := by omega
  have hchain : ∀ k ≥ 2, isOrdered x₁ (repeatedSquare x k) := by
    intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction m with
    | zero => change x₁ < x₁ * x₁; exact xreal1_155 hx₁_pos hx₁_gt1
    | succ j ih => exact isOrdered_mul_self hx₁_gt1 (ih (by omega))
  exact ⟨hx₁_gt1, hx₁_pos, hchain, by
    rw [mul_comm]; exact xreal1_155 hx₁_pos (lt_trans hx₁_gt1 (hchain 32 (by omega)))⟩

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
  | 0 => e | k + 1 => .mul (squareExpr e k) (squareExpr e k)

/-- Standard multiplicative evaluation of a `MonomialExpr` in any commutative monoid. -/
@[expose]
public def MonomialExpr.eval {ι R : Type*} [CommMonoid R] (v : ι → R) : MonomialExpr ι → R
  | .one => 1 | .var i => v i | .mul e₁ e₂ => e₁.eval v * e₂.eval v

/-- Evaluating `squareExpr e k` in `ℕ` equals `repeatedSquare (e.eval v) k`. -/
public theorem eval_squareExpr_nat {ι : Type*} (v : ι → ℕ) (e : MonomialExpr ι) (k : ℕ) :
    (squareExpr e k).eval v = repeatedSquare (e.eval v) k := by
  induction k with
  | zero => rfl
  | succ _ ih => simp only [squareExpr, MonomialExpr.eval, repeatedSquare, ih]

/-- Buggy Mizar polynomial equalizer exponent map (`main.tex:478`): signed 32-bit exponents
wrapping modulo `2^32`. -/
@[expose]
public def MonomialExpr.expInt32 {ι : Type*} [DecidableEq ι] : MonomialExpr ι → ι → Int32
  | .one, _ => 0
  | .var i, j => if j = i then 1 else 0
  | .mul e₁ e₂, j => e₁.expInt32 j + e₂.expInt32 j

/-- True unbounded multivariate polynomial representation via Mathlib's `MvPolynomial ι ℕ`. -/
public noncomputable def MonomialExpr.toMvPoly {ι : Type*} :
    MonomialExpr ι → MvPolynomial ι ℕ
  | .one => 1 | .var i => MvPolynomial.X i | .mul e₁ e₂ => e₁.toMvPoly * e₂.toMvPoly

/-- True unbounded integer-exponent vector `ι →₀ ℤ` for Laurent monomials (`main.tex:478`). -/
public noncomputable def MonomialExpr.expInt {ι : Type*} : MonomialExpr ι → (ι →₀ ℤ)
  | .one => 0 | .var i => Finsupp.single i 1 | .mul e₁ e₂ => e₁.expInt + e₂.expInt

/-- Embedding of `MonomialExpr` into Mathlib's `AddMonoidAlgebra R (ι →₀ ℤ)` (`main.tex:478`). -/
public noncomputable def MonomialExpr.toLaurent {ι R : Type*} [Semiring R]
    (e : MonomialExpr ι) : AddMonoidAlgebra R (ι →₀ ℤ) :=
  AddMonoidAlgebra.single e.expInt 1

/-- Signed 32-bit exponent recurrence `e₀ = 1`, `e_{k+1} = e_k + e_k` (`Int32`) (`main.tex:480`). -/
@[expose]
public def expInt32Rec : ℕ → Int32
  | 0 => 1 | k + 1 => expInt32Rec k + expInt32Rec k

/-- Repeated squaring of variable `0` computes `expInt32Rec k` at variable `0` and `0` elsewhere. -/
public theorem expInt32_squareExpr_var0 (k : ℕ) (j : ℕ) :
    (squareExpr (.var (0 : ℕ)) k).expInt32 j = if j = 0 then expInt32Rec k else 0 := by
  induction k with
  | zero => simp [squareExpr, MonomialExpr.expInt32, expInt32Rec]
  | succ _ ih => simp only [squareExpr, MonomialExpr.expInt32, ih, expInt32Rec]; split <;> simp

/-- Exact `Int32` exponent overflow milestones of Exhibit 1 (`main.tex:467, 480`). -/
public theorem exhibit1_int32_overflow_milestones :
    let xExpr : MonomialExpr ℕ := .var 0
    let x₁Expr := squareExpr xExpr 1
    let x₃₀Expr := squareExpr xExpr 30
    let x₃₁Expr := squareExpr xExpr 31
    let x₃₂Expr := squareExpr xExpr 32
    x₁Expr.expInt32 0 = 2 ∧ x₃₀Expr.expInt32 0 = 1073741824 ∧
      x₃₁Expr.expInt32 0 = Int32.minValue ∧ x₃₂Expr.expInt32 0 = 0 ∧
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
    · subst hj; decide
    · simp [hj]

private theorem exhibit1_buggyPolyEqualizer_unsound_of_gt_one {x : ℕ} (hx : isOrdered 1 x) :
    ¬ (∀ e₁ e₂ : MonomialExpr ℕ, e₁.expInt32 = e₂.expInt32 →
        ∀ v : ℕ → ℕ, e₁.eval v = e₂.eval v) := by
  intro hbug
  let xExpr : MonomialExpr ℕ := .var 0
  have hstepC := hbug (MonomialExpr.mul (squareExpr xExpr 32) (squareExpr xExpr 1))
    (squareExpr xExpr 1) exhibit1_int32_overflow_milestones.2.2.2.2 (fun _ ↦ x)
  simp only [MonomialExpr.eval, eval_squareExpr_nat, xExpr] at hstepC
  exact (ne_of_lt (exhibit1_ordered_chain hx).2.2.2) hstepC.symm

/-- **Exhibit 1 soundness bug (`main.tex:451-483`)**:
assuming Mizar's unchecked `Int32`-exponent polynomial equality rule derives `False`. -/
public theorem exhibit1_buggyPolyEqualizer_unsound :
    ¬ (∀ e₁ e₂ : MonomialExpr ℕ, e₁.expInt32 = e₂.expInt32 →
        ∀ v : ℕ → ℕ, e₁.eval v = e₂.eval v) :=
  exhibit1_buggyPolyEqualizer_unsound_of_gt_one (x := 2) (by unfold isOrdered; omega)

/-- Soundness of the repaired unbounded polynomial equalizer (`MvPolynomial ι ℕ`). -/
public theorem eval_toMvPoly {ι R : Type*} [CommSemiring R] (v : ι → R) (e : MonomialExpr ι) :
    MvPolynomial.eval₂ (Nat.castRingHom R) v e.toMvPoly = e.eval v := by
  induction e with
  | one | var _ => simp [MonomialExpr.toMvPoly, MonomialExpr.eval]
  | mul _ _ ih1 ih2 => simp [MonomialExpr.toMvPoly, MonomialExpr.eval, ih1, ih2]

/-- Soundness of unbounded `MvPolynomial` equality. -/
public theorem exhibit1_mvPoly_sound {ι R : Type*} [CommSemiring R]
    {e₁ e₂ : MonomialExpr ι} (heq : e₁.toMvPoly = e₂.toMvPoly) (v : ι → R) :
    e₁.eval v = e₂.eval v := by
  rw [← eval_toMvPoly v e₁, ← eval_toMvPoly v e₂, heq]

/-- Soundness of unbounded Laurent polynomial (`AddMonoidAlgebra R (ι →₀ ℤ)`) equality on
unit-valued variables. -/
public theorem exhibit1_laurent_sound {ι R : Type*} [CommRing R] [Nontrivial R]
    {e₁ e₂ : MonomialExpr ι}
    (heq : (e₁.toLaurent : AddMonoidAlgebra R (ι →₀ ℤ)) = e₂.toLaurent)
    (v : ι → Rˣ) : e₁.eval (fun i ↦ (v i : R)) = e₂.eval (fun i ↦ (v i : R)) := by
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
    | one | var _ => simp [MonomialExpr.eval, MonomialExpr.expInt]
    | mul _ _ iha ihb =>
      simp only [MonomialExpr.eval, MonomialExpr.expInt, iha, ihb, ← Units.val_mul]
      congr 1; rw [Finsupp.prod_add_index (fun _ _ ↦ zpow_zero _) (fun _ _ _ _ ↦ zpow_add _ _ _)]
  rw [heval e₁, heval e₂, hexp]

private theorem exhibit1_toMvPoly_ne_of_gt_one {x : ℕ} (hx : isOrdered 1 x) :
    let xExpr : MonomialExpr ℕ := .var 0
    (MonomialExpr.mul (squareExpr xExpr 32) (squareExpr xExpr 1)).toMvPoly ≠
      (squareExpr xExpr 1).toMvPoly := by
  intro xExpr heq
  have hval := exhibit1_mvPoly_sound heq (fun _ : ℕ ↦ x)
  simp only [MonomialExpr.eval, eval_squareExpr_nat, xExpr] at hval
  exact (ne_of_lt (exhibit1_ordered_chain hx).2.2.2) hval.symm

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
    | succ _ ih =>
      simp only [squareExpr, MonomialExpr.expInt, Finsupp.add_apply, ih, pow_succ]; omega
  refine ⟨by simp [MonomialExpr.expInt, hexp], by simp [hexp],
    exhibit1_toMvPoly_ne_of_gt_one (x := 2) (by unfold isOrdered; omega)⟩

/-- Full multivariate polynomial expressions over variables `ι` with integer constants, addition,
negation, and multiplication, modeling Mizar's `∑ᵢ cᵢ ∏ⱼ x_{i,j}^{n_{i,j}}`
(`main.tex:478`). -/
public inductive PolyExpr (ι : Type*) : Type _
  | const (c : ℤ) : PolyExpr ι | var (i : ι) : PolyExpr ι
  | add (p₁ p₂ : PolyExpr ι) : PolyExpr ι | neg (p : PolyExpr ι) : PolyExpr ι
  | mul (p₁ p₂ : PolyExpr ι) : PolyExpr ι
  deriving DecidableEq, Repr

/-- Repeated squaring for `PolyExpr` (`p₀ = p`, `p_{k+1} = p_k * p_k`). -/
@[expose] public def squarePolyExpr {ι : Type*} (p : PolyExpr ι) : ℕ → PolyExpr ι
  | 0 => p | k + 1 => .mul (squarePolyExpr p k) (squarePolyExpr p k)

/-- Standard commutative-ring evaluation of a `PolyExpr`. -/
@[expose] public def PolyExpr.eval {ι R : Type*} [CommRing R] (v : ι → R) : PolyExpr ι → R
  | .const c => (c : R) | .var i => v i
  | .add p₁ p₂ => p₁.eval v + p₂.eval v | .neg p => - p.eval v
  | .mul p₁ p₂ => p₁.eval v * p₂.eval v

/-- Evaluating `squarePolyExpr (.var i) k` at an integer-cast natural valuation equals the cast
of `repeatedSquare (v i) k` (`main.tex:460-466`). -/
public theorem eval_squarePolyExpr_natCast {ι : Type*} (v : ι → ℕ) (i : ι) (k : ℕ) :
    (squarePolyExpr (.var i) k).eval (fun j ↦ (v j : ℤ)) = (repeatedSquare (v i) k : ℤ) := by
  induction k with
  | zero => rfl
  | succ _ ih => simp only [squarePolyExpr, PolyExpr.eval, repeatedSquare, ih, Nat.cast_mul]

/-- True unbounded Laurent polynomial semantics of a `PolyExpr` (`main.tex:478`). -/
public noncomputable def PolyExpr.toLaurent {ι : Type*} :
    PolyExpr ι → AddMonoidAlgebra ℤ (ι →₀ ℤ)
  | .const c => AddMonoidAlgebra.single 0 c
  | .var i => AddMonoidAlgebra.single (Finsupp.single i 1) 1
  | .add p₁ p₂ => p₁.toLaurent + p₂.toLaurent
  | .neg p => - p.toLaurent | .mul p₁ p₂ => p₁.toLaurent * p₂.toLaurent

private noncomputable def evalLaurentMonoidHom {ι R : Type*} [CommRing R] (v : ι → Rˣ) :
    Multiplicative (ι →₀ ℤ) →* R where
  toFun e := (e.toAdd.prod (fun i k ↦ v i ^ k) : Rˣ)
  map_one' := by simp
  map_mul' e₁ e₂ := by
    classical
    simp only [toAdd_mul, ← Units.val_mul]
    exact congrArg Units.val
      (Finsupp.prod_add_index (fun _ _ ↦ zpow_zero _) (fun _ _ _ _ ↦ zpow_add _ _ _))

private noncomputable def evalLaurent {ι R : Type*} [CommRing R] (v : ι → Rˣ) :
    AddMonoidAlgebra ℤ (ι →₀ ℤ) →ₐ[ℤ] R :=
  AddMonoidAlgebra.lift ℤ R (ι →₀ ℤ) (evalLaurentMonoidHom v)

private theorem evalLaurent_toLaurent {ι R : Type*} [CommRing R] (v : ι → Rˣ) (p : PolyExpr ι) :
    evalLaurent v p.toLaurent = p.eval (fun i ↦ (v i : R)) := by
  induction p with
  | const _ => simp [PolyExpr.toLaurent, evalLaurent, evalLaurentMonoidHom, PolyExpr.eval]
  | var _ =>
    simp only [PolyExpr.toLaurent, evalLaurent, AddMonoidAlgebra.lift_single, PolyExpr.eval,
      one_smul]
    exact congrArg (Units.val : Rˣ → R) (by simp)
  | add _ _ ih1 ih2 => simp [PolyExpr.toLaurent, PolyExpr.eval, map_add, ih1, ih2]
  | neg _ ih => simp [PolyExpr.toLaurent, PolyExpr.eval, map_neg, ih]
  | mul _ _ ih1 ih2 => simp [PolyExpr.toLaurent, PolyExpr.eval, map_mul, ih1, ih2]

/-- Soundness of full Laurent polynomial equality (`AddMonoidAlgebra ℤ (ι →₀ ℤ)`) on
unit valuations (`main.tex:478`). -/
public theorem exhibit1_laurentPoly_sound {ι R : Type*} [CommRing R]
    {p₁ p₂ : PolyExpr ι} (heq : p₁.toLaurent = p₂.toLaurent) (v : ι → Rˣ) :
    p₁.eval (fun i ↦ (v i : R)) = p₂.eval (fun i ↦ (v i : R)) := by
  rw [← evalLaurent_toLaurent v p₁, ← evalLaurent_toLaurent v p₂, heq]

/-- Buggy Mizar monomial factor list (`main.tex:478, 480`). -/
public abbrev BuggyMonomial (ι : Type*) := List (ι × Int32)

/-- Buggy Mizar polynomial representation (`main.tex:478, 480`). -/
public abbrev BuggyPoly (ι : Type*) := List (ℤ × BuggyMonomial ι)

/-- Multiply two sorted `BuggyMonomial` factor lists without deleting zero exponents
(`main.tex:480`). -/
@[expose] public def buggyMulMonomial {ι : Type*} [Ord ι] :
    BuggyMonomial ι → BuggyMonomial ι → BuggyMonomial ι
  | [], m₂ => m₂ | m₁, [] => m₁
  | (i₁, e₁) :: r₁, (i₂, e₂) :: r₂ => match compare i₁ i₂ with
    | .lt => (i₁, e₁) :: buggyMulMonomial r₁ ((i₂, e₂) :: r₂)
    | .gt => (i₂, e₂) :: buggyMulMonomial ((i₁, e₁) :: r₁) r₂
    | .eq => (i₁, e₁ + e₂) :: buggyMulMonomial r₁ r₂

/-- Canonical ordering on `BuggyMonomial` factor lists. -/
@[expose] public def cmpBuggyMonomial {ι : Type*} [Ord ι] :
    BuggyMonomial ι → BuggyMonomial ι → Ordering
  | [], [] => .eq | [], _ :: _ => .lt | _ :: _, [] => .gt
  | (i₁, e₁) :: r₁, (i₂, e₂) :: r₂ => match compare i₁ i₂ with
    | .eq => match compare e₁.toInt e₂.toInt with | .eq => cmpBuggyMonomial r₁ r₂ | o => o
    | o => o

/-- Add two canonical `BuggyPoly` lists. -/
@[expose] public def buggyAddPoly {ι : Type*} [Ord ι] : BuggyPoly ι → BuggyPoly ι → BuggyPoly ι
  | [], p₂ => p₂ | p₁, [] => p₁
  | (c₁, m₁) :: r₁, (c₂, m₂) :: r₂ => match cmpBuggyMonomial m₁ m₂ with
    | .lt => (c₁, m₁) :: buggyAddPoly r₁ ((c₂, m₂) :: r₂)
    | .gt => (c₂, m₂) :: buggyAddPoly ((c₁, m₁) :: r₁) r₂
    | .eq => let c := c₁ + c₂; if c = 0 then buggyAddPoly r₁ r₂ else (c, m₁) :: buggyAddPoly r₁ r₂

/-- Negate a `BuggyPoly`. -/
@[expose] public def buggyNegPoly {ι : Type*} : BuggyPoly ι → BuggyPoly ι
  | [] => [] | (c, m) :: r => (-c, m) :: buggyNegPoly r

/-- Multiply a single `(c₁, m₁)` term across a `BuggyPoly`. -/
@[expose] public def buggyScaleTermPoly {ι : Type*} [Ord ι] (c₁ : ℤ) (m₁ : BuggyMonomial ι) :
    BuggyPoly ι → BuggyPoly ι
  | [] => []
  | (c₂, m₂) :: r₂ =>
    buggyAddPoly (if c₁ * c₂ = 0 then [] else [(c₁ * c₂, buggyMulMonomial m₁ m₂)])
      (buggyScaleTermPoly c₁ m₁ r₂)

/-- Multiply two `BuggyPoly` representations using `buggyMulMonomial`. -/
@[expose] public def buggyMulPoly {ι : Type*} [Ord ι] : BuggyPoly ι → BuggyPoly ι → BuggyPoly ι
  | [], _ => []
  | (c₁, m₁) :: r₁, p₂ => buggyAddPoly (buggyScaleTermPoly c₁ m₁ p₂) (buggyMulPoly r₁ p₂)

/-- PC Mizar's buggy polynomial equalizer normalizer on `PolyExpr` (`main.tex:478-480`). -/
@[expose] public def buggyPoly {ι : Type*} [Ord ι] : PolyExpr ι → BuggyPoly ι
  | .const c => if c = 0 then [] else [(c, [])]
  | .var i => [(1, [(i, 1)])]
  | .add p₁ p₂ => buggyAddPoly (buggyPoly p₁) (buggyPoly p₂)
  | .neg p => buggyNegPoly (buggyPoly p)
  | .mul p₁ p₂ => buggyMulPoly (buggyPoly p₁) (buggyPoly p₂)

private theorem buggyPoly_squarePolyExpr_var0 (k : ℕ) :
    buggyPoly (squarePolyExpr (.var (0 : ℕ)) k) = [(1, [(0, expInt32Rec k)])] := by
  induction k with
  | zero => rfl
  | succ _ ih =>
    simp [squarePolyExpr, buggyPoly, buggyMulPoly, buggyScaleTermPoly, buggyAddPoly,
      buggyMulMonomial, expInt32Rec, ih]

/-- `x₃₂` retains factor `(0, (0 : Int32))` and is NOT equated to `1` by `buggyPoly`
(`main.tex:480`). -/
public theorem exhibit1_buggyFullPoly_x32_ne_one :
    let xPoly : PolyExpr ℕ := .var 0
    let x₃₂Poly := squarePolyExpr xPoly 32
    buggyPoly x₃₂Poly = [(1, [(0, (0 : Int32))])] ∧
      buggyPoly (.const 1 : PolyExpr ℕ) = [(1, [])] ∧
      buggyPoly x₃₂Poly ≠ buggyPoly (.const 1 : PolyExpr ℕ) := by
  intro xPoly x₃₂Poly
  have hx32 : buggyPoly x₃₂Poly = [(1, [(0, (0 : Int32))])] := by
    rw [buggyPoly_squarePolyExpr_var0, show expInt32Rec 32 = 0 by decide]
  have h1 : buggyPoly (.const 1 : PolyExpr ℕ) = [(1, [])] := rfl
  refine ⟨hx32, h1, ?_⟩; rw [hx32, h1]; decide

/-- `buggyPoly (x₃₂ * x₁) = buggyPoly x₁` (step **C**, `main.tex:467, 480`). -/
public theorem exhibit1_buggyFullPoly_x32_mul_x1_eq_x1 :
    let xPoly : PolyExpr ℕ := .var 0
    let x₁Poly := squarePolyExpr xPoly 1
    let x₃₂Poly := squarePolyExpr xPoly 32
    buggyPoly (.mul x₃₂Poly x₁Poly) = buggyPoly x₁Poly ∧
      buggyPoly x₁Poly = [(1, [(0, (2 : Int32))])] := by
  intro xPoly x₁Poly x₃₂Poly
  have hx1 : buggyPoly x₁Poly = [(1, [(0, (2 : Int32))])] := by
    rw [buggyPoly_squarePolyExpr_var0, show expInt32Rec 1 = 2 by decide]
  have hx32 : buggyPoly x₃₂Poly = [(1, [(0, (0 : Int32))])] :=
    exhibit1_buggyFullPoly_x32_ne_one.1
  refine ⟨?_, hx1⟩
  simp [buggyPoly, hx32, hx1, buggyMulPoly, buggyScaleTermPoly, buggyAddPoly, buggyMulMonomial]

/-- **Exhibit 1 full-polynomial soundness bug (`main.tex:451-483`)**:
assuming soundness of `buggyPoly` equality on `PolyExpr ℕ` derives `False`. -/
public theorem exhibit1_buggyFullPolyEqualizer_unsound :
    ¬ (∀ p₁ p₂ : PolyExpr ℕ, buggyPoly p₁ = buggyPoly p₂ →
        ∀ v : ℕ → ℤ, p₁.eval v = p₂.eval v) := by
  intro hbug; let xPoly : PolyExpr ℕ := .var 0
  let x₁Poly := squarePolyExpr xPoly 1; let x₃₂Poly := squarePolyExpr xPoly 32
  have hval := hbug (.mul x₃₂Poly x₁Poly) x₁Poly exhibit1_buggyFullPoly_x32_mul_x1_eq_x1.1
    (fun _ ↦ (2 : ℤ))
  have hx1 : x₁Poly.eval (fun _ ↦ (2 : ℤ)) = (repeatedSquare 2 1 : ℤ) :=
    eval_squarePolyExpr_natCast (fun _ ↦ 2) 0 1
  have hx32 : x₃₂Poly.eval (fun _ ↦ (2 : ℤ)) = (repeatedSquare 2 32 : ℤ) :=
    eval_squarePolyExpr_natCast (fun _ ↦ 2) 0 32
  simp only [PolyExpr.eval, hx32, hx1] at hval
  have hordZ : (repeatedSquare 2 1 : ℤ) < (repeatedSquare 2 32 * repeatedSquare 2 1 : ℤ) := by
    exact_mod_cast (exhibit1_ordered_chain (x := 2) (by unfold isOrdered; omega)).2.2.2
  omega

/-- True Laurent polynomial semantics `toLaurent` separates `x₃₂ * x₁` from `x₁`
(`main.tex:478, 480`). -/
public theorem exhibit1_laurentPoly_separates :
    let xPoly : PolyExpr ℕ := .var 0
    let x₁Poly := squarePolyExpr xPoly 1
    let x₃₂Poly := squarePolyExpr xPoly 32
    (PolyExpr.mul x₃₂Poly x₁Poly).toLaurent ≠ x₁Poly.toLaurent := by
  intro xPoly x₁Poly x₃₂Poly
  have hpow : ∀ k, (squarePolyExpr xPoly k).toLaurent =
      AddMonoidAlgebra.single (Finsupp.single (0 : ℕ) (2 ^ k : ℤ)) 1 := by
    intro k; induction k with
    | zero => simp [squarePolyExpr, xPoly, PolyExpr.toLaurent]
    | succ _ ih =>
      simp only [squarePolyExpr, PolyExpr.toLaurent, ih, AddMonoidAlgebra.single_mul_single,
        ← Finsupp.single_add, one_mul, pow_succ, mul_two]
  rw [PolyExpr.toLaurent, hpow 32, hpow 1, AddMonoidAlgebra.single_mul_single,
    ← Finsupp.single_add, one_mul]
  intro heq
  have hcoeff := congrArg
    (fun p : AddMonoidAlgebra ℤ (ℕ →₀ ℤ) ↦ p.coeff (Finsupp.single 0 (2 : ℤ))) heq
  simp only [AddMonoidAlgebra.coeff_single, pow_one, Finsupp.single_eq_same] at hcoeff
  have hne : Finsupp.single (0 : ℕ) ((2 : ℤ) ^ 32 + 2) ≠ Finsupp.single (0 : ℕ) (2 : ℤ) := by
    intro h; have h0 := congrArg (fun f : ℕ →₀ ℤ ↦ f 0) h; simp at h0
  rw [Finsupp.single_eq_of_ne hne.symm] at hcoeff; omega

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
  | .imp a b, target => match asDesugaredImp target with
    | some (ta, tb) => match soundMatch assign a ta with
      | some assign' => soundMatch assign' b tb | none => none
    | none => none
  | .and a b, .conj [ta, tb] => match soundMatch assign a ta with
    | some assign' => soundMatch assign' b tb | none => none
  | .and _ _, _ => none

/-- The scheme `Foo{P[set,set]} : P[1,1] implies P[1,1]` from Exhibit 2 (`main.tex:490`). -/
@[expose] public def schemeFoo : SchemeFormula :=
  .imp (.schemePred true 0 [.numeral 1, .numeral 1])
    (.schemePred true 0 [.numeral 1, .numeral 1])

/-- The target formula `1 = 1 implies 1 <> 1` from Exhibit 2 (`main.tex:495`). -/
@[expose] public def exhibit2Target : Formula :=
  mkImp (.pred .regular 0 [.numeral 1, .numeral 1])
    (.neg (.pred .regular 0 [.numeral 1, .numeral 1]))

/-- Unfolding lemma for `exhibit2Target`. -/
public theorem exhibit2Target_eq :
    exhibit2Target =
      mkImp (.pred .regular 0 [.numeral 1, .numeral 1])
        (.neg (.pred .regular 0 [.numeral 1, .numeral 1])) := by rfl

/-- Scheme `Foo` is universally valid (`main.tex:490-491`). -/
public theorem schemeFoo_valid {U : Type u} (M : CoreModel U) (ρ : Env U)
    (σ : ℕ → List U → Prop) : evalSchemeFormula M ρ σ schemeFoo :=
  show evalSchemeFormula M ρ σ schemeFoo from fun h ↦ h

/-- The buggy schematizer accepts `1 = 1 implies 1 <> 1` as an instance of `Foo`
(`main.tex:495, 500`). -/
public theorem buggyMatch_accepts_exhibit2 :
    (buggyMatch (fun _ ↦ none) schemeFoo exhibit2Target).isSome = true := by
  rw [exhibit2Target, mkImp_pred_neg_pred]
  simp [buggyMatch, schemeFoo, asDesugaredImp, asSignedRegularPred]

/-- **Exhibit 2 soundness bug (`main.tex:484-501`)**:
assuming the buggy polarity-ignoring schematizer rule derives `False` in `zfCoreModel`. -/
public theorem exhibit2_buggySchematizer_unsound :
    ¬ (∀ (ψ : SchemeFormula) (φ : Formula),
        (∀ σ, evalSchemeFormula zfCoreModel zfEmptyEnv σ ψ) →
        (buggyMatch (fun _ ↦ none) ψ φ).isSome = true →
        evalFormula zfCoreModel zfEmptyEnv φ) := by
  intro hbug
  have himp := hbug schemeFoo exhibit2Target (schemeFoo_valid zfCoreModel zfEmptyEnv)
    buggyMatch_accepts_exhibit2
  rw [exhibit2Target, evalFormula_mkImp] at himp
  have heq : evalFormula zfCoreModel zfEmptyEnv (.pred .regular 0 [.numeral 1, .numeral 1]) := by
    simp
  exact (evalFormula_neg zfCoreModel zfEmptyEnv _).mp (himp heq) heq

private def AssignExtends (a₁ a₂ : ℕ → Option (Bool × ℕ)) : Prop :=
  ∀ pid v, a₁ pid = some v → a₂ pid = some v

private theorem assignExtends_refl (a : ℕ → Option (Bool × ℕ)) : AssignExtends a a := fun _ _ h ↦ h

private theorem assignExtends_trans {a₁ a₂ a₃ : ℕ → Option (Bool × ℕ)}
    (h12 : AssignExtends a₁ a₂) (h23 : AssignExtends a₂ a₃) : AssignExtends a₁ a₃ :=
  fun pid v h ↦ h23 pid v (h12 pid v h)

private def interpOfSoundAssign {U : Type u} (M : CoreModel U)
    (a : ℕ → Option (Bool × ℕ)) : ℕ → List U → Prop := fun pid args ↦
  match a pid with
  | some (true, rid) => args ∈ M.predInterp .regular rid
  | some (false, rid) => args ∉ M.predInterp .regular rid
  | none => False

private theorem asSignedRegularPred_eval {U : Type u} (M : CoreModel U) (ρ : Env U)
    {φ : Formula} {tpos : Bool} {rid : ℕ} {args : List Term}
    (hpred : asSignedRegularPred φ = some (tpos, rid, args)) :
    evalFormula M ρ φ ↔
      if tpos then evalTerms M ρ args ∈ M.predInterp .regular rid
      else evalTerms M ρ args ∉ M.predInterp .regular rid := by
  cases φ with
  | pred k _ _ =>
    cases k <;> simp only [asSignedRegularPred, Option.some.injEq, Prod.mk.injEq] at hpred
    · exact False.elim (by cases hpred)
    · rcases hpred with ⟨rfl, rfl, rfl⟩; simp
  | neg inner =>
    cases inner with
    | pred k _ _ =>
      cases k <;> simp only [asSignedRegularPred, Option.some.injEq, Prod.mk.injEq] at hpred
      · exact False.elim (by cases hpred)
      · rcases hpred with ⟨rfl, rfl, rfl⟩; simp
    | _ => simp [asSignedRegularPred] at hpred
  | _ => simp [asSignedRegularPred] at hpred

private theorem soundMatch_extends_and_equiv {U : Type u} (M : CoreModel U) (ρ : Env U) :
    ∀ (ψ : SchemeFormula) (φ : Formula) (a₀ a₁ : ℕ → Option (Bool × ℕ)),
      soundMatch a₀ ψ φ = some a₁ → AssignExtends a₀ a₁ ∧
        ∀ a₂, AssignExtends a₁ a₂ →
          (evalSchemeFormula M ρ (interpOfSoundAssign M a₂) ψ ↔ evalFormula M ρ φ)
  | .schemePred spos pid sArgs, φ, a₀, a₁, hmatch => by
    unfold soundMatch at hmatch
    cases hpred : asSignedRegularPred φ with
    | none => simp [hpred] at hmatch
    | some val =>
      rcases val with ⟨tpos, rid, tArgs⟩; simp only [hpred] at hmatch
      by_cases hargs : sArgs = tArgs
      · subst hargs; simp only [ite_true] at hmatch
        have hspec := asSignedRegularPred_eval M ρ hpred
        cases ha0 : a₀ pid with
        | none =>
          simp only [ha0, Option.some.injEq] at hmatch; subst hmatch
          refine ⟨fun j v hj ↦ ?_, fun a₂ hext ↦ ?_⟩
          · by_cases hjp : j = pid
            · subst hjp; simp [ha0] at hj
            · simp [hjp, hj]
          · have hpid : a₂ pid = some (spos == tpos, rid) := hext pid _ (by simp)
            rw [hspec]; cases spos <;> cases tpos <;>
              simp [evalSchemeFormula, interpOfSoundAssign, hpid]
        | some p =>
          rcases p with ⟨pol', rid'⟩; simp only [ha0] at hmatch; split at hmatch
          · rename_i hcond; rcases hcond with ⟨rfl, rfl⟩
            simp only [Option.some.injEq] at hmatch; subst hmatch
            refine ⟨assignExtends_refl a₀, fun a₂ hext ↦ ?_⟩
            have hpid : a₂ pid = some (spos == tpos, rid') := hext pid _ ha0
            rw [hspec]; cases spos <;> cases tpos <;>
              simp [evalSchemeFormula, interpOfSoundAssign, hpid]
          · simp at hmatch
      · simp [hargs] at hmatch
  | .imp a b, φ, a₀, a₁, hmatch => by
    unfold soundMatch at hmatch
    cases himp : asDesugaredImp φ with
    | none => simp [himp] at hmatch
    | some pair =>
      rcases pair with ⟨ta, tb⟩; simp only [himp] at hmatch
      cases hm1 : soundMatch a₀ a ta with
      | none => simp [hm1] at hmatch
      | some a_mid =>
        simp only [hm1] at hmatch
        obtain ⟨hext1, heq1⟩ := soundMatch_extends_and_equiv M ρ a ta a₀ a_mid hm1
        obtain ⟨hext2, heq2⟩ := soundMatch_extends_and_equiv M ρ b tb a_mid a₁ hmatch
        refine ⟨assignExtends_trans hext1 hext2, fun a₂ hext ↦ ?_⟩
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
                  and_true, evalFormula_mkNeg]; tauto
              | [] | [_] | _ :: _ :: _ :: _ => simp [asDesugaredImp] at himp
            | _ => simp [asDesugaredImp] at himp
          | _ => simp [asDesugaredImp] at himp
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
          refine ⟨assignExtends_trans hext1 hext2, fun a₂ hext ↦ ?_⟩
          simp only [evalSchemeFormula, evalFormula_conj, evalFormulas_cons, evalFormulas_nil,
            and_true]
          exact and_congr (heq1 a₂ (assignExtends_trans hext2 hext)) (heq2 a₂ hext)
      | [] | [_] | _ :: _ :: _ :: _ => simp [soundMatch] at hmatch
    | _ => simp [soundMatch] at hmatch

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
