module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishnu Murali, Ashutosh Trivedi, Majid
   Zamani, "Co-Buchi Barrier Certificates for Discrete-time Dynamical Systems",
   arXiv:2311.07695v1, https://arxiv.org/abs/2311.07695. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_07695.Product
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Ring.SumsOfSquares
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sum-of-Squares Formulation for Co-Büchi Barrier Certificates

This module formalizes Section 5.2 of Murali, Trivedi, and Zamani,
*Co-Büchi Barrier Certificates for Discrete-time Dynamical Systems* (`arXiv:2311.07695v1`,
`main.tex:495-541`), using Mathlib's `IsSumSq` and `MvPolynomial` together with
`TauCeti.IsSemialgebraic`.

## Main definitions

- `Papers.arxiv_2311_07695.BasicSemialgebraic`: basic closed semi-algebraic set
  `{x : Fin n → ℝ | ∀ r, 0 ≤ eval x (h r)}` (`main.tex:497`).
- `Papers.arxiv_2311_07695.CoBuchiSOSCertificate`: sum-of-squares certificate for a CBBC
  (`eq:sos_cbar_1`–`eq:sos_cbar_5`, `main.tex:505-511`).
- `Papers.arxiv_2311_07695.ProductSOSCertificate`: sign-repaired sum-of-squares certificate for a
  synchronous-product CBBC (`eq:sos_1`–`eq:sos_5`, `main.tex:521-532`).
- `Papers.arxiv_2311_07695.LiteralProductSOSCertificate`: literal printed sign convention of
  `eq:sos_1`–`eq:sos_5` (`main.tex:521-531`), shown unsound by a concrete counterexample.

## Main results

- `Papers.arxiv_2311_07695.basicSemialgebraic_isSemialgebraic`: every basic closed semi-algebraic
  set is `TauCeti.IsSemialgebraic`.
- `Papers.arxiv_2311_07695.isCoBuchiBarrier_of_sos`: Lemma 1 (`main.tex:513-516`).
- `Papers.arxiv_2311_07695.isProductCoBuchiBarrier_of_sos`: repaired Lemma 2
  (`main.tex:536-539`), with corrected signs in `eq:sos_4`–`eq:sos_5`.
- `Papers.arxiv_2311_07695.literalProductSOS_not_implies_isProductCoBuchiBarrier`: public
  counterexample to literal Lemma 2 (`eq:sos_4`–`eq:sos_5`, `main.tex:529-539`).

## Formalization Notes

In `main.tex:529-530` (`eq:sos_4` and `eq:sos_5`), the signs on `-\Bb(x, \hat{\xi}, \ell)` and
`+\Bb(f(x), j, \ell)` (resp. `+\Bb(f(x), j, \ell + 1)`) are inverted relative to `eq:sos_cbar_4`–
`eq:sos_cbar_5` (`main.tex:509-510`) and Definition 4.1 (`eq:prod_cond_4`–`eq:prod_cond_5`).
`literalProductSOS_not_implies_isProductCoBuchiBarrier` proves a concrete counterexample to the
literal equations under all standing hypotheses, and `isProductCoBuchiBarrier_of_sos` proves the
repaired statement.
-/

public section

open Set MvPolynomial
open Cslib Cslib.Automata Cslib.Automata.NA Cslib.Automata.ωAcceptor

namespace Papers.arxiv_2311_07695

/-! ### Basic semi-algebraic sets and sum-of-squares evaluation -/

/-- A basic closed semi-algebraic subset of `ℝ^n` defined by a finite vector of polynomial
inequalities `h(x) ≥ 0` (`main.tex:497`). -/
def BasicSemialgebraic {n m : ℕ} (h : Fin m → MvPolynomial (Fin n) ℝ) : Set (Fin n → ℝ) :=
  { x : Fin n → ℝ | ∀ r : Fin m, 0 ≤ MvPolynomial.eval x (h r) }

/-- Membership characterization for `BasicSemialgebraic`. -/
theorem mem_basicSemialgebraic_iff {n m : ℕ} {h : Fin m → MvPolynomial (Fin n) ℝ}
    {x : Fin n → ℝ} :
    x ∈ BasicSemialgebraic h ↔ ∀ r : Fin m, 0 ≤ MvPolynomial.eval x (h r) :=
  Iff.rfl

/-- Every basic closed semi-algebraic set is semialgebraic in the sense of
`TauCeti.IsSemialgebraic`. -/
theorem basicSemialgebraic_isSemialgebraic {n m : ℕ} (h : Fin m → MvPolynomial (Fin n) ℝ) :
    TauCeti.IsSemialgebraic (BasicSemialgebraic h) := by
  have heq :
      BasicSemialgebraic h = ⋂ r : Fin m, { x : Fin n → ℝ | 0 ≤ MvPolynomial.eval x (h r) } := by
    ext x
    simp [BasicSemialgebraic]
  rw [heq]
  exact TauCeti.IsSemialgebraic.iInter fun r ↦ TauCeti.isSemialgebraic_eval_nonneg (h r)

/-- Any sum-of-squares multivariate polynomial over `ℝ` evaluates nonnegatively everywhere. -/
theorem eval_nonneg_of_isSumSq {σ : Type*} (v : σ → ℝ) {p : MvPolynomial σ ℝ} (hp : IsSumSq p) :
    0 ≤ MvPolynomial.eval v p := by
  induction hp with
  | zero => simp
  | sq_add a hs ih =>
    simp only [map_add, map_mul]
    exact add_nonneg (mul_self_nonneg _) ih

private theorem eval_aeval_eq {σ τ : Type*} (f : σ → MvPolynomial τ ℝ) (v : τ → ℝ)
    (p : MvPolynomial σ ℝ) :
    MvPolynomial.eval v (MvPolynomial.aeval f p) =
      MvPolynomial.eval (fun s ↦ MvPolynomial.eval v (f s)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]

/-- Composition of a polynomial `p` with a polynomial vector map `fPoly : Fin n → MvPolynomial`. -/
noncomputable def compPoly {n : ℕ} (fPoly : Fin n → MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval fPoly

/-- `compPoly` on a coordinate variable `X j`. -/
@[simp]
theorem compPoly_X {n : ℕ} (fPoly : Fin n → MvPolynomial (Fin n) ℝ) (j : Fin n) :
    compPoly fPoly (MvPolynomial.X j) = fPoly j := by
  unfold compPoly
  simp

/-- `compPoly` on a constant polynomial `C a`. -/
theorem compPoly_C {n : ℕ} (fPoly : Fin n → MvPolynomial (Fin n) ℝ) (a : ℝ) :
    compPoly fPoly (MvPolynomial.C a) = MvPolynomial.C a := by
  unfold compPoly
  simp

/-- Evaluating `compPoly fPoly p` at `x` equals evaluating `p` at `fun j ↦ eval x (fPoly j)`. -/
theorem eval_compPoly {n : ℕ} (fPoly : Fin n → MvPolynomial (Fin n) ℝ)
    (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (compPoly fPoly p) =
      MvPolynomial.eval (fun j ↦ MvPolynomial.eval x (fPoly j)) p :=
  eval_aeval_eq fPoly x p

/-! ### Lemma 1: SOS formulation for single-system CBBCs (`main.tex:499-516`) -/

/-- Variable index type `Fin n ⊕ Unit` for single-system CBBC polynomials (state + counter). -/
abbrev CoBuchiVar (n : ℕ) : Type := Fin n ⊕ Unit

/-- Lift a state-space polynomial in `Fin n` to a polynomial in `(Fin n ⊕ Unit)` (state + counter).
-/
noncomputable def liftState1 {n : ℕ} :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n ⊕ Unit) ℝ :=
  MvPolynomial.rename Sum.inl

/-- `liftState1` on a coordinate variable `X j`. -/
@[simp]
theorem liftState1_X {n : ℕ} (j : Fin n) :
    liftState1 (MvPolynomial.X j) = MvPolynomial.X (Sum.inl j) := by
  unfold liftState1
  simp

/-- `liftState1` on a constant polynomial `C a`. -/
theorem liftState1_C {n : ℕ} (a : ℝ) :
    liftState1 (n := n) (MvPolynomial.C a) = MvPolynomial.C a := by
  unfold liftState1
  simp

/-- Substitute a constant counter value `c` into a polynomial in `(x, i)`. -/
noncomputable def substCounter {n : ℕ} (c : ℝ) :
    MvPolynomial (Fin n ⊕ Unit) ℝ →ₐ[ℝ] MvPolynomial (Fin n ⊕ Unit) ℝ :=
  MvPolynomial.aeval (Sum.elim (fun j ↦ MvPolynomial.X (Sum.inl j)) (fun _ ↦ MvPolynomial.C c))

/-- `substCounter` preserves state variables `X (Sum.inl j)`. -/
@[simp]
theorem substCounter_X_inl {n : ℕ} (c : ℝ) (j : Fin n) :
    substCounter c (MvPolynomial.X (Sum.inl j)) = MvPolynomial.X (Sum.inl j) := by
  unfold substCounter
  simp

/-- `substCounter` replaces the counter variable `X (Sum.inr ())` by `C c`. -/
@[simp]
theorem substCounter_X_inr {n : ℕ} (c : ℝ) (u : Unit) :
    substCounter (n := n) c (MvPolynomial.X (Sum.inr u)) = MvPolynomial.C c := by
  unfold substCounter
  simp

/-- `substCounter` fixes constants `C a`. -/
theorem substCounter_C {n : ℕ} (c a : ℝ) :
    substCounter (n := n) c (MvPolynomial.C a) = MvPolynomial.C a := by
  unfold substCounter
  simp

/-- Substitute `(fPoly(x), c)` into a polynomial in `(x, i)`. -/
noncomputable def substStepCounter {n : ℕ} (fPoly : Fin n → MvPolynomial (Fin n) ℝ) (c : ℝ) :
    MvPolynomial (Fin n ⊕ Unit) ℝ →ₐ[ℝ] MvPolynomial (Fin n ⊕ Unit) ℝ :=
  MvPolynomial.aeval (Sum.elim (fun j ↦ liftState1 (fPoly j)) (fun _ ↦ MvPolynomial.C c))

/-- `substStepCounter` replaces `X (Sum.inl j)` by `liftState1 (fPoly j)`. -/
@[simp]
theorem substStepCounter_X_inl {n : ℕ} (fPoly : Fin n → MvPolynomial (Fin n) ℝ) (c : ℝ)
    (j : Fin n) :
    substStepCounter fPoly c (MvPolynomial.X (Sum.inl j)) = liftState1 (fPoly j) := by
  unfold substStepCounter
  simp

/-- `substStepCounter` replaces `X (Sum.inr u)` by `C c`. -/
@[simp]
theorem substStepCounter_X_inr {n : ℕ} (fPoly : Fin n → MvPolynomial (Fin n) ℝ) (c : ℝ)
    (u : Unit) :
    substStepCounter fPoly c (MvPolynomial.X (Sum.inr u)) = MvPolynomial.C c := by
  unfold substStepCounter
  simp

/-- `substStepCounter` fixes constants `C a`. -/
theorem substStepCounter_C {n : ℕ} (fPoly : Fin n → MvPolynomial (Fin n) ℝ) (c a : ℝ) :
    substStepCounter fPoly c (MvPolynomial.C a) = MvPolynomial.C a := by
  unfold substStepCounter
  simp

/-- Real-valued function `(x, i) ↦ B(x, i)` induced by a polynomial
`B : MvPolynomial (Fin n ⊕ Unit) ℝ`. -/
noncomputable def evalCoBuchiPoly {n : ℕ} (B : MvPolynomial (Fin n ⊕ Unit) ℝ)
    (x : Fin n → ℝ) (i : ℕ) : ℝ :=
  MvPolynomial.eval (Sum.elim x (fun _ ↦ (i : ℝ))) B

private theorem eval_liftState1 {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ)
    (u : Unit → ℝ) :
    MvPolynomial.eval (Sum.elim x u) (liftState1 p) = MvPolynomial.eval x p := by
  unfold liftState1
  rw [MvPolynomial.eval_rename]
  rfl

private theorem eval_substCounter {n : ℕ} (c : ℝ) (p : MvPolynomial (Fin n ⊕ Unit) ℝ)
    (x : Fin n → ℝ) (u : Unit → ℝ) :
    MvPolynomial.eval (Sum.elim x u) (substCounter c p) =
      MvPolynomial.eval (Sum.elim x (fun _ ↦ c)) p := by
  unfold substCounter
  rw [eval_aeval_eq]
  congr 2
  funext s
  cases s with
  | inl j => simp
  | inr _ => simp

private theorem eval_substStepCounter {n : ℕ} (fPoly : Fin n → MvPolynomial (Fin n) ℝ) (c : ℝ)
    (p : MvPolynomial (Fin n ⊕ Unit) ℝ) (x : Fin n → ℝ) (u : Unit → ℝ) :
    MvPolynomial.eval (Sum.elim x u) (substStepCounter fPoly c p) =
      MvPolynomial.eval (Sum.elim (fun j ↦ MvPolynomial.eval x (fPoly j)) (fun _ ↦ c)) p := by
  unfold substStepCounter
  rw [eval_aeval_eq]
  congr 2
  funext s
  cases s with
  | inl j =>
    simp only [Sum.elim_inl]
    exact eval_liftState1 (fPoly j) x u
  | inr _ => simp

private theorem sum_eval_mul_nonneg {σ : Type*} {n m : ℕ}
    (lift : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial σ ℝ) (v : σ → ℝ) (x : Fin n → ℝ)
    (hlift : ∀ p, MvPolynomial.eval v (lift p) = MvPolynomial.eval x p)
    (lam : Fin m → MvPolynomial σ ℝ) (g : Fin m → MvPolynomial (Fin n) ℝ)
    (hlam : ∀ r, IsSumSq (lam r)) (hg : ∀ r, 0 ≤ MvPolynomial.eval x (g r)) :
    0 ≤ MvPolynomial.eval v (∑ r : Fin m, lam r * lift (g r)) := by
  rw [map_sum]
  refine Finset.sum_nonneg fun r _ ↦ ?_
  rw [map_mul, hlift (g r)]
  exact mul_nonneg (eval_nonneg_of_isSumSq v (hlam r)) (hg r)

/-- Sum-of-squares certificate for a CBBC (`eq:sos_cbar_1`–`eq:sos_cbar_5`, `main.tex:505-511`)
over a polynomial system `S` with basic closed semi-algebraic descriptions of `\Xx_0 \ \Xx_{VF}`,
`\Xx_0 ∩ \Xx_{VF}`, `\Xx_{VF}`, and `\Xx \ \Xx_{VF}`. -/
structure CoBuchiSOSCertificate {n m0N m0V mV mN : ℕ} (S : DiscreteSystem (Fin n → ℝ))
    (visitSet : Set (Fin n → ℝ)) (k : ℕ) (fPoly : Fin n → MvPolynomial (Fin n) ℝ)
    (g0N : Fin m0N → MvPolynomial (Fin n) ℝ) (g0V : Fin m0V → MvPolynomial (Fin n) ℝ)
    (gV : Fin mV → MvPolynomial (Fin n) ℝ) (gN : Fin mN → MvPolynomial (Fin n) ℝ)
    (B : MvPolynomial (Fin n ⊕ Unit) ℝ) where
  /-- The transition function `S.step` is given by the polynomial map `fPoly` on `S.stateSet`. -/
  step_eq : ∀ x ∈ S.stateSet, S.step x = fun j ↦ MvPolynomial.eval x (fPoly j)
  /-- `g0N` describes `\Xx_0 \ \Xx_{VF}`. -/
  init_not_mem_eq : S.init \ visitSet = BasicSemialgebraic g0N
  /-- `g0V` describes `\Xx_0 ∩ \Xx_{VF}`. -/
  init_mem_eq : S.init ∩ visitSet = BasicSemialgebraic g0V
  /-- `gV` describes `\Xx_{VF}`. -/
  visitSet_eq : visitSet = BasicSemialgebraic gV
  /-- `gN` describes `\Xx \ \Xx_{VF}`. -/
  state_not_mem_eq : S.stateSet \ visitSet = BasicSemialgebraic gN
  /-- Strict margin `ε > 0`. -/
  eps : ℝ
  /-- Positivity of `ε`. -/
  eps_pos : 0 < eps
  /-- SOS multipliers for condition (26). -/
  lam0N : Fin m0N → MvPolynomial (Fin n ⊕ Unit) ℝ
  /-- Each multiplier in `lam0N` is SOS. -/
  lam0N_sos : ∀ r, IsSumSq (lam0N r)
  /-- SOS multipliers for condition (27). -/
  lam0V : Fin m0V → MvPolynomial (Fin n ⊕ Unit) ℝ
  /-- Each multiplier in `lam0V` is SOS. -/
  lam0V_sos : ∀ r, IsSumSq (lam0V r)
  /-- SOS multipliers for condition (28). -/
  lamVEnd : Fin mV → MvPolynomial (Fin n ⊕ Unit) ℝ
  /-- Each multiplier in `lamVEnd` is SOS. -/
  lamVEnd_sos : ∀ r, IsSumSq (lamVEnd r)
  /-- SOS multipliers for condition (29), indexed by `ℓ ≤ k`. -/
  lamN : Fin (k + 1) → Fin mN → MvPolynomial (Fin n ⊕ Unit) ℝ
  /-- Each multiplier in `lamN` is SOS. -/
  lamN_sos : ∀ ℓ r, IsSumSq (lamN ℓ r)
  /-- SOS multipliers for condition (30), indexed by `ℓ ≤ k`. -/
  lamV : Fin (k + 1) → Fin mV → MvPolynomial (Fin n ⊕ Unit) ℝ
  /-- Each multiplier in `lamV` is SOS. -/
  lamV_sos : ∀ ℓ r, IsSumSq (lamV ℓ r)
  /-- Condition (26) (`eq:sos_cbar_1`). -/
  cond1 : IsSumSq (-substCounter 0 B - ∑ r : Fin m0N, lam0N r * liftState1 (g0N r))
  /-- Condition (27) (`eq:sos_cbar_2`). -/
  cond2 : IsSumSq (-substCounter 1 B - ∑ r : Fin m0V, lam0V r * liftState1 (g0V r))
  /-- Condition (28) (`eq:sos_cbar_3`). -/
  cond3 : IsSumSq (substCounter ((k + 1 : ℕ) : ℝ) B -
    ∑ r : Fin mV, lamVEnd r * liftState1 (gV r) - MvPolynomial.C eps)
  /-- Condition (29) (`eq:sos_cbar_4`). -/
  cond4 : ∀ ℓ : Fin (k + 1),
    IsSumSq (-substStepCounter fPoly (ℓ : ℕ) B + substCounter (ℓ : ℕ) B -
      ∑ r : Fin mN, lamN ℓ r * liftState1 (compPoly fPoly (gN r)))
  /-- Condition (30) (`eq:sos_cbar_5`). -/
  cond5 : ∀ ℓ : Fin (k + 1),
    IsSumSq (-substStepCounter fPoly ((ℓ : ℕ) + 1 : ℕ) B + substCounter (ℓ : ℕ) B -
      ∑ r : Fin mV, lamV ℓ r * liftState1 (compPoly fPoly (gV r)))

/-- Lemma 1 (`main.tex:513-516`): if a polynomial `B` admits a `CoBuchiSOSCertificate`, then
`evalCoBuchiPoly B` is a CBBC satisfying Definition 3.1 (`eq:cbar_cond_1`–`eq:cbar_cond_5`). -/
theorem isCoBuchiBarrier_of_sos {n m0N m0V mV mN : ℕ} {S : DiscreteSystem (Fin n → ℝ)}
    {visitSet : Set (Fin n → ℝ)} {k : ℕ} {fPoly : Fin n → MvPolynomial (Fin n) ℝ}
    {g0N : Fin m0N → MvPolynomial (Fin n) ℝ} {g0V : Fin m0V → MvPolynomial (Fin n) ℝ}
    {gV : Fin mV → MvPolynomial (Fin n) ℝ} {gN : Fin mN → MvPolynomial (Fin n) ℝ}
    {B : MvPolynomial (Fin n ⊕ Unit) ℝ}
    (cert : CoBuchiSOSCertificate S visitSet k fPoly g0N g0V gV gN B) :
    IsCoBuchiBarrier S visitSet k (evalCoBuchiPoly B) where
  init_not_mem x hx := by
    rw [cert.init_not_mem_eq, mem_basicSemialgebraic_iff] at hx
    have hnn := eval_nonneg_of_isSumSq (Sum.elim x (fun _ ↦ (0 : ℝ))) cert.cond1
    have hmul := sum_eval_mul_nonneg liftState1 (Sum.elim x (fun _ ↦ (0 : ℝ))) x
      (fun p ↦ eval_liftState1 p x _) cert.lam0N g0N cert.lam0N_sos hx
    simp only [map_sub, map_neg, eval_substCounter] at hnn
    change MvPolynomial.eval (Sum.elim x (fun _ ↦ ((0 : ℕ) : ℝ))) B ≤ 0
    simp only [Nat.cast_zero]
    linarith
  init_mem x hx := by
    rw [cert.init_mem_eq, mem_basicSemialgebraic_iff] at hx
    have hnn := eval_nonneg_of_isSumSq (Sum.elim x (fun _ ↦ (1 : ℝ))) cert.cond2
    have hmul := sum_eval_mul_nonneg liftState1 (Sum.elim x (fun _ ↦ (1 : ℝ))) x
      (fun p ↦ eval_liftState1 p x _) cert.lam0V g0V cert.lam0V_sos hx
    simp only [map_sub, map_neg, eval_substCounter] at hnn
    change MvPolynomial.eval (Sum.elim x (fun _ ↦ ((1 : ℕ) : ℝ))) B ≤ 0
    simp only [Nat.cast_one]
    linarith
  exceed_pos x hx := by
    rw [cert.visitSet_eq, mem_basicSemialgebraic_iff] at hx
    have hnn := eval_nonneg_of_isSumSq (Sum.elim x (fun _ ↦ ((k + 1 : ℕ) : ℝ))) cert.cond3
    have hmul := sum_eval_mul_nonneg liftState1 (Sum.elim x (fun _ ↦ ((k + 1 : ℕ) : ℝ))) x
      (fun p ↦ eval_liftState1 p x _) cert.lamVEnd gV cert.lamVEnd_sos hx
    simp only [map_sub, eval_substCounter, MvPolynomial.eval_C] at hnn
    have heps := cert.eps_pos
    change 0 < MvPolynomial.eval (Sum.elim x (fun _ ↦ ((k + 1 : ℕ) : ℝ))) B
    linarith
  step_not_mem x hx i hi hnot := by
    have hfx_mem : S.step x ∈ S.stateSet \ visitSet := ⟨S.step_mapsTo hx, hnot⟩
    rw [cert.state_not_mem_eq, mem_basicSemialgebraic_iff] at hfx_mem
    let ℓ : Fin (k + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    have hnn := eval_nonneg_of_isSumSq (Sum.elim x (fun _ ↦ (i : ℝ))) (cert.cond4 ℓ)
    have hg : ∀ r, 0 ≤ MvPolynomial.eval x (compPoly fPoly (gN r)) := fun r ↦ by
      rw [eval_compPoly, ← cert.step_eq x hx]
      exact hfx_mem r
    have hmul := sum_eval_mul_nonneg liftState1 (Sum.elim x (fun _ ↦ (i : ℝ))) x
      (fun p ↦ eval_liftState1 p x _) (cert.lamN ℓ) (fun r ↦ compPoly fPoly (gN r))
      (cert.lamN_sos ℓ) hg
    simp only [map_sub, map_add, map_neg, eval_substStepCounter, eval_substCounter] at hnn
    change MvPolynomial.eval (Sum.elim (S.step x) (fun _ ↦ (i : ℝ))) B -
      MvPolynomial.eval (Sum.elim x (fun _ ↦ (i : ℝ))) B ≤ 0
    rw [cert.step_eq x hx]
    linarith
  step_mem x hx i hi hmem := by
    rw [cert.visitSet_eq, mem_basicSemialgebraic_iff] at hmem
    let ℓ : Fin (k + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    have hnn := eval_nonneg_of_isSumSq (Sum.elim x (fun _ ↦ (i : ℝ))) (cert.cond5 ℓ)
    have hg : ∀ r, 0 ≤ MvPolynomial.eval x (compPoly fPoly (gV r)) := fun r ↦ by
      rw [eval_compPoly, ← cert.step_eq x hx]
      exact hmem r
    have hmul := sum_eval_mul_nonneg liftState1 (Sum.elim x (fun _ ↦ (i : ℝ))) x
      (fun p ↦ eval_liftState1 p x _) (cert.lamV ℓ) (fun r ↦ compPoly fPoly (gV r))
      (cert.lamV_sos ℓ) hg
    simp only [map_sub, map_add, map_neg, eval_substStepCounter, eval_substCounter] at hnn
    change MvPolynomial.eval (Sum.elim (S.step x) (fun _ ↦ ((i + 1 : ℕ) : ℝ))) B -
      MvPolynomial.eval (Sum.elim x (fun _ ↦ (i : ℝ))) B ≤ 0
    rw [cert.step_eq x hx]
    linarith

/-! ### Lemma 2: SOS formulation for synchronous-product CBBCs (`main.tex:518-539`) -/

/-- Lift a state-space polynomial in `Fin n` to a polynomial in `(Fin n ⊕ Fin 2)` (state `x`,
automaton state index `ξ`, counter `ℓ`). -/
noncomputable def liftState2 {n : ℕ} :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n ⊕ Fin 2) ℝ :=
  MvPolynomial.rename Sum.inl

/-- `liftState2` on a coordinate variable `X j`. -/
@[simp]
theorem liftState2_X {n : ℕ} (j : Fin n) :
    liftState2 (MvPolynomial.X j) = MvPolynomial.X (Sum.inl j) := by
  unfold liftState2
  simp

/-- `liftState2` on a constant polynomial `C a`. -/
theorem liftState2_C {n : ℕ} (a : ℝ) :
    liftState2 (n := n) (MvPolynomial.C a) = MvPolynomial.C a := by
  unfold liftState2
  simp

/-- Substitute constant automaton state index `qVal` and counter `cVal` into `B(x, ξ, ℓ)`. -/
noncomputable def substAutCounter {n : ℕ} (qVal cVal : ℝ) :
    MvPolynomial (Fin n ⊕ Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin n ⊕ Fin 2) ℝ :=
  MvPolynomial.aeval
    (Sum.elim (fun j ↦ MvPolynomial.X (Sum.inl j))
      (fun idx ↦ if idx = 0 then MvPolynomial.C qVal else MvPolynomial.C cVal))

/-- `substAutCounter` preserves state variables `X (Sum.inl j)`. -/
@[simp]
theorem substAutCounter_X_inl {n : ℕ} (qVal cVal : ℝ) (j : Fin n) :
    substAutCounter qVal cVal (MvPolynomial.X (Sum.inl j)) = MvPolynomial.X (Sum.inl j) := by
  unfold substAutCounter
  simp

/-- `substAutCounter` replaces the automaton-state variable `X (Sum.inr 0)` by `C qVal`. -/
@[simp]
theorem substAutCounter_X_inr_zero {n : ℕ} (qVal cVal : ℝ) :
    substAutCounter (n := n) qVal cVal (MvPolynomial.X (Sum.inr 0)) = MvPolynomial.C qVal := by
  unfold substAutCounter
  simp

/-- `substAutCounter` replaces the counter variable `X (Sum.inr 1)` by `C cVal`. -/
@[simp]
theorem substAutCounter_X_inr_one {n : ℕ} (qVal cVal : ℝ) :
    substAutCounter (n := n) qVal cVal (MvPolynomial.X (Sum.inr 1)) = MvPolynomial.C cVal := by
  unfold substAutCounter
  simp

/-- `substAutCounter` fixes constants `C a`. -/
theorem substAutCounter_C {n : ℕ} (qVal cVal a : ℝ) :
    substAutCounter (n := n) qVal cVal (MvPolynomial.C a) = MvPolynomial.C a := by
  unfold substAutCounter
  simp

/-- Substitute `(fPoly(x), qVal, cVal)` into `B(x, ξ, ℓ)`. -/
noncomputable def substStepAutCounter {n : ℕ} (fPoly : Fin n → MvPolynomial (Fin n) ℝ)
    (qVal cVal : ℝ) :
    MvPolynomial (Fin n ⊕ Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin n ⊕ Fin 2) ℝ :=
  MvPolynomial.aeval
    (Sum.elim (fun j ↦ liftState2 (fPoly j))
      (fun idx ↦ if idx = 0 then MvPolynomial.C qVal else MvPolynomial.C cVal))

/-- `substStepAutCounter` replaces `X (Sum.inl j)` by `liftState2 (fPoly j)`. -/
@[simp]
theorem substStepAutCounter_X_inl {n : ℕ} (fPoly : Fin n → MvPolynomial (Fin n) ℝ)
    (qVal cVal : ℝ) (j : Fin n) :
    substStepAutCounter fPoly qVal cVal (MvPolynomial.X (Sum.inl j)) = liftState2 (fPoly j) := by
  unfold substStepAutCounter
  simp

/-- `substStepAutCounter` replaces `X (Sum.inr 0)` by `C qVal`. -/
@[simp]
theorem substStepAutCounter_X_inr_zero {n : ℕ} (fPoly : Fin n → MvPolynomial (Fin n) ℝ)
    (qVal cVal : ℝ) :
    substStepAutCounter fPoly qVal cVal (MvPolynomial.X (Sum.inr 0)) = MvPolynomial.C qVal := by
  unfold substStepAutCounter
  simp

/-- `substStepAutCounter` replaces `X (Sum.inr 1)` by `C cVal`. -/
@[simp]
theorem substStepAutCounter_X_inr_one {n : ℕ} (fPoly : Fin n → MvPolynomial (Fin n) ℝ)
    (qVal cVal : ℝ) :
    substStepAutCounter fPoly qVal cVal (MvPolynomial.X (Sum.inr 1)) = MvPolynomial.C cVal := by
  unfold substStepAutCounter
  simp

/-- `substStepAutCounter` fixes constants `C a`. -/
theorem substStepAutCounter_C {n : ℕ} (fPoly : Fin n → MvPolynomial (Fin n) ℝ)
    (qVal cVal a : ℝ) :
    substStepAutCounter fPoly qVal cVal (MvPolynomial.C a) = MvPolynomial.C a := by
  unfold substStepAutCounter
  simp

/-- Real-valued function `(x, q, ℓ) ↦ B(x, q, ℓ)` induced by a polynomial
`B : MvPolynomial (Fin n ⊕ Fin 2) ℝ` on finite automaton states `Fin mQ`. -/
noncomputable def evalProductPoly {n mQ : ℕ} (B : MvPolynomial (Fin n ⊕ Fin 2) ℝ)
    (x : Fin n → ℝ) (q : Fin mQ) (ℓ : ℕ) : ℝ :=
  MvPolynomial.eval (Sum.elim x (fun idx ↦ if idx = 0 then ((q : ℕ) : ℝ) else (ℓ : ℝ))) B

private theorem eval_liftState2 {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ)
    (u : Fin 2 → ℝ) :
    MvPolynomial.eval (Sum.elim x u) (liftState2 p) = MvPolynomial.eval x p := by
  unfold liftState2
  rw [MvPolynomial.eval_rename]
  rfl

private theorem eval_substAutCounter {n : ℕ} (qVal cVal : ℝ)
    (p : MvPolynomial (Fin n ⊕ Fin 2) ℝ) (x : Fin n → ℝ) (u : Fin 2 → ℝ) :
    MvPolynomial.eval (Sum.elim x u) (substAutCounter qVal cVal p) =
      MvPolynomial.eval (Sum.elim x (fun idx ↦ if idx = 0 then qVal else cVal)) p := by
  unfold substAutCounter
  rw [eval_aeval_eq]
  congr 2
  funext s
  cases s with
  | inl j => simp
  | inr idx =>
    fin_cases idx <;> simp

private theorem eval_substStepAutCounter {n : ℕ} (fPoly : Fin n → MvPolynomial (Fin n) ℝ)
    (qVal cVal : ℝ) (p : MvPolynomial (Fin n ⊕ Fin 2) ℝ) (x : Fin n → ℝ) (u : Fin 2 → ℝ) :
    MvPolynomial.eval (Sum.elim x u) (substStepAutCounter fPoly qVal cVal p) =
      MvPolynomial.eval
        (Sum.elim (fun j ↦ MvPolynomial.eval x (fPoly j))
          (fun idx ↦ if idx = 0 then qVal else cVal)) p := by
  unfold substStepAutCounter
  rw [eval_aeval_eq]
  congr 2
  funext s
  cases s with
  | inl j =>
    simp only [Sum.elim_inl]
    exact eval_liftState2 (fPoly j) x u
  | inr idx =>
    fin_cases idx <;> simp

/-- Sign-repaired sum-of-squares certificate for a synchronous-product CBBC
(`eq:sos_1`–`eq:sos_5`, `main.tex:521-539`), correcting the inverted signs on `eq:sos_4` and
`eq:sos_5` so that `B(x, \hat{\xi}, \ell) - B(f(x), j, \ell) - λ^T g_σ(x)` and
`B(x, \hat{\xi}, \ell) - B(f(x), j, \ell + 1) - λ^T g_σ(x)` are SOS. -/
structure ProductSOSCertificate {n mQ mX m0 : ℕ} {Symbol : Type*}
    (S : DiscreteSystem (Fin n → ℝ)) (L : (Fin n → ℝ) → Symbol) (A : NA.Buchi (Fin mQ) Symbol)
    (k : ℕ) (fPoly : Fin n → MvPolynomial (Fin n) ℝ)
    (g : Fin mX → MvPolynomial (Fin n) ℝ) (g0 : Fin m0 → MvPolynomial (Fin n) ℝ)
    (mLabel : Symbol → ℕ) (gLabel : ∀ σ : Symbol, Fin (mLabel σ) → MvPolynomial (Fin n) ℝ)
    (B : MvPolynomial (Fin n ⊕ Fin 2) ℝ) where
  /-- Polynomial transition map `S.step`. -/
  step_eq : ∀ x ∈ S.stateSet, S.step x = fun j ↦ MvPolynomial.eval x (fPoly j)
  /-- `g` describes `\Xx`. -/
  stateSet_eq : S.stateSet = BasicSemialgebraic g
  /-- `g0` describes `\Xx_0`. -/
  init_eq : S.init = BasicSemialgebraic g0
  /-- `gLabel σ` describes `\Xx_σ = {x ∈ \Xx | L x = σ}`. -/
  label_eq : ∀ σ : Symbol, { x ∈ S.stateSet | L x = σ } = BasicSemialgebraic (gLabel σ)
  /-- Strict margin `ε > 0`. -/
  eps : ℝ
  /-- Positivity of `ε`. -/
  eps_pos : 0 < eps
  /-- SOS multipliers for conditions (31)–(32). -/
  lam0 : Fin mQ → Fin m0 → MvPolynomial (Fin n ⊕ Fin 2) ℝ
  /-- Each multiplier in `lam0` is SOS. -/
  lam0_sos : ∀ q r, IsSumSq (lam0 q r)
  /-- SOS multipliers for condition (33). -/
  lamX : Fin mQ → Fin mX → MvPolynomial (Fin n ⊕ Fin 2) ℝ
  /-- Each multiplier in `lamX` is SOS. -/
  lamX_sos : ∀ q r, IsSumSq (lamX q r)
  /-- SOS multipliers for conditions (34)–(35). -/
  lamLabel : ∀ σ : Symbol, Fin (k + 1) → Fin mQ → Fin mQ → Fin (mLabel σ) →
    MvPolynomial (Fin n ⊕ Fin 2) ℝ
  /-- Each multiplier in `lamLabel` is SOS. -/
  lamLabel_sos : ∀ σ ℓ q q' r, IsSumSq (lamLabel σ ℓ q q' r)
  /-- Condition (31) (`eq:sos_1`). -/
  cond1 : ∀ q ∈ A.start \ A.accept,
    IsSumSq (-substAutCounter (q : ℕ) 0 B - ∑ r : Fin m0, lam0 q r * liftState2 (g0 r))
  /-- Condition (32) (`eq:sos_2`). -/
  cond2 : ∀ q ∈ A.start ∩ A.accept,
    IsSumSq (-substAutCounter (q : ℕ) 1 B - ∑ r : Fin m0, lam0 q r * liftState2 (g0 r))
  /-- Condition (33) (`eq:sos_3`). -/
  cond3 : ∀ q ∈ A.accept,
    IsSumSq (substAutCounter (q : ℕ) ((k + 1 : ℕ) : ℝ) B -
      ∑ r : Fin mX, lamX q r * liftState2 (g r) - MvPolynomial.C eps)
  /-- Repaired condition (34) (`eq:sos_4` with corrected sign):
  `B(x, q, ℓ) - B(f(x), q', ℓ) - λ_σ^T g_σ(x)` is SOS. -/
  cond4 : ∀ (σ : Symbol) (ℓ : Fin (k + 1)) (q q' : Fin mQ), A.Tr q σ q' → q' ∉ A.accept →
    IsSumSq (substAutCounter (q : ℕ) (ℓ : ℕ) B - substStepAutCounter fPoly (q' : ℕ) (ℓ : ℕ) B -
      ∑ r : Fin (mLabel σ), lamLabel σ ℓ q q' r * liftState2 (gLabel σ r))
  /-- Repaired condition (35) (`eq:sos_5` with corrected sign):
  `B(x, q, ℓ) - B(f(x), q', ℓ + 1) - λ_σ^T g_σ(x)` is SOS. -/
  cond5 : ∀ (σ : Symbol) (ℓ : Fin (k + 1)) (q q' : Fin mQ), A.Tr q σ q' → q' ∈ A.accept →
    IsSumSq (substAutCounter (q : ℕ) (ℓ : ℕ) B -
      substStepAutCounter fPoly (q' : ℕ) ((ℓ : ℕ) + 1 : ℕ) B -
      ∑ r : Fin (mLabel σ), lamLabel σ ℓ q q' r * liftState2 (gLabel σ r))

/-- Repaired Lemma 2 (`main.tex:536-539`): if `B` admits a sign-repaired `ProductSOSCertificate`,
then `evalProductPoly B` is a product CBBC satisfying Definition 4.1 (`eq:prod_cond_1`–
`eq:prod_cond_5`). -/
theorem isProductCoBuchiBarrier_of_sos {n mQ mX m0 : ℕ} {Symbol : Type*}
    {S : DiscreteSystem (Fin n → ℝ)} {L : (Fin n → ℝ) → Symbol} {A : NA.Buchi (Fin mQ) Symbol}
    {k : ℕ} {fPoly : Fin n → MvPolynomial (Fin n) ℝ}
    {g : Fin mX → MvPolynomial (Fin n) ℝ} {g0 : Fin m0 → MvPolynomial (Fin n) ℝ}
    {mLabel : Symbol → ℕ} {gLabel : ∀ σ : Symbol, Fin (mLabel σ) → MvPolynomial (Fin n) ℝ}
    {B : MvPolynomial (Fin n ⊕ Fin 2) ℝ}
    (cert : ProductSOSCertificate S L A k fPoly g g0 mLabel gLabel B) :
    IsProductCoBuchiBarrier S L A k (evalProductPoly B) where
  init_not_acc x hx q hq := by
    rw [cert.init_eq, mem_basicSemialgebraic_iff] at hx
    let u : Fin 2 → ℝ := fun idx ↦ if idx = 0 then ((q : ℕ) : ℝ) else 0
    have hnn := eval_nonneg_of_isSumSq (Sum.elim x u) (cert.cond1 q hq)
    have hmul := sum_eval_mul_nonneg liftState2 (Sum.elim x u) x
      (fun p ↦ eval_liftState2 p x u) (cert.lam0 q) g0 (cert.lam0_sos q) hx
    simp only [map_sub, map_neg, eval_substAutCounter] at hnn
    change MvPolynomial.eval
      (Sum.elim x (fun idx ↦ if idx = 0 then ((q : ℕ) : ℝ) else ((0 : ℕ) : ℝ))) B ≤ 0
    simp only [Nat.cast_zero]
    linarith
  init_acc x hx q hq := by
    rw [cert.init_eq, mem_basicSemialgebraic_iff] at hx
    let u : Fin 2 → ℝ := fun idx ↦ if idx = 0 then ((q : ℕ) : ℝ) else 1
    have hnn := eval_nonneg_of_isSumSq (Sum.elim x u) (cert.cond2 q hq)
    have hmul := sum_eval_mul_nonneg liftState2 (Sum.elim x u) x
      (fun p ↦ eval_liftState2 p x u) (cert.lam0 q) g0 (cert.lam0_sos q) hx
    simp only [map_sub, map_neg, eval_substAutCounter] at hnn
    change MvPolynomial.eval
      (Sum.elim x (fun idx ↦ if idx = 0 then ((q : ℕ) : ℝ) else ((1 : ℕ) : ℝ))) B ≤ 0
    simp only [Nat.cast_one]
    linarith
  exceed_pos x hx q hq := by
    rw [cert.stateSet_eq, mem_basicSemialgebraic_iff] at hx
    let u : Fin 2 → ℝ := fun idx ↦ if idx = 0 then ((q : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)
    have hnn := eval_nonneg_of_isSumSq (Sum.elim x u) (cert.cond3 q hq)
    have hmul := sum_eval_mul_nonneg liftState2 (Sum.elim x u) x
      (fun p ↦ eval_liftState2 p x u) (cert.lamX q) g (cert.lamX_sos q) hx
    simp only [map_sub, eval_substAutCounter, MvPolynomial.eval_C] at hnn
    have heps := cert.eps_pos
    change 0 < MvPolynomial.eval (Sum.elim x u) B
    linarith
  step_not_acc x hx ℓ hℓ q q' htr hnot := by
    have hmem : x ∈ { y ∈ S.stateSet | L y = L x } := ⟨hx, rfl⟩
    rw [cert.label_eq (L x), mem_basicSemialgebraic_iff] at hmem
    let ℓ' : Fin (k + 1) := ⟨ℓ, Nat.lt_succ_of_le hℓ⟩
    let u : Fin 2 → ℝ := fun idx ↦ if idx = 0 then ((q : ℕ) : ℝ) else (ℓ : ℝ)
    have hnn := eval_nonneg_of_isSumSq (Sum.elim x u) (cert.cond4 (L x) ℓ' q q' htr hnot)
    have hmul := sum_eval_mul_nonneg liftState2 (Sum.elim x u) x
      (fun p ↦ eval_liftState2 p x u) (cert.lamLabel (L x) ℓ' q q') (gLabel (L x))
      (cert.lamLabel_sos (L x) ℓ' q q') hmem
    simp only [map_sub, eval_substAutCounter, eval_substStepAutCounter] at hnn
    change MvPolynomial.eval
        (Sum.elim (S.step x) (fun idx ↦ if idx = 0 then ((q' : ℕ) : ℝ) else (ℓ : ℝ))) B ≤
      MvPolynomial.eval
        (Sum.elim x (fun idx ↦ if idx = 0 then ((q : ℕ) : ℝ) else (ℓ : ℝ))) B
    rw [cert.step_eq x hx]
    linarith
  step_acc x hx ℓ hℓ q q' htr hacc := by
    have hmem : x ∈ { y ∈ S.stateSet | L y = L x } := ⟨hx, rfl⟩
    rw [cert.label_eq (L x), mem_basicSemialgebraic_iff] at hmem
    let ℓ' : Fin (k + 1) := ⟨ℓ, Nat.lt_succ_of_le hℓ⟩
    let u : Fin 2 → ℝ := fun idx ↦ if idx = 0 then ((q : ℕ) : ℝ) else (ℓ : ℝ)
    have hnn := eval_nonneg_of_isSumSq (Sum.elim x u) (cert.cond5 (L x) ℓ' q q' htr hacc)
    have hmul := sum_eval_mul_nonneg liftState2 (Sum.elim x u) x
      (fun p ↦ eval_liftState2 p x u) (cert.lamLabel (L x) ℓ' q q') (gLabel (L x))
      (cert.lamLabel_sos (L x) ℓ' q q') hmem
    simp only [map_sub, eval_substAutCounter, eval_substStepAutCounter] at hnn
    change MvPolynomial.eval
        (Sum.elim (S.step x) (fun idx ↦ if idx = 0 then ((q' : ℕ) : ℝ) else ((ℓ + 1 : ℕ) : ℝ))) B ≤
      MvPolynomial.eval
        (Sum.elim x (fun idx ↦ if idx = 0 then ((q : ℕ) : ℝ) else (ℓ : ℝ))) B
    rw [cert.step_eq x hx]
    linarith

/-! ### Counterexample to literal Lemma 2 (`eq:sos_4`–`eq:sos_5`, `main.tex:529-539`) -/

/-- Literal printed sign convention of Lemma 2 (`eq:sos_1`–`eq:sos_5`, `main.tex:521-539`),
where `eq:sos_4` and `eq:sos_5` require `-\Bb(x, q, \ell) + \Bb(f(x), q', \ell) - λ^T g_σ(x)`
(resp. `+\Bb(f(x), q', \ell + 1)`) to be SOS, and `B` itself is also SOS (`main.tex:537`). -/
structure LiteralProductSOSCertificate {n mQ mX m0 : ℕ} {Symbol : Type*}
    (S : DiscreteSystem (Fin n → ℝ)) (L : (Fin n → ℝ) → Symbol) (A : NA.Buchi (Fin mQ) Symbol)
    (k : ℕ) (fPoly : Fin n → MvPolynomial (Fin n) ℝ)
    (g : Fin mX → MvPolynomial (Fin n) ℝ) (g0 : Fin m0 → MvPolynomial (Fin n) ℝ)
    (mLabel : Symbol → ℕ) (gLabel : ∀ σ : Symbol, Fin (mLabel σ) → MvPolynomial (Fin n) ℝ)
    (B : MvPolynomial (Fin n ⊕ Fin 2) ℝ) where
  /-- `B` itself is SOS (matching the literal wording "a sum-of-squares polynomial `\Bb`" in
  `main.tex:537`). -/
  barrier_sos : IsSumSq B
  /-- Polynomial transition map `S.step`. -/
  step_eq : ∀ x ∈ S.stateSet, S.step x = fun j ↦ MvPolynomial.eval x (fPoly j)
  /-- `g` describes `\Xx`. -/
  stateSet_eq : S.stateSet = BasicSemialgebraic g
  /-- `g0` describes `\Xx_0`. -/
  init_eq : S.init = BasicSemialgebraic g0
  /-- `gLabel σ` describes `\Xx_σ = {x ∈ \Xx | L x = σ}`. -/
  label_eq : ∀ σ : Symbol, { x ∈ S.stateSet | L x = σ } = BasicSemialgebraic (gLabel σ)
  /-- Strict margin `ε > 0`. -/
  eps : ℝ
  /-- Positivity of `ε`. -/
  eps_pos : 0 < eps
  /-- SOS multipliers for conditions (31)–(32). -/
  lam0 : Fin mQ → Fin m0 → MvPolynomial (Fin n ⊕ Fin 2) ℝ
  /-- Each multiplier in `lam0` is SOS. -/
  lam0_sos : ∀ q r, IsSumSq (lam0 q r)
  /-- SOS multipliers for condition (33). -/
  lamX : Fin mQ → Fin mX → MvPolynomial (Fin n ⊕ Fin 2) ℝ
  /-- Each multiplier in `lamX` is SOS. -/
  lamX_sos : ∀ q r, IsSumSq (lamX q r)
  /-- SOS multipliers for conditions (34)–(35). -/
  lamLabel : ∀ σ : Symbol, Fin (k + 1) → Fin mQ → Fin mQ → Fin (mLabel σ) →
    MvPolynomial (Fin n ⊕ Fin 2) ℝ
  /-- Each multiplier in `lamLabel` is SOS. -/
  lamLabel_sos : ∀ σ ℓ q q' r, IsSumSq (lamLabel σ ℓ q q' r)
  /-- Condition (31) (`eq:sos_1`). -/
  cond1 : ∀ q ∈ A.start \ A.accept,
    IsSumSq (-substAutCounter (q : ℕ) 0 B - ∑ r : Fin m0, lam0 q r * liftState2 (g0 r))
  /-- Condition (32) (`eq:sos_2`). -/
  cond2 : ∀ q ∈ A.start ∩ A.accept,
    IsSumSq (-substAutCounter (q : ℕ) 1 B - ∑ r : Fin m0, lam0 q r * liftState2 (g0 r))
  /-- Condition (33) (`eq:sos_3`). -/
  cond3 : ∀ q ∈ A.accept,
    IsSumSq (substAutCounter (q : ℕ) ((k + 1 : ℕ) : ℝ) B -
      ∑ r : Fin mX, lamX q r * liftState2 (g r) - MvPolynomial.C eps)
  /-- Literal printed condition (34) (`eq:sos_4`, `main.tex:529`). -/
  cond4_literal : ∀ (σ : Symbol) (ℓ : Fin (k + 1)) (q q' : Fin mQ), A.Tr q σ q' → q' ∉ A.accept →
    IsSumSq (-substAutCounter (q : ℕ) (ℓ : ℕ) B + substStepAutCounter fPoly (q' : ℕ) (ℓ : ℕ) B -
      ∑ r : Fin (mLabel σ), lamLabel σ ℓ q q' r * liftState2 (gLabel σ r))
  /-- Literal printed condition (35) (`eq:sos_5`, `main.tex:530`). -/
  cond5_literal : ∀ (σ : Symbol) (ℓ : Fin (k + 1)) (q q' : Fin mQ), A.Tr q σ q' → q' ∈ A.accept →
    IsSumSq (-substAutCounter (q : ℕ) (ℓ : ℕ) B +
      substStepAutCounter fPoly (q' : ℕ) ((ℓ : ℕ) + 1 : ℕ) B -
      ∑ r : Fin (mLabel σ), lamLabel σ ℓ q q' r * liftState2 (gLabel σ r))

/-- Public counterexample to literal Lemma 2 (`eq:sos_4`–`eq:sos_5`, `main.tex:529-539`):
there exist a 1D polynomial discrete-time system `S` with basic closed semi-algebraic state,
initial, and label sets, a 2-state automaton `A`, bound `k = 1`, and an SOS polynomial
`B(x, ξ, ℓ) = x^2 + ℓ^2` satisfying every hypothesis of `LiteralProductSOSCertificate`, yet
`evalProductPoly B` fails to be a product CBBC and `TR(S, L) ⊈ L(A_{c,1})`. -/
theorem literalProductSOS_not_implies_isProductCoBuchiBarrier :
    ∃ (S : DiscreteSystem (Fin 1 → ℝ)) (L : (Fin 1 → ℝ) → Unit) (A : NA.Buchi (Fin 2) Unit)
      (fPoly : Fin 1 → MvPolynomial (Fin 1) ℝ) (g : Fin 2 → MvPolynomial (Fin 1) ℝ)
      (g0 : Fin 1 → MvPolynomial (Fin 1) ℝ) (gLabel : Unit → Fin 2 → MvPolynomial (Fin 1) ℝ)
      (B : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ),
      Nonempty (LiteralProductSOSCertificate S L A 1 fPoly g g0 (fun _ ↦ 2) gLabel B) ∧
        ¬ IsProductCoBuchiBarrier S L A 1 (evalProductPoly B) ∧
        ¬ S.traces L ≤ language (toBoundedUCA A 1) := by
  let g : Fin 2 → MvPolynomial (Fin 1) ℝ :=
    ![MvPolynomial.X 0, MvPolynomial.C 1 - MvPolynomial.X 0]
  let g0 : Fin 1 → MvPolynomial (Fin 1) ℝ := ![-(MvPolynomial.X 0 * MvPolynomial.X 0)]
  let fPoly : Fin 1 → MvPolynomial (Fin 1) ℝ := ![MvPolynomial.X 0]
  let S : DiscreteSystem (Fin 1 → ℝ) :=
    { stateSet := BasicSemialgebraic g
      init := BasicSemialgebraic g0
      init_subset := by
        intro x hx
        rw [mem_basicSemialgebraic_iff] at hx ⊢
        have h0 : 0 ≤ -(x 0 * x 0) := by simpa [g0] using hx 0
        have hx0 : x 0 = 0 := by nlinarith
        intro r
        fin_cases r <;> simp [g, hx0]
      step := id
      step_mapsTo := Set.mapsTo_id _ }
  let L : (Fin 1 → ℝ) → Unit := fun _ ↦ ()
  let A : NA.Buchi (Fin 2) Unit :=
    { Tr := fun _ _ q' ↦ q' = 1
      start := {0}
      accept := {1} }
  let xVar : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ := MvPolynomial.X (Sum.inl 0)
  let lVar : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ := MvPolynomial.X (Sum.inr 1)
  let B : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ := xVar * xVar + lVar * lVar
  have hB_sos : IsSumSq B := by
    have h1 : IsSumSq (lVar * lVar) := by
      have h0 := IsSumSq.sq_add lVar IsSumSq.zero
      rw [add_zero] at h0
      exact h0
    exact IsSumSq.sq_add xVar h1
  have hsubst : ∀ (qVal cVal : ℝ),
      substAutCounter qVal cVal B = xVar * xVar + MvPolynomial.C (cVal * cVal) := by
    intro qVal cVal
    simp [B, xVar, lVar, substAutCounter]
  have hsubstStep : ∀ (qVal cVal : ℝ),
      substStepAutCounter fPoly qVal cVal B = xVar * xVar + MvPolynomial.C (cVal * cVal) := by
    intro qVal cVal
    simp [B, xVar, lVar, fPoly, substStepAutCounter, liftState2]
  have h1_sos : IsSumSq (1 : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ) := by
    have h0 := IsSumSq.sq_add (1 : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ) IsSumSq.zero
    rw [mul_one, add_zero] at h0
    exact h0
  have hC4 : (MvPolynomial.C (4 : ℝ) : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ) = 4 := by
    simpa using (map_ofNat (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 1 ⊕ Fin 2) ℝ) 4)
  have hcert : LiteralProductSOSCertificate S L A 1 fPoly g g0 (fun _ ↦ 2) (fun _ ↦ g) B :=
    { barrier_sos := hB_sos
      step_eq := fun x _ ↦ by
        funext j
        fin_cases j
        simp [S, fPoly]
      stateSet_eq := rfl
      init_eq := rfl
      label_eq := fun _ ↦ by ext x; simp [S, L]
      eps := 1
      eps_pos := zero_lt_one
      lam0 := fun _ _ ↦ 1
      lam0_sos := fun _ _ ↦ h1_sos
      lamX := fun _ _ ↦ 0
      lamX_sos := fun _ _ ↦ IsSumSq.zero
      lamLabel := fun _ _ _ _ _ ↦ 0
      lamLabel_sos := fun _ _ _ _ _ ↦ IsSumSq.zero
      cond1 := fun q hq ↦ by
        rw [hsubst]
        have heq : -(xVar * xVar + MvPolynomial.C ((0 : ℝ) * 0)) -
            ∑ r : Fin 1, (1 : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ) * liftState2 (g0 r) = 0 := by
          simp [g0, liftState2, xVar]
        rw [heq]
        exact IsSumSq.zero
      cond2 := fun q hq ↦ by
        exfalso
        have h0 : q = 0 := hq.1
        have h1 : q = 1 := hq.2
        exact absurd (h0.symm.trans h1) (by decide)
      cond3 := fun q _ ↦ by
        rw [hsubst]
        have heq : xVar * xVar + MvPolynomial.C ((((1 + 1 : ℕ) : ℝ)) * ((1 + 1 : ℕ) : ℝ)) -
            ∑ r : Fin 2, (0 : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ) * liftState2 (g r) -
            MvPolynomial.C 1 =
            xVar * xVar + ((1 : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ) * 1 +
              ((1 : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ) * 1 +
                ((1 : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ) * 1 + 0))) := by
          simp only [Finset.sum_const_zero, zero_mul, sub_zero, Nat.cast_add, Nat.cast_one,
            mul_one, add_zero, map_one]
          norm_num [hC4]
          ring
        rw [heq]
        exact IsSumSq.sq_add xVar
          (IsSumSq.sq_add 1 (IsSumSq.sq_add 1 (IsSumSq.sq_add 1 IsSumSq.zero)))
      cond4_literal := fun _ _ _ q' htr hnot ↦ absurd htr hnot
      cond5_literal := fun _ ℓ q q' _ _ ↦ by
        rw [hsubst, hsubstStep]
        fin_cases ℓ
        · have heq : -(xVar * xVar + MvPolynomial.C (((0 : ℕ) : ℝ) * ((0 : ℕ) : ℝ))) +
              (xVar * xVar + MvPolynomial.C ((((0 : ℕ) + 1 : ℕ) : ℝ) * (((0 : ℕ) + 1 : ℕ) : ℝ))) -
              ∑ r : Fin 2, (0 : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ) * liftState2 (g r) =
              (1 : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ) * 1 + 0 := by
            simp only [Finset.sum_const_zero, zero_mul, sub_zero]
            norm_num
          rw [heq]
          exact IsSumSq.sq_add 1 IsSumSq.zero
        · have heq : -(xVar * xVar + MvPolynomial.C (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ))) +
              (xVar * xVar + MvPolynomial.C ((((1 : ℕ) + 1 : ℕ) : ℝ) * (((1 : ℕ) + 1 : ℕ) : ℝ))) -
              ∑ r : Fin 2, (0 : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ) * liftState2 (g r) =
              (1 : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ) * 1 +
                ((1 : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ) * 1 +
                  ((1 : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ) * 1 + 0)) := by
            simp only [Finset.sum_const_zero, zero_mul, sub_zero]
            norm_num [hC4]
          rw [heq]
          exact IsSumSq.sq_add 1 (IsSumSq.sq_add 1 (IsSumSq.sq_add 1 IsSumSq.zero)) }
  refine ⟨S, L, A, fPoly, g, g0, fun _ ↦ g, B, ⟨hcert⟩, ?_, ?_⟩
  · intro hbar
    have h0mem : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ S.stateSet := by
      intro r
      fin_cases r <;> simp [g]
    have hstep := hbar.step_acc (fun _ ↦ 0) h0mem 0 (Nat.zero_le 1) (0 : Fin 2) (1 : Fin 2) rfl rfl
    have hval : evalProductPoly B (S.step (fun _ ↦ 0)) (1 : Fin 2) 1 = 1 := by
      simp [evalProductPoly, B, xVar, lVar, S]
    have hval0 : evalProductPoly B (fun _ ↦ 0) (0 : Fin 2) 0 = 0 := by
      simp [evalProductPoly, B, xVar, lVar]
    linarith
  · intro hle
    have h0init : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ S.init := by
      intro r
      fin_cases r
      simp [g0]
    have hxs : S.IsStateSeq (S.stateSeq (fun _ ↦ 0)) := S.isStateSeq_stateSeq h0init
    have hw : (S.stateSeq (fun _ ↦ 0)).map L ∈ S.traces L :=
      (DiscreteSystem.mem_traces_iff S L _).mpr ⟨_, hxs, rfl⟩
    have hacc : (S.stateSeq (fun _ ↦ 0)).map L ∈ language (toBoundedUCA A 1) := hle hw
    rw [mem_language, boundedUCA_accepts_iff] at hacc
    let ρ : ωSequence (Fin 2) := ⟨fun t ↦ if t = 0 then 0 else 1⟩
    have hrun : (toBoundedUCA A 1).Run ((S.stateSeq (fun _ ↦ 0)).map L) ρ := by
      rw [run_toBoundedUCA_iff]
      refine ⟨?_, fun t ↦ ?_⟩
      · change (if (0 : ℕ) = 0 then (0 : Fin 2) else 1) ∈ ({0} : Set (Fin 2))
        simp
      · change (if t + 1 = 0 then (0 : Fin 2) else 1) = 1
        simp
    have hvis := hacc ρ hrun
    rw [toBoundedUCA_accept, toBoundedUCA_bound, visitsAtMost_iff_exists_finset] at hvis
    obtain ⟨I, hcard, hsub⟩ := hvis
    have h1 : 1 ∈ I := hsub 1 (by simp [ρ, A])
    have h2 : 2 ∈ I := hsub 2 (by simp [ρ, A])
    have hle2 : ({1, 2} : Finset ℕ) ⊆ I := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> assumption
    have hcard2 : 2 ≤ I.card := Finset.card_le_card hle2
    omega

end Papers.arxiv_2311_07695
