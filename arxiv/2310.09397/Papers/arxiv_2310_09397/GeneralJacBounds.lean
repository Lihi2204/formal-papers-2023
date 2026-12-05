module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer L. Gordon, Manav Kant, Eric Ma,
   Leonard J. Schulman, Andrei Staicu, "Identifiability of Product of Experts Models",
   arXiv:2310.09397 (v1), https://arxiv.org/abs/2310.09397. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2310_09397.AtomicPoly
public import Papers.arxiv_2310_09397.GeneralRecurrence
public import Papers.arxiv_2310_09397.PerturbedRoots
public import Papers.arxiv_2310_09397.SymmetricMethod

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# General-Prior Scaled Jacobian, Block Bounds (`L04`), and Permutation Bound (`L05`)

Defines the general-prior moment map `genPoeMap`, its line evaluation point `evalPointOfLine`, the
row-scaled Jacobian `scaledGenJac`, and proves `L04` and `L05` (with the `L05` exponent
counterexample).
-/

noncomputable section

public section

namespace Papers.arxiv_2310_09397

open Polynomial

/-! ### Moment map `genPoeMap`, line evaluation point, and scaled Jacobian `B` -/

/-- Embed a bivariate polynomial $P(\mathbf{x}, \mathbf{y})$ into the $j$-th latent coordinate
pair $(\mathbf{x}_j, \mathbf{y}_j) = (X_{2j}, X_{2j+1})$. -/
def pairEmbed {ℓ : ℕ} (j : Fin ℓ) (P : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial (Fin (2 * ℓ)) ℝ :=
  MvPolynomial.aeval
    ![MvPolynomial.X ⟨2 * j.1, by omega⟩, MvPolynomial.X ⟨2 * j.1 + 1, by omega⟩] P

/-- Unapplied formula for `pairEmbed`. -/
theorem pairEmbed_def {ℓ : ℕ} (j : Fin ℓ) :
    pairEmbed j = fun P : MvPolynomial (Fin 2) ℝ ↦ MvPolynomial.aeval
      ![MvPolynomial.X ⟨2 * j.1, by omega⟩, MvPolynomial.X ⟨2 * j.1 + 1, by omega⟩] P := by
  rfl

/-- Evaluation formula for `pairEmbed`. -/
@[simp] theorem eval_pairEmbed {ℓ : ℕ} (j : Fin ℓ) (P : MvPolynomial (Fin 2) ℝ)
    (z : Fin (2 * ℓ) → ℝ) :
    MvPolynomial.eval z (pairEmbed j P) =
      MvPolynomial.eval ![z ⟨2 * j.1, by omega⟩, z ⟨2 * j.1 + 1, by omega⟩] P := by
  rw [pairEmbed]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q ihP ihQ => rw [map_add, map_add, ihP, ihQ, map_add]
  | mul_X P k ih =>
    rw [map_mul, map_mul, ih, map_mul, MvPolynomial.aeval_X]
    fin_cases k <;> simp

private lemma pderiv_pairEmbed {ℓ : ℕ} (j m : Fin ℓ) (b : Fin 2)
    (P : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.pderiv ⟨2 * m.1 + b.1, by omega⟩ (pairEmbed j P) =
      if j = m then pairEmbed j (MvPolynomial.pderiv b P) else 0 := by
  rw [pairEmbed, MvPolynomial.pderiv_aeval, Fin.sum_univ_two]
  have hne0 : (⟨2 * j.1, by omega⟩ : Fin (2 * ℓ)) ≠ ⟨2 * m.1 + 1, by omega⟩ :=
    fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  have hne1 : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * ℓ)) ≠ ⟨2 * m.1, by omega⟩ :=
    fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  fin_cases b <;> by_cases hj : j = m
  · subst hj
    dsimp; rw [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne hne1]
    simp [pairEmbed]
  · have h0 : (⟨2 * j.1, by omega⟩ : Fin (2 * ℓ)) ≠ ⟨2 * m.1, by omega⟩ := fun h ↦
      hj (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    dsimp; rw [MvPolynomial.pderiv_X_of_ne h0, MvPolynomial.pderiv_X_of_ne hne1]; simp [hj]
  · subst hj
    dsimp; rw [MvPolynomial.pderiv_X_of_ne hne0, MvPolynomial.pderiv_X_self]; simp [pairEmbed]
  · have h1 : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * ℓ)) ≠ ⟨2 * m.1 + 1, by omega⟩ := fun h ↦
      hj (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    dsimp; rw [MvPolynomial.pderiv_X_of_ne hne0, MvPolynomial.pderiv_X_of_ne h1]; simp [hj]

private lemma pderiv_finset_prod {σ ι : Type*} [DecidableEq ι] (k : σ) (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) :
    MvPolynomial.pderiv k (∏ j ∈ s, f j) =
      ∑ j ∈ s, (∏ r ∈ s.erase j, f r) * MvPolynomial.pderiv k (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, MvPolynomial.pderiv_mul, ih, Finset.sum_insert has,
      Finset.erase_insert has, Finset.mul_sum]
    have hsum : ∑ i ∈ s, f a * ((∏ r ∈ s.erase i, f r) * MvPolynomial.pderiv k (f i)) =
        ∑ i ∈ s, (∏ r ∈ (insert a s).erase i, f r) * MvPolynomial.pderiv k (f i) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have haj : a ≠ j := (ne_of_mem_of_not_mem hj has).symm
      have hae : a ∉ s.erase j := fun h ↦ has (Finset.mem_of_mem_erase h)
      rw [Finset.erase_insert_of_ne haj, Finset.prod_insert hae, mul_assoc]
    rw [hsum, mul_comm (MvPolynomial.pderiv k (f a)), add_comm]

private lemma pderiv_univ_pairEmbed_prod {ℓ : ℕ} (m : Fin ℓ) (b : Fin 2)
    (P : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.pderiv ⟨2 * m.1 + b.1, by omega⟩ (∏ j : Fin ℓ, pairEmbed j P) =
      (∏ r ∈ Finset.univ.erase m, pairEmbed r P) * pairEmbed m (MvPolynomial.pderiv b P) := by
  rw [pderiv_finset_prod, Finset.sum_eq_single m]
  · rw [pderiv_pairEmbed, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · intro j _ hjm; rw [pderiv_pairEmbed, ite_eq_right_iff.mpr fun h ↦ absurd h hjm, mul_zero]
  · intro hm; exact absurd (Finset.mem_univ m) hm

/-- General-prior polynomial moment map
$(\mathbf{x}_0, \mathbf{y}_0, \dots, \mathbf{x}_{\ell-1}, \mathbf{y}_{\ell-1}) \mapsto
(q_2, q_5, \dots, q_{2(n+1)}, q_{4(n+1)+1}, \dots)$. -/
def genPoeMap (ℓ : ℕ) (γ : ℝ) : Fin (2 * ℓ) → MvPolynomial (Fin (2 * ℓ)) ℝ :=
  fun i ↦ ∏ j : Fin ℓ,
    pairEmbed j (genR γ (if i.1 % 2 = 0 then 2 * (i.1 / 2 + 1) else 4 * (i.1 / 2 + 1) + 1))

/-- Unapplied formula for `genPoeMap`. -/
theorem genPoeMap_def (ℓ : ℕ) (γ : ℝ) :
    genPoeMap ℓ γ = fun i ↦ ∏ j : Fin ℓ, pairEmbed j
      (genR γ (if i.1 % 2 = 0 then 2 * (i.1 / 2 + 1) else 4 * (i.1 / 2 + 1) + 1)) := by
  rfl

/-- Evaluation formula for `genPoeMap`. -/
@[simp] theorem genPoeMap_apply (ℓ : ℕ) (γ : ℝ) (i : Fin (2 * ℓ)) :
    genPoeMap ℓ γ i = ∏ j : Fin ℓ, pairEmbed j
      (genR γ (if i.1 % 2 = 0 then 2 * (i.1 / 2 + 1) else 4 * (i.1 / 2 + 1) + 1)) := by
  rfl

/-- Even coordinate $2n$ of `genPoeMap ℓ γ` computes $q_{2(n+1)}$. -/
theorem genPoeMap_even (ℓ : ℕ) (γ : ℝ) (n : Fin ℓ) :
    genPoeMap ℓ γ ⟨2 * n.1, by omega⟩ =
      ∏ j : Fin ℓ, pairEmbed j (genR γ (2 * (n.1 + 1))) := by
  rw [genPoeMap_apply]
  simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2)]

/-- Odd coordinate $2n + 1$ of `genPoeMap ℓ γ` computes $q_{4(n+1)+1}$. -/
theorem genPoeMap_odd (ℓ : ℕ) (γ : ℝ) (n : Fin ℓ) :
    genPoeMap ℓ γ ⟨2 * n.1 + 1, by omega⟩ =
      ∏ j : Fin ℓ, pairEmbed j (genR γ (4 * (n.1 + 1) + 1)) := by
  rw [genPoeMap_apply]
  simp only [show (2 * n.1 + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte,
    show (2 * n.1 + 1) / 2 = n.1 by omega]

/-- Point $(\gamma/2, d_0, \dots, \gamma/2, d_{\ell-1}) \in \mathbb{R}^{2\ell}$ on the line
$\mathbf{x}_j = \gamma/2$. -/
def evalPointOfLine (γ : ℝ) {ℓ : ℕ} (d : Fin ℓ → ℝ) : Fin (2 * ℓ) → ℝ :=
  fun k ↦ if k.1 % 2 = 0 then γ / 2 else d ⟨k.1 / 2, by omega⟩

/-- Unapplied formula for `evalPointOfLine`. -/
theorem evalPointOfLine_def (γ : ℝ) {ℓ : ℕ} (d : Fin ℓ → ℝ) :
    evalPointOfLine γ d = fun k ↦ if k.1 % 2 = 0 then γ / 2 else d ⟨k.1 / 2, by omega⟩ := by
  rfl

/-- Entrywise evaluation of `evalPointOfLine`. -/
theorem evalPointOfLine_apply (γ : ℝ) {ℓ : ℕ} (d : Fin ℓ → ℝ) (k : Fin (2 * ℓ)) :
    evalPointOfLine γ d k = if k.1 % 2 = 0 then γ / 2 else d ⟨k.1 / 2, by omega⟩ := by
  rfl

/-- Even coordinates of `evalPointOfLine γ d` equal $\gamma / 2$. -/
@[simp] theorem evalPointOfLine_even (γ : ℝ) {ℓ : ℕ} (d : Fin ℓ → ℝ) (j : Fin ℓ) :
    evalPointOfLine γ d ⟨2 * j.1, by omega⟩ = γ / 2 := by
  simp [evalPointOfLine_apply]

/-- Odd coordinates of `evalPointOfLine γ d` equal $d_j$. -/
@[simp] theorem evalPointOfLine_odd (γ : ℝ) {ℓ : ℕ} (d : Fin ℓ → ℝ) (j : Fin ℓ) :
    evalPointOfLine γ d ⟨2 * j.1 + 1, by omega⟩ = d j := by
  rw [evalPointOfLine_apply]
  simp [show (2 * j.1 + 1) % 2 = 1 by omega, show (2 * j.1 + 1) / 2 = j.1 by omega]

/-- Evaluating `pairEmbed j P` at `evalPointOfLine γ d` evaluates `P` at `![γ / 2, d j]`. -/
theorem eval_pairEmbed_evalPointOfLine (γ : ℝ) {ℓ : ℕ} (d : Fin ℓ → ℝ)
    (j : Fin ℓ) (P : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.eval (evalPointOfLine γ d) (pairEmbed j P) =
      MvPolynomial.eval ![γ / 2, d j] P := by
  rw [eval_pairEmbed, evalPointOfLine_even, evalPointOfLine_odd]

private def lineSRowPoly (γ : ℝ) {ℓ : ℕ} (i : Fin (2 * ℓ)) : ℝ[X] :=
  if i.1 % 2 = 0 then lineS γ (2 * (i.1 / 2 + 1) + 1) else lineS γ (4 * (i.1 / 2 + 1) + 2)

private lemma lineSRowPoly_mk (γ : ℝ) {ℓ : ℕ} (n : Fin ℓ) (a : Fin 2) :
    lineSRowPoly (ℓ := ℓ) γ ⟨2 * n.1 + a.1, by have := a.2; omega⟩ =
      if a = 0 then lineS γ (2 * (n.1 + 1) + 1) else lineS γ (4 * (n.1 + 1) + 2) := by
  fin_cases a
  · simp [lineSRowPoly, Nat.mul_div_right _ (by decide : 0 < 2)]
  · simp [lineSRowPoly, show (2 * n.1 + 1) % 2 = 1 by omega,
      show (2 * n.1 + 1) / 2 = n.1 by omega]

/-- Row scaling factor for row `i` of `scaledGenJac`. -/
def genJacRowScale {γ : ℝ} (hγ : 0 < γ) {ℓ : ℕ} (d : Fin ℓ → ℝ) (i : Fin (2 * ℓ)) : ℝ :=
  let n : Fin ℓ := ⟨i.1 / 2, by omega⟩
  (lineSRowPoly γ i).eval (d n) / ∏ k ∈ genRSet hγ ℓ n, (lineSRowPoly γ i).eval (d k)

/-- Row scaling factor at even row `2 * n`. -/
theorem genJacRowScale_even {γ : ℝ} (hγ : 0 < γ) {ℓ : ℕ} (d : Fin ℓ → ℝ) (n : Fin ℓ) :
    genJacRowScale hγ d ⟨2 * n.1, by omega⟩ =
      (lineS γ (2 * (n.1 + 1) + 1)).eval (d n) /
        ∏ k ∈ genRSet hγ ℓ n, (lineS γ (2 * (n.1 + 1) + 1)).eval (d k) := by
  dsimp only [genJacRowScale]
  have hn : (⟨2 * n.1 / 2, by omega⟩ : Fin ℓ) = n :=
    Fin.ext (Nat.mul_div_right _ (by decide : 0 < 2))
  have hi : (⟨2 * n.1, by omega⟩ : Fin (2 * ℓ)) = ⟨2 * n.1 + (0 : Fin 2).1, by omega⟩ := rfl
  rw [hn, hi, lineSRowPoly_mk]; rfl

/-- Row scaling factor at odd row `2 * n + 1`. -/
theorem genJacRowScale_odd {γ : ℝ} (hγ : 0 < γ) {ℓ : ℕ} (d : Fin ℓ → ℝ) (n : Fin ℓ) :
    genJacRowScale hγ d ⟨2 * n.1 + 1, by omega⟩ =
      (lineS γ (4 * (n.1 + 1) + 2)).eval (d n) /
        ∏ k ∈ genRSet hγ ℓ n, (lineS γ (4 * (n.1 + 1) + 2)).eval (d k) := by
  dsimp only [genJacRowScale]
  have hn : (⟨(2 * n.1 + 1) / 2, by omega⟩ : Fin ℓ) = n := Fin.ext (by dsimp; omega)
  have hi : (⟨2 * n.1 + 1, by omega⟩ : Fin (2 * ℓ)) = ⟨2 * n.1 + (1 : Fin 2).1, by omega⟩ := rfl
  rw [hn, hi, lineSRowPoly_mk]; simp

/-- Scaled Jacobian matrix $B$ obtained by multiplying each row of
`polyJacobianEval (genPoeMap ℓ γ) (evalPointOfLine γ d)` by `genJacRowScale hγ d`. -/
def scaledGenJac {γ : ℝ} (hγ : 0 < γ) {ℓ : ℕ} (d : Fin ℓ → ℝ) :
    Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) ℝ :=
  Matrix.diagonal (genJacRowScale hγ d) *
    polyJacobianEval (genPoeMap ℓ γ) (evalPointOfLine γ d)

/-- Unapplied formula for `scaledGenJac`. -/
theorem scaledGenJac_def {γ : ℝ} (hγ : 0 < γ) {ℓ : ℕ} (d : Fin ℓ → ℝ) :
    scaledGenJac hγ d = Matrix.diagonal (genJacRowScale hγ d) *
      polyJacobianEval (genPoeMap ℓ γ) (evalPointOfLine γ d) := by
  rfl

/-- Entrywise formula for `scaledGenJac`. -/
@[simp] theorem scaledGenJac_apply {γ : ℝ} (hγ : 0 < γ) {ℓ : ℕ} (d : Fin ℓ → ℝ)
    (i j : Fin (2 * ℓ)) :
    scaledGenJac hγ d i j = genJacRowScale hγ d i *
      polyJacobianEval (genPoeMap ℓ γ) (evalPointOfLine γ d) i j := by
  simp [scaledGenJac]

private lemma lineSRowPoly_ne_zero {γ : ℝ} (hγ : 0 < γ) {ℓ : ℕ} (d : Fin ℓ → ℝ)
    {n : Fin ℓ} (hd : ∀ k ∈ genRSet hγ ℓ n,
      (lineS γ (2 * (n.1 + 1) + 1)).eval (d k) ≠ 0 ∧
      (lineS γ (4 * (n.1 + 1) + 2)).eval (d k) ≠ 0)
    (a : Fin 2) {k : Fin ℓ} (hk : k ∈ genRSet hγ ℓ n) :
    (lineSRowPoly (ℓ := ℓ) γ ⟨2 * n.1 + a.1, by have := a.2; omega⟩).eval (d k) ≠ 0 := by
  rw [lineSRowPoly_mk]
  fin_cases a
  · simpa using (hd k hk).1
  · simpa using (hd k hk).2

/-- `scaledGenJac hγ d` is nonsingular if and only if the unscaled Jacobian at
`evalPointOfLine γ d` is nonsingular, whenever the row-scaling values on `genRSet` are
nonzero. -/
theorem scaledGenJac_det_ne_zero_iff {γ : ℝ} (hγ : 0 < γ) {ℓ : ℕ} (d : Fin ℓ → ℝ)
    (hd : ∀ n k : Fin ℓ, k ∈ genRSet hγ ℓ n →
      (lineS γ (2 * (n.1 + 1) + 1)).eval (d k) ≠ 0 ∧
      (lineS γ (4 * (n.1 + 1) + 2)).eval (d k) ≠ 0) :
    Matrix.det (scaledGenJac hγ d) ≠ 0 ↔
      Matrix.det (polyJacobianEval (genPoeMap ℓ γ) (evalPointOfLine γ d)) ≠ 0 := by
  rw [scaledGenJac_def, Matrix.det_mul, Matrix.det_diagonal]
  refine mul_ne_zero_iff_left (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
  let n : Fin ℓ := ⟨i.1 / 2, by omega⟩
  let a : Fin 2 := ⟨i.1 % 2, Nat.mod_lt _ (by omega)⟩
  have hi : i = ⟨2 * n.1 + a.1, by have := a.2; omega⟩ := Fin.ext (by dsimp [n, a]; omega)
  have hne : ∀ k ∈ genRSet hγ ℓ n, (lineSRowPoly γ i).eval (d k) ≠ 0 :=
    fun k hk ↦ hi ▸ lineSRowPoly_ne_zero hγ d (hd n) a hk
  exact div_ne_zero (hne n (L01_self_mem_RSet hγ n)) (Finset.prod_ne_zero_iff.mpr hne)

private lemma polyJacobianEval_genPoeMap_block {γ : ℝ} {ℓ : ℕ} (d : Fin ℓ → ℝ)
    (n m : Fin ℓ) (a b : Fin 2) :
    let i : Fin (2 * ℓ) := ⟨2 * n.1 + a.1, by have := a.2; omega⟩
    polyJacobianEval (genPoeMap ℓ γ) (evalPointOfLine γ d) i
        ⟨2 * m.1 + b.1, by have := b.2; omega⟩ =
      (∏ r ∈ Finset.univ.erase m, (lineSRowPoly γ i).eval (d r)) *
        polyJacobianEval (genPairMap γ (2 * (n.1 + 1))) ![γ / 2, d m] a b := by
  intro i
  rw [polyJacobianEval_apply, genPoeMap_apply, pderiv_univ_pairEmbed_prod, map_mul,
    eval_pairEmbed_evalPointOfLine, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [eval_pairEmbed_evalPointOfLine, show i = ⟨2 * n.1 + a.1, by have := a.2; omega⟩ from rfl,
      lineSRowPoly_mk]
    fin_cases a
    · simp only [add_zero, Nat.mul_mod_right, ↓reduceIte,
        Nat.mul_div_right _ (by decide : 0 < 2)]
      exact genR_eval_line γ (d r) (n := 2 * (n.1 + 1) + 1) (by omega)
    · simp only [show (2 * n.1 + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte,
        show (2 * n.1 + 1) / 2 = n.1 by omega]
      exact genR_eval_line γ (d r) (n := 4 * (n.1 + 1) + 2) (by omega)
  · rw [polyJacobianEval_apply, genPairMap_apply]
    fin_cases a <;> dsimp [i]
    · simp [Nat.mul_div_right _ (by decide : 0 < 2)]
    · simp [show (2 * n.1 + 1) % 2 = 1 by omega, show (2 * n.1 + 1) / 2 = n.1 by omega,
        show 2 * (2 * (n.1 + 1)) + 1 = 4 * (n.1 + 1) + 1 by omega]

private lemma prod_erase_eq_div_mul_compl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Finset ι) {m : ι} (hm : m ∈ R) (f : ι → ℝ) (hf : ∀ k ∈ R, f k ≠ 0) :
    (∏ r ∈ Finset.univ.erase m, f r) / (∏ k ∈ R, f k) =
      (∏ k ∈ Finset.univ \ R, f k) / f m := by
  have h1 : (∏ r ∈ Finset.univ.erase m, f r) =
      (∏ k ∈ R.erase m, f k) * ∏ k ∈ Finset.univ \ R, f k := by
    rw [← Finset.prod_union]
    · congr 1; ext x; simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_union,
        Finset.mem_sdiff, true_and, and_true]
      exact ⟨fun h ↦ by by_cases hx : x ∈ R <;> tauto,
        fun h ↦ by rcases h with ⟨h, _⟩ | h; exacts [h, fun he ↦ h (he ▸ hm)]⟩
    · rw [Finset.disjoint_left]; intro x hx hxd
      exact (Finset.mem_sdiff.mp hxd).2 (Finset.mem_of_mem_erase hx)
  have h2 : (∏ k ∈ R, f k) = f m * ∏ k ∈ R.erase m, f k := (Finset.mul_prod_erase R f hm).symm
  have hR_ne : (∏ k ∈ R.erase m, f k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ hf k (Finset.mem_of_mem_erase hk)
  have hm_ne : f m ≠ 0 := hf m hm
  rw [h1, h2]; field_simp

private lemma prod_erase_eq_mul_compl_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Finset ι) {m : ι} (hm : m ∉ R) (f : ι → ℝ) (hf : ∀ k ∈ R, f k ≠ 0) :
    (∏ r ∈ Finset.univ.erase m, f r) / (∏ k ∈ R, f k) =
      ∏ k ∈ (Finset.univ \ R).erase m, f k := by
  have h1 : (∏ r ∈ Finset.univ.erase m, f r) =
      (∏ k ∈ R, f k) * ∏ k ∈ (Finset.univ \ R).erase m, f k := by
    rw [← Finset.prod_union]
    · congr 1; ext x; simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_union,
        Finset.mem_sdiff, true_and, and_true]
      exact ⟨fun h ↦ by by_cases hx : x ∈ R <;> tauto,
        fun h ↦ by rcases h with h | ⟨h, _⟩; exacts [fun he ↦ hm (he ▸ h), h]⟩
    · rw [Finset.disjoint_left]; intro x hxR hxd
      exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hxd)).2 hxR
  rw [h1, mul_div_cancel_left₀ _ (Finset.prod_ne_zero_iff.mpr hf)]

private lemma scaledGenJac_block_mem {γ : ℝ} (hγ : 0 < γ) {ℓ : ℕ} (d : Fin ℓ → ℝ)
    {n : Fin ℓ} (hd : ∀ k ∈ genRSet hγ ℓ n,
      (lineS γ (2 * (n.1 + 1) + 1)).eval (d k) ≠ 0 ∧
      (lineS γ (4 * (n.1 + 1) + 2)).eval (d k) ≠ 0)
    (m : Fin ℓ) (hm : m ∈ genRSet hγ ℓ n) (a b : Fin 2) :
    let i : Fin (2 * ℓ) := ⟨2 * n.1 + a.1, by have := a.2; omega⟩
    scaledGenJac hγ d i ⟨2 * m.1 + b.1, by have := b.2; omega⟩ =
      ((lineSRowPoly γ i).eval (d n) / (lineSRowPoly γ i).eval (d m)) *
        (∏ k ∈ Finset.univ \ genRSet hγ ℓ n, (lineSRowPoly γ i).eval (d k)) *
        polyJacobianEval (genPairMap γ (2 * (n.1 + 1))) ![γ / 2, d m] a b := by
  intro i
  have hi_fin : (⟨i.1 / 2, by omega⟩ : Fin ℓ) = n := Fin.ext (by dsimp [i]; have := a.2; omega)
  have hpe := prod_erase_eq_div_mul_compl (genRSet hγ ℓ n) hm
    (fun k ↦ (lineSRowPoly γ i).eval (d k))
    (fun k hk ↦ by dsimp [i]; exact lineSRowPoly_ne_zero hγ d hd a hk)
  rw [scaledGenJac_apply, polyJacobianEval_genPoeMap_block, genJacRowScale]
  simp only [hi_fin]
  rw [← mul_assoc]
  congr 1
  change ((lineSRowPoly γ i).eval (d n) / ∏ k ∈ genRSet hγ ℓ n, (lineSRowPoly γ i).eval (d k)) *
      ∏ r ∈ Finset.univ.erase m, (lineSRowPoly γ i).eval (d r) = _
  rw [div_mul_eq_mul_div, mul_div_assoc, hpe]
  ring

private lemma scaledGenJac_block_notMem {γ : ℝ} (hγ : 0 < γ) {ℓ : ℕ} (d : Fin ℓ → ℝ)
    {n : Fin ℓ} (hd : ∀ k ∈ genRSet hγ ℓ n,
      (lineS γ (2 * (n.1 + 1) + 1)).eval (d k) ≠ 0 ∧
      (lineS γ (4 * (n.1 + 1) + 2)).eval (d k) ≠ 0)
    (m : Fin ℓ) (hm : m ∉ genRSet hγ ℓ n) (a b : Fin 2) :
    let i : Fin (2 * ℓ) := ⟨2 * n.1 + a.1, by have := a.2; omega⟩
    scaledGenJac hγ d i ⟨2 * m.1 + b.1, by have := b.2; omega⟩ =
      (lineSRowPoly γ i).eval (d n) *
        (∏ k ∈ (Finset.univ \ genRSet hγ ℓ n).erase m, (lineSRowPoly γ i).eval (d k)) *
        polyJacobianEval (genPairMap γ (2 * (n.1 + 1))) ![γ / 2, d m] a b := by
  intro i
  have hi_fin : (⟨i.1 / 2, by omega⟩ : Fin ℓ) = n := Fin.ext (by dsimp [i]; have := a.2; omega)
  have hpe := prod_erase_eq_mul_compl_erase (genRSet hγ ℓ n) hm
    (fun k ↦ (lineSRowPoly γ i).eval (d k))
    (fun k hk ↦ by dsimp [i]; exact lineSRowPoly_ne_zero hγ d hd a hk)
  rw [scaledGenJac_apply, polyJacobianEval_genPoeMap_block, genJacRowScale]
  simp only [hi_fin]
  rw [← mul_assoc]
  congr 1
  change ((lineSRowPoly γ i).eval (d n) / ∏ k ∈ genRSet hγ ℓ n, (lineSRowPoly γ i).eval (d k)) *
      ∏ r ∈ Finset.univ.erase m, (lineSRowPoly γ i).eval (d r) = _
  rw [div_mul_eq_mul_div, mul_div_assoc, hpe]

/-- Exact $2 \times 2$ block formula for $N_{n, m}$ when all required `lineS` values at `d_m`
and on `genRSet hγ ℓ n` are nonzero. -/
theorem scaledGenJac_block_eq {γ : ℝ} (hγ : 0 < γ) {ℓ : ℕ} (d : Fin ℓ → ℝ)
    (n m : Fin ℓ)
    (hd : ∀ k ∈ genRSet hγ ℓ n,
      (lineS γ (2 * (n.1 + 1) + 1)).eval (d k) ≠ 0 ∧
      (lineS γ (4 * (n.1 + 1) + 2)).eval (d k) ≠ 0)
    (hm1 : (lineS γ (2 * (n.1 + 1) + 1)).eval (d m) ≠ 0)
    (hm2 : (lineS γ (4 * (n.1 + 1) + 2)).eval (d m) ≠ 0) :
    Matrix.of (fun a b : Fin 2 ↦
        scaledGenJac hγ d ⟨2 * n.1 + a.1, by have := a.2; omega⟩
          ⟨2 * m.1 + b.1, by have := b.2; omega⟩) =
      Matrix.diagonal ![
        ((lineS γ (2 * (n.1 + 1) + 1)).eval (d n) /
          (lineS γ (2 * (n.1 + 1) + 1)).eval (d m)) *
          ∏ k ∈ Finset.univ \ genRSet hγ ℓ n, (lineS γ (2 * (n.1 + 1) + 1)).eval (d k),
        ((lineS γ (4 * (n.1 + 1) + 2)).eval (d n) /
          (lineS γ (4 * (n.1 + 1) + 2)).eval (d m)) *
          ∏ k ∈ Finset.univ \ genRSet hγ ℓ n, (lineS γ (4 * (n.1 + 1) + 2)).eval (d k)] *
        polyJacobianEval (genPairMap γ (2 * (n.1 + 1))) ![γ / 2, d m] := by
  ext a b
  simp only [Matrix.of_apply, Matrix.diagonal_mul]
  by_cases hmR : m ∈ genRSet hγ ℓ n
  · rw [scaledGenJac_block_mem hγ d hd m hmR a b, lineSRowPoly_mk]
    fin_cases a <;> simp
  · rw [scaledGenJac_block_notMem hγ d hd m hmR a b, lineSRowPoly_mk]
    have hmul (f : Fin ℓ → ℝ) (hfm : f m ≠ 0) :
        f n * (∏ k ∈ (Finset.univ \ genRSet hγ ℓ n).erase m, f k) =
          (f n / f m) * ∏ k ∈ Finset.univ \ genRSet hγ ℓ n, f k := by
      have hm_sdiff : m ∈ Finset.univ \ genRSet hγ ℓ n :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, hmR⟩
      rw [← Finset.mul_prod_erase (Finset.univ \ genRSet hγ ℓ n) f hm_sdiff]; field_simp
    fin_cases a
    · exact congrArg (· * _) (hmul (fun k ↦ (lineS γ (2 * (n.1 + 1) + 1)).eval (d k)) hm1)
    · exact congrArg (· * _) (hmul (fun k ↦ (lineS γ (4 * (n.1 + 1) + 2)).eval (d k)) hm2)

/-! ### Matrix entry and permutation bounds (`L04` and `L05`) -/

private lemma abs_lineSRowPoly_le {γ : ℝ} {ℓ : ℕ} (d : Fin ℓ → ℝ) {M : ℝ}
    (hM_line : ∀ r k : Fin ℓ,
      |(lineS γ (2 * (r.1 + 1) + 1)).eval (d k)| ≤ M ∧
      |(lineS γ (4 * (r.1 + 1) + 2)).eval (d k)| ≤ M)
    (n k : Fin ℓ) (a : Fin 2) :
    |(lineSRowPoly (ℓ := ℓ) γ ⟨2 * n.1 + a.1, by have := a.2; omega⟩).eval (d k)| ≤ M := by
  rw [lineSRowPoly_mk]; split_ifs
  · exact (hM_line n k).1
  · exact (hM_line n k).2

/-- Lemma `L04`: entrywise bound on the scaled Jacobian `B = scaledGenJac hγ d`.
For `(i, j)` in block `(n, m)`, `|B i j| ≤ M ^ ℓ` if `m ∈ genRSet hγ ℓ n`, and
`|B i j| ≤ ε * M ^ (ℓ - 1)` otherwise. -/
theorem L04_scaledGenJac_entry_bound {γ ε M : ℝ} (hγ : 0 < γ) (hε : 0 ≤ ε) (hM : 1 ≤ M)
    {ℓ : ℕ} (d : Fin ℓ → ℝ)
    (hM_line : ∀ r k : Fin ℓ,
      |(lineS γ (2 * (r.1 + 1) + 1)).eval (d k)| ≤ M ∧
      |(lineS γ (4 * (r.1 + 1) + 2)).eval (d k)| ≤ M)
    (hM_jac : ∀ r k : Fin ℓ, ∀ a b : Fin 2,
      |polyJacobianEval (genPairMap γ (2 * (r.1 + 1))) ![γ / 2, d k] a b| ≤ M)
    (hd_nz : ∀ r k : Fin ℓ, k ∈ genRSet hγ ℓ r →
      (lineS γ (2 * (r.1 + 1) + 1)).eval (d k) ≠ 0 ∧
      (lineS γ (4 * (r.1 + 1) + 2)).eval (d k) ≠ 0)
    (hd_le : ∀ r k : Fin ℓ, k ∈ genRSet hγ ℓ r →
      |(lineS γ (2 * (r.1 + 1) + 1)).eval (d r)| ≤
        |(lineS γ (2 * (r.1 + 1) + 1)).eval (d k)| ∧
      |(lineS γ (4 * (r.1 + 1) + 2)).eval (d r)| ≤
        |(lineS γ (4 * (r.1 + 1) + 2)).eval (d k)|)
    (hd_eps : ∀ r : Fin ℓ,
      |(lineS γ (2 * (r.1 + 1) + 1)).eval (d r)| ≤ ε ∧
      |(lineS γ (4 * (r.1 + 1) + 2)).eval (d r)| ≤ ε)
    (i j : Fin (2 * ℓ)) :
    let n : Fin ℓ := ⟨i.1 / 2, by omega⟩
    let m : Fin ℓ := ⟨j.1 / 2, by omega⟩
    if m ∈ genRSet hγ ℓ n then |scaledGenJac hγ d i j| ≤ M ^ ℓ
    else |scaledGenJac hγ d i j| ≤ ε * M ^ (ℓ - 1) := by
  intro n m
  have hℓ : 1 ≤ ℓ := by have := n.2; omega
  let a : Fin 2 := ⟨i.1 % 2, Nat.mod_lt _ (by omega)⟩
  let b : Fin 2 := ⟨j.1 % 2, Nat.mod_lt _ (by omega)⟩
  have hi_eq : i = ⟨2 * n.1 + a.1, by have := a.2; omega⟩ := Fin.ext (by dsimp [n, a]; omega)
  have hj_eq : j = ⟨2 * m.1 + b.1, by have := b.2; omega⟩ := Fin.ext (by dsimp [m, b]; omega)
  have hjac : |polyJacobianEval (genPairMap γ (2 * (n.1 + 1))) ![γ / 2, d m] a b| ≤ M :=
    hM_jac n m a b
  have hM0 : 0 ≤ M := by linarith
  by_cases hmR : m ∈ genRSet hγ ℓ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmR h), hi_eq, hj_eq,
      scaledGenJac_block_mem hγ d (fun k hk ↦ hd_nz n k hk) m hmR a b]
    have hdiv : |(lineSRowPoly (ℓ := ℓ) γ ⟨2 * n.1 + a.1, by have := a.2; omega⟩).eval (d n) /
        (lineSRowPoly (ℓ := ℓ) γ ⟨2 * n.1 + a.1, by have := a.2; omega⟩).eval (d m)| ≤ 1 := by
      rw [abs_div, div_le_one (abs_pos.mpr (lineSRowPoly_ne_zero hγ d (hd_nz n) a hmR)),
        lineSRowPoly_mk]
      split_ifs
      · exact (hd_le n m hmR).1
      · exact (hd_le n m hmR).2
    have hcard : (Finset.univ \ genRSet hγ ℓ n).card ≤ ℓ - 1 :=
      (Finset.card_le_card fun k hk ↦ Finset.mem_erase.mpr ⟨fun h ↦
        (Finset.mem_sdiff.mp hk).2 (h ▸ L01_self_mem_RSet hγ n), Finset.mem_univ k⟩).trans
        (by simp)
    have hprod : |∏ k ∈ Finset.univ \ genRSet hγ ℓ n,
        (lineSRowPoly (ℓ := ℓ) γ ⟨2 * n.1 + a.1, by have := a.2; omega⟩).eval (d k)| ≤
        M ^ (ℓ - 1) := by
      rw [Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
        (fun k _ ↦ abs_lineSRowPoly_le d hM_line n k a)).trans
        (by rw [Finset.prod_const]; exact pow_le_pow_right₀ hM hcard)
    rw [abs_mul, abs_mul]
    calc |(lineSRowPoly (ℓ := ℓ) γ ⟨2 * n.1 + a.1, by have := a.2; omega⟩).eval (d n) /
            (lineSRowPoly (ℓ := ℓ) γ ⟨2 * n.1 + a.1, by have := a.2; omega⟩).eval (d m)| *
          |∏ k ∈ Finset.univ \ genRSet hγ ℓ n,
            (lineSRowPoly (ℓ := ℓ) γ ⟨2 * n.1 + a.1, by have := a.2; omega⟩).eval (d k)| *
          |polyJacobianEval (genPairMap γ (2 * (n.1 + 1))) ![γ / 2, d m] a b|
        ≤ 1 * M ^ (ℓ - 1) * M := mul_le_mul (mul_le_mul hdiv hprod (abs_nonneg _) zero_le_one)
          hjac (abs_nonneg _) (mul_nonneg zero_le_one (pow_nonneg hM0 _))
      _ = M ^ ℓ := by rw [one_mul, ← pow_succ, Nat.sub_add_cancel hℓ]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmR), hi_eq, hj_eq,
      scaledGenJac_block_notMem hγ d (fun k hk ↦ hd_nz n k hk) m hmR a b]
    have hmn : m ≠ n := fun h ↦ hmR (h ▸ L01_self_mem_RSet hγ n)
    have hℓ2 : 2 ≤ ℓ := by
      rcases eq_or_lt_of_le hℓ with h1 | h1; · exfalso; apply hmn; ext; omega
      · exact h1
    have hdn_eps : |(lineSRowPoly (ℓ := ℓ) γ
        ⟨2 * n.1 + a.1, by have := a.2; omega⟩).eval (d n)| ≤ ε := by
      rw [lineSRowPoly_mk]; split_ifs
      · exact (hd_eps n).1
      · exact (hd_eps n).2
    have hcard : ((Finset.univ \ genRSet hγ ℓ n).erase m).card ≤ ℓ - 2 := by
      refine (Finset.card_le_card (Finset.erase_subset_erase m fun k hk ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_sdiff.mp hk).2 (h ▸ L01_self_mem_RSet hγ n),
          Finset.mem_univ k⟩)).trans ?_
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hmn, Finset.mem_univ m⟩),
        Finset.card_erase_of_mem (Finset.mem_univ n), Finset.card_univ, Fintype.card_fin]; omega
    have hprod : |∏ k ∈ (Finset.univ \ genRSet hγ ℓ n).erase m,
        (lineSRowPoly (ℓ := ℓ) γ ⟨2 * n.1 + a.1, by have := a.2; omega⟩).eval (d k)| ≤
        M ^ (ℓ - 2) := by
      rw [Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
        (fun k _ ↦ abs_lineSRowPoly_le d hM_line n k a)).trans
        (by rw [Finset.prod_const]; exact pow_le_pow_right₀ hM hcard)
    rw [abs_mul, abs_mul]
    calc |(lineSRowPoly (ℓ := ℓ) γ ⟨2 * n.1 + a.1, by have := a.2; omega⟩).eval (d n)| *
          |∏ k ∈ (Finset.univ \ genRSet hγ ℓ n).erase m,
            (lineSRowPoly (ℓ := ℓ) γ ⟨2 * n.1 + a.1, by have := a.2; omega⟩).eval (d k)| *
          |polyJacobianEval (genPairMap γ (2 * (n.1 + 1))) ![γ / 2, d m] a b|
        ≤ ε * M ^ (ℓ - 2) * M := mul_le_mul (mul_le_mul hdn_eps hprod (abs_nonneg _) hε)
          hjac (abs_nonneg _) (mul_nonneg hε (pow_nonneg hM0 _))
      _ = ε * M ^ (ℓ - 1) := by rw [mul_assoc, ← pow_succ, show ℓ - 2 + 1 = ℓ - 1 by omega]

private lemma pairPerm_iff {ℓ : ℕ} (π : Equiv.Perm (Fin (2 * ℓ))) :
    (∀ n : Fin ℓ, (π ⟨2 * n.1, by omega⟩).1 / 2 = n.1 ∧
      (π ⟨2 * n.1 + 1, by omega⟩).1 / 2 = n.1) ↔
      ∀ i : Fin (2 * ℓ), (π i).1 / 2 = i.1 / 2 := by
  constructor
  · intro h i; let n : Fin ℓ := ⟨i.1 / 2, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one i.1 with hm | hm
    · have hi : i = ⟨2 * n.1, by omega⟩ := Fin.ext (by dsimp [n]; omega)
      rw [hi, (h n).1]; dsimp [n]; omega
    · have hi : i = ⟨2 * n.1 + 1, by omega⟩ := Fin.ext (by dsimp [n]; omega)
      rw [hi, (h n).2]; dsimp [n]; omega
  · intro h n
    exact ⟨by simpa [Nat.mul_div_right _ (by decide : 0 < 2)] using h ⟨2 * n.1, by omega⟩,
      by simpa [show (2 * n.1 + 1) / 2 = n.1 by omega] using h ⟨2 * n.1 + 1, by omega⟩⟩

/-- Subgroup $H \le S_{2\ell}$ generated by the $\ell$ adjacent transpositions swapping
coordinates $2n$ and $2n + 1$. -/
def pairPermSubgroup (ℓ : ℕ) : Subgroup (Equiv.Perm (Fin (2 * ℓ))) where
  carrier := {π | ∀ n : Fin ℓ, (π ⟨2 * n.1, by omega⟩).1 / 2 = n.1 ∧
    (π ⟨2 * n.1 + 1, by omega⟩).1 / 2 = n.1}
  mul_mem' {π σ} hπ hσ := (pairPerm_iff (π * σ)).mpr fun i ↦ by
    rw [Equiv.Perm.mul_apply, (pairPerm_iff π).mp hπ (σ i), (pairPerm_iff σ).mp hσ i]
  one_mem' := fun n ↦ by
    simp [Nat.mul_div_right _ (by decide : 0 < 2), show (2 * n.1 + 1) / 2 = n.1 by omega]
  inv_mem' {π} hπ := (pairPerm_iff π⁻¹).mpr fun i ↦
    (((pairPerm_iff π).mp hπ (π⁻¹ i)).symm.trans (congrArg (fun j : Fin (2 * ℓ) ↦ j.1 / 2)
      (by rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply])))

/-- Membership characterization for `pairPermSubgroup`. -/
@[simp] theorem mem_pairPermSubgroup_iff {ℓ : ℕ} (π : Equiv.Perm (Fin (2 * ℓ))) :
    π ∈ pairPermSubgroup ℓ ↔ ∀ n : Fin ℓ, (π ⟨2 * n.1, by omega⟩).1 / 2 = n.1 ∧
      (π ⟨2 * n.1 + 1, by omega⟩).1 / 2 = n.1 :=
  Iff.rfl

/-- Block-preservation characterization of membership in `pairPermSubgroup`. -/
theorem mem_pairPermSubgroup_iff_div {ℓ : ℕ} (π : Equiv.Perm (Fin (2 * ℓ))) :
    π ∈ pairPermSubgroup ℓ ↔ ∀ i : Fin (2 * ℓ), (π i).1 / 2 = i.1 / 2 :=
  (mem_pairPermSubgroup_iff π).trans (pairPerm_iff π)

/-- Finset view of `pairPermSubgroup ℓ` inside `Equiv.Perm (Fin (2 * ℓ))`. -/
def pairPermFinset (ℓ : ℕ) : Finset (Equiv.Perm (Fin (2 * ℓ))) := by
  classical
  exact Finset.univ.filter (· ∈ pairPermSubgroup ℓ)

/-- Membership in `pairPermFinset`. -/
theorem mem_pairPermFinset_iff {ℓ : ℕ} (π : Equiv.Perm (Fin (2 * ℓ))) :
    π ∈ pairPermFinset ℓ ↔ π ∈ pairPermSubgroup ℓ := by
  classical
  simp [pairPermFinset]

/-- Lemma `L05`: every permutation `π ∉ pairPermSubgroup ℓ` contributes at most
`ε * M ^ (2 * ℓ ^ 2 - 1)` in absolute value to `det B`. -/
theorem L05_offDiag_perm_bound {γ ε M : ℝ} (hγ : 0 < γ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hM : 1 ≤ M) {ℓ : ℕ} (B : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) ℝ)
    (hB : ∀ i j : Fin (2 * ℓ),
      let n : Fin ℓ := ⟨i.1 / 2, by omega⟩
      let m : Fin ℓ := ⟨j.1 / 2, by omega⟩
      if m ∈ genRSet hγ ℓ n then |B i j| ≤ M ^ ℓ else |B i j| ≤ ε * M ^ (ℓ - 1))
    {π : Equiv.Perm (Fin (2 * ℓ))} (hπ : π ∉ pairPermSubgroup ℓ) :
    |((Equiv.Perm.sign π : ℤ) : ℝ) * ∏ i : Fin (2 * ℓ), B i (π i)| ≤
      ε * M ^ (2 * ℓ ^ 2 - 1) := by
  have hex : ∃ j : Fin (2 * ℓ), j.1 / 2 < (π j).1 / 2 := by
    by_contra! hle
    apply hπ ((mem_pairPermSubgroup_iff_div π).mpr fun i ↦ ?_)
    by_contra hne
    have hsum_lt : ∑ k : Fin (2 * ℓ), (π k).1 / 2 < ∑ k : Fin (2 * ℓ), k.1 / 2 :=
      Finset.sum_lt_sum (fun k _ ↦ hle k) ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) hne⟩
    rw [Equiv.sum_comp π (fun k : Fin (2 * ℓ) ↦ k.1 / 2)] at hsum_lt
    exact lt_irrefl _ hsum_lt
  obtain ⟨j, hj⟩ := hex
  have hℓ : 1 ≤ ℓ := by have := j.2; omega
  let n : Fin ℓ := ⟨j.1 / 2, by omega⟩
  let m : Fin ℓ := ⟨(π j).1 / 2, by omega⟩
  have hmR : m ∉ genRSet hγ ℓ n := fun hm ↦ by
    have := L01_mem_RSet_le hγ hm; dsimp [n, m] at this; omega
  have hj_bound : |B j (π j)| ≤ ε * M ^ (ℓ - 1) := by
    have hBj := hB j (π j); dsimp [n, m] at hmR hBj
    rwa [ite_eq_right_iff.mpr (fun h ↦ absurd h hmR)] at hBj
  have hk_bound : ∀ k : Fin (2 * ℓ), |B k (π k)| ≤ M ^ ℓ := fun k ↦ by
    have hBk := hB k (π k)
    by_cases hkR : (⟨(π k).1 / 2, by omega⟩ : Fin ℓ) ∈ genRSet hγ ℓ ⟨k.1 / 2, by omega⟩
    · rwa [ite_eq_left_iff.mpr (fun h ↦ absurd hkR h)] at hBk
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkR)] at hBk
      have h1 : ε * M ^ (ℓ - 1) ≤ 1 * M ^ ℓ :=
        mul_le_mul hε1 (pow_le_pow_right₀ hM (Nat.sub_le ℓ 1)) (pow_nonneg (by linarith) _)
          zero_le_one
      linarith
  have hsign : |((Equiv.Perm.sign π : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  rw [abs_mul, hsign, one_mul, Finset.abs_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have hprod : ∏ k ∈ Finset.univ.erase j, |B k (π k)| ≤ (M ^ ℓ) ^ (2 * ℓ - 1) :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun k _ ↦ hk_bound k)).trans
      (by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin])
  have hexp : (ℓ - 1) + ℓ * (2 * ℓ - 1) = 2 * ℓ ^ 2 - 1 := by
    rcases ℓ with _ | t; · omega
    have h2 : 1 ≤ 2 * (t + 1) ^ 2 := by nlinarith
    zify [show 1 ≤ t + 1 by omega, show 1 ≤ 2 * (t + 1) by omega, h2]; ring
  calc |B j (π j)| * ∏ k ∈ Finset.univ.erase j, |B k (π k)|
      ≤ (ε * M ^ (ℓ - 1)) * (M ^ ℓ) ^ (2 * ℓ - 1) :=
        mul_le_mul hj_bound hprod (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
          (mul_nonneg hε0 (pow_nonneg (by linarith) _))
    _ = ε * M ^ (2 * ℓ ^ 2 - 1) := by rw [mul_assoc, ← pow_mul, ← pow_add, hexp]

/-- Counterexample at $\ell = 2$, $M = 2$ showing why `L05_offDiag_perm_bound` requires exponent
$2\ell^2 - 1 = 7$ rather than $\ell^2 - 1 = 3$ (Section 3.6 `L05`). -/
theorem L05_exponent_counterexample {γ : ℝ} (hγ : 0 < γ) :
    let π : Equiv.Perm (Fin (2 * 2)) := Equiv.swap 1 2
    let B₁ : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ := Matrix.of fun i j ↦
      if (⟨j.1 / 2, by omega⟩ : Fin 2) ∈ genRSet hγ 2 ⟨i.1 / 2, by omega⟩ then (2 : ℝ) ^ 2
      else (1 / 2 : ℝ) * (2 : ℝ) ^ (2 - 1)
    (π ∉ pairPermSubgroup 2 ∧
      (∀ i j : Fin (2 * 2),
        if (⟨j.1 / 2, by omega⟩ : Fin 2) ∈ genRSet hγ 2 ⟨i.1 / 2, by omega⟩ then
          |B₁ i j| ≤ (2 : ℝ) ^ 2
        else |B₁ i j| ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (2 - 1)) ∧
      (1 / 2 : ℝ) * (2 : ℝ) ^ (2 ^ 2 - 1) <
        |((Equiv.Perm.sign π : ℤ) : ℝ) * ∏ i : Fin (2 * 2), B₁ i (π i)|) ∧
    (∀ ε : ℝ, 0 < ε →
      let B₂ : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ := Matrix.of fun i j ↦
        if j.1 / 2 ≤ i.1 / 2 then (2 : ℝ) ^ 2 else ε * (2 : ℝ) ^ (2 - 1)
      (∀ i j : Fin (2 * 2),
        if j.1 / 2 ≤ i.1 / 2 then |B₂ i j| ≤ (2 : ℝ) ^ 2
        else |B₂ i j| ≤ ε * (2 : ℝ) ^ (2 - 1)) ∧
      |((Equiv.Perm.sign π : ℤ) : ℝ) * ∏ i : Fin (2 * 2), B₂ i (π i)| =
        ε * (2 : ℝ) ^ (2 * 2 ^ 2 - 1) ∧
      ε * (2 : ℝ) ^ (2 ^ 2 - 1) <
        |((Equiv.Perm.sign π : ℤ) : ℝ) * ∏ i : Fin (2 * 2), B₂ i (π i)|) := by
  intro π B₁
  have hπ : π ∉ pairPermSubgroup 2 := fun h ↦ by have := (h 0).2; simp [π] at this
  have hR00 : (0 : Fin 2) ∈ genRSet hγ 2 0 := L01_self_mem_RSet hγ 0
  have hR11 : (1 : Fin 2) ∈ genRSet hγ 2 1 := L01_self_mem_RSet hγ 1
  have hR01 : (1 : Fin 2) ∉ genRSet hγ 2 0 :=
    fun h ↦ by have := L01_mem_RSet_le hγ h; simp at this
  have hR10 : (0 : Fin 2) ∉ genRSet hγ 2 1 := by
    rw [mem_genRSet_iff, atomicOddRoot_eq, atomicRoot_eval_lineS_iff hγ (by omega) (by omega)]
    decide
  have hsign : |((Equiv.Perm.sign π : ℤ) : ℝ)| = 1 := by
    rw [Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2)]; norm_num
  refine ⟨⟨hπ, fun i j ↦ ?_, ?_⟩, fun ε hε ↦ ?_⟩
  · dsimp only [B₁]; by_cases hm : (⟨j.1 / 2, by omega⟩ : Fin 2) ∈ genRSet hγ 2 ⟨i.1 / 2, by omega⟩
    · simp only [hm, ↓reduceIte, Matrix.of_apply]; norm_num
    · simp only [hm, ↓reduceIte, Matrix.of_apply]; norm_num
  · rw [abs_mul, hsign, one_mul, Fin.prod_univ_four]
    have h0 : (⟨(0 : Fin 4).1 / 2, by decide⟩ : Fin 2) = 0 := rfl
    have h1 : (⟨(1 : Fin 4).1 / 2, by decide⟩ : Fin 2) = 0 := rfl
    have h2 : (⟨(2 : Fin 4).1 / 2, by decide⟩ : Fin 2) = 1 := rfl
    have h3 : (⟨(3 : Fin 4).1 / 2, by decide⟩ : Fin 2) = 1 := rfl
    have hp0 : π 0 = 0 := rfl; have hp1 : π 1 = 2 := rfl
    have hp2 : π 2 = 1 := rfl; have hp3 : π 3 = 3 := rfl
    dsimp only [B₁]; simp only [Matrix.of_apply, hp0, hp1, hp2, hp3, h0, h1, h2, h3,
      hR00, hR01, hR10, hR11, ↓reduceIte]
    norm_num
  · intro B₂
    have hp0 : π 0 = 0 := rfl; have hp1 : π 1 = 2 := rfl
    have hp2 : π 2 = 1 := rfl; have hp3 : π 3 = 3 := rfl
    refine ⟨fun i j ↦ ?_, ?_, ?_⟩
    · dsimp only [B₂]; by_cases hle : j.1 / 2 ≤ i.1 / 2
      · simp only [hle, ↓reduceIte, Matrix.of_apply]; norm_num
      · simp only [hle, ↓reduceIte, Matrix.of_apply, abs_mul, abs_of_pos hε]; norm_num
    · rw [abs_mul, hsign, one_mul, Fin.prod_univ_four]
      dsimp only [B₂]; simp only [Matrix.of_apply, hp0, hp1, hp2, hp3]
      norm_num [abs_of_pos hε]; ring
    · rw [abs_mul, hsign, one_mul, Fin.prod_univ_four]
      dsimp only [B₂]; simp only [Matrix.of_apply, hp0, hp1, hp2, hp3]
      norm_num [abs_of_pos hε]; linarith

end Papers.arxiv_2310_09397
