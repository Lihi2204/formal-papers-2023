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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2310_09397.AtomicPoly
public import Papers.arxiv_2310_09397.GeneralRecurrence
public import Papers.arxiv_2310_09397.SymmetricMethod

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Bounded
import Papers.arxiv_2310_09397.Model

/-!
# Perturbed Common Roots, Jacobian Expansion, and Inductive Bounds

Formalizes Section 3.6 (`NEWJ`, `L02`, `L01`, compact bounds, and `INE`) of the paper under
standard Lean axioms:

* `genF`, `genG`, `genPairMap`, `newJ_det_identity`, and `L02_genPairMap_det_eval_line`:
  bivariate auxiliary polynomials $F_i$, $G_i$, the symbolic Jacobian determinant identity for
  $(r_i, r_{2i+1})$, and its evaluation along the line $\mathbf{x} = \gamma/2$.
* `atomicOddRoot`, `genRSet`, `genDSet`, `L01_mem_RSet_le`, `L01_self_mem_RSet`,
  `L01_mem_RSet_iff_eval_4n2`, and `L01_literal_counterexample`: atomic roots $c_n$ of
  $s_{2n+1}$, divisibility sets $R_n = \{j \mid s_{2n+1}(c_j) = 0\}$ and $D_j$, and
  counterexamples to the literal even-index definition $\{j \mid s_{2n}(c_j) = 0\}$.
* `perturbation_pos_sign_counterexample`, `exists_perturbation_bounds`, and
  `exists_perturbation_points`: counterexample showing why strict positivity cannot hold
  simultaneously for $s_{2k+1}$ and $s_{4k+2}$ near $c_1$, compact lower/upper bounds $(A, M)$
  on intervals $I_n = [c_n - \delta, c_n + \delta]$, and the inductive construction of
  perturbation points $d_1, \dots, d_\ell$ satisfying `INE`.
-/

noncomputable section

public section

namespace Papers.arxiv_2310_09397

open Polynomial

/-! ### Auxiliary polynomials $F_i$, $G_i$, and Jacobian determinant identities (`NEWJ`, `L02`) -/

/-- Auxiliary Jacobian determinant polynomial
$F_i = \frac{\partial r_i}{\partial \mathbf{x}} \frac{\partial r_{i+1}}{\partial \mathbf{y}}
- \frac{\partial r_i}{\partial \mathbf{y}} \frac{\partial r_{i+1}}{\partial \mathbf{x}}$. -/
def genF (γ : ℝ) (i : ℕ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.pderiv 0 (genR γ i) * MvPolynomial.pderiv 1 (genR γ (i + 1)) -
    MvPolynomial.pderiv 1 (genR γ i) * MvPolynomial.pderiv 0 (genR γ (i + 1))

/-- Unapplied formula for `genF`. -/
theorem genF_def (γ : ℝ) : genF γ = fun i ↦
    MvPolynomial.pderiv 0 (genR γ i) * MvPolynomial.pderiv 1 (genR γ (i + 1)) -
      MvPolynomial.pderiv 1 (genR γ i) * MvPolynomial.pderiv 0 (genR γ (i + 1)) := by rfl

/-- Evaluation formula for `genF`. -/
@[simp] theorem genF_apply (γ : ℝ) (i : ℕ) : genF γ i =
    MvPolynomial.pderiv 0 (genR γ i) * MvPolynomial.pderiv 1 (genR γ (i + 1)) -
      MvPolynomial.pderiv 1 (genR γ i) * MvPolynomial.pderiv 0 (genR γ (i + 1)) := by rfl

/-- Auxiliary polynomial $G_i$ (for $i \ge 1$, with `genPShift γ (i - 1)` representing $p_{i-2}$):
$p_{i-2}(\partial_x r_i + 2 x \partial_y r_i) - (x^2 - y)(\partial_x r_i \partial_y p_{i-2} -
\partial_y r_i \partial_x p_{i-2})$. -/
def genG (γ : ℝ) (i : ℕ) : MvPolynomial (Fin 2) ℝ :=
  genPShift γ (i - 1) * (MvPolynomial.pderiv 0 (genR γ i) +
      2 * MvPolynomial.X 0 * MvPolynomial.pderiv 1 (genR γ i)) -
    (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1) *
      (MvPolynomial.pderiv 0 (genR γ i) * MvPolynomial.pderiv 1 (genPShift γ (i - 1)) -
        MvPolynomial.pderiv 1 (genR γ i) * MvPolynomial.pderiv 0 (genPShift γ (i - 1)))

/-- Unapplied formula for `genG`. -/
theorem genG_def (γ : ℝ) : genG γ = fun i ↦
    genPShift γ (i - 1) * (MvPolynomial.pderiv 0 (genR γ i) +
        2 * MvPolynomial.X 0 * MvPolynomial.pderiv 1 (genR γ i)) -
      (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1) *
        (MvPolynomial.pderiv 0 (genR γ i) * MvPolynomial.pderiv 1 (genPShift γ (i - 1)) -
          MvPolynomial.pderiv 1 (genR γ i) * MvPolynomial.pderiv 0 (genPShift γ (i - 1))) := by
  rfl

/-- Evaluation formula for `genG`. -/
@[simp] theorem genG_apply (γ : ℝ) (i : ℕ) : genG γ i =
    genPShift γ (i - 1) * (MvPolynomial.pderiv 0 (genR γ i) +
        2 * MvPolynomial.X 0 * MvPolynomial.pderiv 1 (genR γ i)) -
      (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1) *
        (MvPolynomial.pderiv 0 (genR γ i) * MvPolynomial.pderiv 1 (genPShift γ (i - 1)) -
          MvPolynomial.pderiv 1 (genR γ i) * MvPolynomial.pderiv 0 (genPShift γ (i - 1))) := by
  rfl

/-- Pair polynomial map $(\mathbf{x}, \mathbf{y}) \mapsto (r_i, r_{2i+1})$. -/
def genPairMap (γ : ℝ) (i : ℕ) : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![genR γ i, genR γ (2 * i + 1)]

/-- Unapplied formula for `genPairMap`. -/
theorem genPairMap_def (γ : ℝ) :
    genPairMap γ = fun i ↦ ![genR γ i, genR γ (2 * i + 1)] := by rfl

/-- Evaluation formula for `genPairMap`. -/
@[simp] theorem genPairMap_apply (γ : ℝ) (i : ℕ) :
    genPairMap γ i = ![genR γ i, genR γ (2 * i + 1)] := by rfl

/-- Equation `NEWJ`: symbolic Jacobian determinant identity for `genPairMap γ i` ($i \ge 1$). -/
theorem newJ_det_identity (γ : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    polyJacobianDetPoly (genPairMap γ i) =
      genR γ (i + 1) * (MvPolynomial.pderiv 0 (genR γ i) * MvPolynomial.pderiv 1 (genPShift γ i) -
        MvPolynomial.pderiv 1 (genR γ i) * MvPolynomial.pderiv 0 (genPShift γ i)) +
      genPShift γ i * genF γ i + genR γ i * genG γ i := by
  rw [polyJacobianDetPoly_def, Matrix.det_fin_two]
  simp only [polyJacobianPoly_apply, genPairMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsplit := genR_split γ (k := i - 1) (n := 2 * i + 1) (by omega)
  rw [show i - 1 + 1 = i by omega, show 2 * i + 1 - (i - 1) - 1 = i + 1 by omega,
    show 2 * i + 1 - (i - 1) - 2 = i by omega] at hsplit
  have hd0 : MvPolynomial.pderiv (0 : Fin 2)
      (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) =
      2 * MvPolynomial.X 0 := by
    rw [map_sub, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]; simp
  have hd1 : MvPolynomial.pderiv (1 : Fin 2)
      (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) = -1 := by
    rw [map_sub, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
      MvPolynomial.pderiv_X_self]; simp
  rw [hsplit]
  simp only [map_sub, MvPolynomial.pderiv_mul, hd0, hd1, genF_apply, genG_apply]
  ring

private def lineHom (γ : ℝ) : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] ℝ[X] :=
  MvPolynomial.aeval ![Polynomial.C (γ / 2), Polynomial.X]

private lemma eval_lineHom (γ : ℝ) (P : MvPolynomial (Fin 2) ℝ) (y : ℝ) :
    (lineHom γ P).eval y = MvPolynomial.eval ![γ / 2, y] P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [lineHom]
  | add P Q ihP ihQ => simp [map_add, ihP, ihQ]
  | mul_X P k ih =>
    rw [map_mul, map_mul, eval_mul, ih, MvPolynomial.eval_X]
    fin_cases k <;> simp [lineHom]

private lemma lineHom_genR (γ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    lineHom γ (genR γ (n - 1)) = lineS γ n :=
  Polynomial.funext fun y ↦ by rw [eval_lineHom, genR_eval_line γ y hn]

private lemma derivative_lineHom (γ : ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    Polynomial.derivative (lineHom γ P) = lineHom γ (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [lineHom]
  | add P Q ihP ihQ => simp [map_add, ihP, ihQ]
  | mul_X P k ih =>
    fin_cases k <;> dsimp
    · simp only [map_mul, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, add_zero,
        Polynomial.derivative_mul, ih]; simp [lineHom]
    · simp only [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, mul_one,
        map_add, Polynomial.derivative_mul, ih]; simp [lineHom]

private lemma genPShift_sub_genR (γ : ℝ) {i : ℕ} (hi : 2 ≤ i) :
    genPShift γ i - genR γ i =
      (2 * MvPolynomial.X 0 - MvPolynomial.C γ) * genPShift γ (i - 1) := by
  have hr := genR_split γ (k := i - 2) (n := i) (by omega)
  have hp := genPShift_succ_succ γ (i - 2)
  rw [show i - 2 + 2 = i by omega, show i - 2 + 1 = i - 1 by omega] at hp
  rw [show i - 2 + 1 = i - 1 by omega, show i - (i - 2) - 1 = 1 by omega,
    show i - (i - 2) - 2 = 0 by omega, genR_one, genR_zero] at hr
  rw [hp, hr]; ring

/-- Lemma `L02`: evaluation of `polyJacobianEval (genPairMap γ i)` on the line
$\mathbf{x} = \gamma / 2$ for $i \ge 2$. -/
theorem L02_genPairMap_det_eval_line (γ : ℝ) {i : ℕ} (hi : 2 ≤ i) (v₀ : ℝ) :
    Matrix.det (polyJacobianEval (genPairMap γ i) ![γ / 2, v₀]) =
      -2 * (lineS γ (i + 2)).eval v₀ * (lineS γ i).eval v₀ *
        (Polynomial.derivative (lineS γ (i + 1))).eval v₀ +
      (lineS γ (i + 1)).eval v₀ *
        (MvPolynomial.eval ![γ / 2, v₀] (genF γ i) +
          MvPolynomial.eval ![γ / 2, v₀] (genG γ i)) := by
  have hdiff : genPShift γ i =
      genR γ i + (2 * MvPolynomial.X 0 - MvPolynomial.C γ) * genPShift γ (i - 1) := by
    linear_combination genPShift_sub_genR γ hi
  have hlin0 : MvPolynomial.eval ![γ / 2, v₀] (2 * MvPolynomial.X 0 - MvPolynomial.C γ) = 0 := by
    simp; ring
  have hpd1 : MvPolynomial.pderiv (1 : Fin 2)
      (2 * MvPolynomial.X 0 - MvPolynomial.C γ : MvPolynomial (Fin 2) ℝ) = 0 := by
    rw [map_sub, show (2 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C 2 from rfl,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
      MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, MvPolynomial.pderiv_C,
      sub_zero]
  have hpd0 : MvPolynomial.pderiv (0 : Fin 2)
      (2 * MvPolynomial.X 0 - MvPolynomial.C γ : MvPolynomial (Fin 2) ℝ) = 2 := by
    rw [map_sub, show (2 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C 2 from rfl,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
      MvPolynomial.pderiv_X_self, mul_one, MvPolynomial.pderiv_C, sub_zero]
  have hd1_p : MvPolynomial.eval ![γ / 2, v₀] (MvPolynomial.pderiv 1 (genPShift γ i)) =
      MvPolynomial.eval ![γ / 2, v₀] (MvPolynomial.pderiv 1 (genR γ i)) := by
    rw [hdiff, map_add, MvPolynomial.pderiv_mul, hpd1]; simp [hlin0]
  have hd0_p : MvPolynomial.eval ![γ / 2, v₀] (MvPolynomial.pderiv 0 (genPShift γ i)) =
      MvPolynomial.eval ![γ / 2, v₀] (MvPolynomial.pderiv 0 (genR γ i)) +
        2 * (lineS γ i).eval v₀ := by
    rw [hdiff, map_add, MvPolynomial.pderiv_mul, hpd0]
    simp only [map_add, map_mul, MvPolynomial.eval_ofNat, hlin0, zero_mul, add_zero]
    rw [genPShift_eval_line γ v₀ (by omega)]
  have hd1_s : MvPolynomial.eval ![γ / 2, v₀] (MvPolynomial.pderiv 1 (genR γ i)) =
      (Polynomial.derivative (lineS γ (i + 1))).eval v₀ := by
    rw [← eval_lineHom, ← derivative_lineHom,
      show genR γ i = genR γ ((i + 1) - 1) from rfl, lineHom_genR γ (by omega)]
  rw [← eval_polyJacobianDetPoly, newJ_det_identity γ (by omega)]
  simp only [map_add, map_mul, map_sub]
  rw [hd1_p, hd0_p, hd1_s, show genR γ (i + 1) = genR γ ((i + 2) - 1) from rfl,
    genR_eval_line γ v₀ (by omega), show genPShift γ i = genPShift γ ((i + 1) - 1) from rfl,
    genPShift_eval_line γ v₀ (by omega), show genR γ i = genR γ ((i + 1) - 1) from rfl,
    genR_eval_line γ v₀ (by omega)]
  ring

/-! ### Atomic odd roots and Observation `L01` (`231012.tex:603-612`) -/

/-- Chosen atomic root $c_n$ of $h_{2(n+1)+1}$ (so of $s_{2(n+1)+1}$) for `n : Fin ℓ` and
`hγ : 0 < γ`. -/
def atomicOddRoot {ℓ : ℕ} {γ : ℝ} (hγ : 0 < γ) (n : Fin ℓ) : ℝ :=
  atomicRoot hγ (show 3 ≤ 2 * (n.1 + 1) + 1 by omega)

/-- Unapplied formula for `atomicOddRoot`. -/
theorem atomicOddRoot_def {ℓ : ℕ} {γ : ℝ} (hγ : 0 < γ) : (atomicOddRoot (ℓ := ℓ) hγ) =
    fun n ↦ atomicRoot hγ (show 3 ≤ 2 * (n.1 + 1) + 1 by omega) := by rfl

/-- Evaluation formula for `atomicOddRoot`. -/
@[simp] theorem atomicOddRoot_eq {ℓ : ℕ} {γ : ℝ} (hγ : 0 < γ) (n : Fin ℓ) :
    atomicOddRoot hγ n = atomicRoot hγ (show 3 ≤ 2 * (n.1 + 1) + 1 by omega) := by rfl

/-- Set $R_n = \{j \in \mathrm{Fin}\,\ell \mid s_{2(n+1)+1}(c_j) = 0\}$. -/
def genRSet {γ : ℝ} (hγ : 0 < γ) (ℓ : ℕ) (n : Fin ℓ) : Finset (Fin ℓ) := by
  classical
  exact Finset.univ.filter fun j ↦ (lineS γ (2 * (n.1 + 1) + 1)).eval (atomicOddRoot hγ j) = 0

/-- Unapplied formula for `genRSet`. -/
theorem genRSet_def {γ : ℝ} (hγ : 0 < γ) (ℓ : ℕ) : genRSet hγ ℓ = fun n ↦
    @Finset.filter (Fin ℓ) (fun j ↦ (lineS γ (2 * (n.1 + 1) + 1)).eval (atomicOddRoot hγ j) = 0)
      (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `genRSet`. -/
@[simp] theorem mem_genRSet_iff {γ : ℝ} (hγ : 0 < γ) (ℓ : ℕ) (n j : Fin ℓ) :
    j ∈ genRSet hγ ℓ n ↔ (lineS γ (2 * (n.1 + 1) + 1)).eval (atomicOddRoot hγ j) = 0 := by
  classical
  simp [genRSet]

/-- Dual set $D_j = \{n \in \mathrm{Fin}\,\ell \mid j \in R_n\}$. -/
def genDSet {γ : ℝ} (hγ : 0 < γ) (ℓ : ℕ) (j : Fin ℓ) : Finset (Fin ℓ) :=
  Finset.univ.filter fun n ↦ j ∈ genRSet hγ ℓ n

/-- Unapplied formula for `genDSet`. -/
theorem genDSet_def {γ : ℝ} (hγ : 0 < γ) (ℓ : ℕ) :
    genDSet hγ ℓ = fun j ↦ Finset.univ.filter fun n ↦ j ∈ genRSet hγ ℓ n := by rfl

/-- Membership characterization for `genDSet`. -/
@[simp] theorem mem_genDSet_iff {γ : ℝ} (hγ : 0 < γ) (ℓ : ℕ) (j n : Fin ℓ) :
    n ∈ genDSet hγ ℓ j ↔ j ∈ genRSet hγ ℓ n := by simp [genDSet]

private lemma mem_genRSet_iff_dvd {γ : ℝ} (hγ : 0 < γ) (ℓ : ℕ) (n j : Fin ℓ) :
    j ∈ genRSet hγ ℓ n ↔ 2 * (j.1 + 1) + 1 ∣ 2 * (n.1 + 1) + 1 := by
  rw [mem_genRSet_iff, atomicOddRoot_eq,
    atomicRoot_eval_lineS_iff hγ (n := 2 * (j.1 + 1) + 1) (m := 2 * (n.1 + 1) + 1)
      (by omega) (by omega)]

/-- Observation `L01` (part 1): if $j \in R_n$, then $j \le n$. -/
theorem L01_mem_RSet_le {γ : ℝ} (hγ : 0 < γ) {ℓ : ℕ} {n j : Fin ℓ}
    (hj : j ∈ genRSet hγ ℓ n) : j.1 ≤ n.1 := by
  have := Nat.le_of_dvd (by omega) ((mem_genRSet_iff_dvd hγ ℓ n j).mp hj); omega

/-- Observation `L01` (reflexivity): $n \in R_n$ for every $n : \mathrm{Fin}\,\ell$. -/
theorem L01_self_mem_RSet {γ : ℝ} (hγ : 0 < γ) {ℓ : ℕ} (n : Fin ℓ) : n ∈ genRSet hγ ℓ n :=
  (mem_genRSet_iff_dvd hγ ℓ n n).mpr dvd_rfl

/-- Observation `L01` (part 2): $s_{4(n+1)+2}(c_j) = 0 \iff j \in R_n$. -/
theorem L01_mem_RSet_iff_eval_4n2 {γ : ℝ} (hγ : 0 < γ) {ℓ : ℕ} (n j : Fin ℓ) :
    (lineS γ (4 * (n.1 + 1) + 2)).eval (atomicOddRoot hγ j) = 0 ↔ j ∈ genRSet hγ ℓ n := by
  rw [mem_genRSet_iff_dvd, atomicOddRoot_eq,
    atomicRoot_eval_lineS_iff hγ (n := 2 * (j.1 + 1) + 1) (m := 4 * (n.1 + 1) + 2)
      (by omega) (by omega),
    show 4 * (n.1 + 1) + 2 = 2 * (2 * (n.1 + 1) + 1) by omega]
  exact (Nat.coprime_two_right.mpr (by rw [Nat.odd_iff]; omega)).dvd_mul_left

/-- Erratum witness for the literal definition $R_n = \{j \mid s_{2n}(c_j) = 0\}$ in
`231012.tex:603`: for any $\gamma > 0$, Observation `L01` fails at $n = 1, j = 1$
($s_6(c_1) = 0 \land s_2(c_1) \ne 0$) and at $n = 3, j = 1$
($s_6(c_1) = 0 \land s_{14}(c_1) \ne 0$). -/
theorem L01_literal_counterexample {γ : ℝ} (hγ : 0 < γ) :
    let c₁ : ℝ := atomicRoot hγ (by decide : 3 ≤ 3)
    ((lineS γ 6).eval c₁ = 0 ∧ (lineS γ 2).eval c₁ ≠ 0) ∧
      ((lineS γ 6).eval c₁ = 0 ∧ (lineS γ 14).eval c₁ ≠ 0) := by
  intro c₁
  have h6 : (lineS γ 6).eval c₁ = 0 :=
    (atomicRoot_eval_lineS_iff hγ (by decide : 3 ≤ 3) (by decide : 1 ≤ 6)).mpr (by decide)
  refine ⟨⟨h6, ?_⟩, ⟨h6, ?_⟩⟩ <;>
    · dsimp [c₁]
      rw [atomicRoot_eval_lineS_iff hγ (by decide : 3 ≤ 3) (by decide)]
      decide

/-! ### Perturbation sign counterexample, compact bounds, and inductive points (`INE`) -/

/-- Erratum witness for the sign condition in `231012.tex:622-626`: for any $\gamma > 0$,
$c_1 = -\frac{3}{4}\gamma^2$ satisfies $s_3(c_1) = s_6(c_1) = 0$, $s_3'(c_1) = 1 > 0$, and
$s_6'(c_1) = -2\gamma^3 < 0$, so no $d_1$ within $\frac{2}{3}\gamma^2$ of $c_1$ makes both
$s_3(d_1) > 0$ and $s_6(d_1) > 0$. -/
theorem perturbation_pos_sign_counterexample {γ : ℝ} (hγ : 0 < γ) :
    let c₁ : ℝ := -(3 / 4 : ℝ) * γ ^ 2
    c₁ = atomicRoot hγ (by decide : 3 ≤ 3) ∧
      (lineS γ 3).eval c₁ = 0 ∧
      (lineS γ 6).eval c₁ = 0 ∧
      (Polynomial.derivative (lineS γ 3)).eval c₁ = 1 ∧
      0 < (Polynomial.derivative (lineS γ 3)).eval c₁ ∧
      (Polynomial.derivative (lineS γ 6)).eval c₁ = -2 * γ ^ 3 ∧
      (Polynomial.derivative (lineS γ 6)).eval c₁ < 0 ∧
      ∀ d₁ : ℝ, |d₁ - c₁| < (2 / 3 : ℝ) * γ ^ 2 →
        ¬ (0 < (lineS γ 3).eval d₁ ∧ 0 < (lineS γ 6).eval d₁) := by
  intro c₁
  have hs2 : lineS γ 2 = Polynomial.C γ := by
    rw [show lineS γ 2 = lineS γ (0 + 2) from rfl, lineS_succ_succ, lineS_one, lineS_zero]
    simp
  have hs3 : lineS γ 3 = Polynomial.X + Polynomial.C ((3 / 4 : ℝ) * γ ^ 2) := by
    refine Polynomial.funext fun y ↦ ?_
    rw [show lineS γ 3 = lineS γ (1 + 2) from rfl, lineS_succ_succ, hs2, lineS_one]
    simp only [eval_sub, eval_mul, eval_C, eval_X, eval_add, eval_one]
    ring
  have hs4 : lineS γ 4 = Polynomial.C (2 * γ) * Polynomial.X +
      Polynomial.C ((1 / 2 : ℝ) * γ ^ 3) := by
    refine Polynomial.funext fun y ↦ ?_
    rw [show lineS γ 4 = lineS γ (2 + 2) from rfl, lineS_succ_succ, hs3, hs2]
    simp only [eval_sub, eval_mul, eval_C, eval_X, eval_add]
    ring
  have hs6 : lineS γ 6 = lineS γ 3 * (Polynomial.C (3 * γ) * Polynomial.X +
      Polynomial.C ((1 / 4 : ℝ) * γ ^ 3)) := by
    have hsplit := C21_lineS_split γ (k := 3) (n := 6) (by decide) (by decide)
    rw [show 6 - 3 + 1 = 4 by rfl, show 3 - 1 = 2 by rfl, show 6 - 3 = 3 by rfl] at hsplit
    refine Polynomial.funext fun y ↦ ?_
    have hy := congrArg (Polynomial.eval y) hsplit
    rw [hs4, hs2] at hy
    simp only [eval_sub, eval_mul, eval_C, eval_X, eval_add] at hy ⊢; linarith
  have hc1_root3 : (lineS γ 3).eval c₁ = 0 := by rw [hs3]; simp [c₁]
  have hc1_eq : c₁ = atomicRoot hγ (by decide : 3 ≤ 3) := by
    have ha := (atomicRoot_eval_lineS_iff hγ (by decide : 3 ≤ 3) (by decide : 1 ≤ 3)).mpr dvd_rfl
    rw [hs3] at ha; simp only [eval_add, eval_X, eval_C] at ha; dsimp [c₁]; linarith
  have hd3 : Polynomial.derivative (lineS γ 3) = 1 := by rw [hs3]; simp
  have hd6 : (Polynomial.derivative (lineS γ 6)).eval c₁ = -2 * γ ^ 3 := by
    rw [hs6, Polynomial.derivative_mul, eval_add, eval_mul, eval_mul, hc1_root3, zero_mul,
      add_zero, hd3]; simp [c₁]; ring
  refine ⟨hc1_eq, hc1_root3, by rw [hs6, eval_mul, hc1_root3, zero_mul],
    by rw [hd3, eval_one], by rw [hd3, eval_one]; norm_num, hd6,
    by rw [hd6]; exact mul_neg_of_neg_of_pos (by norm_num) (pow_pos hγ 3), ?_⟩
  rintro d₁ hd₁ ⟨h3pos, h6pos⟩
  have hd1_lt : d₁ < -(1 / 12 : ℝ) * γ ^ 2 := by
    have := (abs_lt.mp hd₁).2; dsimp [c₁] at this; linarith
  have hfac : 3 * γ * d₁ + (1 / 4 : ℝ) * γ ^ 3 < 0 := by
    have hmul := mul_lt_mul_of_pos_left hd1_lt (by positivity : 0 < 3 * γ); linarith
  have h6neg : (lineS γ 6).eval d₁ < 0 := by
    rw [hs6, eval_mul]; simp only [eval_add, eval_mul, eval_C, eval_X]
    exact mul_neg_of_pos_of_neg h3pos hfac
  linarith

private lemma exists_pos_lower_bound_of_eval_ne_zero {p : ℝ[X]} {c : ℝ} (hp : p.eval c ≠ 0) :
    ∃ δ A : ℝ, 0 < δ ∧ 0 < A ∧ ∀ z ∈ Set.Icc (c - δ) (c + δ), A ≤ |p.eval z| := by
  set A : ℝ := |p.eval c| / 2
  have hA : 0 < A := half_pos (abs_pos.mpr hp)
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp (p.continuous.continuousAt (x := c)) A hA
  refine ⟨δ / 2, A, half_pos hδ, hA, fun z hz ↦ ?_⟩
  have hdiff :=
    hball (x := z) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2])
  rw [Real.dist_eq] at hdiff
  have htri : |p.eval c| - |p.eval z| ≤ |p.eval z - p.eval c| := by
    have h := abs_sub_abs_le_abs_sub (p.eval c) (p.eval z); rwa [abs_sub_comm] at h
  dsimp [A] at hdiff ⊢; linarith

private lemma exists_finset_lower_bound {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (p : ι → ℝ[X]) (hne : ∀ i ∈ s, (p i).eval (c i) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ A : ℝ, 0 < A ∧ A ≤ 1 ∧
      ∀ i ∈ s, ∀ z ∈ Set.Icc (c i - δ) (c i + δ), A ≤ |(p i).eval z| := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, 1, one_pos, le_rfl, fun _ hi ↦ absurd hi (Finset.notMem_empty _)⟩
  | @insert a s _ ih =>
    obtain ⟨δ₁, A₁, hδ₁, hA₁, h1⟩ :=
      exists_pos_lower_bound_of_eval_ne_zero (hne a (Finset.mem_insert_self a s))
    obtain ⟨δ₂, hδ₂, A₂, hA₂, hA₂le, h2⟩ := ih fun i hi ↦ hne i (Finset.mem_insert_of_mem hi)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, min (min A₁ 1) A₂,
      lt_min (lt_min hA₁ one_pos) hA₂, (min_le_right _ _).trans hA₂le, fun i hi z hz ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans
        (h1 z ⟨by linarith [hz.1, min_le_left δ₁ δ₂], by linarith [hz.2, min_le_left δ₁ δ₂]⟩)
    · exact (min_le_right _ _).trans
        (h2 i his z ⟨by linarith [hz.1, min_le_right δ₁ δ₂],
          by linarith [hz.2, min_le_right δ₁ δ₂]⟩)

private lemma exists_finset_max_ge_one {ι : Type*} (s : Finset ι) {Q : ι → ℝ → Prop}
    (hmono : ∀ i ∈ s, ∀ M₁ M₂ : ℝ, M₁ ≤ M₂ → Q i M₁ → Q i M₂)
    (hex : ∀ i ∈ s, ∃ M : ℝ, 1 ≤ M ∧ Q i M) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i ∈ s, Q i M := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, fun _ hi ↦ absurd hi (Finset.notMem_empty _)⟩
  | @insert a s _ ih =>
    obtain ⟨M₁, hM₁, hQa⟩ := hex a (Finset.mem_insert_self a s)
    obtain ⟨M₂, hM₂, hQs⟩ := ih
      (fun i hi ↦ hmono i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hex i (Finset.mem_insert_of_mem hi))
    refine ⟨max M₁ M₂, le_trans hM₁ (le_max_left M₁ M₂), fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hmono i (Finset.mem_insert_self i s) M₁ (max M₁ M₂) (le_max_left M₁ M₂) hQa
    · exact hmono i (Finset.mem_insert_of_mem his) M₂ (max M₁ M₂) (le_max_right M₁ M₂) (hQs i his)

private lemma continuous_mvEval_line (γ : ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    Continuous (fun z : ℝ ↦ MvPolynomial.eval ![γ / 2, z] P) := by
  rw [show (fun z : ℝ ↦ MvPolynomial.eval ![γ / 2, z] P) = fun z ↦ (lineHom γ P).eval z from
    funext fun z ↦ (eval_lineHom γ P z).symm]
  exact (lineHom γ P).continuous

private def boundFn (γ : ℝ) (n : ℕ) : Fin 11 → ℝ → ℝ
  | 0 => fun z ↦ (lineS γ (2 * n + 2)).eval z
  | 1 => fun z ↦ (lineS γ (2 * n + 3)).eval z
  | 2 => fun z ↦ (lineS γ (2 * n + 4)).eval z
  | 3 => fun z ↦ (lineS γ (4 * n + 6)).eval z
  | 4 => fun z ↦ MvPolynomial.eval ![γ / 2, z] (MvPolynomial.pderiv 0 (genR γ (2 * n + 2)))
  | 5 => fun z ↦ MvPolynomial.eval ![γ / 2, z] (MvPolynomial.pderiv 1 (genR γ (2 * n + 2)))
  | 6 => fun z ↦ MvPolynomial.eval ![γ / 2, z] (MvPolynomial.pderiv 0 (genR γ (4 * n + 5)))
  | 7 => fun z ↦ MvPolynomial.eval ![γ / 2, z] (MvPolynomial.pderiv 1 (genR γ (4 * n + 5)))
  | 8 => fun z ↦ MvPolynomial.eval ![γ / 2, z] (genF γ (2 * n + 2))
  | 9 => fun z ↦ MvPolynomial.eval ![γ / 2, z] (genG γ (2 * n + 2))
  | 10 => fun z ↦ (Polynomial.derivative (lineS γ (2 * n + 3))).eval z

private lemma continuous_boundFn (γ : ℝ) (n : ℕ) (j : Fin 11) : Continuous (boundFn γ n j) := by
  fin_cases j <;> first | exact Polynomial.continuous _ | exact continuous_mvEval_line γ _

/-- Compact lower and upper bounds (`δ > 0`, `A ∈ (0, 1]`, `M ≥ 1`) on the intervals
$I_n = [c_n - \delta, c_n + \delta]$ for `231012.tex:614-620`. -/
theorem exists_perturbation_bounds {ℓ : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ A ∈ Set.Ioc (0 : ℝ) 1, ∃ M : ℝ, 1 ≤ M ∧
      (∀ n : Fin ℓ, ∀ z ∈ Set.Icc (atomicOddRoot hγ n - δ) (atomicOddRoot hγ n + δ),
        A ≤ |(lineS γ (2 * (n.1 + 1))).eval z| ∧
        A ≤ |(lineS γ (2 * (n.1 + 1) + 2)).eval z| ∧
        A ≤ |(Polynomial.derivative (lineS γ (2 * (n.1 + 1) + 1))).eval z|) ∧
      (∀ n k : Fin ℓ, k ∉ genRSet hγ ℓ n →
        ∀ z ∈ Set.Icc (atomicOddRoot hγ k - δ) (atomicOddRoot hγ k + δ),
          A ≤ |(lineS γ (2 * (n.1 + 1) + 1)).eval z| ∧
          A ≤ |(lineS γ (4 * (n.1 + 1) + 2)).eval z|) ∧
      (∀ n m : Fin ℓ, ∀ z ∈ Set.Icc (atomicOddRoot hγ m - δ) (atomicOddRoot hγ m + δ),
        |(lineS γ (2 * n.1 + 2)).eval z| ≤ M ∧
        |(lineS γ (2 * n.1 + 3)).eval z| ≤ M ∧
        |(lineS γ (2 * n.1 + 4)).eval z| ≤ M ∧
        |(lineS γ (4 * n.1 + 6)).eval z| ≤ M ∧
        |MvPolynomial.eval ![γ / 2, z] (MvPolynomial.pderiv 0 (genR γ (2 * n.1 + 2)))| ≤ M ∧
        |MvPolynomial.eval ![γ / 2, z] (MvPolynomial.pderiv 1 (genR γ (2 * n.1 + 2)))| ≤ M ∧
        |MvPolynomial.eval ![γ / 2, z] (MvPolynomial.pderiv 0 (genR γ (4 * n.1 + 5)))| ≤ M ∧
        |MvPolynomial.eval ![γ / 2, z] (MvPolynomial.pderiv 1 (genR γ (4 * n.1 + 5)))| ≤ M ∧
        |MvPolynomial.eval ![γ / 2, z] (genF γ (2 * n.1 + 2))| ≤ M ∧
        |MvPolynomial.eval ![γ / 2, z] (genG γ (2 * n.1 + 2))| ≤ M ∧
        |(Polynomial.derivative (lineS γ (2 * n.1 + 3))).eval z| ≤ M) := by
  let q₁ : Fin ℓ × Fin 3 → ℝ[X]
    | (n, 0) => lineS γ (2 * (n.1 + 1))
    | (n, 1) => lineS γ (2 * (n.1 + 1) + 2)
    | (n, 2) => Polynomial.derivative (lineS γ (2 * (n.1 + 1) + 1))
  have hne₁ : ∀ p ∈ (Finset.univ : Finset (Fin ℓ × Fin 3)),
      (q₁ p).eval (atomicOddRoot hγ p.1) ≠ 0 := by
    rintro ⟨n, j⟩ _
    fin_cases j <;> dsimp [q₁]
    · intro h0; rw [atomicOddRoot_eq] at h0
      have hdvd := (atomicRoot_eval_lineS_iff hγ (n := 2 * (n.1 + 1) + 1)
        (m := 2 * (n.1 + 1)) (by omega) (by omega)).mp h0
      have := Nat.le_of_dvd (by omega) hdvd; omega
    · intro h0; rw [atomicOddRoot_eq] at h0
      have hdvd := (atomicRoot_eval_lineS_iff hγ (n := 2 * (n.1 + 1) + 1)
        (m := 2 * (n.1 + 1) + 2) (by omega) (by omega)).mp h0
      rcases hdvd with ⟨q, hq⟩
      rcases q with _ | _ | q <;> [omega; omega; skip]
      have hlt : 2 * (n.1 + 1) + 2 < (2 * (n.1 + 1) + 1) * (q + 2) := by nlinarith
      exact absurd hq (Nat.ne_of_lt hlt)
    · rw [atomicOddRoot_eq]
      exact atomicRoot_derivative_lineS_ne_zero hγ (by omega) (by omega) dvd_rfl
  obtain ⟨δ₁, hδ₁, A₁, hA₁, hA₁le, hlow₁⟩ :=
    exists_finset_lower_bound Finset.univ (fun p ↦ atomicOddRoot hγ p.1) q₁ hne₁
  let q₂ : Fin ℓ × Fin ℓ × Fin 2 → ℝ[X]
    | (n, k, j) => if k ∈ genRSet hγ ℓ n then 1
        else match j with
        | 0 => lineS γ (2 * (n.1 + 1) + 1)
        | 1 => lineS γ (4 * (n.1 + 1) + 2)
  have hne₂ : ∀ p ∈ (Finset.univ : Finset (Fin ℓ × Fin ℓ × Fin 2)),
      (q₂ p).eval (atomicOddRoot hγ p.2.1) ≠ 0 := by
    rintro ⟨n, k, j⟩ _
    dsimp [q₂]
    by_cases hk : k ∈ genRSet hγ ℓ n
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      fin_cases j
      · simpa [mem_genRSet_iff] using hk
      · exact mt (L01_mem_RSet_iff_eval_4n2 hγ n k).mp hk
  obtain ⟨δ₂, hδ₂, A₂, hA₂, hA₂le, hlow₂⟩ :=
    exists_finset_lower_bound Finset.univ (fun p ↦ atomicOddRoot hγ p.2.1) q₂ hne₂
  let δ := min δ₁ δ₂
  let A := min A₁ A₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hA : A ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min hA₁ hA₂, (min_le_left _ _).trans hA₁le⟩
  let Q_up (t : Fin ℓ × Fin ℓ × Fin 11) (M : ℝ) : Prop :=
    ∀ z ∈ Set.Icc (atomicOddRoot hγ t.2.1 - δ) (atomicOddRoot hγ t.2.1 + δ),
      |boundFn γ t.1.1 t.2.2 z| ≤ M
  have hex_up : ∀ t ∈ (Finset.univ : Finset (Fin ℓ × Fin ℓ × Fin 11)),
      ∃ M : ℝ, 1 ≤ M ∧ Q_up t M := by
    rintro ⟨n, m, j⟩ _
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := atomicOddRoot hγ m - δ)
      (b := atomicOddRoot hγ m + δ)).exists_bound_of_continuousOn
      (continuous_boundFn γ n.1 j).continuousOn
    refine ⟨max 1 B, le_max_left 1 B, fun z hz ↦ ?_⟩
    exact (by simpa [Real.norm_eq_abs] using hB z hz : |boundFn γ n.1 j z| ≤ B).trans
      (le_max_right 1 B)
  obtain ⟨M, hM, hup⟩ := exists_finset_max_ge_one Finset.univ
    (fun t _ _ _ hle hQ z hz ↦ (hQ z hz).trans hle) hex_up
  refine ⟨δ, hδ, A, hA, M, hM, fun n z hz ↦ ?_, fun n k hk z hz ↦ ?_, fun n m z hz ↦ ?_⟩
  · have hz₁ : z ∈ Set.Icc (atomicOddRoot hγ n - δ₁) (atomicOddRoot hγ n + δ₁) :=
      ⟨by linarith [hz.1, min_le_left δ₁ δ₂], by linarith [hz.2, min_le_left δ₁ δ₂]⟩
    exact ⟨(min_le_left _ _).trans (hlow₁ (n, 0) (Finset.mem_univ _) z hz₁),
      (min_le_left _ _).trans (hlow₁ (n, 1) (Finset.mem_univ _) z hz₁),
      (min_le_left _ _).trans (hlow₁ (n, 2) (Finset.mem_univ _) z hz₁)⟩
  · have hz₂ : z ∈ Set.Icc (atomicOddRoot hγ k - δ₂) (atomicOddRoot hγ k + δ₂) :=
      ⟨by linarith [hz.1, min_le_right δ₁ δ₂], by linarith [hz.2, min_le_right δ₁ δ₂]⟩
    have h0 := (min_le_right A₁ A₂).trans (hlow₂ (n, k, 0) (Finset.mem_univ _) z hz₂)
    have h1 := (min_le_right A₁ A₂).trans (hlow₂ (n, k, 1) (Finset.mem_univ _) z hz₂)
    dsimp [q₂] at h0 h1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk] at h0 h1
    exact ⟨h0, h1⟩
  · let g := fun j ↦ hup (n, m, j) (Finset.mem_univ _) z hz
    exact ⟨g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7, g 8, g 9, g 10⟩

private lemma exists_finset_poly_lt_of_eval_zero {c δ₁ η : ℝ} (hδ₁ : 0 < δ₁) (hη : 0 < η)
    (S : Finset ℝ[X]) (hSc : ∀ p ∈ S, p.eval c = 0) :
    ∃ δ₂ : ℝ, 0 < δ₂ ∧ δ₂ ≤ δ₁ ∧ ∀ x, |x - c| < δ₂ → ∀ p ∈ S, |p.eval x| < η := by
  induction S using Finset.induction_on with
  | empty => exact ⟨δ₁, hδ₁, le_rfl, fun _ _ _ hp ↦ absurd hp (Finset.notMem_empty _)⟩
  | @insert p S _ ih =>
    obtain ⟨δs, hδs_pos, hδs_le, hSlt⟩ := ih (fun q hq ↦ hSc q (Finset.mem_insert_of_mem hq))
    obtain ⟨δp, hδp_pos, hpball⟩ :=
      Metric.continuousAt_iff.mp (p.continuous.continuousAt (x := c)) η hη
    refine ⟨min δp δs, lt_min hδp_pos hδs_pos, (min_le_right δp δs).trans hδs_le,
      fun x hx q hq ↦ ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqS
    · have hdist : dist x c < δp := by
        rw [Real.dist_eq]; exact lt_of_lt_of_le hx (min_le_left _ _)
      simpa [Real.dist_eq, hSc q (Finset.mem_insert_self q S)] using hpball hdist
    · exact hSlt x (lt_of_lt_of_le hx (min_le_right _ _)) q hqS

private lemma exists_near_root_nonzero_lt {c δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (S : Finset ℝ[X]) (hS0 : ∀ p ∈ S, p ≠ 0) (hSc : ∀ p ∈ S, p.eval c = 0) :
    ∃ x ∈ Set.Icc (c - δ) (c + δ), ∀ p ∈ S, 0 < |p.eval x| ∧ |p.eval x| < η := by
  let Rgt : Finset ℝ := (S.biUnion fun p ↦ p.roots.toFinset).filter (c < ·)
  have hδ₁ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ δ ∧ ∀ x, c < x → x < c + δ₁ → ∀ p ∈ S, p.eval x ≠ 0 := by
    by_cases hne : Rgt.Nonempty
    · set r₀ := Rgt.min' hne
      have hr₀ : c < r₀ := (Finset.mem_filter.mp (Rgt.min'_mem hne)).2
      refine ⟨min δ ((r₀ - c) / 2), lt_min hδ (half_pos (sub_pos.mpr hr₀)), min_le_left _ _,
        fun x hcx hxd p hpS hev ↦ ?_⟩
      have hmem : x ∈ Rgt := Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨p, hpS, Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots (hS0 p hpS)).mpr hev)⟩, hcx⟩
      have hle : r₀ ≤ x := Rgt.min'_le x hmem
      have hxd' : x < c + (r₀ - c) / 2 :=
        lt_of_lt_of_le hxd (by linarith [min_le_right δ ((r₀ - c) / 2)])
      linarith
    · refine ⟨δ, hδ, le_rfl, fun x hcx _ p hpS hev ↦ hne ⟨x, Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨p, hpS, Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots (hS0 p hpS)).mpr hev)⟩, hcx⟩⟩⟩
  obtain ⟨δ₁, hδ₁_pos, _, hne0⟩ := hδ₁
  obtain ⟨δ₂, hδ₂_pos, hδ₂_le, hlt⟩ := exists_finset_poly_lt_of_eval_zero hδ₁_pos hη S hSc
  refine ⟨c + δ₂ / 2, ⟨by linarith, by linarith⟩, fun p hp ↦ ⟨abs_pos.mpr ?_, hlt _ ?_ p hp⟩⟩
  · exact hne0 (c + δ₂ / 2) (by linarith) (by linarith) p hp
  · rw [add_sub_cancel_left, abs_of_pos (half_pos hδ₂_pos)]; linarith

private lemma exists_perturbation_prefix {ℓ : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {δ : ℝ} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ (m : ℕ) (hm : m ≤ ℓ), ∃ (d : Fin m → ℝ) (η : ℝ), 0 < η ∧ η ≤ ε ∧
      (∀ i : Fin m, d i ∈ Set.Icc (atomicOddRoot hγ ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ - δ)
        (atomicOddRoot hγ ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ + δ)) ∧
      (∀ (k : Fin m) (n : Fin ℓ), ⟨k.1, Nat.lt_of_lt_of_le k.2 hm⟩ ∈ genRSet hγ ℓ n →
        0 < |(lineS γ (2 * (n.1 + 1) + 1)).eval (d k)| ∧
        0 < |(lineS γ (4 * (n.1 + 1) + 2)).eval (d k)|) ∧
      (∀ (n k : Fin m),
        ⟨k.1, Nat.lt_of_lt_of_le k.2 hm⟩ ∈ genRSet hγ ℓ ⟨n.1, Nat.lt_of_lt_of_le n.2 hm⟩ →
        |(lineS γ (2 * (n.1 + 1) + 1)).eval (d n)| < ε ∧
        |(lineS γ (4 * (n.1 + 1) + 2)).eval (d n)| < ε ∧
        |(lineS γ (2 * (n.1 + 1) + 1)).eval (d n)| ≤
          |(lineS γ (2 * (n.1 + 1) + 1)).eval (d k)| ∧
        |(lineS γ (4 * (n.1 + 1) + 2)).eval (d n)| ≤
          |(lineS γ (4 * (n.1 + 1) + 2)).eval (d k)|) ∧
      (∀ (k : Fin m) (n : Fin ℓ),
        m ≤ n.1 → ⟨k.1, Nat.lt_of_lt_of_le k.2 hm⟩ ∈ genRSet hγ ℓ n →
        η ≤ |(lineS γ (2 * (n.1 + 1) + 1)).eval (d k)| ∧
        η ≤ |(lineS γ (4 * (n.1 + 1) + 2)).eval (d k)|) := by
  intro m; induction m with
  | zero =>
    intro _; exact ⟨Fin.elim0, ε, hε, le_rfl, fun i ↦ i.elim0, fun k ↦ k.elim0,
      fun n ↦ n.elim0, fun k ↦ k.elim0⟩
  | succ m ih =>
    intro hm
    obtain ⟨d, η, hη_pos, hη_le, hd_int, hd_nz, hd_ine, hd_tail⟩ := ih (by omega)
    let m₀ : Fin ℓ := ⟨m, hm⟩
    let D := genDSet hγ ℓ m₀
    let S : Finset ℝ[X] := D.image (fun n ↦ lineS γ (2 * (n.1 + 1) + 1)) ∪
      D.image (fun n ↦ lineS γ (4 * (n.1 + 1) + 2))
    have hS0 : ∀ p ∈ S, p ≠ 0 := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp <;>
        rcases Finset.mem_image.mp hp with ⟨n, _, rfl⟩ <;> exact lineS_ne_zero hγ (by omega)
    have hSc : ∀ p ∈ S, p.eval (atomicOddRoot hγ m₀) = 0 := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp <;>
        rcases Finset.mem_image.mp hp with ⟨n, hnD, rfl⟩
      · exact (mem_genRSet_iff hγ ℓ n m₀).mp ((mem_genDSet_iff hγ ℓ m₀ n).mp hnD)
      · exact (L01_mem_RSet_iff_eval_4n2 hγ n m₀).mpr ((mem_genDSet_iff hγ ℓ m₀ n).mp hnD)
    obtain ⟨d_new, hd_new_int, hd_new_spec⟩ := exists_near_root_nonzero_lt hδ hη_pos S hS0 hSc
    have hm₀D : m₀ ∈ D := (mem_genDSet_iff hγ ℓ m₀ m₀).mpr (L01_self_mem_RSet hγ m₀)
    have hD_ne : D.Nonempty := ⟨m₀, hm₀D⟩
    let fD (n : Fin ℓ) : ℝ :=
      min |(lineS γ (2 * (n.1 + 1) + 1)).eval d_new| |(lineS γ (4 * (n.1 + 1) + 2)).eval d_new|
    let η' : ℝ := D.inf' hD_ne fD
    have h_new : ∀ n ∈ D, 0 < |(lineS γ (2 * (n.1 + 1) + 1)).eval d_new| ∧
        |(lineS γ (2 * (n.1 + 1) + 1)).eval d_new| < η ∧
        0 < |(lineS γ (4 * (n.1 + 1) + 2)).eval d_new| ∧
        |(lineS γ (4 * (n.1 + 1) + 2)).eval d_new| < η := fun n hnD ↦ by
      have h1 := hd_new_spec _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨n, hnD, rfl⟩))
      have h2 := hd_new_spec _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n, hnD, rfl⟩))
      exact ⟨h1.1, h1.2, h2.1, h2.2⟩
    have hη'_pos : 0 < η' := (Finset.lt_inf'_iff hD_ne).mpr fun n hnD ↦
      lt_min (h_new n hnD).1 (h_new n hnD).2.2.1
    have hη'_lt : η' < η := lt_of_le_of_lt (Finset.inf'_le fD hm₀D)
      (lt_of_le_of_lt (min_le_left _ _) (h_new m₀ hm₀D).2.1)
    let d' : Fin (m + 1) → ℝ := fun i ↦ if hi : i.1 < m then d ⟨i.1, hi⟩ else d_new
    have hd'_lt : ∀ (i : Fin (m + 1)) (hi : i.1 < m), d' i = d ⟨i.1, hi⟩ :=
      fun i hi ↦ by dsimp [d']; split_ifs; rfl
    have hd'_eq : ∀ (i : Fin (m + 1)), ¬ i.1 < m → d' i = d_new :=
      fun i hni ↦ by dsimp [d']; split_ifs; rfl
    refine ⟨d', η', hη'_pos, le_trans (le_of_lt hη'_lt) hη_le, ?_, ?_, ?_, ?_⟩
    · intro i; by_cases hi : i.1 < m
      · rw [hd'_lt i hi]; exact hd_int ⟨i.1, hi⟩
      · rw [hd'_eq i hi]
        rwa [show (⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ : Fin ℓ) = m₀ from
          Fin.ext (by dsimp [m₀]; have := i.2; omega)]
    · intro k n hkR; by_cases hk : k.1 < m
      · rw [hd'_lt k hk]; exact hd_nz ⟨k.1, hk⟩ n hkR
      · rw [hd'_eq k hk]
        have hkm : (⟨k.1, Nat.lt_of_lt_of_le k.2 hm⟩ : Fin ℓ) = m₀ :=
          Fin.ext (by dsimp [m₀]; have := k.2; omega)
        rw [hkm] at hkR; have hnD : n ∈ D := (mem_genDSet_iff hγ ℓ m₀ n).mpr hkR
        exact ⟨(h_new n hnD).1, (h_new n hnD).2.2.1⟩
    · intro n k hkR; by_cases hn : n.1 < m
      · have hkn := L01_mem_RSet_le hγ hkR; dsimp at hkn; have hk : k.1 < m := by omega
        rw [hd'_lt n hn, hd'_lt k hk]; exact hd_ine ⟨n.1, hn⟩ ⟨k.1, hk⟩ hkR
      · have hnm : n.1 = m := by have := n.2; omega
        rw [hd'_eq n hn]; have hself := h_new m₀ hm₀D
        have h1_lt : |(lineS γ (2 * (n.1 + 1) + 1)).eval d_new| < η := by
          rw [hnm]; exact hself.2.1
        have h2_lt : |(lineS γ (4 * (n.1 + 1) + 2)).eval d_new| < η := by
          rw [hnm]; exact hself.2.2.2
        refine ⟨lt_of_lt_of_le h1_lt hη_le, lt_of_lt_of_le h2_lt hη_le, ?_, ?_⟩
        · by_cases hk : k.1 < m
          · rw [hd'_lt k hk]
            exact le_of_lt (lt_of_lt_of_le h1_lt
              (hd_tail ⟨k.1, hk⟩ ⟨n.1, Nat.lt_of_lt_of_le n.2 hm⟩ (by dsimp; omega) hkR).1)
          · rw [hd'_eq k hk]
        · by_cases hk : k.1 < m
          · rw [hd'_lt k hk]
            exact le_of_lt (lt_of_lt_of_le h2_lt
              (hd_tail ⟨k.1, hk⟩ ⟨n.1, Nat.lt_of_lt_of_le n.2 hm⟩ (by dsimp; omega) hkR).2)
          · rw [hd'_eq k hk]
    · intro k n hmn hkR; by_cases hk : k.1 < m
      · rw [hd'_lt k hk]; have ht := hd_tail ⟨k.1, hk⟩ n (by omega) hkR
        exact ⟨(le_of_lt hη'_lt).trans ht.1, (le_of_lt hη'_lt).trans ht.2⟩
      · rw [hd'_eq k hk]
        have hkm : (⟨k.1, Nat.lt_of_lt_of_le k.2 hm⟩ : Fin ℓ) = m₀ :=
          Fin.ext (by dsimp [m₀]; have := k.2; omega)
        rw [hkm] at hkR; have hnD : n ∈ D := (mem_genDSet_iff hγ ℓ m₀ n).mpr hkR
        have hinf := Finset.inf'_le fD hnD
        exact ⟨le_trans hinf (min_le_left _ _), le_trans hinf (min_le_right _ _)⟩

/-- Inductive construction of perturbation points `d : Fin ℓ → ℝ` (`INE`, `231012.tex:622-629`).
For every `δ > 0` and `ε > 0`, there exist `d i ∈ [c_i - δ, c_i + δ]` such that all
$s_{2(n+1)+1}(d_k)$ and $s_{4(n+1)+2}(d_k)$ ($k \in R_n$) are nonzero, $|s_{2(n+1)+1}(d_n)| <
\varepsilon$, $|s_{4(n+1)+2}(d_n)| < \varepsilon$, and $|s_{2(n+1)+1}(d_n)| \le
|s_{2(n+1)+1}(d_k)|$, $|s_{4(n+1)+2}(d_n)| \le |s_{4(n+1)+2}(d_k)|$. -/
theorem exists_perturbation_points {ℓ : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {δ : ℝ} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : Fin ℓ → ℝ,
      (∀ i : Fin ℓ, d i ∈ Set.Icc (atomicOddRoot hγ i - δ) (atomicOddRoot hγ i + δ)) ∧
      (∀ n k : Fin ℓ, k ∈ genRSet hγ ℓ n →
        0 < |(lineS γ (2 * (n.1 + 1) + 1)).eval (d k)| ∧
        0 < |(lineS γ (4 * (n.1 + 1) + 2)).eval (d k)| ∧
        |(lineS γ (2 * (n.1 + 1) + 1)).eval (d n)| < ε ∧
        |(lineS γ (4 * (n.1 + 1) + 2)).eval (d n)| < ε ∧
        |(lineS γ (2 * (n.1 + 1) + 1)).eval (d n)| ≤
          |(lineS γ (2 * (n.1 + 1) + 1)).eval (d k)| ∧
        |(lineS γ (4 * (n.1 + 1) + 2)).eval (d n)| ≤
          |(lineS γ (4 * (n.1 + 1) + 2)).eval (d k)|) := by
  obtain ⟨d, _, _, _, hd_int, hd_nz, hd_ine, _⟩ :=
    exists_perturbation_prefix hγ hδ hε ℓ le_rfl
  exact ⟨d, hd_int, fun n k hkR ↦
    ⟨(hd_nz k n hkR).1, (hd_nz k n hkR).2, (hd_ine n k hkR).1, (hd_ine n k hkR).2.1,
      (hd_ine n k hkR).2.2.1, (hd_ine n k hkR).2.2.2⟩⟩

end Papers.arxiv_2310_09397
