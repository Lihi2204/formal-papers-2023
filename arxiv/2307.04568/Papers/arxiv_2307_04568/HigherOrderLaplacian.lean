module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sayeed Anwar, Dibakar Ghosh, Timoteo
   Carletti, "Global synchronization on time-varying higher-order structures", arXiv:2307.04568
   (v1), https://arxiv.org/abs/2307.04568. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Higher-Order Hypergraph Laplacians and Non-Invasive Linearization

Formalizes Section II (Eqs. (1)–(9)) and Appendix A (Eqs. (A1)–(A7)) of
Anwar, Ghosh, and Carletti (`arXiv:2307.04568v1`), defining symmetric weighted higher-order
interaction tensors, generalized node degrees, generalized link strengths, higher-order
Laplacian matrices, synchronous invariant orbits, and exact Fréchet derivatives along the
synchronous manifold for general non-invasive, diffusive-like, and additive difference couplings.

## Main declarations

- `SymmetricHigherOrderTensor`: symmetric weighted simple `(d + 1)`-uniform hypergraph tensor
  vanishing on tuples with repeated vertices.
- `degree`, `pairStrength`, `laplacian`, `perturbationTensor`: generalized `d`-degree, link
  strength, higher-order Laplacian matrix, and perturbation tensor.
- `laplacian_symmetric`, `laplacian_row_sum_zero`, `laplacian_neg_semidefinite`: symmetry,
  zero row sum, and negative semi-definiteness of the higher-order Laplacian.
- `IsNonInvasive`, `diffusiveCoupling`, `additiveDifferenceCoupling`, `coupledVectorField`:
  coupled dynamical system and non-invasive coupling classes.
- `sync_orbit_solves_coupledODE`: invariance of the synchronous solution under non-invasive
  couplings.
- `perturbationTensor_contraction`, `nonInvasive_hasFDerivAt`, `diffusive_hasFDerivAt`,
  `additiveDifference_hasFDerivAt`: tensor contraction identity and exact Fréchet linearizations
  around the synchronous state.

## Source correspondence

- `CarlettiEtAl.tex`, Section II (`sec:themodel`), Eqs. (1)–(9) and Appendix A (`app:noninv`),
  Eqs. (A1)–(A7), in `arXiv:2307.04568v1`.
-/

public section

namespace Papers.arxiv_2307_04568

open Finset BigOperators

/-- Symmetric weighted interaction tensor of order `d` (encoding `(d + 1)`-body interactions)
on `n` nodes, vanishing on tuples with repeated nodes. -/
@[ext]
structure SymmetricHigherOrderTensor (n d : ℕ) where
  /-- Entry value on an ordered `(d + 1)`-tuple of node indices. -/
  val : (Fin (d + 1) → Fin n) → ℝ
  /-- Invariance under arbitrary permutations of the `(d + 1)` node indices. -/
  symm : ∀ (σ : Equiv.Perm (Fin (d + 1))) (w : Fin (d + 1) → Fin n), val (w ∘ σ) = val w
  /-- Vanishing on tuples with repeated node indices (no multi-node self-incidence). -/
  vanish_of_not_injective : ∀ (w : Fin (d + 1) → Fin n), ¬ Function.Injective w → val w = 0

instance (n d : ℕ) : CoeFun (SymmetricHigherOrderTensor n d)
    (fun _ ↦ (Fin (d + 1) → Fin n) → ℝ) where
  coe A := A.val

@[simp]
theorem SymmetricHigherOrderTensor.coe_mk {n d : ℕ}
    (val : (Fin (d + 1) → Fin n) → ℝ)
    (symm : ∀ (σ : Equiv.Perm (Fin (d + 1))) (w : Fin (d + 1) → Fin n), val (w ∘ σ) = val w)
    (vanish : ∀ (w : Fin (d + 1) → Fin n), ¬ Function.Injective w → val w = 0) :
    ((⟨val, symm, vanish⟩ : SymmetricHigherOrderTensor n d) : (Fin (d + 1) → Fin n) → ℝ) = val :=
  rfl

/-- Entrywise non-negativity of a higher-order interaction tensor. -/
@[expose] def SymmetricHigherOrderTensor.IsNonneg {n d : ℕ}
    (A : SymmetricHigherOrderTensor n d) : Prop :=
  ∀ w, 0 ≤ A w

@[simp]
theorem SymmetricHigherOrderTensor.isNonneg_iff {n d : ℕ}
    (A : SymmetricHigherOrderTensor n d) :
    A.IsNonneg ↔ ∀ w, 0 ≤ A w :=
  Iff.rfl

/-- Zero interaction tensor on `n` nodes of order `d`. -/
@[expose] def SymmetricHigherOrderTensor.zero (n d : ℕ) : SymmetricHigherOrderTensor n d where
  val _ := 0
  symm _ _ := rfl
  vanish_of_not_injective _ _ := rfl

@[simp]
theorem SymmetricHigherOrderTensor.zero_apply (n d : ℕ) (w : Fin (d + 1) → Fin n) :
    SymmetricHigherOrderTensor.zero n d w = 0 :=
  rfl

/-- Complete uniform interaction tensor assigning weight `c` to every injective `(d + 1)`-tuple
of nodes in `Fin n` and `0` otherwise. -/
noncomputable def SymmetricHigherOrderTensor.completeUniform (n d : ℕ) (c : ℝ) :
    SymmetricHigherOrderTensor n d where
  val w := by
    classical
    exact if Function.Injective w then c else 0
  symm σ w := by
    classical
    have hiff : Function.Injective (w ∘ σ) ↔ Function.Injective w :=
      ⟨fun h ↦ by
        have h' := h.comp σ.symm.injective
        simpa [Function.comp_assoc] using h',
       fun h ↦ h.comp σ.injective⟩
    simp [hiff]
  vanish_of_not_injective w hw := by
    classical
    simp [hw]

theorem SymmetricHigherOrderTensor.completeUniform_apply {n d : ℕ} (c : ℝ)
    {w : Fin (d + 1) → Fin n} (hw : Function.Injective w) :
    SymmetricHigherOrderTensor.completeUniform n d c w = c := by
  classical
  dsimp [SymmetricHigherOrderTensor.completeUniform]
  simp only [hw, ite_true]

theorem SymmetricHigherOrderTensor.completeUniform_apply_of_not_injective {n d : ℕ} (c : ℝ)
    {w : Fin (d + 1) → Fin n} (hw : ¬ Function.Injective w) :
    SymmetricHigherOrderTensor.completeUniform n d c w = 0 := by
  classical
  dsimp [SymmetricHigherOrderTensor.completeUniform]
  simp only [hw, ite_false]

/-- Generalized `(d + 1)`-degree `k_i^{(d+1)}` of node `i` (Eq. (5)). -/
@[expose] noncomputable def degree {n d : ℕ} (A : SymmetricHigherOrderTensor n (d + 1))
    (i : Fin n) : ℝ :=
  (1 / ((d + 1).factorial : ℝ)) * ∑ w : Fin (d + 1) → Fin n, A (Fin.cons i w)

theorem degree_def {n d : ℕ} (A : SymmetricHigherOrderTensor n (d + 1)) (i : Fin n) :
    degree A i =
      (1 / ((d + 1).factorial : ℝ)) * ∑ w : Fin (d + 1) → Fin n, A (Fin.cons i w) :=
  rfl

@[simp]
theorem factorial_mul_degree {n d : ℕ} (A : SymmetricHigherOrderTensor n (d + 1)) (i : Fin n) :
    ((d + 1).factorial : ℝ) * degree A i = ∑ w : Fin (d + 1) → Fin n, A (Fin.cons i w) := by
  have hfac : ((d + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [degree_def]
  field_simp [hfac]

/-- Generalized link strength `k_{ij}^{(d+1)}` of the node pair `(i, j)` (Eq. (6)). -/
@[expose] noncomputable def pairStrength {n d : ℕ} (A : SymmetricHigherOrderTensor n (d + 1))
    (i j : Fin n) : ℝ :=
  (1 / (d.factorial : ℝ)) * ∑ w : Fin d → Fin n, A (Fin.cons i (Fin.cons j w))

theorem pairStrength_def {n d : ℕ} (A : SymmetricHigherOrderTensor n (d + 1)) (i j : Fin n) :
    pairStrength A i j =
      (1 / (d.factorial : ℝ)) * ∑ w : Fin d → Fin n, A (Fin.cons i (Fin.cons j w)) :=
  rfl

@[simp]
theorem factorial_mul_pairStrength {n d : ℕ} (A : SymmetricHigherOrderTensor n (d + 1))
    (i j : Fin n) :
    (d.factorial : ℝ) * pairStrength A i j =
      ∑ w : Fin d → Fin n, A (Fin.cons i (Fin.cons j w)) := by
  have hfac : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [pairStrength_def]
  field_simp [hfac]

/-- Symmetry `k_{ij}^{(d+1)} = k_{ji}^{(d+1)}` of generalized link strengths. -/
theorem pairStrength_symm {n d : ℕ} (A : SymmetricHigherOrderTensor n (d + 1)) (i j : Fin n) :
    pairStrength A i j = pairStrength A j i := by
  simp only [pairStrength_def]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hperm : Fin.cons j (Fin.cons i w) = (Fin.cons i (Fin.cons j w)) ∘ Equiv.swap 0 1 := by
    funext r
    refine Fin.cases ?_ (fun r' ↦ Fin.cases ?_ (fun r'' ↦ ?_) r') r
    · simp
    · simp
    · have h0 : r''.succ.succ ≠ (0 : Fin (d + 2)) := Fin.succ_ne_zero _
      have h1 : r''.succ.succ ≠ (1 : Fin (d + 2)) :=
        fun h ↦ Fin.succ_ne_zero r'' (Fin.succ_inj.mp h)
      simp [Equiv.swap_apply_of_ne_of_ne h0 h1]
  rw [hperm, A.symm]

/-- Generalized higher-order Laplacian matrix `L^{(d+1)}` (Eq. (7)), with negative diagonal
`- (d + 1)! k_i^{(d+1)}` and off-diagonal `d! k_{ij}^{(d+1)}`. -/
noncomputable def laplacian {n d : ℕ} (A : SymmetricHigherOrderTensor n (d + 1)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then -(((d + 1).factorial : ℝ) * degree A i)
    else (d.factorial : ℝ) * pairStrength A i j

@[simp]
theorem laplacian_diag {n d : ℕ} (A : SymmetricHigherOrderTensor n (d + 1)) (i : Fin n) :
    laplacian A i i = -∑ w : Fin (d + 1) → Fin n, A (Fin.cons i w) := by
  simp [laplacian]

@[simp]
theorem laplacian_offDiag {n d : ℕ} (A : SymmetricHigherOrderTensor n (d + 1))
    {i j : Fin n} (hij : i ≠ j) :
    laplacian A i j = ∑ w : Fin d → Fin n, A (Fin.cons i (Fin.cons j w)) := by
  simp [laplacian, hij]

/-- Unified entry formula for `laplacian A i j` valid for both `i = j` and `i ≠ j`. -/
theorem laplacian_apply_eq_diag_add_sum {n d : ℕ} (A : SymmetricHigherOrderTensor n (d + 1))
    (i j : Fin n) :
    laplacian A i j =
      (if i = j then -∑ w : Fin (d + 1) → Fin n, A (Fin.cons i w) else 0) +
        ∑ w : Fin d → Fin n, A (Fin.cons i (Fin.cons j w)) := by
  by_cases hij : i = j
  · subst hij
    have hzero : ∀ w : Fin d → Fin n, A (Fin.cons i (Fin.cons i w)) = 0 := by
      intro w
      refine A.vanish_of_not_injective _ fun hinj ↦ ?_
      have h01 : (0 : Fin (d + 2)) = 1 := hinj (by simp)
      exact Fin.zero_ne_one h01
    simp [hzero]
  · simp [hij]

/-- Symmetry `(L^{(d+1)})ᵀ = L^{(d+1)}` of the generalized higher-order Laplacian. -/
theorem laplacian_symmetric {n d : ℕ} (A : SymmetricHigherOrderTensor n (d + 1)) :
    Matrix.IsSymm (laplacian A) := by
  ext i j
  simp only [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [laplacian_offDiag A hij, laplacian_offDiag A (Ne.symm hij)]
    have h1 : (d.factorial : ℝ) * pairStrength A j i =
        ∑ w : Fin d → Fin n, A (Fin.cons j (Fin.cons i w)) :=
      factorial_mul_pairStrength A j i
    have h2 : (d.factorial : ℝ) * pairStrength A i j =
        ∑ w : Fin d → Fin n, A (Fin.cons i (Fin.cons j w)) :=
      factorial_mul_pairStrength A i j
    rw [← h1, ← h2, pairStrength_symm]

/-- Zero row-sum property `∑ j, L_{ij}^{(d+1)} = 0` of the higher-order Laplacian. -/
theorem laplacian_row_sum_zero {n d : ℕ} (A : SymmetricHigherOrderTensor n (d + 1)) (i : Fin n) :
    ∑ j : Fin n, laplacian A i j = 0 := by
  simp_rw [laplacian_apply_eq_diag_add_sum]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ i]
  simp only [Finset.mem_univ, ite_true]
  let e : Fin n × (Fin d → Fin n) ≃ (Fin (d + 1) → Fin n) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun u ↦ (u 0, Fin.tail u)
      left_inv := fun ⟨j, w⟩ ↦ by simp
      right_inv := fun u ↦ Fin.cons_self_tail u }
  have hbij : (∑ j : Fin n, ∑ w : Fin d → Fin n, A (Fin.cons i (Fin.cons j w))) =
      ∑ u : Fin (d + 1) → Fin n, A (Fin.cons i u) := by
    rw [← Finset.sum_product']
    exact Fintype.sum_equiv e _ _ fun ⟨j, w⟩ ↦ rfl
  rw [hbij, neg_add_cancel]

/-- Zero column-sum property `∑ i, L_{ij}^{(d+1)} = 0` of the higher-order Laplacian. -/
theorem laplacian_col_sum_zero {n d : ℕ} (A : SymmetricHigherOrderTensor n (d + 1)) (j : Fin n) :
    ∑ i : Fin n, laplacian A i j = 0 := by
  have hsymm := laplacian_symmetric A
  have hcol : ∀ i, laplacian A i j = laplacian A j i := fun i ↦ by
    have := congr_fun (congr_fun hsymm j) i
    simpa [Matrix.transpose_apply] using this
  simp_rw [hcol]
  exact laplacian_row_sum_zero A j

/-- Negative semi-definiteness `∑ i, ∑ j, v i * L_{ij}^{(d+1)} * v j ≤ 0` of the higher-order
Laplacian when the interaction tensor has non-negative weights. -/
theorem laplacian_neg_semidefinite {n d : ℕ} (A : SymmetricHigherOrderTensor n (d + 1))
    (hA : A.IsNonneg) (v : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, v i * laplacian A i j * v j ≤ 0 := by
  have hite_erase : ∀ (i : Fin n) (g : Fin n → ℝ),
      (∑ j : Fin n, (if i = j then 0 else g j)) = ∑ j ∈ Finset.univ.erase i, g j := by
    intro i g
    rw [← Finset.add_sum_erase (f := fun j ↦ if i = j then 0 else g j) _ (Finset.mem_univ i)]
    simp only [ite_true, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
    simp only [hij, ite_false]
  have hrow : ∀ i : Fin n,
      laplacian A i i = -∑ j : Fin n, (if i = j then 0 else laplacian A i j) := by
    intro i
    have h0 := laplacian_row_sum_zero A i
    rw [← Finset.add_sum_erase (f := fun j ↦ laplacian A i j) _ (Finset.mem_univ i)] at h0
    rw [hite_erase]
    linarith
  have hsymm : ∀ i j : Fin n, laplacian A i j = laplacian A j i := fun i j ↦ by
    have := congr_fun (congr_fun (laplacian_symmetric A) j) i
    simpa [Matrix.transpose_apply] using this
  have hnonneg_off : ∀ i j : Fin n, 0 ≤ (if i = j then 0 else laplacian A i j) := by
    intro i j
    split_ifs with hij
    · exact le_rfl
    · rw [laplacian_offDiag A hij]
      exact Finset.sum_nonneg fun w _ ↦ hA _
  have hid : 2 * (∑ i : Fin n, ∑ j : Fin n, v i * laplacian A i j * v j) =
      -∑ i : Fin n, ∑ j : Fin n, (if i = j then 0 else laplacian A i j) * (v i - v j) ^ 2 := by
    have hsplit : ∀ i : Fin n, ∑ j : Fin n, v i * laplacian A i j * v j =
        v i * laplacian A i i * v i +
          ∑ j : Fin n, (if i = j then 0 else laplacian A i j) * (v i * v j) := by
      intro i
      have hfactor : ∀ j : Fin n,
          (if i = j then 0 else laplacian A i j) * (v i * v j) =
            if i = j then 0 else laplacian A i j * (v i * v j) := fun j ↦ by
        split_ifs <;> ring
      simp_rw [hfactor]
      rw [← Finset.add_sum_erase (f := fun j ↦ v i * laplacian A i j * v j) _ (Finset.mem_univ i),
        hite_erase]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    simp_rw [hsplit, hrow]
    have hswap : (∑ i : Fin n, ∑ j : Fin n,
        (if i = j then 0 else laplacian A i j) * v j ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, (if i = j then 0 else laplacian A i j) * v i ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp
      · simp only [hij, Ne.symm hij, ite_false]
        rw [hsymm j i]
    have hinner1 : ∀ i : Fin n,
        v i * (-∑ j : Fin n, (if i = j then 0 else laplacian A i j)) * v i +
          ∑ j : Fin n, (if i = j then 0 else laplacian A i j) * (v i * v j) =
        ∑ j : Fin n, (if i = j then 0 else laplacian A i j) * (v i * v j - v i ^ 2) := by
      intro i
      have h1 : v i * (-∑ j : Fin n, (if i = j then 0 else laplacian A i j)) * v i =
          ∑ j : Fin n, (if i = j then 0 else laplacian A i j) * (-(v i ^ 2)) := by
        have hmul : v i * (-∑ j : Fin n, (if i = j then 0 else laplacian A i j)) * v i =
            -((∑ j : Fin n, (if i = j then 0 else laplacian A i j)) * v i ^ 2) := by ring
        rw [hmul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hinner1]
    calc
      2 * ∑ i : Fin n, ∑ j : Fin n,
          (if i = j then 0 else laplacian A i j) * (v i * v j - v i ^ 2)
        = -(∑ i : Fin n, ∑ j : Fin n, (if i = j then 0 else laplacian A i j) * v i ^ 2 +
            ∑ i : Fin n, ∑ j : Fin n, (if i = j then 0 else laplacian A i j) * v i ^ 2 -
            2 * ∑ i : Fin n, ∑ j : Fin n,
              (if i = j then 0 else laplacian A i j) * (v i * v j)) := by
          simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
            ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = -(∑ i : Fin n, ∑ j : Fin n, (if i = j then 0 else laplacian A i j) * v i ^ 2 +
            ∑ i : Fin n, ∑ j : Fin n, (if i = j then 0 else laplacian A i j) * v j ^ 2 -
            2 * ∑ i : Fin n, ∑ j : Fin n,
              (if i = j then 0 else laplacian A i j) * (v i * v j)) := by
          rw [← hswap]
      _ = -∑ i : Fin n, ∑ j : Fin n, (if i = j then 0 else laplacian A i j) * (v i - v j) ^ 2 := by
          congr 1
          simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hnonneg_sum : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      (if i = j then 0 else laplacian A i j) * (v i - v j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hnonneg_off i j) (sq_nonneg _)
  linarith

/-- Linearization tensor `B_{i j_1 ... j_{d+1}} = A_{i j_1 ... j_{d+1}} - (d+1)! k_i^{(d+1)} δ`
from Eq. (4). -/
@[expose] noncomputable def perturbationTensor {n d : ℕ}
    (A : SymmetricHigherOrderTensor n (d + 1)) (u : Fin (d + 2) → Fin n) : ℝ :=
  A u - (((d + 1).factorial : ℝ) * degree A (u 0)) * (if ∀ r, u r = u 0 then 1 else 0)

theorem perturbationTensor_def {n d : ℕ} (A : SymmetricHigherOrderTensor n (d + 1))
    (u : Fin (d + 2) → Fin n) :
    perturbationTensor A u =
      A u - (((d + 1).factorial : ℝ) * degree A (u 0)) * (if ∀ r, u r = u 0 then 1 else 0) :=
  rfl

/-- Exact tensor contraction identity (Eq. (8)): summing `B_{i, w}` over all neighbor tuples `w`
whose `ℓ`-th coordinate equals `j` recovers `L_{ij}^{(d+1)}` independently of `ℓ`. -/
theorem perturbationTensor_contraction {n d : ℕ} (A : SymmetricHigherOrderTensor n (d + 1))
    (i j : Fin n) (ℓ : Fin (d + 1)) :
    (∑ w : Fin (d + 1) → Fin n, if w ℓ = j then perturbationTensor A (Fin.cons i w) else 0) =
      laplacian A i j := by
  by_cases hij : i = j
  · subst hij
    have hdiag : ∀ w : Fin (d + 1) → Fin n,
        (if w ℓ = i then perturbationTensor A (Fin.cons i w) else 0) =
          if w = fun _ ↦ i then -∑ u : Fin (d + 1) → Fin n, A (Fin.cons i u) else 0 := by
      intro w
      by_cases hw_const : w = fun _ ↦ i
      · subst hw_const
        have hnotinj : ¬ Function.Injective
            (Fin.cons (α := fun _ ↦ Fin n) i (fun _ : Fin (d + 1) ↦ i)) := by
          intro hinj
          have h01 : (0 : Fin (d + 2)) = 1 := hinj (by simp)
          exact Fin.zero_ne_one h01
        have hall : ∀ r : Fin (d + 2),
            (Fin.cons (α := fun _ ↦ Fin n) i (fun _ : Fin (d + 1) ↦ i)) r = i := by
          intro r; refine Fin.cases rfl (fun _ ↦ rfl) r
        simp [perturbationTensor_def, A.vanish_of_not_injective _ hnotinj, hall]
      · simp only [hw_const, ite_false]
        split_ifs with hwl
        · have hnotinj : ¬ Function.Injective (Fin.cons (α := fun _ ↦ Fin n) i w) := by
            intro hinj
            have h0 : (0 : Fin (d + 2)) = ℓ.succ := hinj (by simp [hwl])
            exact absurd h0 (Fin.succ_ne_zero ℓ).symm
          have hnotall : ¬ ∀ r : Fin (d + 2), (Fin.cons (α := fun _ ↦ Fin n) i w) r = i := by
            intro hall
            apply hw_const
            funext k
            simpa using hall k.succ
          simp [perturbationTensor_def, A.vanish_of_not_injective _ hnotinj, hnotall]
        · rfl
    simp_rw [hdiag, Finset.sum_ite_eq', Finset.mem_univ, ite_true, laplacian_diag]
  · have hoff : ∀ w : Fin (d + 1) → Fin n,
        (if w ℓ = j then perturbationTensor A (Fin.cons i w) else 0) =
          if w ℓ = j then A (Fin.cons i w) else 0 := by
      intro w
      split_ifs with hwl
      · have hnotall : ¬ ∀ r : Fin (d + 2), (Fin.cons (α := fun _ ↦ Fin n) i w) r = i := by
          intro hall
          have h := hall ℓ.succ
          simp only [Fin.cons_succ] at h
          exact hij (hwl ▸ h).symm
        simp [perturbationTensor_def, hnotall]
      · rfl
    simp_rw [hoff, laplacian_offDiag A hij]
    rw [← Finset.sum_filter]
    let e : (Fin d → Fin n) ≃ {w : Fin (d + 1) → Fin n // w ℓ = j} :=
      { toFun := fun u ↦
          ⟨Fin.insertNth (α := fun _ ↦ Fin n) ℓ j u,
            Fin.insertNth_apply_same (α := fun _ ↦ Fin n) ℓ j u⟩
        invFun := fun w ↦ Fin.removeNth ℓ w.1
        left_inv := fun u ↦ Fin.removeNth_insertNth (α := fun _ ↦ Fin n) ℓ j u
        right_inv := fun ⟨w, hw⟩ ↦ by
          apply Subtype.ext
          funext k
          have hins :
              Fin.insertNth (α := fun _ ↦ Fin n) ℓ (w ℓ) (Fin.removeNth ℓ w) = w := by
            rw [Fin.insertNth_removeNth, Function.update_eq_self]
          simpa [hw] using congr_fun hins k }
    have hsort : (∑ w ∈ Finset.univ.filter (fun w : Fin (d + 1) → Fin n ↦ w ℓ = j),
        A (Fin.cons i w)) =
        ∑ w : {w : Fin (d + 1) → Fin n // w ℓ = j}, A (Fin.cons i w.1) :=
      Finset.sum_subtype (Finset.univ.filter (fun w : Fin (d + 1) → Fin n ↦ w ℓ = j))
        (p := fun w ↦ w ℓ = j) (fun _ ↦ by simp) (fun w ↦ A (Fin.cons i w))
    rw [hsort]
    refine (Fintype.sum_equiv e _ _ fun u ↦ ?_).symm
    change A (Fin.cons i (Fin.cons j u)) = A (Fin.cons i (Fin.insertNth ℓ j u))
    let f₀ : Fin (d + 1) → Fin (d + 1) := fun k ↦
      if hlt : k < ℓ then
        (⟨k.1, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ ℓ.2)⟩ : Fin d).succ
      else if k = ℓ then 0 else k
    let g₀ : Fin (d + 1) → Fin (d + 1) :=
      Fin.cons (α := fun _ ↦ Fin (d + 1)) ℓ (fun m ↦ ℓ.succAbove m)
    have hf₀_ℓ : f₀ ℓ = 0 := by simp [f₀]
    have hf₀_sa : ∀ m : Fin d, f₀ (ℓ.succAbove m) = m.succ := by
      intro m
      by_cases hlt : m.castSucc < ℓ
      · have hsa := Fin.succAbove_of_castSucc_lt ℓ m hlt
        simp only [f₀, hsa, hlt, dite_true]
        ext; simp
      · have hle : ℓ ≤ m.castSucc := not_lt.mp hlt
        have hsa := Fin.succAbove_of_le_castSucc ℓ m hle
        have hnotlt : ¬ m.succ < ℓ := by
          change ¬ m.1 + 1 < ℓ.1; change ℓ.1 ≤ m.1 at hle; omega
        have hne : m.succ ≠ ℓ := by
          intro h; have : m.1 + 1 = ℓ.1 := congr_arg Fin.val h
          change ℓ.1 ≤ m.1 at hle; omega
        simp only [f₀, hsa, hnotlt, hne, dite_false, ite_false]
    let σ₀ : Equiv.Perm (Fin (d + 1)) :=
      { toFun := f₀
        invFun := g₀
        left_inv := fun k ↦ by
          by_cases hk : k = ℓ
          · subst hk; simp [g₀, hf₀_ℓ]
          · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hk
            simp [g₀, hf₀_sa]
        right_inv := fun r ↦ Fin.cases (by simp [g₀, hf₀_ℓ]) (fun m ↦ by simp [g₀, hf₀_sa]) r }
    let σ : Equiv.Perm (Fin (d + 2)) :=
      { toFun := Fin.cons (α := fun _ ↦ Fin (d + 2)) 0 (fun k ↦ (σ₀ k).succ)
        invFun := Fin.cons (α := fun _ ↦ Fin (d + 2)) 0 (fun k ↦ (σ₀.symm k).succ)
        left_inv := fun r ↦ Fin.cases (by simp) (fun k ↦ by simp) r
        right_inv := fun r ↦ Fin.cases (by simp) (fun k ↦ by simp) r }
    have hcomp : Fin.cons i (Fin.insertNth ℓ j u) = (Fin.cons i (Fin.cons j u)) ∘ σ := by
      funext r
      refine Fin.cases ?_ (fun k ↦ ?_) r
      · simp [σ]
      · simp only [Function.comp_apply, σ, Fin.cons_succ]
        by_cases hk : k = ℓ
        · rw [hk]
          simp [σ₀, hf₀_ℓ, Fin.insertNth_apply_same]
        · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hk
          simp [σ₀, hf₀_sa, Fin.insertNth_apply_succAbove]
    rw [hcomp, A.symm]

section CouplingPredicates

variable {E : Type*}

/-- Non-invasive coupling condition `g(x, ..., x) = 0` (Eq. (A1)). -/
def IsNonInvasive [Zero E] {k : ℕ} (g : (Fin (k + 1) → E) → E) : Prop :=
  ∀ x : E, g (fun _ ↦ x) = 0

@[simp]
theorem isNonInvasive_iff [Zero E] {k : ℕ} (g : (Fin (k + 1) → E) → E) :
    IsNonInvasive g ↔ ∀ x : E, g (fun _ ↦ x) = 0 :=
  Iff.rfl

/-- Diffusive-like higher-order coupling `g(x₀, x₁, ..., x_k) = h(x₁, ..., x_k) - h(x₀, ..., x₀)`
(Eq. (3)). -/
@[expose] def diffusiveCoupling [Sub E] {k : ℕ} (h : (Fin k → E) → E)
    (u : Fin (k + 1) → E) : E :=
  h (Fin.tail u) - h (fun _ ↦ u 0)

theorem diffusiveCoupling_apply [Sub E] {k : ℕ} (h : (Fin k → E) → E) (u : Fin (k + 1) → E) :
    diffusiveCoupling h u = h (Fin.tail u) - h (fun _ ↦ u 0) :=
  rfl

/-- Every diffusive-like coupling is automatically non-invasive. -/
theorem diffusiveCoupling_isNonInvasive [AddGroup E] {k : ℕ} (h : (Fin k → E) → E) :
    IsNonInvasive (diffusiveCoupling h) := by
  intro x
  have htail : Fin.tail (fun _ : Fin (k + 1) ↦ x) = fun _ : Fin k ↦ x := rfl
  simp [diffusiveCoupling_apply, htail]

/-- Additive pairwise-difference non-invasive coupling
`g(x₀, x₁, ..., x_k) = ∑ ℓ, φ(x₀ - x_{ℓ+1})` (Eq. (A6)). -/
@[expose] def additiveDifferenceCoupling [AddCommMonoid E] [Sub E] {k : ℕ} (φ : E → E)
    (u : Fin (k + 1) → E) : E :=
  ∑ ℓ : Fin k, φ (u 0 - u ℓ.succ)

theorem additiveDifferenceCoupling_apply [AddCommMonoid E] [Sub E] {k : ℕ} (φ : E → E)
    (u : Fin (k + 1) → E) :
    additiveDifferenceCoupling φ u = ∑ ℓ : Fin k, φ (u 0 - u ℓ.succ) :=
  rfl

/-- If `φ 0 = 0`, then `additiveDifferenceCoupling φ` is non-invasive. -/
theorem additiveDifferenceCoupling_isNonInvasive [AddCommGroup E] {k : ℕ} {φ : E → E}
    (hφ0 : φ 0 = 0) :
    IsNonInvasive (k := k) (additiveDifferenceCoupling φ) := by
  intro x
  simp [additiveDifferenceCoupling_apply, hφ0]

end CouplingPredicates

section CoupledDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coupled higher-order vector field on `n` identical units (Eq. (2)). -/
noncomputable def coupledVectorField {n D : ℕ} (f : E → E) (q : Fin D → ℝ)
    (A : ∀ d : Fin D, SymmetricHigherOrderTensor n (d.1 + 1))
    (g : ∀ d : Fin D, (Fin (d.1 + 2) → E) → E)
    (x : Fin n → E) (i : Fin n) : E :=
  f (x i) + ∑ d : Fin D, q d •
    ∑ w : Fin (d.1 + 1) → Fin n,
      (A d (Fin.cons i w)) • g d (fun r ↦ x (Fin.cons (α := fun _ ↦ Fin n) i w r))

theorem coupledVectorField_apply {n D : ℕ} (f : E → E) (q : Fin D → ℝ)
    (A : ∀ d : Fin D, SymmetricHigherOrderTensor n (d.1 + 1))
    (g : ∀ d : Fin D, (Fin (d.1 + 2) → E) → E)
    (x : Fin n → E) (i : Fin n) :
    coupledVectorField f q A g x i =
      f (x i) + ∑ d : Fin D, q d •
        ∑ w : Fin (d.1 + 1) → Fin n,
          (A d (Fin.cons i w)) • g d (fun r ↦ x (Fin.cons (α := fun _ ↦ Fin n) i w r)) := by
  simp only [coupledVectorField]

/-- Invariance of the synchronous manifold (Section II & Appendix A): if `s` solves the isolated
system `ds/dt = f(s)` and every coupling `g d` is non-invasive, then the synchronous state
`x_i(t) = s(t)` solves the full time-varying coupled higher-order system (Eq. (2)). -/
theorem sync_orbit_solves_coupledODE {n D : ℕ} {f : E → E} {q : Fin D → ℝ}
    {A : ℝ → ∀ d : Fin D, SymmetricHigherOrderTensor n (d.1 + 1)}
    {g : ∀ d : Fin D, (Fin (d.1 + 2) → E) → E}
    (hg : ∀ d : Fin D, IsNonInvasive (g d))
    {s : ℝ → E} {t : ℝ} (hs : HasDerivAt s (f (s t)) t) (i : Fin n) :
    HasDerivAt (fun τ ↦ s τ)
      (coupledVectorField f q (A t) g (fun _ ↦ s t) i) t := by
  have hzero : coupledVectorField f q (A t) g (fun _ ↦ s t) i = f (s t) := by
    unfold coupledVectorField
    simp_rw [hg _ (s t)]
    simp
  rwa [hzero]

/-- Differentiating the non-invasiveness identity `g(x, ..., x) = 0` at `s` yields
`∑ r : Fin (k + 1), D_r g(s, ..., s)(v) = 0` (Eq. (A3)). -/
theorem nonInvasive_diagonal_deriv_sum {k : ℕ} {g : (Fin (k + 1) → E) → E}
    (hg : IsNonInvasive g) {s : E} {dg : (Fin (k + 1) → E) →L[ℝ] E}
    (hdg : HasFDerivAt g dg (fun _ ↦ s)) (v : E) :
    ∑ r : Fin (k + 1), dg (Pi.single r v) = 0 := by
  let diag : E →L[ℝ] (Fin (k + 1) → E) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ E
  have hcomp : HasFDerivAt (fun x : E ↦ g (diag x)) (dg.comp diag) s :=
    hdg.comp s diag.hasFDerivAt
  have hconst : (fun x : E ↦ g (diag x)) = fun _ ↦ (0 : E) := by
    funext x
    exact hg x
  rw [hconst] at hcomp
  have hzero := hcomp.unique (hasFDerivAt_const (0 : E) s)
  have hv := congr_arg (fun L : E →L[ℝ] E ↦ L v) hzero
  simp only [ContinuousLinearMap.comp_apply, zero_apply, diag] at hv
  have hdecomp : (fun _ : Fin (k + 1) ↦ v) = ∑ r : Fin (k + 1), Pi.single r v := by
    funext r₀
    simp [Finset.sum_apply, Pi.single_apply]
  change dg (fun _ : Fin (k + 1) ↦ v) = 0 at hv
  rw [hdecomp, map_sum] at hv
  exact hv

private theorem hasFDerivAt_sum_univ {ι X Y : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ι → X → Y} {f' : ι → X →L[ℝ] Y} {x : X}
    (h : ∀ i : ι, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun y ↦ ∑ i : ι, f i y) (∑ i : ι, f' i) x := by
  have hfn : (∑ i : ι, f i) = fun y ↦ ∑ i : ι, f i y := by
    funext y; exact Finset.sum_apply y Finset.univ f
  rw [← hfn]
  exact HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ h i

/-- Exact Fréchet derivative of the coupled vector field (Eq. (2)) along the synchronous state
`fun _ ↦ s` under general non-invasive couplings (cf. Appendix A, Eq. (A5), with sign
matching the Laplacian convention of Eq. (7)). -/
theorem nonInvasive_hasFDerivAt {n D : ℕ} {f : E → E} {q : Fin D → ℝ}
    (A : ∀ d : Fin D, SymmetricHigherOrderTensor n (d.1 + 1))
    {g : ∀ d : Fin D, (Fin (d.1 + 2) → E) → E}
    (hg : ∀ d : Fin D, IsNonInvasive (g d))
    {s : E} {df : E →L[ℝ] E} (hdf : HasFDerivAt f df s)
    {dg : ∀ d : Fin D, (Fin (d.1 + 2) → E) →L[ℝ] E}
    (hdg : ∀ d : Fin D, HasFDerivAt (g d) (dg d) (fun _ ↦ s)) :
    HasFDerivAt (coupledVectorField f q A g)
      (ContinuousLinearMap.pi fun i : Fin n ↦
        df.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) i) +
          ∑ d : Fin D, q d • ∑ j : Fin n, (laplacian (A d) i j) •
            ∑ ℓ : Fin (d.1 + 1),
              (dg d).comp
                ((ContinuousLinearMap.single ℝ (fun _ : Fin (d.1 + 2) ↦ E) ℓ.succ).comp
                  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) j)))
      (fun _ ↦ s) := by
  refine hasFDerivAt_pi.mpr fun i ↦ ?_
  have hf_term : HasFDerivAt (fun x : Fin n → E ↦ f (x i))
      (df.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) i)) (fun _ ↦ s) :=
    hdf.comp (fun _ ↦ s)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) i).hasFDerivAt
  have hsum_d : HasFDerivAt
      (fun x : Fin n → E ↦ ∑ d : Fin D, q d •
        ∑ w : Fin (d.1 + 1) → Fin n,
          (A d (Fin.cons i w)) • g d (fun r ↦ x (Fin.cons (α := fun _ ↦ Fin n) i w r)))
      (∑ d : Fin D, q d •
        ∑ w : Fin (d.1 + 1) → Fin n, (A d (Fin.cons i w)) •
          ((dg d).comp (ContinuousLinearMap.pi fun r : Fin (d.1 + 2) ↦
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E)
              (Fin.cons (α := fun _ ↦ Fin n) i w r))))
      (fun _ ↦ s) := by
    refine hasFDerivAt_sum_univ fun d ↦ ?_
    have hinner_w : HasFDerivAt
        (fun x : Fin n → E ↦ ∑ w : Fin (d.1 + 1) → Fin n,
          (A d (Fin.cons i w)) • g d (fun r ↦ x (Fin.cons (α := fun _ ↦ Fin n) i w r)))
        (∑ w : Fin (d.1 + 1) → Fin n, (A d (Fin.cons i w)) •
          ((dg d).comp (ContinuousLinearMap.pi fun r : Fin (d.1 + 2) ↦
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E)
              (Fin.cons (α := fun _ ↦ Fin n) i w r))))
        (fun _ ↦ s) := by
      refine hasFDerivAt_sum_univ fun w ↦ ?_
      let pick : (Fin n → E) →L[ℝ] (Fin (d.1 + 2) → E) :=
        ContinuousLinearMap.pi fun r : Fin (d.1 + 2) ↦
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E)
            (Fin.cons (α := fun _ ↦ Fin n) i w r)
      exact ((hdg d).comp (fun _ ↦ s) pick.hasFDerivAt).const_smul (A d (Fin.cons i w))
    exact hinner_w.const_smul (q d)
  have htot := hf_term.add hsum_d
  convert htot using 1
  · rfl
  ext δx
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    sum_apply, smul_apply, ContinuousLinearMap.single_apply]
  rw [add_right_inj]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  congr 1
  have hdiag0 : dg d (Pi.single 0 (δx i)) =
      -∑ ℓ : Fin (d.1 + 1), dg d (Pi.single ℓ.succ (δx i)) := by
    have h0 := nonInvasive_diagonal_deriv_sum (hg d) (hdg d) (δx i)
    rw [Fin.sum_univ_succ] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hterm : ∀ w : Fin (d.1 + 1) → Fin n,
      dg d (fun r ↦ δx (Fin.cons (α := fun _ ↦ Fin n) i w r)) =
        dg d (Pi.single 0 (δx i)) + ∑ ℓ : Fin (d.1 + 1), dg d (Pi.single ℓ.succ (δx (w ℓ))) := by
    intro w
    have hvec : (fun r : Fin (d.1 + 2) ↦ δx (Fin.cons (α := fun _ ↦ Fin n) i w r)) =
        Pi.single 0 (δx i) + ∑ ℓ : Fin (d.1 + 1), Pi.single ℓ.succ (δx (w ℓ)) := by
      funext r
      refine Fin.cases ?_ (fun m ↦ ?_) r
      · simp [Finset.sum_apply]
      · simp [Finset.sum_apply, Pi.single_apply, Fin.succ_inj]
    rw [hvec, map_add, map_sum]
  have hsplit_w :
      (∑ w : Fin (d.1 + 1) → Fin n,
        (A d (Fin.cons i w)) • dg d (fun r ↦ δx (Fin.cons (α := fun _ ↦ Fin n) i w r))) =
      (∑ w : Fin (d.1 + 1) → Fin n, (A d (Fin.cons i w)) • dg d (Pi.single 0 (δx i))) +
      ∑ w : Fin (d.1 + 1) → Fin n, (A d (Fin.cons i w)) •
        ∑ ℓ : Fin (d.1 + 1), dg d (Pi.single ℓ.succ (δx (w ℓ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hterm w, smul_add]
  have hrhs :
      (∑ w : Fin (d.1 + 1) → Fin n,
        (A d (Fin.cons i w)) • dg d ((ContinuousLinearMap.pi fun r : Fin (d.1 + 2) ↦
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E)
            (Fin.cons (α := fun _ ↦ Fin n) i w r)) δx)) =
      ∑ w : Fin (d.1 + 1) → Fin n,
        (A d (Fin.cons i w)) • dg d (fun r ↦ δx (Fin.cons (α := fun _ ↦ Fin n) i w r)) := rfl
  rw [hrhs, hsplit_w, hdiag0, ← Finset.sum_smul]
  have hdeg : ∑ w : Fin (d.1 + 1) → Fin n, A d (Fin.cons i w) =
      ((d.1 + 1).factorial : ℝ) * degree (A d) i :=
    (factorial_mul_degree (A d) i).symm
  rw [hdeg, smul_neg, ← neg_smul]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  have hreidx : ∀ ℓ : Fin (d.1 + 1),
      (∑ w : Fin (d.1 + 1) → Fin n, (A d (Fin.cons i w)) • dg d (Pi.single ℓ.succ (δx (w ℓ)))) =
        ∑ j : Fin n,
          (∑ w : Fin (d.1 + 1) → Fin n, if w ℓ = j then A d (Fin.cons i w) else 0) •
            dg d (Pi.single ℓ.succ (δx j)) := by
    intro ℓ
    have h1 : ∀ w : Fin (d.1 + 1) → Fin n,
        (A d (Fin.cons i w)) • dg d (Pi.single ℓ.succ (δx (w ℓ))) =
          ∑ j : Fin n, (if w ℓ = j then A d (Fin.cons i w) else 0) •
            dg d (Pi.single ℓ.succ (δx j)) := by
      intro w
      rw [Finset.sum_eq_single (w ℓ)]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_smul]
  symm
  rw [Finset.sum_comm, Finset.sum_congr rfl fun ℓ _ ↦ hreidx ℓ]
  symm
  have hcombine :
      (-(((d.1 + 1).factorial : ℝ) * degree (A d) i)) •
        ∑ ℓ : Fin (d.1 + 1), dg d (Pi.single ℓ.succ (δx i)) +
      ∑ ℓ : Fin (d.1 + 1), ∑ j : Fin n,
        (∑ w : Fin (d.1 + 1) → Fin n, if w ℓ = j then A d (Fin.cons i w) else 0) •
          dg d (Pi.single ℓ.succ (δx j)) =
      ∑ ℓ : Fin (d.1 + 1), ∑ j : Fin n, (laplacian (A d) i j) •
        dg d (Pi.single ℓ.succ (δx j)) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hdiag_split :
        (-(((d.1 + 1).factorial : ℝ) * degree (A d) i)) • dg d (Pi.single ℓ.succ (δx i)) =
        ∑ j : Fin n,
          (if i = j then -(((d.1 + 1).factorial : ℝ) * degree (A d) i) else 0) •
            dg d (Pi.single ℓ.succ (δx j)) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hij; simp [Ne.symm hij]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hdiag_split, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← add_smul]
    congr 1
    by_cases hij : i = j
    · subst hij
      have hzero_w :
          (∑ w : Fin (d.1 + 1) → Fin n, if w ℓ = i then A d (Fin.cons i w) else 0) = 0 := by
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        split_ifs with hwl
        · refine A d |>.vanish_of_not_injective _ fun hinj ↦ ?_
          have h0 : (0 : Fin (d.1 + 2)) = ℓ.succ := hinj (by simp [hwl])
          exact absurd h0 (Fin.succ_ne_zero ℓ).symm
        · rfl
      simp [hzero_w, laplacian]
    · simp only [hij, ite_false, zero_add]
      have hc := perturbationTensor_contraction (A d) i j ℓ
      rw [← hc]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      split_ifs with hwl
      · have hnotall : ¬ ∀ r : Fin (d.1 + 2), (Fin.cons (α := fun _ ↦ Fin n) i w) r = i := by
          intro hall
          have h := hall ℓ.succ
          simp only [Fin.cons_succ] at h
          exact hij (hwl ▸ h).symm
        simp [perturbationTensor_def, hnotall]
      · rfl
  rw [Finset.smul_sum] at hcombine
  exact hcombine.symm

/-- Combined diagonal directional derivative `J_{h^{(k)}} = ∑ ℓ : Fin k, D_ℓ h(s, ..., s)`
appearing in Eq. (9). -/
@[expose] noncomputable def diagonalJacobianSum {k : ℕ} (dh : (Fin k → E) →L[ℝ] E) : E →L[ℝ] E :=
  ∑ ℓ : Fin k, dh.comp (ContinuousLinearMap.single ℝ (fun _ : Fin k ↦ E) ℓ)

theorem diagonalJacobianSum_apply {k : ℕ} (dh : (Fin k → E) →L[ℝ] E) (v : E) :
    diagonalJacobianSum dh v = ∑ ℓ : Fin k, dh (Pi.single ℓ v) := by
  simp [diagonalJacobianSum]

/-- Exact Fréchet derivative of the coupled vector field under diffusive-like coupling
`g^{(d)}(x₀, x₁, ..., x_d) = h^{(d)}(x₁, ..., x_d) - h^{(d)}(x₀, ..., x₀)` (Eq. (9)). -/
theorem diffusive_hasFDerivAt {n D : ℕ} {f : E → E} {q : Fin D → ℝ}
    (A : ∀ d : Fin D, SymmetricHigherOrderTensor n (d.1 + 1))
    {h : ∀ d : Fin D, (Fin (d.1 + 1) → E) → E}
    {s : E} {df : E →L[ℝ] E} (hdf : HasFDerivAt f df s)
    {dh : ∀ d : Fin D, (Fin (d.1 + 1) → E) →L[ℝ] E}
    (hdh : ∀ d : Fin D, HasFDerivAt (h d) (dh d) (fun _ ↦ s)) :
    HasFDerivAt (coupledVectorField f q A (fun d ↦ diffusiveCoupling (h d)))
      (ContinuousLinearMap.pi fun i : Fin n ↦
        df.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) i) +
          ∑ d : Fin D, q d • ∑ j : Fin n, (laplacian (A d) i j) •
            (diagonalJacobianSum (dh d)).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) j))
      (fun _ ↦ s) := by
  let tailCLM : ∀ d : Fin D, (Fin (d.1 + 2) → E) →L[ℝ] (Fin (d.1 + 1) → E) := fun d ↦
    ContinuousLinearMap.pi fun ℓ : Fin (d.1 + 1) ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d.1 + 2) ↦ E) ℓ.succ
  let diag0CLM : ∀ d : Fin D, (Fin (d.1 + 2) → E) →L[ℝ] (Fin (d.1 + 1) → E) := fun d ↦
    ContinuousLinearMap.pi fun _ : Fin (d.1 + 1) ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d.1 + 2) ↦ E) 0
  have hdg : ∀ d : Fin D, HasFDerivAt (diffusiveCoupling (h d))
      ((dh d).comp (tailCLM d) - (dh d).comp (diag0CLM d)) (fun _ ↦ s) := by
    intro d
    exact ((hdh d).comp (fun _ ↦ s) (tailCLM d).hasFDerivAt).sub
      ((hdh d).comp (fun _ ↦ s) (diag0CLM d).hasFDerivAt)
  have hmain := nonInvasive_hasFDerivAt (q := q) A
    (fun d ↦ diffusiveCoupling_isNonInvasive (h d)) hdf hdg
  convert hmain using 1
  ext δx i
  simp only [ContinuousLinearMap.pi_apply, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, sum_apply, smul_apply, ContinuousLinearMap.single_apply,
    diagonalJacobianSum_apply]
  rw [add_right_inj]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hstep : ∀ ℓ : Fin (d.1 + 1),
      dh d (tailCLM d (Pi.single ℓ.succ (δx j))) - dh d (diag0CLM d (Pi.single ℓ.succ (δx j))) =
        dh d (Pi.single ℓ (δx j)) := by
    intro ℓ
    have htail : tailCLM d (Pi.single ℓ.succ (δx j)) = Pi.single ℓ (δx j) := by
      funext r
      simp [tailCLM, Pi.single_apply, Fin.succ_inj]
    have hdiag0 : diag0CLM d (Pi.single ℓ.succ (δx j)) = 0 := by
      funext r
      simp [diag0CLM]
    simp [htail, hdiag0]
  simp_rw [hstep]

/-- Effective higher-order Laplacian `G_{ij} = ∑ d : Fin D, (d + 1) * q_d * L_{ij}^{(d+1)}`
for additive pairwise-difference non-invasive couplings (Eq. (A7)). -/
noncomputable def effectiveAdditiveLaplacian {n D : ℕ} (q : Fin D → ℝ)
    (A : ∀ d : Fin D, SymmetricHigherOrderTensor n (d.1 + 1)) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ d : Fin D, (((d.1 + 1 : ℕ) : ℝ) * q d) • laplacian (A d)

@[simp]
theorem effectiveAdditiveLaplacian_apply {n D : ℕ} (q : Fin D → ℝ)
    (A : ∀ d : Fin D, SymmetricHigherOrderTensor n (d.1 + 1)) (i j : Fin n) :
    effectiveAdditiveLaplacian q A i j =
      ∑ d : Fin D, (((d.1 + 1 : ℕ) : ℝ) * q d) * laplacian (A d) i j := by
  simp [effectiveAdditiveLaplacian, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Exact Fréchet derivative of the coupled vector field under additive pairwise-difference
non-invasive coupling `g^{(d)}(x₀, x₁, ..., x_d) = ∑ ℓ, φ(x₀ - x_{ℓ+1})` (repaired Eq. (A7)). -/
theorem additiveDifference_hasFDerivAt {n D : ℕ} {f φ : E → E} {q : Fin D → ℝ}
    (A : ∀ d : Fin D, SymmetricHigherOrderTensor n (d.1 + 1))
    (hφ0 : φ 0 = 0)
    {s : E} {df : E →L[ℝ] E} (hdf : HasFDerivAt f df s)
    {dφ : E →L[ℝ] E} (hdφ : HasFDerivAt φ dφ 0) :
    HasFDerivAt (coupledVectorField f q A (fun _ ↦ additiveDifferenceCoupling φ))
      (ContinuousLinearMap.pi fun i : Fin n ↦
        df.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) i) -
          ∑ j : Fin n, (effectiveAdditiveLaplacian q A i j) •
            dφ.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) j))
      (fun _ ↦ s) := by
  let diffCLM : ∀ d : Fin D, Fin (d.1 + 1) → (Fin (d.1 + 2) → E) →L[ℝ] E := fun d ℓ ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d.1 + 2) ↦ E) 0 -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d.1 + 2) ↦ E) ℓ.succ
  have hdg : ∀ d : Fin D, HasFDerivAt (additiveDifferenceCoupling φ)
      (∑ ℓ : Fin (d.1 + 1), dφ.comp (diffCLM d ℓ)) (fun _ ↦ s) := by
    intro d
    refine hasFDerivAt_sum_univ fun ℓ ↦ ?_
    have h0 : diffCLM d ℓ (fun _ ↦ s) = 0 := by simp [diffCLM]
    have hdφ' : HasFDerivAt φ dφ (diffCLM d ℓ (fun _ ↦ s)) := h0 ▸ hdφ
    exact hdφ'.comp (fun _ ↦ s) (diffCLM d ℓ).hasFDerivAt
  have hmain := nonInvasive_hasFDerivAt (q := q) A
    (fun _ ↦ additiveDifferenceCoupling_isNonInvasive hφ0) hdf hdg
  convert hmain using 1
  ext δx i
  simp only [ContinuousLinearMap.pi_apply, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, sum_apply, smul_apply, ContinuousLinearMap.single_apply,
    effectiveAdditiveLaplacian, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [sub_eq_add_neg, add_right_inj]
  symm
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_smul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hinner :
      (∑ ℓ : Fin (d.1 + 1), ∑ ℓ' : Fin (d.1 + 1),
        q d • laplacian (A d) i j • dφ (diffCLM d ℓ' (Pi.single ℓ.succ (δx j)))) =
      -((((d.1 + 1 : ℕ) : ℝ) * q d * laplacian (A d) i j) • dφ (δx j)) := by
    have heval : ∀ ℓ ℓ' : Fin (d.1 + 1),
        diffCLM d ℓ' (Pi.single ℓ.succ (δx j)) = if ℓ' = ℓ then -δx j else 0 := by
      intro ℓ ℓ'
      simp only [diffCLM, sub_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
        (Fin.succ_ne_zero ℓ).symm, ite_false, Fin.succ_inj, zero_sub]
      split_ifs <;> simp
    simp_rw [heval]
    have hsum1 : ∀ ℓ : Fin (d.1 + 1),
        (∑ ℓ' : Fin (d.1 + 1), q d • laplacian (A d) i j •
          dφ (if ℓ' = ℓ then -δx j else 0)) =
        -(q d • laplacian (A d) i j • dφ (δx j)) := by
      intro ℓ
      have hite : ∀ ℓ' : Fin (d.1 + 1),
          q d • laplacian (A d) i j • dφ (if ℓ' = ℓ then -δx j else 0) =
            if ℓ' = ℓ then -(q d • laplacian (A d) i j • dφ (δx j)) else 0 := by
        intro ℓ'
        split_ifs <;> simp
      simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_congr rfl fun ℓ _ ↦ hsum1 ℓ]
    simp only [Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_add_one]
    congr 2
    ring
  exact hinner

end CoupledDynamics

end Papers.arxiv_2307_04568
