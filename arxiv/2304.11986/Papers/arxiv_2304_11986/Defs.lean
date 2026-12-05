module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Deb, A. K. Das, "On sparse solution of
   tensor complementarity problem", arXiv:2304.11986, https://arxiv.org/abs/2304.11986. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.NonnegativeTensor.Basic
public import PaperLib.LinearAlgebra.NonnegativeTensor.Inverse
public import PaperLib.Optimization.Complementarity.Copositive
public import PaperLib.Optimization.Complementarity.FischerBurmeister
public import PaperLib.Optimization.Complementarity.Tensor
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Definitions and Core Properties for Sparse Tensor Complementarity Problems

Core definitions, structured tensor classes, $\ell_p$/$\ell_0$ sparsity functionals, and the
Fischer–Burmeister regularized merit function for `arXiv:2304.11986` (*On sparse solution of
tensor complementarity problem*, R. Deb and A. K. Das, 2023), built directly on canonical
`Hypermatrix`, `Complementarity`, and `EuclideanSpace` carriers.

## Main declarations

* `tcpMap`, `tensorMulVec_eq_contract`, `sq_euclideanNorm_eq_sum_sq`: the affine tensor
  complementarity mapping `u ↦ Complementarity.tensorMulVec A u + q` and canonical Euclidean norm
  identities on `EuclideanSpace ℝ V`.
* `IsP0Tensor`, `IsStrongPTensor`, `IsStrongStrictlySemipositiveTensor`, `IsSemiSymmetric`,
  `contractMat`, `tensorFrobNorm`, `sum_sq_contractMat_le`: structured tensor classes
  complementing canonical `Complementarity.IsPTensor` and `Hypermatrix.IsZTensor`, together with
  the `(m - 2)`-fold contraction matrix and Frobenius norm bound.
* `lpPowNorm`, `l0Norm`, `tendsto_lpPowNorm_zero`, `IsLeastLpSolution`, `IsSparseSolution`,
  `IsLeastElement`: the `ℓ_p` quasi-norm power `‖u‖_p^p`, support cardinality `‖u‖_0`, minimal
  `ℓ_p` solutions, sparse solutions, and componentwise least elements.
* `qNegPart`, `psiFB`, `regObj`, `IsGlobalMinimizer`, `IsLocalMinimizer`,
  `regObj_gt_of_not_mem_box`: the Fischer–Burmeister merit function
  `Complementarity.fischerBurmeisterMerit (tcpMap A q) u`, the `ℓ_p`-regularized objective
  `f(u) = Ψ_FB(u) + t ‖u‖_p^p`, canonical minimizer predicates, and coercivity box estimate.

## Source correspondence

* `main.tex` (`arXiv:2304.11986v1`):
  - Section 1 & Section 2: `tcpMap`,
    `Complementarity.tcpFeasibleSet`, `Complementarity.tcpSolutionSet`.
  - Section 2, Definition 2.1 (`main.tex:242-244`): `Complementarity.IsPTensor`, `IsP0Tensor`.
  - Section 2, `main.tex:247-271`:
    `lpPowNorm`, `l0Norm`, `tendsto_lpPowNorm_zero`, `IsLeastLpSolution`, `IsSparseSolution`.
  - Section 2, Definition 2.2 (`main.tex:273-275`): `IsStrongPTensor`.
  - Section 2, Definition 2.3 (`main.tex:277-279`): `Hypermatrix.IsZTensor`.
  - Section 3, Remark 3.1 (`main.tex:296`): `IsStrongStrictlySemipositiveTensor`.
  - Section 3: `Complementarity.fischerBurmeister`,
    `Complementarity.fischerBurmeisterVec`, `psiFB`, `regObj`, `qNegPart`,
    `IsGlobalMinimizer`, `IsLocalMinimizer`.

## Formalization notes

* In `main.tex:255`, Eq. (3) prints `\|u\|_0 = \lim_{p \to 0^+} \|u\|_p`; mathematically, the
  limit equals `\|u\|_0` for `\|u\|_p^p = \sum_{j=1}^n |u_j|^p` (`tendsto_lpPowNorm_zero`), whereas
  `(\sum_{j=1}^n |u_j|^p)^{1/p}` diverges to `+\infty` when `\|u\|_0 \ge 2`. See
  `Papers/arxiv_2304_11986/README.md` (`## Formalization Notes`).
-/

open Filter
open scoped Topology

namespace Papers.arxiv_2304_11986

@[expose] public section

/-! ### Tensor Complementarity Mapping and Euclidean Norm Helpers -/

section TCPDefs

variable {m : ℕ} {V : Type*} [Fintype V]

/-- `Complementarity.tensorMulVec A u` coincides with `Hypermatrix.contract A u` for all
orders `m`. -/
theorem tensorMulVec_eq_contract (A : Hypermatrix m V ℝ) (u : V → ℝ) :
    Complementarity.tensorMulVec A u = Hypermatrix.contract A u := by
  cases m with
  | zero =>
    rw [Complementarity.tensorMulVec_zero_order, Hypermatrix.contract_zero_order]
  | succ r =>
    ext i
    rw [Complementarity.tensorMulVec_apply (Nat.succ_pos r), Hypermatrix.contract_apply_succ]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    congr 1

/-- The affine tensor complementarity mapping `u ↦ 𝒜 u^{m-1} + q` on canonical `Hypermatrix`. -/
abbrev tcpMap (A : Hypermatrix m V ℝ) (q : V → ℝ) (u : V → ℝ) : V → ℝ :=
  Complementarity.tensorMulVec A u + q

/-- Coordinate evaluation of `tcpMap`. -/
@[simp, grind =]
theorem tcpMap_apply (A : Hypermatrix m V ℝ) (q u : V → ℝ) (i : V) :
    tcpMap A q u i = Complementarity.tensorMulVec A u i + q i :=
  rfl

/-- For order `m ≥ 2`, `tcpMap A q 0 = q`. -/
@[simp]
theorem tcpMap_zero {m : ℕ} (hm : 2 ≤ m) (A : Hypermatrix m V ℝ) (q : V → ℝ) :
    tcpMap A q 0 = q := by
  ext i
  simp [Complementarity.tensorMulVec_zero_right hm A]

/-- Continuity of `tcpMap A q`. -/
theorem continuous_tcpMap (A : Hypermatrix m V ℝ) (q : V → ℝ) :
    Continuous (tcpMap A q) :=
  (Complementarity.continuous_tensorMulVec_right A).add continuous_const

/-- Squared Euclidean norm `‖WithLp.toLp 2 u‖^2` equals `∑ i, u i ^ 2`. -/
theorem sq_euclideanNorm_eq_sum_sq (u : V → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = ∑ i : V, u i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- Euclidean norm inequality `‖WithLp.toLp 2 u‖ ≤ B` for `0 ≤ B` iff `∑ i, u i ^ 2 ≤ B ^ 2`. -/
theorem euclideanNorm_le_iff_sum_sq_le {u : V → ℝ} {B : ℝ} (hB : 0 ≤ B) :
    ‖WithLp.toLp 2 u‖ ≤ B ↔ ∑ i : V, u i ^ 2 ≤ B ^ 2 := by
  rw [← sq_euclideanNorm_eq_sum_sq u]
  exact ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2,
    fun h ↦ le_of_sq_le_sq h hB⟩

end TCPDefs

/-! ### Structured Tensor Classes and Tensor Frobenius Norm -/

section TensorClasses

variable {m : ℕ} {V : Type*} [Fintype V]

/-- Characterization of canonical `Complementarity.IsPTensor` with explicit `u i ≠ 0`
witness. -/
theorem isPTensor_iff_ne_zero {A : Hypermatrix m V ℝ} :
    Complementarity.IsPTensor A ↔
      ∀ u : V → ℝ, u ≠ 0 → ∃ i : V, u i ≠ 0 ∧ 0 < u i * Complementarity.tensorMulVec A u i := by
  rw [Complementarity.isPTensor_iff]
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · obtain ⟨i, hi⟩ := h u hu
    exact ⟨i, fun h0 ↦ by simp [h0] at hi, hi⟩
  · obtain ⟨i, _, hi⟩ := h u hu
    exact ⟨i, hi⟩

/-- Definition 2.1 (Song–Qi 2015): `A` is a **`P₀`-tensor** if for every `u ≠ 0` there is an
index `i` with `u i ≠ 0` and `u i * (𝒜 u^{m-1})_i ≥ 0`. -/
def IsP0Tensor (A : Hypermatrix m V ℝ) : Prop :=
  ∀ u : V → ℝ, u ≠ 0 → ∃ i : V, u i ≠ 0 ∧ 0 ≤ u i * Complementarity.tensorMulVec A u i

/-- Definitional expansion of `IsP0Tensor`. -/
theorem isP0Tensor_def (A : Hypermatrix m V ℝ) :
    IsP0Tensor A ↔
      ∀ u : V → ℝ, u ≠ 0 → ∃ i : V, u i ≠ 0 ∧ 0 ≤ u i * Complementarity.tensorMulVec A u i :=
  Iff.rfl

/-- Logical equivalence for `IsP0Tensor`. -/
@[simp, grind =]
theorem isP0Tensor_iff {A : Hypermatrix m V ℝ} :
    IsP0Tensor A ↔
      ∀ u : V → ℝ, u ≠ 0 → ∃ i : V, u i ≠ 0 ∧ 0 ≤ u i * Complementarity.tensorMulVec A u i :=
  Iff.rfl

/-- Every `P`-tensor (`Complementarity.IsPTensor`) is a `P₀`-tensor. -/
theorem isP0Tensor_of_isPTensor {A : Hypermatrix m V ℝ} (hA : Complementarity.IsPTensor A) :
    IsP0Tensor A := by
  intro u hu
  obtain ⟨i, hne, hpos⟩ := isPTensor_iff_ne_zero.mp hA u hu
  exact ⟨i, hne, hpos.le⟩

/-- Definition 2.2 (Bai–Huang–Wang 2016): `A` is a **strong `P`-tensor** if for any two
distinct vectors `x ≠ y`, `max_i (x i - y i) * ((𝒜 x^{m-1})_i - (𝒜 y^{m-1})_i) > 0`, i.e., there
exists `i` with `(x i - y i) * ((𝒜 x^{m-1})_i - (𝒜 y^{m-1})_i) > 0`. -/
def IsStrongPTensor (A : Hypermatrix m V ℝ) : Prop :=
  ∀ x y : V → ℝ, x ≠ y →
    ∃ i : V,
      0 < (x i - y i) * (Complementarity.tensorMulVec A x i - Complementarity.tensorMulVec A y i)

/-- Definitional expansion of `IsStrongPTensor`. -/
theorem isStrongPTensor_def (A : Hypermatrix m V ℝ) :
    IsStrongPTensor A ↔ ∀ x y : V → ℝ, x ≠ y →
      ∃ i : V,
        0 < (x i - y i) *
          (Complementarity.tensorMulVec A x i - Complementarity.tensorMulVec A y i) :=
  Iff.rfl

/-- Logical equivalence for `IsStrongPTensor`. -/
@[simp, grind =]
theorem isStrongPTensor_iff {A : Hypermatrix m V ℝ} :
    IsStrongPTensor A ↔ ∀ x y : V → ℝ, x ≠ y →
      ∃ i : V,
        0 < (x i - y i) *
          (Complementarity.tensorMulVec A x i - Complementarity.tensorMulVec A y i) :=
  Iff.rfl

/-- Every strong `P`-tensor of order `m ≥ 2` is a `P`-tensor (`Complementarity.IsPTensor`). -/
theorem IsStrongPTensor.isPTensor {m : ℕ} (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : IsStrongPTensor A) : Complementarity.IsPTensor A := by
  rw [Complementarity.isPTensor_iff]
  intro u hu
  obtain ⟨i, hi⟩ := hA u 0 hu
  rw [Complementarity.tensorMulVec_zero_right hm A, Pi.zero_apply, sub_zero, sub_zero] at hi
  exact ⟨i, hi⟩

/-- For a strong `P`-tensor `A`, `tcpMap A q` is a `P`-map on any subset `X`. -/
theorem IsStrongPTensor.isPMapOn {A : Hypermatrix m V ℝ} (hA : IsStrongPTensor A)
    (q : V → ℝ) (X : Set (V → ℝ)) :
    Complementarity.IsPMapOn (tcpMap A q) X := by
  intro x _ y _ hxy
  obtain ⟨i, hi⟩ := hA x y hxy
  refine ⟨i, ?_⟩
  simpa [tcpMap_apply] using hi

/-- Remark 3.1 (`main.tex:296`): `A` is a **strong strictly semipositive tensor** if for any two
distinct nonnegative vectors `x ≠ y` in `Complementarity.nonnegOrthant V`, there exists `i` with
`(x i - y i) * ((𝒜 x^{m-1})_i - (𝒜 y^{m-1})_i) > 0`. -/
def IsStrongStrictlySemipositiveTensor (A : Hypermatrix m V ℝ) : Prop :=
  ∀ x y : V → ℝ, x ∈ Complementarity.nonnegOrthant V → y ∈ Complementarity.nonnegOrthant V →
    x ≠ y →
    ∃ i : V,
      0 < (x i - y i) * (Complementarity.tensorMulVec A x i - Complementarity.tensorMulVec A y i)

/-- Definitional expansion of `IsStrongStrictlySemipositiveTensor`. -/
theorem isStrongStrictlySemipositiveTensor_def (A : Hypermatrix m V ℝ) :
    IsStrongStrictlySemipositiveTensor A ↔
      ∀ x y : V → ℝ, x ∈ Complementarity.nonnegOrthant V →
        y ∈ Complementarity.nonnegOrthant V → x ≠ y →
        ∃ i : V,
          0 < (x i - y i) *
            (Complementarity.tensorMulVec A x i - Complementarity.tensorMulVec A y i) :=
  Iff.rfl

/-- Logical equivalence for `IsStrongStrictlySemipositiveTensor`. -/
@[simp, grind =]
theorem isStrongStrictlySemipositiveTensor_iff {A : Hypermatrix m V ℝ} :
    IsStrongStrictlySemipositiveTensor A ↔
      ∀ x y : V → ℝ, x ∈ Complementarity.nonnegOrthant V →
        y ∈ Complementarity.nonnegOrthant V → x ≠ y →
        ∃ i : V,
          0 < (x i - y i) *
            (Complementarity.tensorMulVec A x i - Complementarity.tensorMulVec A y i) :=
  Iff.rfl

/-- Every strong `P`-tensor is a strong strictly semipositive tensor. -/
theorem IsStrongPTensor.isStrongStrictlySemipositiveTensor {A : Hypermatrix m V ℝ}
    (hA : IsStrongPTensor A) : IsStrongStrictlySemipositiveTensor A :=
  fun x y _ _ hxy ↦ hA x y hxy

omit [Fintype V] in
/-- Any entry of a canonical `Z`-tensor (`Hypermatrix.IsZTensor`) whose multi-index has two
distinct indices is nonpositive. -/
theorem offDiag_nonpos_of_isZTensor {A : Hypermatrix m V ℝ} (hA : A.IsZTensor)
    {α : Fin m → V} {j k : Fin m} (hjk : α j ≠ α k) : A α ≤ 0 :=
  hA α fun hall ↦ hjk (hall j k)

end TensorClasses

section SymmetryAndNorm

variable {m : ℕ} {V : Type*}

/-- A tensor `A` of order `r + 1` is **semi-symmetric** if its entries are invariant under
permutations of the last `r` indices. -/
def IsSemiSymmetric {r : ℕ} (A : Hypermatrix (r + 1) V ℝ) : Prop :=
  ∀ (i : V) (σ : Equiv.Perm (Fin r)) (α : Fin r → V),
    A (Fin.cons i (α ∘ σ)) = A (Fin.cons i α)

/-- Definitional expansion of `IsSemiSymmetric`. -/
theorem isSemiSymmetric_def {r : ℕ} (A : Hypermatrix (r + 1) V ℝ) :
    IsSemiSymmetric A ↔ ∀ (i : V) (σ : Equiv.Perm (Fin r)) (α : Fin r → V),
      A (Fin.cons i (α ∘ σ)) = A (Fin.cons i α) :=
  Iff.rfl

/-- Logical equivalence for `IsSemiSymmetric`. -/
@[simp, grind =]
theorem isSemiSymmetric_iff {r : ℕ} {A : Hypermatrix (r + 1) V ℝ} :
    IsSemiSymmetric A ↔ ∀ (i : V) (σ : Equiv.Perm (Fin r)) (α : Fin r → V),
      A (Fin.cons i (α ∘ σ)) = A (Fin.cons i α) :=
  Iff.rfl

/-- Every symmetric tensor is semi-symmetric. -/
theorem isSemiSymmetric_of_isSymmetric {r : ℕ} {A : Hypermatrix (r + 1) V ℝ}
    (hA : A.IsSymmetric) :
    IsSemiSymmetric A := by
  intro i σ α
  let σ' : Equiv.Perm (Fin (r + 1)) :=
    { toFun := Fin.cases 0 (fun j ↦ (σ j).succ)
      invFun := Fin.cases 0 (fun j ↦ (σ.symm j).succ)
      left_inv := fun j ↦ Fin.cases rfl (fun k ↦ by simp) j
      right_inv := fun j ↦ Fin.cases rfl (fun k ↦ by simp) j }
  have hcomp : (Fin.cons i α : Fin (r + 1) → V) ∘ σ' = Fin.cons i (α ∘ σ) :=
    funext fun j ↦ Fin.cases rfl (fun k ↦ rfl) j
  rw [← hcomp]
  exact hA σ' (Fin.cons i α)

/-- The `(m - 2)`-fold vector contraction matrix `𝒜 u^{m-2}` (`0` when `m < 2`). -/
def contractMat [Fintype V] : {m : ℕ} → Hypermatrix m V ℝ → (V → ℝ) → V → V → ℝ
  | 0, _, _, _, _ => 0
  | 1, _, _, _, _ => 0
  | k + 2, A, u, i, j =>
    ∑ β : Fin k → V, A (Fin.cons i (Fin.cons j β)) * ∏ l : Fin k, u (β l)

/-- Definitional expansion of `contractMat` for order `k + 2`. -/
@[simp, grind =]
theorem contractMat_apply_add_two [Fintype V] {k : ℕ} (A : Hypermatrix (k + 2) V ℝ)
    (u : V → ℝ) (i j : V) :
    contractMat A u i j =
      ∑ β : Fin k → V, A (Fin.cons i (Fin.cons j β)) * ∏ l : Fin k, u (β l) :=
  rfl

/-- For a symmetric tensor `A`, `contractMat A u` is a symmetric matrix. -/
theorem contractMat_symm_of_isSymmetric [Fintype V] {A : Hypermatrix m V ℝ} (hA : A.IsSymmetric)
    (u : V → ℝ) (i j : V) :
    contractMat A u i j = contractMat A u j i := by
  cases m with
  | zero => rfl
  | succ r =>
    cases r with
    | zero => rfl
    | succ k =>
      simp only [contractMat_apply_add_two]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      congr 1
      let σ : Equiv.Perm (Fin (k + 2)) := Equiv.swap 0 1
      have hcomp : (Fin.cons j (Fin.cons i β) : Fin (k + 2) → V) ∘ σ =
          Fin.cons i (Fin.cons j β) := by
        ext idx
        refine Fin.cases ?_ (fun idx' ↦ Fin.cases ?_ (fun l ↦ ?_) idx') idx
        · simp [σ]
        · simp [σ]
        · have hne0 : (l.succ.succ : Fin (k + 2)) ≠ 0 := Fin.succ_ne_zero _
          have hne1 : (l.succ.succ : Fin (k + 2)) ≠ 1 := by
            intro h
            exact Fin.succ_ne_zero l (Fin.succ_injective _ h)
          simp [σ, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
      rw [← hcomp]
      exact hA σ (Fin.cons j (Fin.cons i β))

/-- The Frobenius norm `‖𝒜‖_F = (∑_{α} A_α^2)^{1/2}` of a hypermatrix `A`. -/
noncomputable def tensorFrobNorm [Fintype V] (A : Hypermatrix m V ℝ) : ℝ :=
  Real.sqrt (∑ α : Fin m → V, A α ^ 2)

/-- Definitional expansion of `tensorFrobNorm`. -/
theorem tensorFrobNorm_def [Fintype V] (A : Hypermatrix m V ℝ) :
    tensorFrobNorm A = Real.sqrt (∑ α : Fin m → V, A α ^ 2) :=
  rfl

/-- `tensorFrobNorm A` is nonnegative. -/
theorem tensorFrobNorm_nonneg [Fintype V] (A : Hypermatrix m V ℝ) :
    0 ≤ tensorFrobNorm A :=
  Real.sqrt_nonneg _

/-- Square of `tensorFrobNorm A`. -/
theorem tensorFrobNorm_sq [Fintype V] (A : Hypermatrix m V ℝ) :
    tensorFrobNorm A ^ 2 = ∑ α : Fin m → V, A α ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Cauchy–Schwarz bound for the `(m - 2)`-fold contraction matrix:
`∑ i, ∑ j, (contractMat A u i j)^2 ≤ ‖A‖_F^2 * ‖WithLp.toLp 2 u‖^(2 * (m - 2))` for `2 ≤ m`. -/
theorem sum_sq_contractMat_le [Fintype V] {m : ℕ} (hm : 2 ≤ m) (A : Hypermatrix m V ℝ)
    (u : V → ℝ) :
    ∑ i : V, ∑ j : V, contractMat A u i j ^ 2 ≤
      tensorFrobNorm A ^ 2 * (‖WithLp.toLp 2 u‖ ^ (m - 2)) ^ 2 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel, contractMat_apply_add_two, tensorFrobNorm_sq]
  have hnorm_sq : (‖WithLp.toLp 2 u‖ ^ r) ^ 2 = (∑ k : V, u k ^ 2) ^ r := by
    rw [← pow_mul, mul_comm r 2, pow_mul, sq_euclideanNorm_eq_sum_sq]
  rw [hnorm_sq]
  have hprod : ∑ β : Fin r → V, (∏ l : Fin r, u (β l)) ^ 2 = (∑ k : V, u k ^ 2) ^ r := by
    have hsq : ∀ β : Fin r → V, (∏ l : Fin r, u (β l)) ^ 2 = ∏ l : Fin r, u (β l) ^ 2 :=
      fun β ↦ (Finset.prod_pow Finset.univ 2 fun l ↦ u (β l)).symm
    simp_rw [hsq]
    have hps := (Fintype.prod_sum fun (_ : Fin r) (k : V) ↦ u k ^ 2).symm
    simpa [Fintype.piFinset_univ] using hps
  have hentry : ∀ i j : V,
      (∑ β : Fin r → V, A (Fin.cons i (Fin.cons j β)) * ∏ l : Fin r, u (β l)) ^ 2 ≤
        (∑ β : Fin r → V, A (Fin.cons i (Fin.cons j β)) ^ 2) * (∑ k : V, u k ^ 2) ^ r := by
    intro i j
    rw [← hprod]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun β ↦ A (Fin.cons i (Fin.cons j β))) (fun β ↦ ∏ l : Fin r, u (β l))
  calc
    ∑ i : V, ∑ j : V,
        (∑ β : Fin r → V, A (Fin.cons i (Fin.cons j β)) * ∏ l : Fin r, u (β l)) ^ 2
      ≤ ∑ i : V, ∑ j : V,
          (∑ β : Fin r → V, A (Fin.cons i (Fin.cons j β)) ^ 2) * (∑ k : V, u k ^ 2) ^ r :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
    _ = (∑ i : V, ∑ j : V, ∑ β : Fin r → V, A (Fin.cons i (Fin.cons j β)) ^ 2) *
          (∑ k : V, u k ^ 2) ^ r := by
        simp_rw [← Finset.sum_mul]
    _ = (∑ α : Fin (r + 2) → V, A α ^ 2) * (∑ k : V, u k ^ 2) ^ r := by
        congr 1
        rw [← Equiv.sum_comp Hypermatrix.equivCons, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Equiv.sum_comp Hypermatrix.equivCons, Fintype.sum_prod_type]
        rfl

end SymmetryAndNorm

/-! ### `ℓ_p` Quasi-Norm Power, `ℓ_0` Cardinality, and Solution Concepts -/

section SparsityDefs

variable {m : ℕ} {V : Type*} [Fintype V]

/-- The `p`-th power of the `ℓ_p` quasi-norm, `‖u‖_p^p = ∑ i, |u i|^p`. -/
noncomputable def lpPowNorm (p : ℝ) (u : V → ℝ) : ℝ :=
  ∑ i : V, |u i| ^ p

/-- Definitional expansion of `lpPowNorm`. -/
theorem lpPowNorm_def (p : ℝ) (u : V → ℝ) :
    lpPowNorm p u = ∑ i : V, |u i| ^ p :=
  rfl

/-- `lpPowNorm p u` is nonnegative. -/
theorem lpPowNorm_nonneg (p : ℝ) (u : V → ℝ) :
    0 ≤ lpPowNorm p u :=
  Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (u i)) p

/-- For `p > 0`, `lpPowNorm p 0 = 0`. -/
@[simp]
theorem lpPowNorm_zero {p : ℝ} (hp : 0 < p) :
    lpPowNorm p (0 : V → ℝ) = 0 := by
  simp [lpPowNorm_def, Real.zero_rpow hp.ne']

/-- For `p > 0`, `lpPowNorm p u = 0` iff `u = 0`. -/
theorem lpPowNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) {u : V → ℝ} :
    lpPowNorm p u = 0 ↔ u = 0 := by
  rw [lpPowNorm_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
  simp only [Finset.mem_univ, forall_true_left, Real.rpow_eq_zero (abs_nonneg _) hp.ne',
    abs_eq_zero]
  exact ⟨fun h ↦ funext h, fun h i ↦ by simp [h]⟩

/-- For `p > 0`, `0 < lpPowNorm p u` iff `u ≠ 0`. -/
theorem lpPowNorm_pos_iff {p : ℝ} (hp : 0 < p) {u : V → ℝ} :
    0 < lpPowNorm p u ↔ u ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm]
  exact ⟨fun h hu ↦ h.2 ((lpPowNorm_eq_zero_iff hp).mpr hu),
    fun h ↦ ⟨lpPowNorm_nonneg p u, fun h0 ↦ h ((lpPowNorm_eq_zero_iff hp).mp h0)⟩⟩

/-- For `p > 0`, `u ↦ lpPowNorm p u` is continuous. -/
theorem continuous_lpPowNorm {p : ℝ} (hp : 0 < p) :
    Continuous (lpPowNorm p : (V → ℝ) → ℝ) := by
  unfold lpPowNorm
  fun_prop

/-- Coordinatewise `0 ≤ y i ≤ u i` implies `lpPowNorm p y ≤ lpPowNorm p u` for `p > 0`. -/
theorem lpPowNorm_le_of_le {p : ℝ} (hp : 0 < p) {y u : V → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hyu : ∀ i, y i ≤ u i) :
    lpPowNorm p y ≤ lpPowNorm p u := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [abs_of_nonneg (hy i), abs_of_nonneg ((hy i).trans (hyu i))]
  exact Real.rpow_le_rpow (hy i) (hyu i) hp.le

/-- Coordinatewise `0 ≤ y i ≤ u i` with `y ≠ u` implies strict inequality
`lpPowNorm p y < lpPowNorm p u` for `p > 0`. -/
theorem lpPowNorm_lt_of_le_of_ne {p : ℝ} (hp : 0 < p) {y u : V → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hyu : ∀ i, y i ≤ u i) (hne : y ≠ u) :
    lpPowNorm p y < lpPowNorm p u := by
  have hex : ∃ l : V, y l < u l := by
    by_contra hall
    push Not at hall
    exact hne (funext fun i ↦ le_antisymm (hyu i) (hall i))
  obtain ⟨l, hl⟩ := hex
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨l, Finset.mem_univ l, ?_⟩
  · rw [abs_of_nonneg (hy i), abs_of_nonneg ((hy i).trans (hyu i))]
    exact Real.rpow_le_rpow (hy i) (hyu i) hp.le
  · rw [abs_of_nonneg (hy l), abs_of_nonneg ((hy l).trans (hyu l))]
    exact Real.rpow_lt_rpow (hy l) hl hp

/-- For `0 < p ≤ 2`, `‖WithLp.toLp 2 u‖ ^ p ≤ lpPowNorm p u`. -/
theorem euclideanNorm_rpow_le_lpPowNorm {p : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) (u : V → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ p ≤ lpPowNorm p u := by
  have hnorm_eq : ‖WithLp.toLp 2 u‖ ^ p = (∑ i : V, u i ^ 2) ^ (p / 2) := by
    rw [← sq_euclideanNorm_eq_sum_sq u, ← Real.rpow_natCast ‖WithLp.toLp 2 u‖ 2,
      ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    ring
  rw [hnorm_eq]
  by_cases hu : u = 0
  · subst hu
    simp [lpPowNorm_zero hp0, Real.zero_rpow (half_pos hp0).ne']
  · set S := lpPowNorm p u
    have hS : 0 < S := (lpPowNorm_pos_iff hp0).mpr hu
    have hterm : ∀ i : V, u i ^ 2 ≤ S ^ ((2 : ℝ) / p) * (|u i| ^ p / S) := by
      intro i
      have hle1 : |u i| ^ p / S ≤ 1 := by
        rw [div_le_one hS]
        exact Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (u j)) p)
          (Finset.mem_univ i)
      have hge1 : (1 : ℝ) ≤ 2 / p := (one_le_div hp0).mpr hp2
      have hrpow : (|u i| ^ p / S) ^ ((2 : ℝ) / p) ≤ |u i| ^ p / S :=
        Real.rpow_le_self_of_le_one (div_nonneg (Real.rpow_nonneg (abs_nonneg _) p) hS.le) hle1 hge1
      rw [Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) p) hS.le,
        ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp0.ne',
        Real.rpow_two, sq_abs] at hrpow
      calc
        u i ^ 2 = S ^ ((2 : ℝ) / p) * (u i ^ 2 / S ^ ((2 : ℝ) / p)) := by
          rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hS _).ne']
        _ ≤ S ^ ((2 : ℝ) / p) * (|u i| ^ p / S) :=
          mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hS.le _)
    have hsum : ∑ i : V, u i ^ 2 ≤ S ^ ((2 : ℝ) / p) := by
      calc
        ∑ i : V, u i ^ 2 ≤ ∑ i : V, S ^ ((2 : ℝ) / p) * (|u i| ^ p / S) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
        _ = S ^ ((2 : ℝ) / p) * (S / S) := by
          rw [← Finset.mul_sum, ← Finset.sum_div]
          rfl
        _ = S ^ ((2 : ℝ) / p) := by
          rw [div_self hS.ne', mul_one]
    calc
      (∑ i : V, u i ^ 2) ^ (p / 2) ≤ (S ^ ((2 : ℝ) / p)) ^ (p / 2) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum (half_pos hp0).le
      _ = S := by
        rw [← Real.rpow_mul hS.le, div_mul_div_cancel₀ hp0.ne', div_self two_ne_zero, Real.rpow_one]

/-- For `0 < p ≤ 2`, `lpPowNorm p u ≤ (Fintype.card V : ℝ) ^ (1 - p / 2) * ‖WithLp.toLp 2 u‖ ^ p`
(corresponding to `‖u‖_p ≤ n^{1/p - 1/2} ‖u‖_2`). -/
theorem lpPowNorm_le_card_rpow_mul_euclideanNorm_rpow {p : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2)
    (u : V → ℝ) :
    lpPowNorm p u ≤ (Fintype.card V : ℝ) ^ (1 - p / 2) * ‖WithLp.toLp 2 u‖ ^ p := by
  have hnorm_eq : ‖WithLp.toLp 2 u‖ ^ p = (∑ i : V, u i ^ 2) ^ (p / 2) := by
    rw [← sq_euclideanNorm_eq_sum_sq u, ← Real.rpow_natCast ‖WithLp.toLp 2 u‖ 2,
      ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    ring
  rw [hnorm_eq]
  by_cases hV : IsEmpty V
  · simp [lpPowNorm_def, Real.zero_rpow (half_pos hp0).ne']
  · have : Nonempty V := not_isEmpty_iff.mp hV
    set n : ℝ := (Fintype.card V : ℝ)
    have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    have hq0 : 0 ≤ p / 2 := (half_pos hp0).le
    have hq1 : p / 2 ≤ 1 := (div_le_one two_pos).mpr hp2
    have hconc := Real.concaveOn_rpow hq0 hq1
    have hw_nonneg : ∀ i ∈ (Finset.univ : Finset V), (0 : ℝ) ≤ 1 / n :=
      fun _ _ ↦ by positivity
    have hw_sum : ∑ _i ∈ (Finset.univ : Finset V), (1 / n) = 1 := by
      simp [n]
    have hjensen := hconc.le_map_sum hw_nonneg hw_sum
      (p := fun i : V ↦ u i ^ 2) (fun i _ ↦ Set.mem_Ici.mpr (sq_nonneg (u i)))
    simp only [smul_eq_mul] at hjensen
    have hmul := mul_le_mul_of_nonneg_left hjensen hn_pos.le
    have hleft : n * ∑ i : V, (1 / n) * (u i ^ 2) ^ (p / 2) = lpPowNorm p u := by
      have hterm_eq :
          (fun i : V ↦ n * ((1 / n) * (u i ^ 2) ^ (p / 2))) = fun i : V ↦ |u i| ^ p := by
        ext i
        rw [← mul_assoc n (1 / n) ((u i ^ 2) ^ (p / 2)), mul_one_div_cancel hn_pos.ne', one_mul,
          ← sq_abs (u i), ← Real.rpow_two |u i|, ← Real.rpow_mul (abs_nonneg _)]
        congr 1
        ring
      rw [Finset.mul_sum, lpPowNorm_def]
      exact congrArg (Finset.sum Finset.univ) hterm_eq
    have hright : n * (∑ i : V, (1 / n) * u i ^ 2) ^ (p / 2) =
        n ^ (1 - p / 2) * (∑ i : V, u i ^ 2) ^ (p / 2) := by
      rw [← Finset.mul_sum (s := Finset.univ) (f := fun i : V ↦ u i ^ 2) (a := 1 / n),
        Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        one_div, Real.inv_rpow hn_pos.le, ← mul_assoc, Real.rpow_sub hn_pos, Real.rpow_one]
      rw [div_eq_mul_inv n (n ^ (p / 2))]
    linarith

/-- The `ℓ_0` quasi-norm `‖u‖_0`, the number of nonzero entries of `u`. -/
noncomputable def l0Norm (u : V → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i ↦ u i ≠ 0).card

/-- Definitional expansion of `l0Norm`. -/
theorem l0Norm_def [DecidableEq ℝ] (u : V → ℝ) :
    l0Norm u = (Finset.univ.filter fun i ↦ u i ≠ 0).card := by
  unfold l0Norm
  congr!

/-- `l0Norm 0 = 0`. -/
@[simp]
theorem l0Norm_zero : l0Norm (0 : V → ℝ) = 0 := by
  classical
  simp [l0Norm]

/-- `l0Norm u = 0` iff `u = 0`. -/
@[simp]
theorem l0Norm_eq_zero_iff {u : V → ℝ} :
    l0Norm u = 0 ↔ u = 0 := by
  classical
  simp only [l0Norm, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    ne_eq, Decidable.not_not, forall_true_left]
  exact ⟨fun h ↦ funext h, fun h i ↦ by simp [h]⟩

/-- `0 < l0Norm u` iff `u ≠ 0`. -/
theorem l0Norm_pos_iff {u : V → ℝ} :
    0 < l0Norm u ↔ u ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, l0Norm_eq_zero_iff]

/-- `l0Norm u ≤ Fintype.card V`. -/
theorem l0Norm_le_card (u : V → ℝ) :
    l0Norm u ≤ Fintype.card V := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- Coordinatewise `0 ≤ y i ≤ u i` implies `l0Norm y ≤ l0Norm u`. -/
theorem l0Norm_le_of_le_of_nonneg {y u : V → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hyu : ∀ i, y i ≤ u i) :
    l0Norm y ≤ l0Norm u := by
  classical
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  intro hui
  apply hi
  have hle : y i ≤ 0 := hui ▸ hyu i
  exact le_antisymm hle (hy i)

/-- `lim_{p → 0⁺} ‖u‖_p^p = ‖u‖_0` (Eq. (3) of `main.tex:255` for `‖u‖_p^p`). -/
theorem tendsto_lpPowNorm_zero (u : V → ℝ) :
    Tendsto (fun p : ℝ ↦ lpPowNorm p u) (𝓝[>] (0 : ℝ)) (𝓝 (l0Norm u : ℝ)) := by
  classical
  have hsum : (l0Norm u : ℝ) = ∑ i : V, if u i ≠ 0 then (1 : ℝ) else 0 := by
    simp [l0Norm, Finset.sum_ite]
  rw [hsum]
  unfold lpPowNorm
  have hgen : ∀ s : Finset V,
      Tendsto (fun p : ℝ ↦ ∑ i ∈ s, |u i| ^ p) (𝓝[>] (0 : ℝ))
        (𝓝 (∑ i ∈ s, if u i ≠ 0 then (1 : ℝ) else 0)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      refine Filter.Tendsto.add ?_ ih
      by_cases hai : u a = 0
      · simp only [hai, abs_zero, ne_eq, not_true_eq_false, ↓reduceIte]
        exact tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with p (hp : (0 : ℝ) < p)
          rw [Real.zero_rpow hp.ne'])
      · simp only [ne_eq, hai, not_false_eq_true, ↓reduceIte]
        have habs : 0 < |u a| := abs_pos.mpr hai
        have hcont : Continuous fun p : ℝ ↦ |u a| ^ p :=
          continuous_const.rpow continuous_id fun _ ↦ Or.inl habs.ne'
        have h0 : |u a| ^ (0 : ℝ) = 1 := Real.rpow_zero _
        simpa [h0] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact hgen Finset.univ

/-- `u` is a **minimal `ℓ_p` norm solution** of `TCP(q, 𝒜)` if
`u ∈ Complementarity.tcpSolutionSet A q` and `‖u‖_p^p ≤ ‖v‖_p^p` for all
`v ∈ Complementarity.tcpSolutionSet A q`. -/
def IsLeastLpSolution (p : ℝ) (A : Hypermatrix m V ℝ) (q u : V → ℝ) : Prop :=
  u ∈ Complementarity.tcpSolutionSet A q ∧
    ∀ v ∈ Complementarity.tcpSolutionSet A q, lpPowNorm p u ≤ lpPowNorm p v

/-- Definitional expansion of `IsLeastLpSolution`. -/
theorem isLeastLpSolution_def (p : ℝ) (A : Hypermatrix m V ℝ) (q u : V → ℝ) :
    IsLeastLpSolution p A q u ↔
      u ∈ Complementarity.tcpSolutionSet A q ∧
        ∀ v ∈ Complementarity.tcpSolutionSet A q, lpPowNorm p u ≤ lpPowNorm p v :=
  Iff.rfl

/-- Logical equivalence for `IsLeastLpSolution`. -/
@[simp, grind =]
theorem isLeastLpSolution_iff {p : ℝ} {A : Hypermatrix m V ℝ} {q u : V → ℝ} :
    IsLeastLpSolution p A q u ↔
      u ∈ Complementarity.tcpSolutionSet A q ∧
        ∀ v ∈ Complementarity.tcpSolutionSet A q, lpPowNorm p u ≤ lpPowNorm p v :=
  Iff.rfl

/-- `u` is a **sparse solution** of `TCP(q, 𝒜)` if `u ∈ Complementarity.tcpSolutionSet A q` and
`‖u‖_0 ≤ ‖v‖_0` for all `v ∈ Complementarity.tcpSolutionSet A q`. -/
def IsSparseSolution (A : Hypermatrix m V ℝ) (q u : V → ℝ) : Prop :=
  u ∈ Complementarity.tcpSolutionSet A q ∧
    ∀ v ∈ Complementarity.tcpSolutionSet A q, l0Norm u ≤ l0Norm v

/-- Definitional expansion of `IsSparseSolution`. -/
theorem isSparseSolution_def (A : Hypermatrix m V ℝ) (q u : V → ℝ) :
    IsSparseSolution A q u ↔
      u ∈ Complementarity.tcpSolutionSet A q ∧
        ∀ v ∈ Complementarity.tcpSolutionSet A q, l0Norm u ≤ l0Norm v :=
  Iff.rfl

/-- Logical equivalence for `IsSparseSolution`. -/
@[simp, grind =]
theorem isSparseSolution_iff {A : Hypermatrix m V ℝ} {q u : V → ℝ} :
    IsSparseSolution A q u ↔
      u ∈ Complementarity.tcpSolutionSet A q ∧
        ∀ v ∈ Complementarity.tcpSolutionSet A q, l0Norm u ≤ l0Norm v :=
  Iff.rfl

end SparsityDefs

section LeastElementDefs

variable {V : Type*}

/-- `u` is the **componentwise least element** of a set `S ⊆ ℝ^V` if `u ∈ S` and `u i ≤ v i` for
every `v ∈ S` and `i : V`. -/
def IsLeastElement (S : Set (V → ℝ)) (u : V → ℝ) : Prop :=
  u ∈ S ∧ ∀ v ∈ S, ∀ i : V, u i ≤ v i

/-- Definitional expansion of `IsLeastElement`. -/
theorem isLeastElement_def (S : Set (V → ℝ)) (u : V → ℝ) :
    IsLeastElement S u ↔ u ∈ S ∧ ∀ v ∈ S, ∀ i : V, u i ≤ v i :=
  Iff.rfl

/-- Logical equivalence for `IsLeastElement`. -/
@[simp, grind =]
theorem isLeastElement_iff {S : Set (V → ℝ)} {u : V → ℝ} :
    IsLeastElement S u ↔ u ∈ S ∧ ∀ v ∈ S, ∀ i : V, u i ≤ v i :=
  Iff.rfl

/-- Any two componentwise least elements of `S` are equal. -/
theorem IsLeastElement.eq {S : Set (V → ℝ)} {u₁ u₂ : V → ℝ}
    (h₁ : IsLeastElement S u₁) (h₂ : IsLeastElement S u₂) :
    u₁ = u₂ :=
  funext fun i ↦ le_antisymm (h₁.2 u₂ h₂.1 i) (h₂.2 u₁ h₁.1 i)

end LeastElementDefs

/-! ### Fischer–Burmeister Merit Function, Minimizers, and `ℓ_p`-Regularized Objective -/

/-- The componentwise negative part `q̃ = -min(0, q)` of `q`. -/
def qNegPart {V : Type*} (q : V → ℝ) : V → ℝ :=
  fun i ↦ -min 0 (q i)

/-- Definitional expansion of `qNegPart`. -/
theorem qNegPart_def {V : Type*} (q : V → ℝ) :
    qNegPart q = fun i ↦ -min 0 (q i) :=
  rfl

/-- Coordinate evaluation `qNegPart q i = max 0 (-q i)`. -/
@[simp, grind =]
theorem qNegPart_apply {V : Type*} (q : V → ℝ) (i : V) :
    qNegPart q i = max 0 (-q i) := by
  dsimp [qNegPart]
  rw [← max_neg_neg, neg_zero]

/-- `qNegPart q i` is nonnegative. -/
theorem qNegPart_nonneg {V : Type*} (q : V → ℝ) (i : V) :
    0 ≤ qNegPart q i := by
  simp

/-- Canonical global minimizer predicate `IsMinOn f Set.univ u`. -/
abbrev IsGlobalMinimizer {V : Type*} (f : (V → ℝ) → ℝ) (u : V → ℝ) : Prop :=
  IsMinOn f Set.univ u

/-- Characterization of `IsGlobalMinimizer f u`. -/
theorem isGlobalMinimizer_iff_forall {V : Type*} {f : (V → ℝ) → ℝ} {u : V → ℝ} :
    IsGlobalMinimizer f u ↔ ∀ v : V → ℝ, f u ≤ f v :=
  ⟨fun h v ↦ h (Set.mem_univ v), fun h v _ ↦ h v⟩

/-- Canonical local minimizer predicate `IsLocalMin f u`. -/
abbrev IsLocalMinimizer {V : Type*} (f : (V → ℝ) → ℝ) (u : V → ℝ) : Prop :=
  IsLocalMin f u

section LocalMinimizerBox

/-- Box-neighborhood characterization of `IsLocalMinimizer` on finite index types `V`. -/
theorem isLocalMinimizer_iff_exists_box {V : Type*} [Finite V] {f : (V → ℝ) → ℝ} {u : V → ℝ} :
    IsLocalMinimizer f u ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ v : V → ℝ, (∀ i, |v i - u i| ≤ δ) → f u ≤ f v := by
  have := Fintype.ofFinite V
  constructor
  · intro hnhds
    change {v : V → ℝ | f u ≤ f v} ∈ 𝓝 u at hnhds
    rw [nhds_pi, Filter.mem_pi] at hnhds
    obtain ⟨I, _, t, ht, hsub⟩ := hnhds
    choose r hr_pos hr_ball using fun i : V ↦ Metric.mem_nhds_iff.mp (ht i)
    by_cases hV : IsEmpty V
    · exact ⟨1, zero_lt_one, fun v _ ↦ hsub (Set.mem_pi.mpr fun i _ ↦ hV.elim i)⟩
    · have : Nonempty V := not_isEmpty_iff.mp hV
      let δ := (Finset.univ.inf' Finset.univ_nonempty r) / 2
      have hδ_pos : 0 < δ := half_pos ((Finset.lt_inf'_iff _).mpr fun i _ ↦ hr_pos i)
      refine ⟨δ, hδ_pos, fun v hv ↦ hsub (Set.mem_pi.mpr fun i _ ↦ hr_ball i ?_)⟩
      rw [Metric.mem_ball, Real.dist_eq]
      have hδ_le : δ ≤ r i / 2 :=
        div_le_div_of_nonneg_right (Finset.inf'_le r (Finset.mem_univ i)) two_pos.le
      linarith [hv i, hr_pos i]
  · rintro ⟨δ, hδ, hmin⟩
    have hmem : {v : V → ℝ | ∀ i, |v i - u i| ≤ δ} ∈ 𝓝 u := by
      rw [Set.ofPred_forall]
      refine Filter.iInter_mem.mpr fun i ↦ ?_
      have hcont : Continuous fun v : V → ℝ ↦ |v i - u i| :=
        continuous_abs.comp ((continuous_apply i).sub continuous_const)
      exact hcont.continuousAt.preimage_mem_nhds (Iic_mem_nhds (by simpa using hδ))
    exact Filter.mem_of_superset hmem hmin

end LocalMinimizerBox

section FischerBurmeisterAndRegularization

variable {m : ℕ} {V : Type*} [Fintype V]

/-- The Fischer–Burmeister merit function
`Ψ_FB(u) = (1/2) ∑ i, ϕ_FB(u_i, (𝒜 u^{m-1} + q)_i)^2`, defined via canonical
`Complementarity.fischerBurmeisterMerit`. -/
noncomputable def psiFB (A : Hypermatrix m V ℝ) (q u : V → ℝ) : ℝ :=
  Complementarity.fischerBurmeisterMerit (tcpMap A q) u

/-- Definitional expansion of `psiFB`. -/
theorem psiFB_def (A : Hypermatrix m V ℝ) (q u : V → ℝ) :
    psiFB A q u =
      (1 / 2 : ℝ) * ∑ i : V, Complementarity.fischerBurmeister (u i) (tcpMap A q u i) ^ 2 :=
  Complementarity.fischerBurmeisterMerit_def (tcpMap A q) u

/-- `Ψ_FB(u) ≥ 0`. -/
theorem psiFB_nonneg (A : Hypermatrix m V ℝ) (q u : V → ℝ) :
    0 ≤ psiFB A q u :=
  Complementarity.fischerBurmeisterMerit_nonneg (tcpMap A q) u

/-- `Ψ_FB(u) = 0 ↔ u ∈ Complementarity.tcpSolutionSet A q`. -/
@[simp, grind =]
theorem psiFB_eq_zero_iff {A : Hypermatrix m V ℝ} {q u : V → ℝ} :
    psiFB A q u = 0 ↔ u ∈ Complementarity.tcpSolutionSet A q :=
  Complementarity.fischerBurmeisterMerit_eq_zero_iff_isNCPSolution

/-- Continuity of `psiFB A q`. -/
theorem continuous_psiFB (A : Hypermatrix m V ℝ) (q : V → ℝ) :
    Continuous (psiFB A q) := by
  have hdef : psiFB A q = fun u : V → ℝ ↦
      (1 / 2 : ℝ) * ∑ i : V, Complementarity.fischerBurmeister (u i) (tcpMap A q u i) ^ 2 :=
    funext (psiFB_def A q)
  rw [hdef]
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
  exact (Complementarity.continuous_fischerBurmeister.comp
    ((continuous_apply i).prodMk ((continuous_apply i).comp (continuous_tcpMap A q)))).pow 2

/-- At `u = 0` (for `m ≥ 2`), `Ψ_FB(0) = 2 ‖WithLp.toLp 2 (qNegPart q)‖^2`. -/
theorem psiFB_zero {m : ℕ} (hm : 2 ≤ m) (A : Hypermatrix m V ℝ) (q : V → ℝ) :
    psiFB A q 0 = 2 * ‖WithLp.toLp 2 (qNegPart q)‖ ^ 2 := by
  rw [psiFB_def, sq_euclideanNorm_eq_sum_sq]
  have hterm : ∀ i : V,
      Complementarity.fischerBurmeister ((0 : V → ℝ) i) (tcpMap A q 0 i) ^ 2 =
        4 * qNegPart q i ^ 2 := by
    intro i
    rw [tcpMap_zero hm, Pi.zero_apply, Complementarity.fischerBurmeister_zero_left, qNegPart_apply]
    rcases le_total (q i) 0 with hq | hq
    · rw [abs_of_nonpos hq, max_eq_right (neg_nonneg.mpr hq)]
      ring
    · rw [abs_of_nonneg hq, max_eq_left (neg_nonpos.mpr hq)]
      ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- The `ℓ_p`-regularized objective `f(u) = (1/2) ‖Φ_FB(u)‖_2^2 + t ‖u‖_p^p`. -/
noncomputable def regObj (p t : ℝ) (A : Hypermatrix m V ℝ) (q u : V → ℝ) : ℝ :=
  psiFB A q u + t * lpPowNorm p u

/-- Definitional expansion of `regObj`. -/
theorem regObj_def (p t : ℝ) (A : Hypermatrix m V ℝ) (q u : V → ℝ) :
    regObj p t A q u = psiFB A q u + t * lpPowNorm p u :=
  rfl

/-- For `t ≥ 0`, `regObj p t A q u ≥ 0`. -/
theorem regObj_nonneg (p : ℝ) {t : ℝ} (ht : 0 ≤ t) (A : Hypermatrix m V ℝ) (q u : V → ℝ) :
    0 ≤ regObj p t A q u :=
  add_nonneg (psiFB_nonneg A q u) (mul_nonneg ht (lpPowNorm_nonneg p u))

/-- Continuity of `regObj p t A q` for `p > 0`. -/
theorem continuous_regObj {p : ℝ} (hp : 0 < p) (t : ℝ) (A : Hypermatrix m V ℝ) (q : V → ℝ) :
    Continuous (regObj p t A q) :=
  (continuous_psiFB A q).add (continuous_const.mul (continuous_lpPowNorm hp))

/-- At `u = 0` (for `m ≥ 2` and `p > 0`), `f(0) = 2 ‖WithLp.toLp 2 (qNegPart q)‖^2`. -/
theorem regObj_zero {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp : 0 < p) (t : ℝ)
    (A : Hypermatrix m V ℝ) (q : V → ℝ) :
    regObj p t A q 0 = 2 * ‖WithLp.toLp 2 (qNegPart q)‖ ^ 2 := by
  rw [regObj_def, psiFB_zero hm, lpPowNorm_zero hp, mul_zero, add_zero]

/-- On `u ∈ Complementarity.tcpSolutionSet A q`, `f(u) = t ‖u‖_p^p`. -/
theorem regObj_eq_of_mem_tcpSolutionSet (p t : ℝ) {A : Hypermatrix m V ℝ} {q u : V → ℝ}
    (hu : u ∈ Complementarity.tcpSolutionSet A q) :
    regObj p t A q u = t * lpPowNorm p u := by
  rw [regObj_def, psiFB_eq_zero_iff.mpr hu, zero_add]

/-- Coercivity box estimate: outside `[-R, R]^V` with `R = ((c + 1) / t)^{1/p}`,
`regObj p t A q v > c` whenever `0 ≤ c`, `p > 0`, and `t > 0`. -/
theorem regObj_gt_of_not_mem_box {p t c : ℝ} (hp : 0 < p) (ht : 0 < t) (hc : 0 ≤ c)
    (A : Hypermatrix m V ℝ) (q v : V → ℝ)
    (hv : v ∉ Set.pi Set.univ
      fun _ : V ↦ Set.Icc (-(((c + 1) / t) ^ ((1 : ℝ) / p))) (((c + 1) / t) ^ ((1 : ℝ) / p))) :
    c + 1 < regObj p t A q v := by
  let R : ℝ := ((c + 1) / t) ^ ((1 : ℝ) / p)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have hex : ∃ i : V, ¬ (-R ≤ v i ∧ v i ≤ R) := by
    by_contra hall
    push Not at hall
    exact hv (Set.mem_univ_pi.mpr hall)
  obtain ⟨i, hi⟩ := hex
  have habs_gt : R < |v i| := by
    rw [lt_abs]
    by_cases hv_le : v i ≤ R
    · right
      have : v i < -R := lt_of_not_ge fun hge ↦ hi ⟨hge, hv_le⟩
      linarith
    · left
      exact lt_of_not_ge hv_le
  have hRp : R ^ p = (c + 1) / t := by
    dsimp only [R]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
  have hrpow_gt : R ^ p < |v i| ^ p := Real.rpow_lt_rpow hR_pos.le habs_gt hp
  have hle_sum : |v i| ^ p ≤ lpPowNorm p v :=
    Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (v j)) p) (Finset.mem_univ i)
  have hmul : c + 1 < t * |v i| ^ p := by
    have := (div_lt_iff₀ ht).mp (hRp ▸ hrpow_gt)
    linarith
  have hpsi : 0 ≤ psiFB A q v := psiFB_nonneg A q v
  have hlp : t * |v i| ^ p ≤ t * lpPowNorm p v := mul_le_mul_of_nonneg_left hle_sum ht.le
  rw [regObj_def p t A q v]
  linarith

end FischerBurmeisterAndRegularization

end

end Papers.arxiv_2304_11986
