module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Pickard, Can Chen, Cooper Stansbury,
   Amit Surana, Anthony M. Bloch, Indika Rajapakse, "Kronecker Product of Tensors and
   Hypergraphs: Structure and Dynamics", arXiv:2305.03875v4, https://arxiv.org/abs/2305.03875,
   DOI: https://doi.org/10.1137/23m1592547. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Combinatorics.Hypergraph.KroneckerProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2305_03875.TensorPreliminaries
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Orthogonally Decomposable Tensors and Continuous-Time Homogeneous Polynomial Flows

Formalization of symmetric rank-one tensors, orthonormal vector bases, orthogonally decomposable
(`odeco`) tensors (`main.tex:317, 535–538`), the unweighted `k ≥ 3` hypergraph `odeco` obstruction
(`main.tex:660, 673, 782, 801`), and continuous-time homogeneous polynomial / hypergraph ODEs,
modal decoupling, and closed-form scalar and vector trajectories (`main.tex:645–669`, Section 3.1.2,
Definition 3.4 Part 1) from Pickard, Chen, Stansbury, Surana, Bloch, and Rajapakse,
*Kronecker Product of Tensors and Hypergraphs: Structure and Dynamics* (`arXiv:2305.03875v4`).

## Main declarations

- **Rank-one tensors, orthonormal vector bases, and `odeco` tensors**:
  `rankOne`, `contract_rankOne`, `eval_rankOne`, `kronecker_rankOne`, `stdVecBasis`,
  `IsOrthonormalVecBasis`, `IsOrthonormalVecBasis.expand`, `IsOrthonormalVecBasis.parseval`,
  `IsOrthonormalVecBasis.kronecker`, `pythagoreanVecBasis`, `odecoTensor`, `contract_odecoTensor`,
  `eval_odecoTensor`, `modal_contract_odecoTensor`,
  `IsOrthonormalVecBasis.isZEigenpair_odecoTensor`, `kronecker_odecoTensor`, `IsOdeco`,
  `IsOdeco.kronecker`, `isOdeco_diagonalTensor`.
- **Unweighted `k ≥ 3` hypergraph `odeco` obstruction (`main.tex:660, 673, 782, 801`)**:
  `adjTensor_eq_zero_iff_edgeSet_eq_empty`, `isOdeco_adjTensor_iff_eq_zero`,
  `isOdeco_adjTensor_iff_edgeSet_eq_empty`, `not_isOdeco_singleEdgeCube_three`.
- **Continuous-time polynomial / hypergraph ODEs & closed-form flows (`main.tex:645–669`)**:
  `contDynRHS`, `contDynEuclideanRHS`, `ofLp_contDynEuclideanRHS`, `hypergraphContRHS`,
  `locallyLipschitzOn_contDynRHS`, `locallyLipschitzOn_contDynEuclideanRHS`,
  `locallyLipschitzOn_scalarPoly`, `hasDerivWithinAt_contDynRHS_odecoTensor_iff`,
  `hasDerivAt_contDynRHS_odecoTensor_iff`, `isForwardODESolIco_contDynRHS_odecoTensor_iff`,
  `isGlobalForwardODESol_contDynRHS_odecoTensor_iff`, `odecoScalarFlow`,
  `odecoScalarFlow_of_three_le_pos`, `odecoScalarFlow_of_three_le_nonpos`,
  `hasDerivAt_odecoScalarFlow_two`, `hasDerivAt_odecoScalarFlow`, `odecoContSol`,
  `modal_odecoContSol`, `norm_odecoContSol_sq`.
-/

public section

open Filter Metric Set Topology Hypermatrix Hypergraph
open scoped Finset Matrix NNReal

namespace Papers.arxiv_2305_03875

/-! ### Section 1: Symmetric Rank-One Tensors, Orthonormal Bases, and `odeco` Tensors -/

section RankOne
variable {k : ℕ} {V W R : Type*} [CommSemiring R]

/-- Symmetric rank-one order-`k` hypermatrix `u ∘ ⋯ ∘ u` (`main.tex:235–240, 317`). -/
def rankOne (u : V → R) : Hypermatrix k V R := fun m ↦ ∏ i : Fin k, u (m i)
theorem rankOne_def (u : V → R) : rankOne (k := k) u = fun m ↦ ∏ i : Fin k, u (m i) := by rfl
@[simp, grind =] theorem rankOne_apply (u : V → R) (m : Fin k → V) :
    rankOne (k := k) u m = ∏ i : Fin k, u (m i) := by rfl
/-- Every symmetric rank-one hypermatrix `rankOne u` is mode-symmetric. -/
theorem isSymmetric_rankOne (u : V → R) : (rankOne (k := k) u).IsSymmetric :=
  fun σ m ↦ Equiv.prod_comp σ fun i ↦ u (m i)
/-- Scaling the generating vector `u` by `c` scales `rankOne u` by `c ^ k`. -/
theorem rankOne_smul (c : R) (u : V → R) :
    rankOne (k := k) (c • u) = (c ^ k) • rankOne (k := k) u :=
  funext fun _ ↦ by simp [Finset.prod_mul_distrib, smul_eq_mul]
/-- For `1 ≤ k`, contracting `rankOne u` against `x` yields `((∑ v, u v * x v) ^ (k - 1)) • u`. -/
theorem contract_rankOne [Fintype V] (hk : 1 ≤ k) (u x : V → R) :
    Hypermatrix.contract (rankOne (k := k) u) x = ((∑ v : V, u v * x v) ^ (k - 1)) • u := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk; funext i
  simp only [Nat.add_sub_cancel, contract_apply_succ, rankOne_apply, Pi.smul_apply, smul_eq_mul]
  have hterm (m : Fin r → V) :
      (∏ j : Fin (r + 1), u ((Fin.cons i m : Fin (r + 1) → V) j)) * (∏ j : Fin r, x (m j)) =
        u i * ∏ j : Fin r, (u (m j) * x (m j)) := by
    rw [Fin.prod_univ_succ, Fin.cons_zero, mul_assoc, ← Finset.prod_mul_distrib]
    simp only [Fin.cons_succ]
  simp_rw [hterm, ← Finset.mul_sum]
  have hpow : (∑ m : Fin r → V, ∏ j : Fin r, (u (m j) * x (m j))) =
      (∑ v : V, u v * x v) ^ r := by
    simpa [Fintype.piFinset_univ] using
      (Fintype.prod_sum fun (_ : Fin r) (v : V) ↦ u v * x v).symm
  rw [hpow, mul_comm]
/-- Evaluating the homogeneous form of `rankOne u` at `x` yields `(∑ v, u v * x v) ^ k`. -/
theorem eval_rankOne [Fintype V] (u x : V → R) :
    Hypermatrix.eval (rankOne (k := k) u) x = (∑ v : V, u v * x v) ^ k := by
  rw [Hypermatrix.eval_def]; simp_rw [rankOne_apply, ← Finset.prod_mul_distrib]
  simpa [Fintype.piFinset_univ] using (Fintype.prod_sum fun (_ : Fin k) (v : V) ↦ u v * x v).symm
/-- The Kronecker product of two rank-one hypermatrices is `rankOne (kroneckerVec u w)`. -/
theorem kronecker_rankOne (u : V → R) (w : W → R) :
    Hypermatrix.kronecker (rankOne (k := k) u) (rankOne (k := k) w) =
      rankOne (k := k) (Hypermatrix.kroneckerVec u w) :=
  funext fun _ ↦ by simp [Finset.prod_mul_distrib]
end RankOne

section StdVecBasis
/-- Standard coordinate vector basis `δ_i` on a type `V` with decidable equality. -/
def stdVecBasis (V : Type*) [DecidableEq V] (i v : V) : ℝ := if i = v then 1 else 0
theorem stdVecBasis_def (V : Type*) [DecidableEq V] (i v : V) :
    stdVecBasis V i v = if i = v then 1 else 0 := by rfl
@[simp, grind =] theorem stdVecBasis_apply {V : Type*} [DecidableEq V] (i v : V) :
    stdVecBasis V i v = if i = v then 1 else 0 := by rfl
end StdVecBasis

section OrthonormalVecBasis
variable {V W : Type*} [Fintype V] [Fintype W]

/-- A `V`-indexed family `u : V → V → ℝ` is an **orthonormal vector basis** if each `u i` has unit
Euclidean norm and distinct vectors are orthogonal. -/
def IsOrthonormalVecBasis (u : V → V → ℝ) : Prop :=
  (∀ i : V, ∑ v : V, u i v * u i v = 1) ∧ ∀ i j : V, i ≠ j → ∑ v : V, u i v * u j v = 0
theorem isOrthonormalVecBasis_def (u : V → V → ℝ) :
    IsOrthonormalVecBasis u = ((∀ i : V, ∑ v : V, u i v * u i v = 1) ∧
      ∀ i j : V, i ≠ j → ∑ v : V, u i v * u j v = 0) := by rfl
@[simp, grind =] theorem isOrthonormalVecBasis_iff (u : V → V → ℝ) :
    IsOrthonormalVecBasis u ↔ (∀ i : V, ∑ v : V, u i v * u i v = 1) ∧
      ∀ i j : V, i ≠ j → ∑ v : V, u i v * u j v = 0 := by rfl
theorem IsOrthonormalVecBasis.sum_mul_self {u : V → V → ℝ} (hu : IsOrthonormalVecBasis u)
    (i : V) : ∑ v : V, u i v * u i v = 1 := hu.1 i
theorem IsOrthonormalVecBasis.sum_sq {u : V → V → ℝ} (hu : IsOrthonormalVecBasis u) (i : V) :
    ∑ v : V, (u i v) ^ 2 = 1 := by simpa only [sq] using hu.sum_mul_self i
theorem IsOrthonormalVecBasis.sum_mul_of_ne {u : V → V → ℝ} (hu : IsOrthonormalVecBasis u)
    {i j : V} (hij : i ≠ j) : ∑ v : V, u i v * u j v = 0 := hu.2 i j hij
/-- Kronecker-delta inner-product characterization of `IsOrthonormalVecBasis`. -/
theorem isOrthonormalVecBasis_iff_ite [DecidableEq V] (u : V → V → ℝ) :
    IsOrthonormalVecBasis u ↔
      ∀ i j : V, (∑ v : V, u i v * u j v) = if i = j then 1 else 0 := by
  refine ⟨fun hu i j ↦ ?_,
    fun h ↦ ⟨fun i ↦ by simpa using h i i, fun i j hij ↦ by simpa [hij] using h i j⟩⟩
  by_cases hij : i = j
  · subst hij; simp [hu.1 i]
  · simp [hij, hu.2 i j hij]
theorem IsOrthonormalVecBasis.sum_mul_eq_ite [DecidableEq V] {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (i j : V) :
    (∑ v : V, u i v * u j v) = if i = j then 1 else 0 :=
  (isOrthonormalVecBasis_iff_ite u).mp hu i j
/-- The standard coordinate basis on a finite type `V` is an orthonormal vector basis. -/
theorem isOrthonormalVecBasis_stdVecBasis [DecidableEq V] :
    IsOrthonormalVecBasis (stdVecBasis V) := by
  rw [isOrthonormalVecBasis_iff_ite]; intro i j
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte, stdVecBasis_apply]
    exact Finset.sum_eq_zero fun v _ ↦ by
      by_cases hiv : i = v <;> [subst hiv; skip]
      exacts [by simp [Ne.symm hij], by simp [hiv]]
/-- Non-standard rational rotation basis `u₀ = (3/5, -4/5)`, `u₁ = (4/5, 3/5)` on `Fin 2`. -/
noncomputable def pythagoreanVecBasis (i v : Fin 2) : ℝ :=
  if i = 0 then (if v = 0 then 3 / 5 else -4 / 5) else (if v = 0 then 4 / 5 else 3 / 5)
theorem pythagoreanVecBasis_def (i v : Fin 2) : pythagoreanVecBasis i v =
    if i = 0 then (if v = 0 then 3 / 5 else -4 / 5) else (if v = 0 then 4 / 5 else 3 / 5) := by rfl
/-- `pythagoreanVecBasis` is a genuine non-standard orthonormal vector basis on `Fin 2`. -/
theorem isOrthonormalVecBasis_pythagoreanVecBasis :
    IsOrthonormalVecBasis pythagoreanVecBasis ∧ pythagoreanVecBasis ≠ stdVecBasis (Fin 2) := by
  refine ⟨(isOrthonormalVecBasis_iff_ite _).mpr fun i j ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [pythagoreanVecBasis_def, Fin.sum_univ_two] <;> norm_num
  · have h00 := congrFun (congrFun h 0) 0
    simp [pythagoreanVecBasis_def, stdVecBasis_apply] at h00; norm_num at h00
/-- On a nonempty finite type `V`, the zero family is not an orthonormal vector basis. -/
theorem not_isOrthonormalVecBasis_zero [Nonempty V] :
    ¬ IsOrthonormalVecBasis (0 : V → V → ℝ) := by
  obtain ⟨i₀⟩ := ‹Nonempty V›; intro h; have h1 := h.sum_mul_self i₀; simp at h1
/-- Column-orthonormality (`Uᵀ * U = 1`) deduced from row-orthonormality (`U * Uᵀ = 1`). -/
theorem IsOrthonormalVecBasis.sum_col_mul [DecidableEq V] {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (v w : V) :
    (∑ j : V, u j v * u j w) = if v = w then 1 else 0 := by
  let U : Matrix V V ℝ := Matrix.of u
  have hUU : U * Uᵀ = 1 := Matrix.ext fun i j ↦ by
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      hu.sum_mul_eq_ite i j]
  have hUtU : Uᵀ * U = 1 := mul_eq_one_comm.mp hUU
  simpa only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    using congrFun (congrFun hUtU v) w
/-- **Completeness**: every `x : V → ℝ` expands as `x = ∑ j, (∑ v, u j v * x v) • u j`. -/
theorem IsOrthonormalVecBasis.expand {u : V → V → ℝ} (hu : IsOrthonormalVecBasis u)
    (x : V → ℝ) : x = ∑ j : V, (∑ v : V, u j v * x v) • u j := by
  classical
  funext w; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc x w = ∑ v : V, x v * (if v = w then 1 else 0) := by simp
    _ = ∑ v : V, x v * (∑ j : V, u j v * u j w) :=
          Finset.sum_congr rfl fun v _ ↦ by rw [hu.sum_col_mul v w]
    _ = ∑ j : V, (∑ v : V, u j v * x v) * u j w := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- **Parseval's identity**: `∑ v, (x v) ^ 2 = ∑ j, (∑ v, u j v * x v) ^ 2`. -/
theorem IsOrthonormalVecBasis.parseval {u : V → V → ℝ} (hu : IsOrthonormalVecBasis u)
    (x : V → ℝ) : ∑ v : V, (x v) ^ 2 = ∑ j : V, (∑ v : V, u j v * x v) ^ 2 := by
  calc ∑ v : V, (x v) ^ 2
      = ∑ v : V, x v * (∑ j : V, (∑ w : V, u j w * x w) * u j v) :=
          Finset.sum_congr rfl fun v _ ↦ by
            have hexp := congrFun (hu.expand x) v
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hexp; rw [sq, ← hexp]
    _ = ∑ j : V, (∑ v : V, u j v * x v) ^ 2 := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ ↦ by ring
theorem IsOrthonormalVecBasis.ext_iff {u : V → V → ℝ} (hu : IsOrthonormalVecBasis u)
    {x y : V → ℝ} : x = y ↔ ∀ j : V, (∑ v : V, u j v * x v) = ∑ v : V, u j v * y v :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ by rw [hu.expand x, hu.expand y]; simp_rw [h]⟩
theorem IsOrthonormalVecBasis.eq_zero_iff {u : V → V → ℝ} (hu : IsOrthonormalVecBasis u)
    {x : V → ℝ} : x = 0 ↔ ∀ j : V, ∑ v : V, u j v * x v = 0 := by
  simpa using hu.ext_iff (x := x) (y := 0)
theorem IsOrthonormalVecBasis.vec_ne_zero {u : V → V → ℝ} (hu : IsOrthonormalVecBasis u)
    (j : V) : u j ≠ 0 := fun h0 ↦ by have hs := hu.sum_mul_self j; simp [h0] at hs
theorem IsOrthonormalVecBasis.sum_abs_pos {u : V → V → ℝ} (hu : IsOrthonormalVecBasis u)
    (j : V) : 0 < ∑ v : V, |u j v| := by
  by_contra hle; push Not at hle
  exact hu.vec_ne_zero j (funext fun v ↦ abs_eq_zero.mp (le_antisymm
    ((Finset.single_le_sum (fun w _ ↦ abs_nonneg (u j w)) (Finset.mem_univ v)).trans hle)
    (abs_nonneg _)))
theorem IsOrthonormalVecBasis.modal_sum_smul {u : V → V → ℝ} (hu : IsOrthonormalVecBasis u)
    (c : V → ℝ) (j : V) : (∑ v : V, u j v * (∑ l : V, c l • u l) v) = c j := by
  classical
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  have hterm (l : V) : (∑ v : V, u j v * (c l * u l v)) = c l * if j = l then 1 else 0 := by
    rw [← hu.sum_mul_eq_ite j l, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hterm]; simp
/-- **Kronecker product of orthonormal vector bases** on `V × W` (`main.tex:533–538, 788–791`). -/
theorem IsOrthonormalVecBasis.kronecker {u : V → V → ℝ} {w : W → W → ℝ}
    (hu : IsOrthonormalVecBasis u) (hw : IsOrthonormalVecBasis w) :
    IsOrthonormalVecBasis (fun p : V × W ↦ Hypermatrix.kroneckerVec (u p.1) (w p.2)) := by
  classical
  rw [isOrthonormalVecBasis_iff_ite]; rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  have hprod :
      (∑ q : V × W,
        Hypermatrix.kroneckerVec (u i₁) (w i₂) q * Hypermatrix.kroneckerVec (u j₁) (w j₂) q) =
      (∑ v : V, u i₁ v * u j₁ v) * (∑ z : W, w i₂ z * w j₂ z) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Hypermatrix.kroneckerVec_apply]; ring
  rw [hprod, hu.sum_mul_eq_ite i₁ j₁, hw.sum_mul_eq_ite i₂ j₂]
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [Prod.mk.injEq, h1, h2]
end OrthonormalVecBasis

section OdecoTensor
variable {k : ℕ} {V W : Type*} [Fintype V] [Fintype W]

/-- Orthogonally decomposable (`odeco`) order-`k` hypermatrix `∑ j : V, lam j • rankOne (u j)`. -/
def odecoTensor (lam : V → ℝ) (u : V → V → ℝ) : Hypermatrix k V ℝ :=
  ∑ j : V, lam j • rankOne (k := k) (u j)
theorem odecoTensor_def (lam : V → ℝ) (u : V → V → ℝ) :
    odecoTensor (k := k) lam u = ∑ j : V, lam j • rankOne (k := k) (u j) := by rfl
@[simp, grind =] theorem odecoTensor_apply (lam : V → ℝ) (u : V → V → ℝ) (m : Fin k → V) :
    odecoTensor (k := k) lam u m = ∑ j : V, lam j * ∏ i : Fin k, u j (m i) := by
  simp [odecoTensor_def]
theorem isSymmetric_odecoTensor (lam : V → ℝ) (u : V → V → ℝ) :
    (odecoTensor (k := k) lam u).IsSymmetric := fun σ m ↦ by
  simp only [odecoTensor_apply, Function.comp_apply]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (lam j * ·) (Equiv.prod_comp σ fun i ↦ u j (m i))
@[simp] theorem odecoTensor_zero_lam (u : V → V → ℝ) :
    odecoTensor (k := k) (0 : V → ℝ) u = 0 := by ext m; simp
theorem smul_odecoTensor (c : ℝ) (lam : V → ℝ) (u : V → V → ℝ) :
    c • odecoTensor (k := k) lam u = odecoTensor (k := k) (c • lam) u := by
  ext m; simp [Finset.mul_sum, mul_assoc]
private theorem contract_sum {ι : Type*} (s : Finset ι) (f : ι → Hypermatrix k V ℝ) (x : V → ℝ) :
    Hypermatrix.contract (∑ j ∈ s, f j) x = ∑ j ∈ s, Hypermatrix.contract (f j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih => rw [Finset.sum_insert hnot, contract_add, ih, Finset.sum_insert hnot]
/-- Contracting `odecoTensor lam u` (`1 ≤ k`) against `x` expands along the vectors `u j`. -/
theorem contract_odecoTensor (hk : 1 ≤ k) (lam : V → ℝ) (u : V → V → ℝ) (x : V → ℝ) :
    Hypermatrix.contract (odecoTensor (k := k) lam u) x =
      ∑ j : V, (lam j * (∑ v : V, u j v * x v) ^ (k - 1)) • u j := by
  rw [odecoTensor_def, contract_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [contract_smul_left, contract_rankOne hk, smul_smul]
/-- Homogeneous polynomial form `eval (odecoTensor lam u) x = ∑ j, lam j * (∑ v, u j v * x v) ^ k`.
-/
theorem eval_odecoTensor (lam : V → ℝ) (u : V → V → ℝ) (x : V → ℝ) :
    Hypermatrix.eval (odecoTensor (k := k) lam u) x =
      ∑ j : V, lam j * (∑ v : V, u j v * x v) ^ k := by
  rw [Hypermatrix.eval_def]; simp_rw [odecoTensor_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [show (∑ m : Fin k → V, (∏ i : Fin k, u j (m i)) * ∏ i : Fin k, x (m i)) =
    Hypermatrix.eval (rankOne (k := k) (u j)) x by rw [Hypermatrix.eval_def]; rfl, eval_rankOne]
/-- Projecting `contract (odecoTensor lam u) x` onto `u j` (`1 ≤ k`, orthonormal `u`). -/
theorem modal_contract_odecoTensor (hk : 1 ≤ k) {u : V → V → ℝ} (hu : IsOrthonormalVecBasis u)
    (lam : V → ℝ) (x : V → ℝ) (j : V) :
    (∑ v : V, u j v * Hypermatrix.contract (odecoTensor (k := k) lam u) x v) =
      lam j * (∑ v : V, u j v * x v) ^ (k - 1) := by
  rw [contract_odecoTensor hk, hu.modal_sum_smul]
/-- For `2 ≤ k` and orthonormal `u`, `contract (odecoTensor lam u) (u j) = lam j • u j`. -/
theorem IsOrthonormalVecBasis.contract_odecoTensor_self (hk : 2 ≤ k) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (lam : V → ℝ) (j : V) :
    Hypermatrix.contract (odecoTensor (k := k) lam u) (u j) = lam j • u j := by
  classical
  rw [contract_odecoTensor (by omega)]
  have hterm (l : V) :
      (lam l * (∑ v : V, u l v * u j v) ^ (k - 1)) • u l =
        if l = j then lam j • u j else 0 := by
    by_cases hlj : l = j
    · subst hlj; simp [hu.sum_mul_self l]
    · simp [hlj, hu.sum_mul_of_ne hlj, zero_pow (by omega : k - 1 ≠ 0)]
  simp_rw [hterm]; simp
/-- Each `(lam j, u j)` in an orthogonal decomposition (`2 ≤ k`) is a Z-eigenpair (`main.tex:787`).
-/
theorem IsOrthonormalVecBasis.isZEigenpair_odecoTensor (hk : 2 ≤ k) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (lam : V → ℝ) (j : V) :
    IsZEigenpair (odecoTensor (k := k) lam u) (lam j) (u j) :=
  (isZEigenpair_iff _ _ _).mpr ⟨hu.sum_sq j, hu.contract_odecoTensor_self hk lam j⟩
/-- For `k = 2`, each `(lam j, u j)` is also an H-eigenpair (`IsEigenvector`) of `odecoTensor`. -/
theorem IsOrthonormalVecBasis.isEigenvector_odecoTensor {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (lam : V → ℝ) (j : V) :
    (odecoTensor (k := 2) lam u).IsEigenvector (lam j) (u j) := by
  refine ⟨hu.vec_ne_zero j, ?_⟩
  rw [hu.contract_odecoTensor_self (by decide) lam j]; funext v; simp
/-- **Property 2.16 (Kronecker product of `odecoTensor`s)** (`main.tex:535–538`). -/
theorem kronecker_odecoTensor (lam : V → ℝ) (u : V → V → ℝ) (mu : W → ℝ) (w : W → W → ℝ) :
    Hypermatrix.kronecker (odecoTensor (k := k) lam u) (odecoTensor (k := k) mu w) =
      odecoTensor (k := k) (fun p : V × W ↦ lam p.1 * mu p.2)
        (fun p : V × W ↦ Hypermatrix.kroneckerVec (u p.1) (w p.2)) := by
  funext m
  simp only [Hypermatrix.kronecker_apply, odecoTensor_apply, Function.comp_apply,
    Hypermatrix.kroneckerVec_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.prod_mul_distrib]; ring

/-- An order-`k` real hypermatrix `T` on finite `V` is **orthogonally decomposable (`odeco`)** if
it admits an orthonormal vector basis `u` and real weights `lam` with `T = odecoTensor lam u`. -/
def IsOdeco (T : Hypermatrix k V ℝ) : Prop :=
  ∃ (lam : V → ℝ) (u : V → V → ℝ), IsOrthonormalVecBasis u ∧ T = odecoTensor (k := k) lam u
theorem isOdeco_def (T : Hypermatrix k V ℝ) : IsOdeco T =
    ∃ (lam : V → ℝ) (u : V → V → ℝ), IsOrthonormalVecBasis u ∧ T = odecoTensor (k := k) lam u := by
  rfl
@[simp, grind =] theorem isOdeco_iff (T : Hypermatrix k V ℝ) : IsOdeco T ↔
    ∃ (lam : V → ℝ) (u : V → V → ℝ), IsOrthonormalVecBasis u ∧ T = odecoTensor (k := k) lam u := by
  rfl
theorem isOdeco_zero : IsOdeco (0 : Hypermatrix k V ℝ) := by
  classical
  exact ⟨0, stdVecBasis V, isOrthonormalVecBasis_stdVecBasis, (odecoTensor_zero_lam _).symm⟩
theorem IsOdeco.isSymmetric {T : Hypermatrix k V ℝ} (hT : IsOdeco T) : T.IsSymmetric := by
  rcases hT with ⟨lam, u, -, rfl⟩; exact isSymmetric_odecoTensor lam u
theorem IsOdeco.smul (c : ℝ) {T : Hypermatrix k V ℝ} (hT : IsOdeco T) : IsOdeco (c • T) := by
  rcases hT with ⟨lam, u, hu, rfl⟩; exact ⟨c • lam, u, hu, smul_odecoTensor c lam u⟩
/-- **Property 2.16 (`IsOdeco` closure under Kronecker product)** (`main.tex:535–538`). -/
theorem IsOdeco.kronecker {A : Hypermatrix k V ℝ} {B : Hypermatrix k W ℝ}
    (hA : IsOdeco A) (hB : IsOdeco B) : IsOdeco (Hypermatrix.kronecker A B) := by
  rcases hA with ⟨lam, u, hu, rfl⟩; rcases hB with ⟨mu, w, hw, rfl⟩
  exact ⟨_, _, hu.kronecker hw, kronecker_odecoTensor lam u mu w⟩
/-- For `1 ≤ k`, `diagonalTensor k d = odecoTensor d (stdVecBasis V)`. -/
theorem diagonalTensor_eq_odecoTensor [DecidableEq V] (hk : 1 ≤ k) (d : V → ℝ) :
    Hypermatrix.diagonalTensor k d = odecoTensor (k := k) d (stdVecBasis V) := by
  have hk0 : 0 < k := hk
  funext m; rw [Hypermatrix.diagonalTensor_apply_of_pos hk0, odecoTensor_apply]
  by_cases hall : ∀ i : Fin k, m i = m ⟨0, hk0⟩
  · have hite : (if ∀ j : Fin k, m j = m ⟨0, hk0⟩ then d (m ⟨0, hk0⟩) else 0) =
        d (m ⟨0, hk0⟩) := by simp [hall]
    rw [hite]
    have hterm (j : V) : d j * (∏ i : Fin k, stdVecBasis V j (m i)) =
        if j = m ⟨0, hk0⟩ then d j else 0 := by
      by_cases hj : j = m ⟨0, hk0⟩
      · simp [hj, stdVecBasis_apply, hall]
      · simp only [hj, ↓reduceIte]
        exact mul_eq_zero_of_right (d j) (Finset.prod_eq_zero (Finset.mem_univ ⟨0, hk0⟩)
          (by simp [stdVecBasis_apply, hj]))
    simp_rw [hterm, Finset.sum_ite_eq']; simp
  · have hite : (if ∀ j : Fin k, m j = m ⟨0, hk0⟩ then d (m ⟨0, hk0⟩) else 0) = 0 := by simp [hall]
    rw [hite]; push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
    refine (Finset.sum_eq_zero fun j _ ↦ mul_eq_zero_of_right (d j) ?_).symm
    by_cases hj0 : j = m ⟨0, hk0⟩
    · exact Finset.prod_eq_zero (Finset.mem_univ i₀)
        (by simp [stdVecBasis_apply, hj0, Ne.symm hi₀])
    · exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hk0⟩) (by simp [stdVecBasis_apply, hj0])
/-- Every diagonal hypermatrix `diagonalTensor k d` is orthogonally decomposable (`IsOdeco`). -/
theorem isOdeco_diagonalTensor [DecidableEq V] (k : ℕ) (d : V → ℝ) :
    IsOdeco (Hypermatrix.diagonalTensor k d) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : Hypermatrix.diagonalTensor 0 d = 0 :=
      funext fun _ ↦ by simp [Hypermatrix.diagonalTensor_apply]
    rw [h0]; exact isOdeco_zero
  · exact ⟨d, stdVecBasis V, isOrthonormalVecBasis_stdVecBasis, diagonalTensor_eq_odecoTensor hk d⟩
end OdecoTensor

/-! ### Section 2: Unweighted `k ≥ 3` Hypergraph `odeco` Obstruction -/

section UnweightedOdecoObstruction
private theorem range_cons_cons_self {V : Type*} {r : ℕ} (v : V) (t : Fin r → V) :
    Set.range (Fin.cons v (Fin.cons v t)) = Set.range (Fin.cons v t) := by
  ext x; simp only [Set.mem_range, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ, or_self_left]
private theorem ncard_range_le_fin {V : Type*} {n : ℕ} (f : Fin n → V) :
    (Set.range f).ncard ≤ n := by
  classical
  have hsub : Set.range f = ↑(Finset.univ.image f) := by ext x; simp
  rw [hsub, Set.ncard_coe_finset]; exact Finset.card_image_le.trans (by simp)
/-- For any `k`-uniform hypergraph `H`, `H.adjTensor k = 0` iff `E(H) = ∅`. -/
theorem adjTensor_eq_zero_iff_edgeSet_eq_empty {V : Type*} {H : Hypergraph V} {k : ℕ}
    (hH : H.IsUniform k) : H.adjTensor k = 0 ↔ E(H) = ∅ := by
  refine ⟨fun h0 ↦ Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_, fun hemp ↦ ?_⟩
  · classical
    let _ : Fintype e := (hH.finite_of_mem he).fintype
    let φ : Fin k ≃ e := (Fintype.equivFinOfCardEq (by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hH.ncard_eq he])).symm
    let m : Fin k → V := fun l ↦ (φ l : V)
    have hrange : Set.range m = e := by
      ext x; simp only [m, Set.mem_range]
      exact ⟨fun ⟨l, hl⟩ ↦ hl ▸ (φ l).2, fun hx ↦ ⟨φ.symm ⟨x, hx⟩, by simp⟩⟩
    have hm := congrFun h0 m
    simp only [adjTensor_apply, hrange, he, ↓reduceIte, Pi.zero_apply] at hm
    exact one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hm
  · funext m; simp [adjTensor_apply, hemp]
/-- **Structural `odeco` obstruction for unweighted uniform hypergraphs (`3 ≤ k`,
`main.tex:660, 673, 782, 801`)**: `IsOdeco (H.adjTensor k)` holds iff `H.adjTensor k = 0`. -/
theorem isOdeco_adjTensor_iff_eq_zero {V : Type*} [Fintype V] {H : Hypergraph V} {k : ℕ}
    (hH : H.IsUniform k) (hk : 3 ≤ k) :
    IsOdeco (H.adjTensor k) ↔ H.adjTensor k = 0 := by
  refine ⟨?_, fun h0 ↦ h0 ▸ isOdeco_zero⟩
  rintro ⟨lam, u, hu, heq⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hdiag (v : V) (t : Fin (r + 1) → V) :
      H.adjTensor (r + 3) (Fin.cons v (Fin.cons v t)) = 0 := by
    classical
    have hnot : Set.range (Fin.cons v (Fin.cons v t) : Fin (r + 3) → V) ∉ E(H) := fun hmem ↦ by
      have hcard := hH.ncard_eq hmem
      rw [range_cons_cons_self] at hcard
      have hle := ncard_range_le_fin (Fin.cons v t); omega
    rw [adjTensor_apply, ite_eq_right_iff]; exact fun h ↦ absurd h hnot
  have hlam (i : V) : lam i = 0 := by
    classical
    have h0 : (∑ v : V, ∑ t : Fin (r + 1) → V,
        H.adjTensor (r + 3) (Fin.cons v (Fin.cons v t)) * ∏ l : Fin (r + 1), u i (t l)) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun t _ ↦ by rw [hdiag v t, zero_mul]
    rw [heq] at h0
    have hstep (v : V) (t : Fin (r + 1) → V) :
        odecoTensor (k := r + 3) lam u (Fin.cons v (Fin.cons v t)) *
          (∏ l : Fin (r + 1), u i (t l)) =
        ∑ j : V, lam j * (u j v * u j v) *
          ∏ l : Fin (r + 1), (u j (t l) * u i (t l)) := by
      rw [odecoTensor_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
      calc lam j * (u j v * (u j v * ∏ x, u j (t x))) * ∏ l, u i (t l)
          = lam j * (u j v * u j v) * ((∏ x, u j (t x)) * ∏ l, u i (t l)) := by ring
        _ = lam j * (u j v * u j v) * ∏ l, u j (t l) * u i (t l) := by rw [Finset.prod_mul_distrib]
    have hj (j : V) :
        (∑ v : V, ∑ t : Fin (r + 1) → V,
          lam j * (u j v * u j v) * ∏ l : Fin (r + 1), (u j (t l) * u i (t l))) =
        if j = i then lam i else 0 := by
      have hf : (∑ v : V, ∑ t : Fin (r + 1) → V,
          lam j * (u j v * u j v) * ∏ l : Fin (r + 1), (u j (t l) * u i (t l))) =
        lam j * (∑ v : V, u j v * u j v) *
          ∑ t : Fin (r + 1) → V, ∏ l : Fin (r + 1), (u j (t l) * u i (t l)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
      have hpow : (∑ t : Fin (r + 1) → V, ∏ l : Fin (r + 1), (u j (t l) * u i (t l))) =
          (∑ w : V, u j w * u i w) ^ (r + 1) := by
        simpa [Fintype.piFinset_univ] using
          (Fintype.prod_sum fun (_ : Fin (r + 1)) (w : V) ↦ u j w * u i w).symm
      rw [hf, hu.sum_mul_self j, mul_one, hpow, hu.sum_mul_eq_ite j i]
      by_cases hji : j = i <;> [subst hji; skip] <;> simp [*]
    simp_rw [hstep] at h0; rw [Finset.sum_comm] at h0
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin (r + 1) → V))
      (t := Finset.univ (α := V))] at h0
    rw [Finset.sum_comm] at h0; simp_rw [hj] at h0; simpa using h0
  rw [heq, show lam = 0 from funext hlam, odecoTensor_zero_lam]
/-- Equivalent edge-set form of the `odeco` obstruction for `k`-uniform hypergraphs (`3 ≤ k`). -/
theorem isOdeco_adjTensor_iff_edgeSet_eq_empty {V : Type*} [Fintype V]
    {H : Hypergraph V} {k : ℕ} (hH : H.IsUniform k) (hk : 3 ≤ k) :
    IsOdeco (H.adjTensor k) ↔ E(H) = ∅ :=
  (isOdeco_adjTensor_iff_eq_zero hH hk).trans (adjTensor_eq_zero_iff_edgeSet_eq_empty hH)
/-- Concrete `[Nontrivial]` negative witness: `singleEdgeCube 3` on `Fin 3` is not `odeco`. -/
theorem not_isOdeco_singleEdgeCube_three : ¬ IsOdeco ((singleEdgeCube 3).adjTensor 3) := by
  rw [isOdeco_adjTensor_iff_edgeSet_eq_empty (isUniform_singleEdgeCube 3) (by decide)]
  intro hemp; have hmem : (Set.univ : Set (Fin 3)) ∈ E(singleEdgeCube 3) := by simp
  rw [hemp] at hmem; exact hmem
end UnweightedOdecoObstruction

/-! ### Section 3: Continuous-Time Polynomial Dynamics, Modal Decoupling, and Closed-Form Flows -/

section ContDynDefs
variable {k : ℕ} {V : Type*} [Fintype V]

/-- Continuous-time homogeneous polynomial vector field `x ↦ T x^{k-1}` (`main.tex:648–652`). -/
def contDynRHS (T : Hypermatrix k V ℝ) (x : V → ℝ) : V → ℝ := Hypermatrix.contract T x
theorem contDynRHS_def (T : Hypermatrix k V ℝ) (x : V → ℝ) :
    contDynRHS T x = Hypermatrix.contract T x := by rfl
@[simp, grind =] theorem contDynRHS_apply (T : Hypermatrix k V ℝ) (x : V → ℝ) (i : V) :
    contDynRHS T x i = Hypermatrix.contract T x i := by rfl
@[simp] theorem contDynRHS_zero_right (hk : 2 ≤ k) (T : Hypermatrix k V ℝ) :
    contDynRHS T (0 : V → ℝ) = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  funext i; simp only [contDynRHS_apply, contract_apply_succ, Pi.zero_apply]
  exact Finset.sum_eq_zero fun m _ ↦ by simp
/-- Euclidean-space realization of `T x^{k-1}` on `EuclideanSpace ℝ V`. -/
noncomputable def contDynEuclideanRHS (T : Hypermatrix k V ℝ) (y : EuclideanSpace ℝ V) :
    EuclideanSpace ℝ V :=
  (EuclideanSpace.equiv V ℝ).symm (contDynRHS T (EuclideanSpace.equiv V ℝ y))
theorem contDynEuclideanRHS_def (T : Hypermatrix k V ℝ) (y : EuclideanSpace ℝ V) :
    contDynEuclideanRHS T y =
      (EuclideanSpace.equiv V ℝ).symm (contDynRHS T (EuclideanSpace.equiv V ℝ y)) := by rfl
theorem contDynEuclideanRHS_eq (T : Hypermatrix k V ℝ) :
    contDynEuclideanRHS T =
      fun y ↦ (EuclideanSpace.equiv V ℝ).symm (contDynRHS T (EuclideanSpace.equiv V ℝ y)) := by rfl
@[simp, grind =] theorem ofLp_contDynEuclideanRHS (T : Hypermatrix k V ℝ)
    (y : EuclideanSpace ℝ V) : (contDynEuclideanRHS T y).ofLp = contDynRHS T y.ofLp := by rfl
/-- Continuous-time polynomial vector field `x ↦ 𝒜(H) x^{k-1}` of `H` (`main.tex:645–653`). -/
noncomputable def hypergraphContRHS (k : ℕ) (H : Hypergraph V) (x : V → ℝ) : V → ℝ :=
  contDynRHS (H.adjTensor k) x
theorem hypergraphContRHS_def (k : ℕ) (H : Hypergraph V) (x : V → ℝ) :
    hypergraphContRHS k H x = contDynRHS (H.adjTensor k) x := by rfl
@[simp, grind =] theorem hypergraphContRHS_apply (k : ℕ) (H : Hypergraph V) (x : V → ℝ) (i : V) :
    hypergraphContRHS k H x i = Hypermatrix.contract (H.adjTensor k) x i := by rfl
/-- Smoothness (`C^∞`) of `contDynRHS T`. -/
theorem contDiff_contDynRHS {n : WithTop ℕ∞} (T : Hypermatrix k V ℝ) :
    ContDiff ℝ n (contDynRHS T) := by
  cases k with
  | zero =>
    have h0 : contDynRHS T = fun _ ↦ 0 := funext fun x ↦ by rw [contDynRHS_def]; simp
    rw [h0]; exact contDiff_const
  | succ _ =>
    refine contDiff_pi.mpr fun i ↦ ?_
    have hi : (fun x : V → ℝ ↦ contDynRHS T x i) =
        fun x : V → ℝ ↦ ∑ m, T (Fin.cons i m) * ∏ j, x (m j) := by
      funext x; rw [contDynRHS_apply, contract_apply_succ]
    rw [hi]; fun_prop
/-- Smoothness (`C^∞`) of `contDynEuclideanRHS T`. -/
theorem contDiff_contDynEuclideanRHS {n : WithTop ℕ∞} (T : Hypermatrix k V ℝ) :
    ContDiff ℝ n (contDynEuclideanRHS T) := by
  have heq : contDynEuclideanRHS T =
      (EuclideanSpace.equiv V ℝ).symm ∘ contDynRHS T ∘ (EuclideanSpace.equiv V ℝ) :=
    funext fun y ↦ contDynEuclideanRHS_def T y
  rw [heq]
  exact (EuclideanSpace.equiv V ℝ).symm.contDiff.comp
    ((contDiff_contDynRHS T).comp (EuclideanSpace.equiv V ℝ).contDiff)
/-- The polynomial vector field `contDynRHS T` is locally Lipschitz on `Set.univ`. -/
theorem locallyLipschitzOn_contDynRHS (T : Hypermatrix k V ℝ) :
    LocallyLipschitzOn Set.univ (contDynRHS T) := fun _ _ ↦
  let ⟨K, U, hU, hK⟩ := (contDiff_contDynRHS (n := 1) T).contDiffAt.exists_lipschitzOnWith
  ⟨K, U, nhdsWithin_le_nhds hU, hK⟩
/-- The Euclidean vector field `contDynEuclideanRHS T` is locally Lipschitz on `Set.univ`. -/
theorem locallyLipschitzOn_contDynEuclideanRHS (T : Hypermatrix k V ℝ) :
    LocallyLipschitzOn Set.univ (contDynEuclideanRHS T) := fun _ _ ↦
  let ⟨K, U, hU, hK⟩ := (contDiff_contDynEuclideanRHS (n := 1) T).contDiffAt.exists_lipschitzOnWith
  ⟨K, U, nhdsWithin_le_nhds hU, hK⟩
/-- Scalar homogeneous polynomial `z ↦ lam * z ^ (k - 1)` is locally Lipschitz on `Set.univ`. -/
theorem locallyLipschitzOn_scalarPoly (k : ℕ) (lam : ℝ) :
    LocallyLipschitzOn Set.univ (fun z : ℝ ↦ lam * z ^ (k - 1)) := fun _ _ ↦
  let ⟨K, U, hU, hK⟩ :=
    ((contDiff_const (c := lam)).mul (contDiff_id.pow (k - 1)) : ContDiff ℝ 1 _).contDiffAt
      |>.exists_lipschitzOnWith
  ⟨K, U, nhdsWithin_le_nhds hU, hK⟩
end ContDynDefs

section ModalDecoupling
variable {k : ℕ} {V : Type*} [Fintype V]

/-- **Modal ODE decoupling within `s`** (`1 ≤ k`, orthonormal `u`). -/
theorem hasDerivWithinAt_contDynRHS_odecoTensor_iff (hk : 1 ≤ k) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (lam : V → ℝ) {x : ℝ → V → ℝ} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt x (contDynRHS (odecoTensor (k := k) lam u) (x t)) s t ↔
      ∀ j : V, HasDerivWithinAt (fun τ ↦ ∑ v : V, u j v * x τ v)
        (lam j * (∑ v : V, u j v * x t v) ^ (k - 1)) s t := by
  rw [hasDerivWithinAt_pi]
  refine ⟨fun hx j ↦ ?_, fun hα v ↦ ?_⟩
  · have hsum : HasDerivWithinAt (fun τ ↦ ∑ v : V, u j v * x τ v)
        (∑ v : V, u j v * contDynRHS (odecoTensor (k := k) lam u) (x t) v) s t :=
      HasDerivWithinAt.fun_sum fun v _ ↦ (hx v).const_mul (u j v)
    rwa [contDynRHS_def, modal_contract_odecoTensor hk hu] at hsum
  · have hexp (τ : ℝ) : x τ v = ∑ j : V, (∑ w : V, u j w * x τ w) * u j v := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun (hu.expand (x τ)) v
    have hd : HasDerivWithinAt (fun τ ↦ ∑ j : V, (∑ w : V, u j w * x τ w) * u j v)
        (∑ j : V, (lam j * (∑ w : V, u j w * x t w) ^ (k - 1)) * u j v) s t :=
      HasDerivWithinAt.fun_sum fun j _ ↦ (hα j).mul_const (u j v)
    have hrhs : (∑ j : V, (lam j * (∑ w : V, u j w * x t w) ^ (k - 1)) * u j v) =
        contDynRHS (odecoTensor (k := k) lam u) (x t) v := by
      rw [contDynRHS_apply, contract_odecoTensor hk]
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hrhs]; exact hd.congr (fun τ _ ↦ hexp τ) (hexp t)
/-- **Modal ODE decoupling (`HasDerivAt`)**. -/
theorem hasDerivAt_contDynRHS_odecoTensor_iff (hk : 1 ≤ k) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (lam : V → ℝ) {x : ℝ → V → ℝ} {t : ℝ} :
    HasDerivAt x (contDynRHS (odecoTensor (k := k) lam u) (x t)) t ↔
      ∀ j : V, HasDerivAt (fun τ ↦ ∑ v : V, u j v * x τ v)
        (lam j * (∑ v : V, u j v * x t v) ^ (k - 1)) t := by
  simp_rw [← hasDerivWithinAt_univ]; exact hasDerivWithinAt_contDynRHS_odecoTensor_iff hk hu lam
theorem isForwardODESolIco_contDynRHS_odecoTensor_iff (hk : 1 ≤ k) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (lam : V → ℝ) (x₀ : V → ℝ) (T : ℝ) (x : ℝ → V → ℝ) :
    ODE.IsForwardODESolIco (contDynRHS (odecoTensor (k := k) lam u)) Set.univ x₀ T x ↔
      0 < T ∧ ∀ j : V, ODE.IsForwardODESolIco (fun z : ℝ ↦ lam j * z ^ (k - 1)) Set.univ
        (∑ v : V, u j v * x₀ v) T (fun τ ↦ ∑ v : V, u j v * x τ v) := by
  simp only [ODE.isForwardODESolIco_iff, mem_univ, implies_true, true_and,
    hasDerivWithinAt_contDynRHS_odecoTensor_iff hk hu lam, hu.ext_iff (x := x 0) (y := x₀)]
  exact ⟨fun ⟨hT, h0, hd⟩ ↦ ⟨hT, fun j ↦ ⟨hT, h0 j, fun t ht ↦ hd t ht j⟩⟩,
    fun ⟨hT, hall⟩ ↦ ⟨hT, fun j ↦ (hall j).2.1, fun t ht j ↦ (hall j).2.2 t ht⟩⟩
theorem isGlobalForwardODESol_contDynRHS_odecoTensor_iff (hk : 1 ≤ k) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (lam : V → ℝ) (x₀ : V → ℝ) (x : ℝ → V → ℝ) :
    ODE.IsGlobalForwardODESol (contDynRHS (odecoTensor (k := k) lam u)) Set.univ x₀ x ↔
      ∀ j : V, ODE.IsGlobalForwardODESol (fun z : ℝ ↦ lam j * z ^ (k - 1)) Set.univ
        (∑ v : V, u j v * x₀ v) (fun τ ↦ ∑ v : V, u j v * x τ v) := by
  simp only [ODE.isGlobalForwardODESol_iff, mem_univ, implies_true, true_and,
    hasDerivWithinAt_contDynRHS_odecoTensor_iff hk hu lam, hu.ext_iff (x := x 0) (y := x₀)]
  exact ⟨fun ⟨h0, hd⟩ j ↦ ⟨h0 j, fun t ht ↦ hd t ht j⟩,
    fun hall ↦ ⟨fun j ↦ (hall j).1, fun t ht j ↦ (hall j).2 t ht⟩⟩
end ModalDecoupling

section ScalarAndVectorFlow

/-- Exact closed-form scalar modal flow for `α' = lam * α^{k-1}`. -/
noncomputable def odecoScalarFlow (k : ℕ) (lam α₀ t : ℝ) : ℝ :=
  if k = 2 then α₀ * Real.exp (lam * t)
  else if 0 < 1 - ((k : ℝ) - 2) * lam * α₀ ^ (k - 2) * t then
    α₀ * (1 - ((k : ℝ) - 2) * lam * α₀ ^ (k - 2) * t) ^ (-(1 / ((k : ℝ) - 2)))
  else 0
theorem odecoScalarFlow_def (k : ℕ) (lam α₀ t : ℝ) : odecoScalarFlow k lam α₀ t =
    if k = 2 then α₀ * Real.exp (lam * t)
    else if 0 < 1 - ((k : ℝ) - 2) * lam * α₀ ^ (k - 2) * t then
      α₀ * (1 - ((k : ℝ) - 2) * lam * α₀ ^ (k - 2) * t) ^ (-(1 / ((k : ℝ) - 2)))
    else 0 := by rfl
@[simp, grind =] theorem odecoScalarFlow_two (lam α₀ t : ℝ) :
    odecoScalarFlow 2 lam α₀ t = α₀ * Real.exp (lam * t) := by simp [odecoScalarFlow_def]
theorem odecoScalarFlow_of_three_le_pos {k : ℕ} (hk : 3 ≤ k) {lam α₀ t : ℝ}
    (ht : 0 < 1 - ((k : ℝ) - 2) * lam * α₀ ^ (k - 2) * t) :
    odecoScalarFlow k lam α₀ t =
      α₀ * (1 - ((k : ℝ) - 2) * lam * α₀ ^ (k - 2) * t) ^ (-(1 / ((k : ℝ) - 2))) := by
  have hk2 : k ≠ 2 := by omega
  simp [odecoScalarFlow_def, hk2, ht]
theorem odecoScalarFlow_of_three_le_nonpos {k : ℕ} (hk : 3 ≤ k) {lam α₀ t : ℝ}
    (ht : 1 - ((k : ℝ) - 2) * lam * α₀ ^ (k - 2) * t ≤ 0) :
    odecoScalarFlow k lam α₀ t = 0 := by
  have hk2 : k ≠ 2 := by omega
  have hnot : ¬ (0 < 1 - ((k : ℝ) - 2) * lam * α₀ ^ (k - 2) * t) := not_lt.mpr ht
  simp [odecoScalarFlow_def, hk2, hnot]
@[simp, grind =] theorem odecoScalarFlow_zero_time (k : ℕ) (lam α₀ : ℝ) :
    odecoScalarFlow k lam α₀ 0 = α₀ := by
  by_cases hk : k = 2 <;> [subst hk; skip] <;> simp [odecoScalarFlow_def, *]
@[simp, grind =] theorem odecoScalarFlow_zero_init {k : ℕ} (hk : 2 ≤ k) (lam t : ℝ) :
    odecoScalarFlow k lam 0 t = 0 := by
  by_cases hk2 : k = 2
  · subst hk2; simp
  · simp [odecoScalarFlow_def, hk2, zero_pow (by omega : k - 2 ≠ 0)]
theorem hasDerivAt_odecoScalarFlow_two (lam α₀ t : ℝ) :
    HasDerivAt (odecoScalarFlow 2 lam α₀) (lam * (odecoScalarFlow 2 lam α₀ t) ^ 1) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ α₀ * Real.exp (lam * s))
      (α₀ * (Real.exp (lam * t) * lam)) t := by
    simpa [mul_comm] using (((hasDerivAt_id t).const_mul lam).exp).const_mul α₀
  have hev : odecoScalarFlow 2 lam α₀ =ᶠ[𝓝 t] fun s ↦ α₀ * Real.exp (lam * s) :=
    Eventually.of_forall fun s ↦ odecoScalarFlow_two lam α₀ s
  exact (hd.congr_of_eventuallyEq hev).congr_deriv (by simp [odecoScalarFlow_two]; ring)
/-- Exact derivative of `odecoScalarFlow k lam α₀` (`3 ≤ k`) on its positive-radicand horizon. -/
theorem hasDerivAt_odecoScalarFlow {k : ℕ} (hk : 3 ≤ k) (lam α₀ : ℝ) {t : ℝ}
    (ht : 0 < 1 - ((k : ℝ) - 2) * lam * α₀ ^ (k - 2) * t) :
    HasDerivAt (odecoScalarFlow k lam α₀) (lam * (odecoScalarFlow k lam α₀ t) ^ (k - 1)) t := by
  have hk2 : k ≠ 2 := by omega
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm_ne : (m : ℝ) + 1 ≠ 0 := hm_pos.ne'
  have hcast : ((m + 3 : ℕ) : ℝ) - 2 = (m : ℝ) + 1 := by push_cast; ring
  have hsub2 : m + 3 - 2 = m + 1 := by omega
  have hsub1 : m + 3 - 1 = m + 2 := by omega
  set c : ℝ := ((m : ℝ) + 1) * lam * α₀ ^ (m + 1)
  set g : ℝ → ℝ := fun s ↦ 1 - c * s
  have hgt : 0 < g t := by simpa only [g, c, hcast, hsub2] using ht
  set p : ℝ := -(1 / ((m : ℝ) + 1))
  have hg_cont : Continuous g := by fun_prop
  have hev : odecoScalarFlow (m + 3) lam α₀ =ᶠ[𝓝 t] fun s ↦ α₀ * (g s) ^ p := by
    filter_upwards [hg_cont.isOpen_preimage _ isOpen_Ioi |>.mem_nhds hgt] with s hs
    have hs' : 0 < 1 - ((m : ℝ) + 1) * lam * α₀ ^ (m + 1) * s := hs
    simp only [odecoScalarFlow_def, hk2, ↓reduceIte, hcast, hsub2, hs', p, g, c]
  have hg_d : HasDerivAt g (-c) t := by
    simpa only [g, zero_sub, mul_one] using
      ((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).const_mul c))
  have hrpow_d : HasDerivAt (fun s ↦ (g s) ^ p) (p * (g t) ^ (p - 1) * (-c)) t :=
    (Real.hasDerivAt_rpow_const (p := p) (Or.inl hgt.ne')).comp t hg_d
  refine ((hrpow_d.const_mul α₀).congr_of_eventuallyEq hev).congr_deriv ?_
  have hval : odecoScalarFlow (m + 3) lam α₀ t = α₀ * (g t) ^ p := hev.self_of_nhds
  have hrpow_pow : ((g t) ^ p) ^ (m + 2) = (g t) ^ (p - 1) := by
    rw [← Real.rpow_natCast ((g t) ^ p) (m + 2), ← Real.rpow_mul hgt.le]
    congr 1; dsimp [p]; push_cast; field_simp [hm_ne]; ring
  rw [hval, hsub1, mul_pow, hrpow_pow]; dsimp [p, c]
  have hpow_succ : α₀ * α₀ ^ (m + 1) = α₀ ^ (m + 2) := by rw [← pow_succ']
  calc α₀ * (-(1 / ((m : ℝ) + 1)) * g t ^ (-(1 / ((m : ℝ) + 1)) - 1) *
        -(((m : ℝ) + 1) * lam * α₀ ^ (m + 1)))
      = lam * (α₀ * α₀ ^ (m + 1)) * ((1 / ((m : ℝ) + 1)) * ((m : ℝ) + 1)) *
          g t ^ (-(1 / ((m : ℝ) + 1)) - 1) := by ring
    _ = lam * (α₀ ^ (m + 2) * g t ^ (-(1 / ((m : ℝ) + 1)) - 1)) := by
          rw [hpow_succ, one_div_mul_cancel hm_ne, mul_one, mul_assoc]

/-- Reconstructed vector trajectory `t ↦ ∑ j, odecoScalarFlow k (lam j) α₀_j t • u j`. -/
noncomputable def odecoContSol {V : Type*} [Fintype V] (k : ℕ) (lam : V → ℝ) (u : V → V → ℝ)
    (x₀ : V → ℝ) (t : ℝ) : V → ℝ :=
  ∑ j : V, odecoScalarFlow k (lam j) (∑ v : V, u j v * x₀ v) t • u j
theorem odecoContSol_def {V : Type*} [Fintype V] (k : ℕ) (lam : V → ℝ) (u : V → V → ℝ)
    (x₀ : V → ℝ) (t : ℝ) : odecoContSol k lam u x₀ t =
      ∑ j : V, odecoScalarFlow k (lam j) (∑ v : V, u j v * x₀ v) t • u j := by rfl
@[simp, grind =] theorem odecoContSol_apply {V : Type*} [Fintype V] (k : ℕ) (lam : V → ℝ)
    (u : V → V → ℝ) (x₀ : V → ℝ) (t : ℝ) (v : V) :
    odecoContSol k lam u x₀ t v =
      ∑ j : V, odecoScalarFlow k (lam j) (∑ w : V, u j w * x₀ w) t * u j v := by
  simp [odecoContSol_def]
theorem odecoContSol_zero_time {V : Type*} [Fintype V] (k : ℕ) (lam : V → ℝ)
    {u : V → V → ℝ} (hu : IsOrthonormalVecBasis u) (x₀ : V → ℝ) :
    odecoContSol k lam u x₀ 0 = x₀ := by
  simp only [odecoContSol_def, odecoScalarFlow_zero_time]; exact (hu.expand x₀).symm
theorem modal_odecoContSol {V : Type*} [Fintype V] (k : ℕ) (lam : V → ℝ) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (x₀ : V → ℝ) (t : ℝ) (j : V) :
    (∑ v : V, u j v * odecoContSol k lam u x₀ t v) =
      odecoScalarFlow k (lam j) (∑ v : V, u j v * x₀ v) t := by
  rw [odecoContSol_def]; exact hu.modal_sum_smul _ j
/-- Parseval identity for the reconstructed `odeco` trajectory `odecoContSol`. -/
theorem norm_odecoContSol_sq {V : Type*} [Fintype V] (k : ℕ) (lam : V → ℝ)
    {u : V → V → ℝ} (hu : IsOrthonormalVecBasis u) (x₀ : V → ℝ) (t : ℝ) :
    ∑ v : V, (odecoContSol k lam u x₀ t v) ^ 2 =
      ∑ j : V, (odecoScalarFlow k (lam j) (∑ v : V, u j v * x₀ v) t) ^ 2 := by
  rw [hu.parseval]; simp_rw [modal_odecoContSol k lam hu]

theorem norm_pi_sq_le_sum_sq {V : Type*} [Fintype V] (x : V → ℝ) :
    ‖x‖ ^ 2 ≤ ∑ v : V, (x v) ^ 2 := by
  have hle : ‖x‖ ≤ Real.sqrt (∑ v : V, (x v) ^ 2) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun v ↦ by
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun w ↦ (x w) ^ 2)
        (fun w _ ↦ sq_nonneg (x w)) (Finset.mem_univ v))
  exact (pow_le_pow_left₀ (norm_nonneg x) hle 2).trans_eq
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
theorem sum_sq_le_card_mul_norm_pi_sq {V : Type*} [Fintype V] (x : V → ℝ) :
    ∑ v : V, (x v) ^ 2 ≤ Fintype.card V * ‖x‖ ^ 2 := by
  calc ∑ v : V, (x v) ^ 2 ≤ ∑ _v : V, ‖x‖ ^ 2 := Finset.sum_le_sum fun v _ ↦ by
        have hv : |x v| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x v
        nlinarith [sq_abs (x v), abs_nonneg (x v), norm_nonneg x]
    _ = Fintype.card V * ‖x‖ ^ 2 := by simp
theorem abs_modal_le_sum_abs_mul_norm {V : Type*} [Fintype V] (u : V → ℝ) (x : V → ℝ) :
    |∑ v : V, u v * x v| ≤ (∑ v : V, |u v|) * ‖x‖ := by
  calc |∑ v : V, u v * x v| ≤ ∑ v : V, |u v * x v| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ v : V, |u v| * |x v| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ v : V, |u v| * ‖x‖ := Finset.sum_le_sum fun v _ ↦
          mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x v)
            (abs_nonneg _)
    _ = (∑ v : V, |u v|) * ‖x‖ := (Finset.sum_mul _ _ _).symm
end ScalarAndVectorFlow

end Papers.arxiv_2305_03875
