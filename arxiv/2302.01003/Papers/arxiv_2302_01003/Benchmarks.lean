module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruiwen Dong, "Termination of linear loops under commutative updates", arXiv:2302.01003 (v2),
https://arxiv.org/abs/2302.01003v2. Original paper copyright (c) 2023 Ruiwen Dong, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2302_01003.Defs
public import Papers.arxiv_2302_01003.Duality
public import Papers.arxiv_2302_01003.KernelModule
public import Papers.arxiv_2302_01003.PolySemiring
public import Papers.arxiv_2302_01003.Termination

/-!
# Concrete 2D Intended-Domain Benchmarks

Concrete non-degenerate 2D ($d = 2$) loop benchmarks instantiating `AreCommuting`, `AreInvertible`,
`IsSalientSet`, `ContainedInClosedHalfspace`, `kernelSubmodule`, and `vectorOrbit` from Ruiwen
Dong, *Termination of linear loops under commutative updates* (`arXiv:2302.01003v2`), under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2302_01003

open BigOperators PointedCone
open Matrix hiding ratToRealVec ratToRealVec_def ratToRealVec_apply

/-! ### Concrete Non-Degenerate 2D Intended-Domain Benchmarks ($d = 2$) -/

/-- **Benchmark 1 update matrices**: $A_0 = \mathrm{diag}(2, 1)$ and $A_1 = \mathrm{diag}(1, 3)$. -/
def benchmark1A : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ
  | 0 => Matrix.of ![![2, 0], ![0, 1]] | 1 => Matrix.of ![![1, 0], ![0, 3]]

/-- **Benchmark 1 constraint vectors**: $c_0 = (1, 0)$ and $c_1 = (0, 1)$. -/
def benchmark1C : Fin 2 → Fin 2 → ℚ | 0 => ![1, 0] | 1 => ![0, 1]

/-- The matrices in `benchmark1A` commute. -/
theorem benchmark1_areCommuting : AreCommuting benchmark1A := by
  rw [areCommuting_def]; intro i j; ext r s
  fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;> simp [benchmark1A,
    Matrix.mul_apply]

/-- The matrices in `benchmark1A` are invertible. -/
theorem benchmark1_areInvertible : AreInvertible benchmark1A := by
  rw [areInvertible_def]; intro j; rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    Matrix.det_fin_two]; fin_cases j <;> norm_num [benchmark1A]

/-- The constraint vectors in `benchmark1C` are non-zero. -/
theorem benchmark1_c_ne_zero : ∀ i : Fin 2, benchmark1C i ≠ 0 := by
  intro i h0; fin_cases i
  · exact one_ne_zero (α := ℚ) (by simpa [benchmark1C] using congr_fun h0 0)
  · exact one_ne_zero (α := ℚ) (by simpa [benchmark1C] using congr_fun h0 1)

private theorem benchmark1_matrixProd_nonneg (m : Fin 2 → ℕ) (i j : Fin 2) :
    0 ≤ matrixProd (fun l ↦ ratToRealMat (benchmark1A l)) m i j := by
  have hpow (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : ∀ r s, 0 ≤ M r s) (e : ℕ) :
      ∀ r s, 0 ≤ (M ^ e) r s := by
    induction e with
    | zero => intro r s; fin_cases r <;> fin_cases s <;> simp
    | succ e ih =>
      intro r s; rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (ih r t) (hM t s)
  have hgen (l r s : Fin 2) : 0 ≤ (ratToRealMat (benchmark1A l) ^ m l) r s :=
    hpow _ (fun a b ↦ by fin_cases l <;> fin_cases a <;> fin_cases b <;> norm_num [benchmark1A])
      (m l) r s
  rw [matrixProd_def, List.finRange_succ, List.finRange_succ, List.finRange_zero]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.mul_apply]
  exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (hgen 0 i t) (hgen 1 t j)

private theorem eq_zero_of_mem_of_neg_mem_benchmark1Cone {x : Fin 2 → ℝ}
    (hx : x ∈ polyhedralCone (fun i ↦ ratToRealVec (benchmark1C i)))
    (hnx : -x ∈ polyhedralCone (fun i ↦ ratToRealVec (benchmark1C i))) : x = 0 := by
  rw [mem_polyhedralCone] at hx hnx; ext l; fin_cases l
  · exact le_antisymm (by simpa [benchmark1C, dotProduct, Fin.sum_univ_two] using hnx 0)
      (by simpa [benchmark1C, dotProduct, Fin.sum_univ_two] using hx 0)
  · exact le_antisymm (by simpa [benchmark1C, dotProduct, Fin.sum_univ_two] using hnx 1)
      (by simpa [benchmark1C, dotProduct, Fin.sum_univ_two] using hx 1)

/-- **Benchmark 1 Non-Termination**: $v = (1, 1)$ stays in `polyhedralCone benchmark1C`. -/
theorem benchmark1_exists_nonzero_vectorOrbit_subset_polyhedralCone :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧
      vectorOrbit (fun j ↦ ratToRealMat (benchmark1A j)) v ⊆
        (polyhedralCone (fun i ↦ ratToRealVec (benchmark1C i)) : Set (Fin 2 → ℝ)) := by
  refine ⟨![1, 1], fun h0 ↦ one_ne_zero (α := ℝ) (by simpa using congr_fun h0 0), ?_⟩
  rintro w hw; rw [mem_vectorOrbit] at hw; obtain ⟨m, rfl⟩ := hw
  rw [SetLike.mem_coe, mem_polyhedralCone]; intro i
  have hcoord (l : Fin 2) :
      0 ≤ ((matrixProd (fun j ↦ ratToRealMat (benchmark1A j)) m).mulVec ![1, 1]) l := by
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one]
    exact add_nonneg (benchmark1_matrixProd_nonneg m l 0) (benchmark1_matrixProd_nonneg m l 1)
  fin_cases i <;> simpa [benchmark1C, dotProduct, Fin.sum_univ_two] using hcoord _

/-- **Benchmark 1 Salience**: the dual orbit of `benchmark1` is salient. -/
theorem benchmark1_isSalientSet_setOrbit_dualCone :
    IsSalientSet (setOrbit (fun j ↦ (ratToRealMat (benchmark1A j)).transpose)
      (dualCone (fun i ↦ ratToRealVec (benchmark1C i)) : Set (Fin 2 → ℝ))) := by
  let S := setOrbit (fun j ↦ (ratToRealMat (benchmark1A j)).transpose)
    (dualCone (fun i ↦ ratToRealVec (benchmark1C i)) : Set (Fin 2 → ℝ))
  let Q1 : PointedCone ℝ (Fin 2 → ℝ) := polyhedralCone (fun i ↦ ratToRealVec (benchmark1C i))
  have htr : (fun j ↦ (ratToRealMat (benchmark1A j)).transpose) =
      fun j ↦ ratToRealMat (benchmark1A j) := funext fun j ↦ by
    rw [← ratToRealMat_transpose]; congr 1
    ext r s; fin_cases j <;> fin_cases r <;> fin_cases s <;> rfl
  have hS_sub : S ⊆ (Q1 : Set (Fin 2 → ℝ)) := by
    rintro w hw; rw [mem_setOrbit] at hw; obtain ⟨m, x, hx, rfl⟩ := hw
    rw [htr, SetLike.mem_coe, mem_polyhedralCone]; obtain ⟨r, hr, rfl⟩ := mem_dualCone_iff.mp hx
    have hcoord (l : Fin 2) :
        0 ≤ ((matrixProd (fun j ↦ ratToRealMat (benchmark1A j)) m).mulVec
          (∑ i : Fin 2, r i • ratToRealVec (benchmark1C i))) l := by
      simp only [mulVec, dotProduct]; exact Finset.sum_nonneg fun s _ ↦ mul_nonneg
        (benchmark1_matrixProd_nonneg m l s) (by fin_cases s <;> simp [Fin.sum_univ_two,
          benchmark1C, hr 0, hr 1])
    intro i; fin_cases i <;> simpa [benchmark1C, dotProduct, Fin.sum_univ_two] using hcoord _
  have hle : coneHull S ≤ Q1 := by rw [coneHull_def]; exact Submodule.span_le.mpr hS_sub
  rw [isSalientSet_def, isSalientCone_def]
  exact fun x hx hne hnx ↦ hne (eq_zero_of_mem_of_neg_mem_benchmark1Cone (hle hx) (hle hnx))

/-- **Benchmark 2 update matrices**: $A_0 = -I_2$ and
$A_1 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def benchmark2A : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ
  | 0 => Matrix.of ![![-1, 0], ![0, -1]] | 1 => Matrix.of ![![0, 1], ![1, 0]]

/-- **Benchmark 2 constraint vectors**: $c_0 = (1, 0)$ and $c_1 = (0, 1)$. -/
def benchmark2C : Fin 2 → Fin 2 → ℚ := benchmark1C

/-- The matrices in `benchmark2A` commute. -/
theorem benchmark2_areCommuting : AreCommuting benchmark2A := by
  rw [areCommuting_def]; intro i j; ext r s
  fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;> simp [benchmark2A,
    Matrix.mul_apply]

/-- The matrices in `benchmark2A` are invertible. -/
theorem benchmark2_areInvertible : AreInvertible benchmark2A := by
  rw [areInvertible_def]; intro j; rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    Matrix.det_fin_two]; fin_cases j <;> norm_num [benchmark2A]

/-- The constraint vectors in `benchmark2C` are non-zero. -/
theorem benchmark2_c_ne_zero : ∀ i : Fin 2, benchmark2C i ≠ 0 := benchmark1_c_ne_zero

/-- **Benchmark 2 positive polynomial witness**: $(1 + X_0, 1 + X_0)$. -/
noncomputable def benchmark2F : Fin 2 → MvPolynomial (Fin 2) ℚ := fun _ ↦ 1 + MvPolynomial.X 0

/-- The real cast of `benchmark2F` lies in $(\mathbb{A}^{++})^2$. -/
theorem benchmark2F_isPosPolyTuple : IsPosPolyTuple (ratToRealPolyTuple benchmark2F) := fun _ ↦ by
  simp only [ratToRealPolyTuple_apply, benchmark2F, map_add, map_one, ratToRealPoly_X]
  exact IsPosPoly.one.add (IsPosPoly.X 0)

/-- `benchmark2F` belongs to `kernelSubmodule benchmark2_areCommuting benchmark2C`. -/
theorem benchmark2F_mem_kernelSubmodule :
    benchmark2F ∈ kernelSubmodule benchmark2_areCommuting benchmark2C := by
  rw [mem_kernelSubmodule, phiEval_def]
  have hA0 : evalMatrix (fun j ↦ (benchmark2A j).transpose)
      (1 + MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) = 0 := by
    rw [evalMatrix_add, evalMatrix_one, evalMatrix_X]
    ext r s; fin_cases r <;> fin_cases s <;> norm_num [benchmark2A]
  simp [benchmark2F, hA0]

/-- **Benchmark 2 Non-Salience**: the dual orbit of `benchmark2` is not salient. -/
theorem benchmark2_not_isSalientSet_setOrbit_dualCone :
    ¬ IsSalientSet (setOrbit (fun j ↦ (ratToRealMat (benchmark2A j)).transpose)
      (dualCone (fun i ↦ ratToRealVec (benchmark2C i)) : Set (Fin 2 → ℝ))) := by
  rw [not_isSalientSet_setOrbit_dualCone_rat_iff_exists_rat_kernelSubmodule
    benchmark2_areCommuting benchmark2_areInvertible benchmark2_c_ne_zero]
  exact ⟨benchmark2F, benchmark2F_mem_kernelSubmodule,
    benchmark2F_isPosPolyTuple.isNontrivialNonnegPolyTuple (by decide)⟩

/-- **Benchmark 2 Universal Termination**: no $v \ne 0$ keeps its orbit in
`polyhedralCone benchmark2C`. -/
theorem benchmark2_not_exists_nonzero_vectorOrbit_subset_polyhedralCone :
    ¬ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧
      vectorOrbit (fun j ↦ ratToRealMat (benchmark2A j)) v ⊆
        (polyhedralCone (fun i ↦ ratToRealVec (benchmark2C i)) : Set (Fin 2 → ℝ)) := by
  rintro ⟨v, hv_ne, hv_sub⟩
  have hA0_eq : (matrixProd (fun j ↦ ratToRealMat (benchmark2A j)) (Pi.single 0 1)).mulVec v =
    -v := by
    rw [matrixProd_single, pow_one]; ext l; fin_cases l <;> simp [benchmark2A, mulVec, dotProduct,
      Fin.sum_univ_two]
  exact hv_ne (eq_zero_of_mem_of_neg_mem_benchmark1Cone (hv_sub (self_mem_vectorOrbit _ v))
    (hA0_eq ▸ hv_sub (matrixProd_mulVec_mem_vectorOrbit _ v (Pi.single 0 1))))

/-- The conical hull of the dual orbit of `benchmark2` is $\top = \mathbb{R}^2$. -/
theorem benchmark2_coneHull_setOrbit_dualCone_eq_top :
    coneHull (setOrbit (fun j ↦ (ratToRealMat (benchmark2A j)).transpose)
      (dualCone (fun i ↦ ratToRealVec (benchmark2C i)) : Set (Fin 2 → ℝ))) = ⊤ := by
  have hnot_half : ¬ ContainedInClosedHalfspace (setOrbit
      (fun j ↦ (ratToRealMat (benchmark2A j)).transpose)
      (dualCone (fun i ↦ ratToRealVec (benchmark2C i)) : Set (Fin 2 → ℝ))) := by
    rw [← exists_nonzero_vectorOrbit_subset_polyhedralCone_iff benchmark2_areCommuting.ratToRealMat]
    exact benchmark2_not_exists_nonzero_vectorOrbit_subset_polyhedralCone
  rwa [containedInClosedHalfspace_iff_coneHull_ne_top (by decide), not_not] at hnot_half

/-- **Benchmark 3 update matrix**: $k = 1$, $A_0 = I_2 \in \mathbb{Q}^{2 \times 2}$. -/
def benchmark3A : Fin 1 → Matrix (Fin 2) (Fin 2) ℚ | 0 => 1

/-- **Benchmark 3 constraint vectors**: $c_0 = (1, 0)$ and $c_1 = (-1, 0)$. -/
def benchmark3C : Fin 2 → Fin 2 → ℚ | 0 => ![1, 0] | 1 => ![-1, 0]

/-- The matrix tuple `benchmark3A` is commuting. -/
theorem benchmark3_areCommuting : AreCommuting benchmark3A := by
  rw [areCommuting_def]; intro i j; fin_cases i; fin_cases j; rfl

/-- The matrix tuple `benchmark3A` is invertible. -/
theorem benchmark3_areInvertible : AreInvertible benchmark3A := by
  rw [areInvertible_def]; intro j; fin_cases j; exact isUnit_one

/-- The constraint vectors in `benchmark3C` are non-zero. -/
theorem benchmark3_c_ne_zero : ∀ i : Fin 2, benchmark3C i ≠ 0 := by
  intro i h0; fin_cases i <;>
    (have h : benchmark3C _ 0 = 0 := congr_fun h0 0; norm_num [benchmark3C] at h)

/-- **Benchmark 3 Non-Salience**: the dual orbit of `benchmark3` is not salient ($d=2 \to d'=1$). -/
theorem benchmark3_not_isSalientSet_setOrbit_dualCone :
    ¬ IsSalientSet (setOrbit (fun j ↦ (ratToRealMat (benchmark3A j)).transpose)
      (dualCone (fun i ↦ ratToRealVec (benchmark3C i)) : Set (Fin 2 → ℝ))) := by
  rw [not_isSalientSet_iff]
  let S := setOrbit (fun j ↦ (ratToRealMat (benchmark3A j)).transpose)
    (dualCone (fun i ↦ ratToRealVec (benchmark3C i)) : Set (Fin 2 → ℝ))
  have hnw : -ratToRealVec (benchmark3C 0) = ratToRealVec (benchmark3C 1) := by
    ext l; fin_cases l <;> norm_num [benchmark3C]
  exact ⟨_, fun h0 ↦ benchmark3_c_ne_zero 0 (ratToRealVec_eq_zero.mp h0),
    subset_coneHull S (subset_setOrbit _ _ (generator_mem_dualCone _ 0)),
    hnw ▸ subset_coneHull S (subset_setOrbit _ _ (generator_mem_dualCone _ 1))⟩

/-- **Benchmark 3 Halfspace Containment**: the dual orbit lies in $\mathcal{H}_{(0, 1)}$. -/
theorem benchmark3_containedInClosedHalfspace_setOrbit_dualCone :
    ContainedInClosedHalfspace (setOrbit (fun j ↦ (ratToRealMat (benchmark3A j)).transpose)
      (dualCone (fun i ↦ ratToRealVec (benchmark3C i)) : Set (Fin 2 → ℝ))) := by
  rw [containedInClosedHalfspace_def]
  refine ⟨![0, 1], fun h0 ↦ one_ne_zero (α := ℝ) (by simpa using congr_fun h0 1), ?_⟩
  rintro w hw; rw [mem_setOrbit] at hw; obtain ⟨m, x, hx, rfl⟩ := hw
  have hm1 : matrixProd (fun j ↦ (ratToRealMat (benchmark3A j)).transpose) m = 1 := by
    rw [matrixProd_eq_pow_of_eq_zero _ m 0 (fun i hi ↦ (hi (Fin.eq_zero i)).elim)]
    simp [benchmark3A]
  rw [hm1, Matrix.one_mulVec, mem_closedHalfspace]
  obtain ⟨r, _, rfl⟩ := mem_dualCone_iff.mp hx; simp [benchmark3C, dotProduct, Fin.sum_univ_two]

/-- **Benchmark 3 Non-Termination**: $v = (0, 1)$ stays in `polyhedralCone benchmark3C`. -/
theorem benchmark3_exists_nonzero_vectorOrbit_subset_polyhedralCone :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ vectorOrbit (fun j ↦ ratToRealMat (benchmark3A j)) v ⊆
      (polyhedralCone (fun i ↦ ratToRealVec (benchmark3C i)) : Set (Fin 2 → ℝ)) := by
  rw [exists_nonzero_vectorOrbit_subset_polyhedralCone_iff benchmark3_areCommuting.ratToRealMat]
  exact benchmark3_containedInClosedHalfspace_setOrbit_dualCone

end Papers.arxiv_2302_01003
