module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongying Lin, Lu Zheng, Bo Zhou, "Largest
   and Least H-Eigenvalues of Symmetric Tensors and Hypergraphs", arXiv:2306.14244,
   https://arxiv.org/abs/2306.14244. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.TDesign
public import PaperLib.Combinatorics.Hypergraph.EvenSpectralIndep
public import PaperLib.Combinatorics.Hypergraph.Linear
public import PaperLib.LinearAlgebra.NonnegativeTensor.WeakPerron

/-!
# Core Definitions and Carrier Bridges for Symmetric Tensors and Uniform Hypergraphs

Formalizes the definitions from Section 1 and Section 2 of Hongying Lin, Lu Zheng, and Bo Zhou,
*Largest and Least H-Eigenvalues of Symmetric Tensors and Hypergraphs* (`arXiv:2306.14244v1`),
stated directly on the canonical order-`k` tensor carrier `Hypermatrix k V ℝ`, the canonical
finite `k`-uniform hypergraph carrier `TauCeti.UniformHypergraph k V`, the set-based bridge
`Hypergraph V`, and combinatorial designs `Finset.IsTDesign`.

## Main declarations

- **Tensor definitions**: `lpNormSphere`, `IsZeroDiagonal`, `maxHEigenvalue`, `principalSubtensor`,
  `zeroOutside`, `extendByZero`, `restrictVec`, `rowSum`, `sliceSum`, `mixedSliceSum`,
  `interlacingRemainder`.
- **Uniform hypergraph definitions**: `adjTensor`, `hypergraphSpectralRadius`,
  `hypergraphMinHEigenvalue`, `edgeMonomial`, `induceSubtype`, `deleteVertices`, `deleteVertex`,
  `deleteEdges`, `deleteEdge`, `IsSteinerSystem`, `maxVertexDeletedSpectralRadius`,
  `IsLeastTensorEigenvector`, `IsLeastEigenvector`, `maxLeastEigenvectorCoord`, `IsOddBipartite`.
- **Structural bridges**: `eval_zeroOutside_eq_eval_principalSubtensor`,
  `contract_zeroOutside_notMem`, `contract_zeroOutside_mem_of_vanish`, `adjTensor_induceSubtype`,
  `adjTensor_deleteVertices`, `isZeroDiagonal_adjTensor`,
  `isWeaklyIrreducible_adjTensor_iff_isConnected`, `eval_adjTensor_eq`, `contract_adjTensor_eq`.

## Source correspondence

- `main.tex`:
  - Lines 74–117 (`\label{eq22-6-22}`): `IsZeroDiagonal`, `maxHEigenvalue`, `lpNormSphere`, and
    reused upstream `Hypermatrix.IsSymmetric`, `Hypermatrix.IsNonneg`, `Hypermatrix.contract`,
    `Hypermatrix.eval`, `Hypermatrix.IsEigenvector`, `Hypermatrix.IsHEigenvalue`,
    `Hypermatrix.minHEigenvalue`, `Hypermatrix.spectralRadius`.
  - Lines 120–125: reused upstream `Hypermatrix.IsWeaklyIrreducible`.
  - Lines 148–165: `adjTensor`, `hypergraphSpectralRadius`, `hypergraphMinHEigenvalue`.
  - Lines 184–202 (`\label{ST}`): `principalSubtensor`, `IsSteinerSystem`.
  - Lines 247–275: `edgeMonomial`, `deleteVertices`, `deleteVertex`, `deleteEdges`, `deleteEdge`,
    `zeroOutside`.
  - Line 693: `rowSum`.
  - Line 1077: `maxVertexDeletedSpectralRadius`.
  - Lines 1205–1206, 1447, 1471–1474: `IsLeastTensorEigenvector`, `IsLeastEigenvector`,
    `maxLeastEigenvectorCoord`, `IsOddBipartite`.
  - Note on line 262: `E(G) \setminus {e : e \cap V_1 = \emptyset}` is a typographical slip for
    retaining edges disjoint from `V_1`, i.e. `e \subseteq V(G) \setminus V_1`, modeled faithfully
    by `deleteVertices`.
-/

public section

namespace Papers.arxiv_2306_14244

open scoped Finset Hypergraph

/-! ### Section 1: Tensor definitions and API on `Hypermatrix k V ℝ` -/

section TensorDefs

variable {k : ℕ} {V : Type*}

/-- The `ℓ_k` unit sphere `{x : V → ℝ | ∑ i : V, |x i| ^ k = 1}` of unit real vectors. -/
def lpNormSphere (k : ℕ) (V : Type*) [Fintype V] : Set (V → ℝ) :=
  {x | ∑ i : V, |x i| ^ k = 1}

lemma lpNormSphere_def (k : ℕ) (V : Type*) [Fintype V] :
    lpNormSphere k V = {x | ∑ i : V, |x i| ^ k = 1} := by rfl

@[simp, grind =]
theorem mem_lpNormSphere_iff [Fintype V] {x : V → ℝ} :
    x ∈ lpNormSphere k V ↔ ∑ i : V, |x i| ^ k = 1 := by
  rw [lpNormSphere_def]; rfl

/-- For even `k`, `lpNormSphere k V` coincides with `Hypermatrix.lpUnitSphere k V`. -/
theorem lpNormSphere_eq_lpUnitSphere_of_even [Fintype V] (hk : Even k) :
    lpNormSphere k V = Hypermatrix.lpUnitSphere k V := by
  ext x
  simp [hk.pow_abs]

/-- Membership in `Hypermatrix.unitSphereNonneg k V` is equivalent to entrywise nonnegativity and
membership in `lpNormSphere k V`. -/
theorem mem_unitSphereNonneg_iff_nonneg_and_mem_lpNormSphere [Fintype V] {x : V → ℝ} :
    x ∈ Hypermatrix.unitSphereNonneg k V ↔ (∀ i : V, 0 ≤ x i) ∧ x ∈ lpNormSphere k V := by
  rw [Hypermatrix.mem_unitSphereNonneg, mem_lpNormSphere_iff]
  refine and_congr_right fun hx ↦ ?_
  have hcongr : ∑ i : V, x i ^ k = ∑ i : V, |x i| ^ k :=
    Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_nonneg (hx i)]
  rw [hcongr]

/-- Any vector in `lpNormSphere k V` (`1 ≤ k`) is nonzero. -/
theorem ne_zero_of_mem_lpNormSphere [Fintype V] (hk : 1 ≤ k) {x : V → ℝ}
    (hx : x ∈ lpNormSphere k V) : x ≠ 0 := by
  rintro rfl
  have h1 := mem_lpNormSphere_iff.mp hx
  simp only [Pi.zero_apply, abs_zero, zero_pow (by omega : k ≠ 0), Finset.sum_const_zero] at h1
  norm_num at h1

/-- A tensor `A : Hypermatrix k V ℝ` is *zero diagonal* if all diagonal entries `A (fun _ ↦ i)`
vanish. -/
def IsZeroDiagonal (A : Hypermatrix k V ℝ) : Prop :=
  ∀ i : V, A (fun _ ↦ i) = 0

lemma isZeroDiagonal_def (A : Hypermatrix k V ℝ) :
    IsZeroDiagonal A ↔ ∀ i : V, A (fun _ ↦ i) = 0 := by rfl

@[simp, grind =]
theorem isZeroDiagonal_iff (A : Hypermatrix k V ℝ) :
    IsZeroDiagonal A ↔ ∀ i : V, A (fun _ ↦ i) = 0 := by rfl

/-- The largest real H-eigenvalue `λ_max(A) = sSup A.hEigenvalueSet` of `A : Hypermatrix k V ℝ`. -/
noncomputable def maxHEigenvalue [Fintype V] (A : Hypermatrix k V ℝ) : ℝ :=
  sSup A.hEigenvalueSet

lemma maxHEigenvalue_def [Fintype V] (A : Hypermatrix k V ℝ) :
    maxHEigenvalue A = sSup A.hEigenvalueSet := by rfl

/-- The principal subtensor `A[I]` of `A : Hypermatrix k V ℝ` on a vertex finset `I : Finset V`,
viewed as a tensor `Hypermatrix k I ℝ` of order `k` and dimension `#I`. -/
def principalSubtensor (A : Hypermatrix k V ℝ) (I : Finset V) : Hypermatrix k I ℝ :=
  fun m ↦ A (fun j ↦ (m j : V))

lemma principalSubtensor_def (A : Hypermatrix k V ℝ) (I : Finset V) :
    principalSubtensor A I = fun m ↦ A (fun j ↦ (m j : V)) := by rfl

@[simp, grind =]
theorem principalSubtensor_apply (A : Hypermatrix k V ℝ) (I : Finset V) (m : Fin k → I) :
    principalSubtensor A I m = A (fun j ↦ (m j : V)) := by rfl

/-- Symmetry is preserved by taking principal subtensors. -/
theorem isSymmetric_principalSubtensor {A : Hypermatrix k V ℝ} (hA : A.IsSymmetric)
    (I : Finset V) : (principalSubtensor A I).IsSymmetric := by
  intro σ m
  rw [principalSubtensor_apply, principalSubtensor_apply]
  exact hA σ (fun j ↦ (m j : V))

/-- Entrywise nonnegativity is preserved by taking principal subtensors. -/
theorem isNonneg_principalSubtensor {A : Hypermatrix k V ℝ} (hA : A.IsNonneg) (I : Finset V) :
    (principalSubtensor A I).IsNonneg := by
  intro m
  rw [principalSubtensor_apply]
  exact hA (fun j ↦ (m j : V))

/-- Zero-diagonal property is preserved by taking principal subtensors. -/
theorem isZeroDiagonal_principalSubtensor {A : Hypermatrix k V ℝ} (hA : IsZeroDiagonal A)
    (I : Finset V) : IsZeroDiagonal (principalSubtensor A I) := by
  intro i
  rw [principalSubtensor_apply]
  exact hA i.1

/-- The zero-extended subtensor `A_I` on `V`, equal to `A m` when all coordinates of `m` lie in `I`
and `0` otherwise. -/
noncomputable def zeroOutside (A : Hypermatrix k V ℝ) (I : Finset V) : Hypermatrix k V ℝ :=
  fun m ↦ by classical exact if ∀ j : Fin k, m j ∈ I then A m else 0

lemma zeroOutside_def (A : Hypermatrix k V ℝ) (I : Finset V) :
    zeroOutside A I = fun m ↦ by classical exact if ∀ j : Fin k, m j ∈ I then A m else 0 := by rfl

@[simp, grind =]
theorem zeroOutside_apply [DecidableEq V] (A : Hypermatrix k V ℝ) (I : Finset V)
    (m : Fin k → V) :
    zeroOutside A I m = if ∀ j : Fin k, m j ∈ I then A m else 0 := by
  rw [zeroOutside_def]; congr!

/-- `zeroOutside A I` is symmetric whenever `A` is symmetric. -/
theorem isSymmetric_zeroOutside {A : Hypermatrix k V ℝ} (hA : A.IsSymmetric) (I : Finset V) :
    (zeroOutside A I).IsSymmetric := by
  classical
  intro σ m
  simp only [zeroOutside_apply, Function.comp_apply]
  have heqv : (∀ j : Fin k, m (σ j) ∈ I) ↔ ∀ j : Fin k, m j ∈ I :=
    ⟨fun h j ↦ by simpa using h (σ.symm j), fun h j ↦ h (σ j)⟩
  by_cases hI : ∀ j : Fin k, m j ∈ I
  · rw [ite_eq_left (heqv.mpr hI), ite_eq_left hI, hA σ m]
  · rw [ite_eq_right (mt heqv.mp hI), ite_eq_right hI]

/-- `zeroOutside A I` is nonnegative whenever `A` is nonnegative. -/
theorem isNonneg_zeroOutside {A : Hypermatrix k V ℝ} (hA : A.IsNonneg) (I : Finset V) :
    (zeroOutside A I).IsNonneg := by
  classical
  intro m; rw [zeroOutside_apply]; split_ifs
  exacts [hA m, le_rfl]

/-- `zeroOutside A I` is zero-diagonal whenever `A` is zero-diagonal. -/
theorem isZeroDiagonal_zeroOutside {A : Hypermatrix k V ℝ} (hA : IsZeroDiagonal A)
    (I : Finset V) : IsZeroDiagonal (zeroOutside A I) := by
  classical
  intro i; rw [zeroOutside_apply]; split_ifs
  exacts [hA i, rfl]

/-- Extend a vector `y : I → ℝ` on `I : Finset V` by zero outside `I` to `V → ℝ`. -/
noncomputable def extendByZero (I : Finset V) (y : I → ℝ) : V → ℝ :=
  fun v ↦ by classical exact if hv : v ∈ I then y ⟨v, hv⟩ else 0

lemma extendByZero_def (I : Finset V) (y : I → ℝ) :
    extendByZero I y = fun v ↦ by classical exact if hv : v ∈ I then y ⟨v, hv⟩ else 0 := by rfl

@[simp, grind =]
theorem extendByZero_mem (I : Finset V) (y : I → ℝ) (i : I) :
    extendByZero I y i.1 = y i := by
  classical simp [extendByZero_def, i.2]

@[simp, grind =]
theorem extendByZero_notMem (I : Finset V) (y : I → ℝ) {v : V} (hv : v ∉ I) :
    extendByZero I y v = 0 := by
  classical simp [extendByZero_def, hv]

/-- Restrict a vector `x : V → ℝ` to a finset subtype `I : Finset V`. -/
def restrictVec (I : Finset V) (x : V → ℝ) : I → ℝ :=
  fun i ↦ x i.1

lemma restrictVec_def (I : Finset V) (x : V → ℝ) :
    restrictVec I x = fun i ↦ x i.1 := by rfl

@[simp, grind =]
theorem restrictVec_apply (I : Finset V) (x : V → ℝ) (i : I) :
    restrictVec I x i = x i.1 := by rfl

@[simp]
theorem restrictVec_extendByZero (I : Finset V) (y : I → ℝ) :
    restrictVec I (extendByZero I y) = y :=
  funext fun i ↦ by simp

/-- Extending `y : I → ℝ` by zero preserves the sum of `k`-th powers (`1 ≤ k`). -/
theorem sum_pow_extendByZero [Fintype V] (hk : 1 ≤ k) (I : Finset V) (y : I → ℝ) :
    (∑ v : V, extendByZero I y v ^ k) = ∑ i : I, y i ^ k := by
  classical
  calc (∑ v : V, extendByZero I y v ^ k)
      = ∑ v ∈ I, extendByZero I y v ^ k :=
        (Finset.sum_subset (Finset.subset_univ I) fun v _ hv ↦ by
          rw [extendByZero_notMem I y hv, zero_pow (by omega : k ≠ 0)]).symm
    _ = ∑ i : I, extendByZero I y i.1 ^ k := (Finset.sum_coe_sort I _).symm
    _ = ∑ i : I, y i ^ k := Finset.sum_congr rfl fun i _ ↦ by rw [extendByZero_mem]

/-- Extending `y ∈ lpUnitSphere k I` (`1 ≤ k`) by zero yields a vector in `lpUnitSphere k V`. -/
theorem extendByZero_mem_lpUnitSphere [Fintype V] (hk : 1 ≤ k) {I : Finset V} {y : I → ℝ}
    (hy : y ∈ Hypermatrix.lpUnitSphere k I) : extendByZero I y ∈ Hypermatrix.lpUnitSphere k V := by
  rw [Hypermatrix.mem_lpUnitSphere_iff, sum_pow_extendByZero hk I y]
  exact Hypermatrix.mem_lpUnitSphere_iff.mp hy

/-- Extending `y ∈ unitSphereNonneg k I` (`1 ≤ k`) by zero yields a vector in
`unitSphereNonneg k V`. -/
theorem extendByZero_mem_unitSphereNonneg [Fintype V] (hk : 1 ≤ k) {I : Finset V} {y : I → ℝ}
    (hy : y ∈ Hypermatrix.unitSphereNonneg k I) :
    extendByZero I y ∈ Hypermatrix.unitSphereNonneg k V := by
  rcases Hypermatrix.mem_unitSphereNonneg.mp hy with ⟨hnn, hsum⟩
  rw [Hypermatrix.mem_unitSphereNonneg]
  refine ⟨fun v ↦ ?_, ?_⟩
  · by_cases hv : v ∈ I
    · rw [show v = (⟨v, hv⟩ : I).1 from rfl, extendByZero_mem]
      exact hnn ⟨v, hv⟩
    · rw [extendByZero_notMem I y hv]
  · rwa [sum_pow_extendByZero hk I y]

/-- Evaluating `zeroOutside A I` on `x` equals evaluating `principalSubtensor A I` on
`restrictVec I x`. -/
theorem eval_zeroOutside_eq_eval_principalSubtensor [Fintype V] (A : Hypermatrix k V ℝ)
    (I : Finset V) (x : V → ℝ) :
    (zeroOutside A I).eval x = (principalSubtensor A I).eval (restrictVec I x) := by
  classical
  rw [Hypermatrix.eval_def, Hypermatrix.eval_def]
  simp_rw [zeroOutside_apply, ite_mul, zero_mul, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun (m : Fin k → I) _ ↦ fun j ↦ (m j : V))
    (fun m _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ (m j).2⟩)
    (fun m₁ _ m₂ _ h ↦ funext fun j ↦ Subtype.ext (congrFun h j))
    (fun m hm ↦ ⟨fun j ↦ ⟨m j, (Finset.mem_filter.mp hm).2 j⟩, Finset.mem_univ _, rfl⟩)
    (fun m _ ↦ by rw [principalSubtensor_apply]; rfl)

/-- Evaluating `zeroOutside A I` on `extendByZero I y` equals evaluating `principalSubtensor A I`
on `y`. -/
theorem eval_zeroOutside_extendByZero [Fintype V] (A : Hypermatrix k V ℝ) (I : Finset V)
    (y : I → ℝ) :
    (zeroOutside A I).eval (extendByZero I y) = (principalSubtensor A I).eval y := by
  rw [eval_zeroOutside_eq_eval_principalSubtensor, restrictVec_extendByZero]

/-- Evaluating `A - zeroOutside A I` on `extendByZero I y` vanishes identically. -/
theorem eval_sub_zeroOutside_extendByZero [Fintype V] (A : Hypermatrix k V ℝ) (I : Finset V)
    (y : I → ℝ) :
    (A - zeroOutside A I).eval (extendByZero I y) = 0 := by
  classical
  rw [Hypermatrix.eval_def]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  simp only [Pi.sub_apply, zeroOutside_apply]
  by_cases hall : ∀ j : Fin k, m j ∈ I
  · simp [hall]
  · push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    have hprod : (∏ j : Fin k, extendByZero I y (m j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (extendByZero_notMem I y hj₀)
    rw [hprod, mul_zero]

/-- Contracting `zeroOutside A I` (`1 ≤ k`) at any vertex `v ∉ I` yields `0`. -/
theorem contract_zeroOutside_notMem [Fintype V] (hk : 1 ≤ k) (A : Hypermatrix k V ℝ)
    (I : Finset V) (x : V → ℝ) {v : V} (hv : v ∉ I) :
    (zeroOutside A I).contract x v = 0 := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Hypermatrix.contract_apply_succ]
  refine Finset.sum_eq_zero fun idx _ ↦ ?_
  have hnot : ¬ ∀ j : Fin (m + 1), (Fin.cons v idx : Fin (m + 1) → V) j ∈ I :=
    fun hall ↦ hv (by simpa using hall 0)
  rw [zeroOutside_apply, ite_eq_right hnot, zero_mul]

/-- Contracting `zeroOutside A I` (`1 ≤ k`) at `i ∈ I` equals contracting `principalSubtensor A I`
with `restrictVec I x` at `i`. -/
theorem contract_zeroOutside_mem_of_vanish [Fintype V] (hk : 1 ≤ k) (A : Hypermatrix k V ℝ)
    (I : Finset V) (x : V → ℝ) (i : I) :
    (zeroOutside A I).contract x i.1 = (principalSubtensor A I).contract (restrictVec I x) i := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Hypermatrix.contract_apply_succ, Hypermatrix.contract_apply_succ]
  have hterm : ∀ idx : Fin m → V,
      zeroOutside A I (Fin.cons i.1 idx) * (∏ j : Fin m, x (idx j)) =
        if ∀ j : Fin m, idx j ∈ I then A (Fin.cons i.1 idx) * ∏ j : Fin m, x (idx j) else 0 :=
    fun idx ↦ by
      rw [zeroOutside_apply]
      have heqv : (∀ j : Fin (m + 1), (Fin.cons i.1 idx : Fin (m + 1) → V) j ∈ I) ↔
          ∀ j : Fin m, idx j ∈ I := by
        rw [Fin.forall_fin_succ]; simp [i.2]
      by_cases hall : ∀ j : Fin m, idx j ∈ I
      · rw [ite_eq_left (heqv.mpr hall), ite_eq_left hall]
      · rw [ite_eq_right (mt heqv.mp hall), ite_eq_right hall, zero_mul]
  simp_rw [hterm, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun (idx' : Fin m → I) _ ↦ fun j ↦ (idx' j : V))
    (fun idx' _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ (idx' j).2⟩)
    (fun idx₁ _ idx₂ _ h ↦ funext fun j ↦ Subtype.ext (congrFun h j))
    (fun idx hidx ↦ ⟨fun j ↦ ⟨idx j, (Finset.mem_filter.mp hidx).2 j⟩, Finset.mem_univ _, rfl⟩)
    (fun idx' _ ↦ ?_)
  have hcons : (fun j : Fin (m + 1) ↦ ((@Fin.cons m (fun _ ↦ I) i idx' j : I) : V)) =
      Fin.cons i.1 (fun j ↦ (idx' j : V)) := by
    funext j
    refine Fin.cases ?_ (fun _ ↦ ?_) j <;> rfl
  rw [principalSubtensor_apply, hcons]
  rfl

/-- The `i`-th row sum `R_i(A) = ∑_{i_2, …, i_k} A(i, i_2, …, i_k)` of `A` (`0` when `k = 0`). -/
def rowSum [Fintype V] (A : Hypermatrix k V ℝ) (i : V) : ℝ :=
  Hypermatrix.contract A 1 i

lemma rowSum_def [Fintype V] (A : Hypermatrix k V ℝ) (i : V) :
    rowSum A i = Hypermatrix.contract A 1 i := by rfl

@[simp, grind =]
theorem rowSum_apply_succ [Fintype V] {m : ℕ} (A : Hypermatrix (m + 1) V ℝ) (i : V) :
    rowSum A i = ∑ idx : Fin m → V, A (Fin.cons i idx) := by
  simp [rowSum_def]

/-- Homogeneous partial sum over tuples whose first `t` entries lie outside `I` and remaining
entries vary over `V`. -/
noncomputable def sliceSum [Fintype V] (A : Hypermatrix k V ℝ) (I : Finset V) (t : ℕ)
    (x : V → ℝ) : ℝ :=
  by classical exact
    ∑ idx : Fin k → V,
      if ∀ r : Fin k, r.1 < t → idx r ∉ I then A idx * ∏ j : Fin k, x (idx j) else 0

lemma sliceSum_def [Fintype V] (A : Hypermatrix k V ℝ) (I : Finset V) (t : ℕ) (x : V → ℝ) :
    sliceSum A I t x =
      by classical exact
        ∑ idx : Fin k → V,
          if ∀ r : Fin k, r.1 < t → idx r ∉ I then A idx * ∏ j : Fin k, x (idx j) else 0 := by rfl

@[simp, grind =]
theorem sliceSum_apply [Fintype V] [DecidableEq V] (A : Hypermatrix k V ℝ) (I : Finset V) (t : ℕ)
    (x : V → ℝ) :
    sliceSum A I t x =
      ∑ idx : Fin k → V,
        if ∀ r : Fin k, r.1 < t → idx r ∉ I then A idx * ∏ j : Fin k, x (idx j) else 0 := by
  rw [sliceSum_def]; congr!

/-- Homogeneous partial sum over tuples whose first `s` entries lie outside `I`, next `m` entries
lie in `I`, and remaining entries vary over `V`. -/
noncomputable def mixedSliceSum [Fintype V] (A : Hypermatrix k V ℝ) (I : Finset V) (s m : ℕ)
    (x : V → ℝ) : ℝ :=
  by classical exact
    ∑ idx : Fin k → V,
      if (∀ r : Fin k, r.1 < s → idx r ∉ I) ∧ (∀ r : Fin k, s ≤ r.1 → r.1 < s + m → idx r ∈ I)
      then (A idx * ∏ j : Fin k, x (idx j)) else 0

lemma mixedSliceSum_def [Fintype V] (A : Hypermatrix k V ℝ) (I : Finset V) (s m : ℕ)
    (x : V → ℝ) :
    mixedSliceSum A I s m x =
      by classical exact
        ∑ idx : Fin k → V,
          if (∀ r : Fin k, r.1 < s → idx r ∉ I) ∧
              (∀ r : Fin k, s ≤ r.1 → r.1 < s + m → idx r ∈ I)
          then (A idx * ∏ j : Fin k, x (idx j)) else 0 := by rfl

@[simp, grind =]
theorem mixedSliceSum_apply [Fintype V] [DecidableEq V] (A : Hypermatrix k V ℝ) (I : Finset V)
    (s m : ℕ) (x : V → ℝ) :
    mixedSliceSum A I s m x =
      ∑ idx : Fin k → V,
        if (∀ r : Fin k, r.1 < s → idx r ∉ I) ∧ (∀ r : Fin k, s ≤ r.1 → r.1 < s + m → idx r ∈ I)
        then (A idx * ∏ j : Fin k, x (idx j)) else 0 := by
  rw [mixedSliceSum_def]; congr!

@[simp]
theorem mixedSliceSum_zero_right [Fintype V] (A : Hypermatrix k V ℝ) (I : Finset V) (s : ℕ)
    (x : V → ℝ) :
    mixedSliceSum A I s 0 x = sliceSum A I s x := by
  classical
  rw [mixedSliceSum_apply, sliceSum_apply]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have hvac : ∀ r : Fin k, s ≤ r.1 → r.1 < s + 0 → idx r ∈ I :=
    fun _ _ h2 ↦ absurd h2 (by omega)
  have hiff : ((∀ r : Fin k, r.1 < s → idx r ∉ I) ∧
      ∀ r : Fin k, s ≤ r.1 → r.1 < s + 0 → idx r ∈ I) ↔
      (∀ r : Fin k, r.1 < s → idx r ∉ I) := and_iff_left hvac
  by_cases h : ∀ r : Fin k, r.1 < s → idx r ∉ I
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

@[simp]
theorem sliceSum_zero [Fintype V] (A : Hypermatrix k V ℝ) (I : Finset V) (x : V → ℝ) :
    sliceSum A I 0 x = A.eval x := by
  classical
  rw [sliceSum_apply, Hypermatrix.eval_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- The alternating binomial remainder term
`∑_{j = 1}^{k - 1} (-1)^j (k.choose (j + 1)) sliceSum A I (j + 1) x` appearing in the interlacing
inequalities for `A[I]`. -/
noncomputable def interlacingRemainder [Fintype V] (A : Hypermatrix k V ℝ) (I : Finset V)
    (x : V → ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (k - 1),
    (-1 : ℝ) ^ j * (k.choose (j + 1) : ℝ) * sliceSum A I (j + 1) x

lemma interlacingRemainder_def [Fintype V] (A : Hypermatrix k V ℝ) (I : Finset V) (x : V → ℝ) :
    interlacingRemainder A I x =
      ∑ j ∈ Finset.Icc 1 (k - 1),
        (-1 : ℝ) ^ j * (k.choose (j + 1) : ℝ) * sliceSum A I (j + 1) x := by rfl

end TensorDefs

/-! ### Section 2: Uniform hypergraph definitions and bridges on `TauCeti.UniformHypergraph` -/

section HypergraphDefs

variable {k : ℕ} {V : Type*}

/-- The Cooper–Dutle order-`k` adjacency tensor `𝒜(G)` of a `k`-uniform hypergraph `G`. -/
noncomputable def adjTensor (G : TauCeti.UniformHypergraph k V) : Hypermatrix k V ℝ :=
  G.toHypergraph.adjTensor k

lemma adjTensor_def (G : TauCeti.UniformHypergraph k V) :
    adjTensor G = G.toHypergraph.adjTensor k := by rfl

@[simp, grind =]
theorem adjTensor_apply (G : TauCeti.UniformHypergraph k V) (m : Fin k → V) :
    adjTensor G m =
      by classical exact
        if Set.range m ∈ E(G.toHypergraph) then 1 / ((k - 1).factorial : ℝ) else 0 := by
  rw [adjTensor_def, Hypergraph.adjTensor_apply]

/-- The adjacency tensor of any `k`-uniform hypergraph is symmetric. -/
theorem isSymmetric_adjTensor (G : TauCeti.UniformHypergraph k V) : (adjTensor G).IsSymmetric :=
  G.toHypergraph.isSymmetric_adjTensor k

/-- The adjacency tensor of any `k`-uniform hypergraph is entrywise nonnegative. -/
theorem isNonneg_adjTensor (G : TauCeti.UniformHypergraph k V) : (adjTensor G).IsNonneg :=
  G.toHypergraph.isNonneg_adjTensor k

/-- For `2 ≤ k`, the adjacency tensor of any `k`-uniform hypergraph is zero-diagonal. -/
theorem isZeroDiagonal_adjTensor (hk : 2 ≤ k) (G : TauCeti.UniformHypergraph k V) :
    IsZeroDiagonal (adjTensor G) := by
  classical
  intro i
  rw [adjTensor_apply, ite_eq_right_iff]
  intro hmem
  have hcard := G.isUniform_toHypergraph.ncard_eq hmem
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hrange : Set.range (fun _ : Fin k ↦ i) = {i} := Set.range_const
  rw [hrange, Set.ncard_singleton] at hcard
  omega

/-- The spectral radius `ρ(G) = ρ(𝒜(G))` of a `k`-uniform hypergraph `G`. -/
noncomputable def hypergraphSpectralRadius [Fintype V] (G : TauCeti.UniformHypergraph k V) : ℝ :=
  G.toHypergraph.spectralRadius k

lemma hypergraphSpectralRadius_def [Fintype V] (G : TauCeti.UniformHypergraph k V) :
    hypergraphSpectralRadius G = G.toHypergraph.spectralRadius k := by rfl

@[simp]
theorem hypergraphSpectralRadius_eq_adjTensor [Fintype V] (G : TauCeti.UniformHypergraph k V) :
    hypergraphSpectralRadius G = (adjTensor G).spectralRadius := by rfl

/-- The spectral radius `ρ(G)` of a `k`-uniform hypergraph is nonnegative. -/
theorem hypergraphSpectralRadius_nonneg [Fintype V] (G : TauCeti.UniformHypergraph k V) :
    0 ≤ hypergraphSpectralRadius G :=
  G.toHypergraph.spectralRadius_nonneg k

/-- The least H-eigenvalue `λ(G) = λ_min(𝒜(G))` of a `k`-uniform hypergraph `G`. -/
noncomputable def hypergraphMinHEigenvalue [Fintype V] (G : TauCeti.UniformHypergraph k V) : ℝ :=
  G.toHypergraph.minHEigenvalue k

lemma hypergraphMinHEigenvalue_def [Fintype V] (G : TauCeti.UniformHypergraph k V) :
    hypergraphMinHEigenvalue G = G.toHypergraph.minHEigenvalue k := by rfl

@[simp]
theorem hypergraphMinHEigenvalue_eq_adjTensor [Fintype V] (G : TauCeti.UniformHypergraph k V) :
    hypergraphMinHEigenvalue G = (adjTensor G).minHEigenvalue := by rfl

/-- The vertex-subset product monomial `x^U = ∏_{w ∈ U} x_w`. -/
def edgeMonomial (x : V → ℝ) (U : Finset V) : ℝ :=
  ∏ w ∈ U, x w

lemma edgeMonomial_def (x : V → ℝ) (U : Finset V) :
    edgeMonomial x U = ∏ w ∈ U, x w := by rfl

@[simp, grind =]
theorem edgeMonomial_apply (x : V → ℝ) (U : Finset V) :
    edgeMonomial x U = ∏ w ∈ U, x w := by rfl

/-- For `[Fintype V]`, `G.toHypergraph.edgeFinset` equals `G.edges`. -/
@[simp]
theorem edgeFinset_toHypergraph [Fintype V] (G : TauCeti.UniformHypergraph k V) :
    G.toHypergraph.edgeFinset = G.edges := by
  ext e
  rw [Hypergraph.mem_edgeFinset, TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet]

/-- For `[Fintype V]` and `[DecidableEq V]`, `G.toHypergraph.incEdgeFinset u` equals
`G.incEdges u`. -/
@[simp]
theorem incEdgeFinset_toHypergraph [Fintype V] [DecidableEq V]
    (G : TauCeti.UniformHypergraph k V) (u : V) :
    G.toHypergraph.incEdgeFinset u = G.incEdges u := by
  ext e
  rw [Hypergraph.mem_incEdgeFinset, TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet,
    TauCeti.UniformHypergraph.mem_incEdges_iff]

/-- Homogeneous form identity `𝒜(G) x^k = k ∑_{e ∈ E(G)} x^e` (`1 ≤ k`). -/
theorem eval_adjTensor_eq [Fintype V] (hk : 1 ≤ k) (G : TauCeti.UniformHypergraph k V)
    (x : V → ℝ) :
    (adjTensor G).eval x = (k : ℝ) * ∑ e ∈ G.edges, edgeMonomial x e := by
  rw [adjTensor_def, G.toHypergraph.eval_adjTensor hk G.isUniform_toHypergraph x,
    edgeFinset_toHypergraph]
  rfl

/-- Contraction entry identity `(𝒜(G) x^{k-1})_u = ∑_{e ∈ E_u(G)} x^{e \ {u}}` (`1 ≤ k`). -/
theorem contract_adjTensor_eq [Fintype V] [DecidableEq V] (hk : 1 ≤ k)
    (G : TauCeti.UniformHypergraph k V) (x : V → ℝ) (u : V) :
    (adjTensor G).contract x u = ∑ e ∈ G.incEdges u, edgeMonomial x (e.erase u) := by
  have h := G.toHypergraph.contract_adjTensor_apply hk G.isUniform_toHypergraph x u
  rw [← adjTensor_def, incEdgeFinset_toHypergraph] at h
  refine h.trans (Finset.sum_congr rfl fun e _ ↦ ?_)
  rw [edgeMonomial_def]
  congr!

/-- Pearson–Zhang connectivity bridge: for `2 ≤ k` on a nonempty vertex type `V`, `G` is connected
(`G.toHypergraph.IsConnected`) if and only if `adjTensor G` is weakly irreducible. -/
theorem isWeaklyIrreducible_adjTensor_iff_isConnected [Nonempty V] (hk : 2 ≤ k)
    (G : TauCeti.UniformHypergraph k V) :
    (adjTensor G).IsWeaklyIrreducible ↔ G.toHypergraph.IsConnected := by
  rw [adjTensor_def, Hypermatrix.isWeaklyIrreducible_iff,
    G.toHypergraph.isConnected_iff_forall_cut_adjTensor_pos hk
      G.toHypergraph_vertexSet G.isUniform_toHypergraph]
  refine forall₃_congr fun I _ _ ↦ exists_congr fun m ↦ and_congr_right fun _ ↦ ?_
  exact and_congr_left fun _ ↦ ⟨fun ⟨_, hm⟩ ↦ hm, fun hm ↦ ⟨by omega, hm⟩⟩

/-- Induced `k`-uniform subhypergraph `G[S]` viewed directly on the subtype `↥S` (`S : Finset V`).
-/
def induceSubtype [DecidableEq V] (G : TauCeti.UniformHypergraph k V) (S : Finset V) :
    TauCeti.UniformHypergraph k S where
  edges := (Finset.univ : Finset S).powersetCard k |>.filter fun e ↦
    e.map (Function.Embedding.subtype _) ∈ G.edges
  edge_card _ he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

lemma induceSubtype_def [DecidableEq V] (G : TauCeti.UniformHypergraph k V) (S : Finset V) :
    induceSubtype G S =
      ⟨(Finset.univ : Finset S).powersetCard k |>.filter fun e ↦
          e.map (Function.Embedding.subtype _) ∈ G.edges,
        fun _ he ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2⟩ := by rfl

@[simp, grind =]
theorem mem_induceSubtype_edges_iff [DecidableEq V] {G : TauCeti.UniformHypergraph k V}
    {S : Finset V} {e : Finset S} :
    e ∈ (induceSubtype G S).edges ↔ e.map (Function.Embedding.subtype _) ∈ G.edges := by
  simp only [induceSubtype_def, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
    true_and, and_iff_right_iff_imp]
  intro hmem
  simpa using G.edge_card _ hmem

/-- Induced subhypergraph on `↥S` preserves linearity. -/
theorem isLinear_induceSubtype [DecidableEq V] {G : TauCeti.UniformHypergraph k V}
    (hG : G.IsLinear) (S : Finset V) : (induceSubtype G S).IsLinear := by
  rw [TauCeti.UniformHypergraph.isLinear_iff_card_inter_le_one] at hG ⊢
  intro e₁ he₁ e₂ he₂ hne
  have hmap_ne : e₁.map (Function.Embedding.subtype _) ≠ e₂.map (Function.Embedding.subtype _) :=
    fun hEq ↦ hne (Finset.map_injective (Function.Embedding.subtype _) hEq)
  have hle := hG (mem_induceSubtype_edges_iff.mp he₁) (mem_induceSubtype_edges_iff.mp he₂) hmap_ne
  rwa [← Finset.map_inter, Finset.card_map] at hle

/-- The adjacency tensor of `induceSubtype G S` equals `principalSubtensor (adjTensor G) S`. -/
@[simp]
theorem adjTensor_induceSubtype [DecidableEq V] (G : TauCeti.UniformHypergraph k V)
    (S : Finset V) :
    adjTensor (induceSubtype G S) = principalSubtensor (adjTensor G) S := by
  funext m
  rw [adjTensor_apply, principalSubtensor_apply, adjTensor_apply]
  have heqv : Set.range m ∈ E((induceSubtype G S).toHypergraph) ↔
      Set.range (fun j ↦ (m j : V)) ∈ E(G.toHypergraph) := by
    rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet,
      TauCeti.UniformHypergraph.toHypergraph_edgeSet]
    constructor
    · rintro ⟨f, hf, hEq⟩
      refine ⟨f.map (Function.Embedding.subtype _), mem_induceSubtype_edges_iff.mp hf, ?_⟩
      ext v
      simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image, Finset.mem_coe,
        Subtype.exists, Set.mem_range]
      constructor
      · rintro ⟨u, huS, huf, rfl⟩
        have hmem : (⟨u, huS⟩ : S) ∈ Set.range m := hEq ▸ Finset.mem_coe.mpr huf
        rcases hmem with ⟨j, hj⟩
        exact ⟨j, congrArg Subtype.val hj⟩
      · rintro ⟨j, rfl⟩
        exact ⟨(m j).1, (m j).2, Finset.mem_coe.mp (hEq.symm ▸ Set.mem_range_self j), rfl⟩
    · rintro ⟨g, hg, hEq⟩
      have hgS : g ⊆ S := fun v hv ↦ by
        obtain ⟨j, rfl⟩ : v ∈ Set.range (fun j ↦ (m j : V)) := hEq ▸ Finset.mem_coe.mpr hv
        exact (m j).2
      let f : Finset S := g.subtype (· ∈ S)
      have hmap : f.map (Function.Embedding.subtype _) = g :=
        (Finset.subtype_map (· ∈ S)).trans (Finset.filter_eq_self.mpr fun x hx ↦ hgS hx)
      refine ⟨f, mem_induceSubtype_edges_iff.mpr (hmap.symm ▸ hg), ?_⟩
      ext ⟨v, hvS⟩
      simp only [f, Finset.mem_coe, Finset.mem_subtype, Set.mem_range]
      constructor
      · intro hvg
        obtain ⟨j, hj⟩ : v ∈ Set.range (fun j ↦ (m j : V)) := hEq ▸ Finset.mem_coe.mpr hvg
        exact ⟨j, Subtype.ext hj⟩
      · rintro ⟨j, hj⟩
        have hjv : (m j : V) = v := congrArg Subtype.val hj
        exact Finset.mem_coe.mp (hEq.symm ▸ ⟨j, hjv⟩)
  classical exact if_congr heqv rfl rfl

/-- Vertex-deleted `k`-uniform subhypergraph `G - I` on the subtype `↥(Finset.univ \ I)`. -/
def deleteVertices [Fintype V] [DecidableEq V] (G : TauCeti.UniformHypergraph k V)
    (I : Finset V) : TauCeti.UniformHypergraph k ↥(Finset.univ \ I) :=
  induceSubtype G (Finset.univ \ I)

lemma deleteVertices_def [Fintype V] [DecidableEq V] (G : TauCeti.UniformHypergraph k V)
    (I : Finset V) :
    deleteVertices G I = induceSubtype G (Finset.univ \ I) := by rfl

@[simp]
theorem adjTensor_deleteVertices [Fintype V] [DecidableEq V] (G : TauCeti.UniformHypergraph k V)
    (I : Finset V) :
    adjTensor (deleteVertices G I) = principalSubtensor (adjTensor G) (Finset.univ \ I) :=
  adjTensor_induceSubtype G (Finset.univ \ I)

/-- Single-vertex deleted `k`-uniform subhypergraph `G - v := G - {v}`. -/
def deleteVertex [Fintype V] [DecidableEq V] (G : TauCeti.UniformHypergraph k V) (v : V) :
    TauCeti.UniformHypergraph k ↥(Finset.univ \ ({v} : Finset V)) :=
  deleteVertices G {v}

lemma deleteVertex_def [Fintype V] [DecidableEq V] (G : TauCeti.UniformHypergraph k V) (v : V) :
    deleteVertex G v = deleteVertices G {v} := by rfl

/-- Edge-deleted `k`-uniform subhypergraph `G - E` retaining vertex set `V` and edge set
`G.edges \ E`. -/
def deleteEdges [DecidableEq V] (G : TauCeti.UniformHypergraph k V)
    (E : Finset (Finset V)) : TauCeti.UniformHypergraph k V where
  edges := G.edges \ E
  edge_card e he := G.edge_card e (Finset.sdiff_subset he)

lemma deleteEdges_def [DecidableEq V] (G : TauCeti.UniformHypergraph k V)
    (E : Finset (Finset V)) :
    deleteEdges G E = ⟨G.edges \ E, fun e he ↦ G.edge_card e (Finset.sdiff_subset he)⟩ := by rfl

@[simp, grind =]
theorem edges_deleteEdges [DecidableEq V] (G : TauCeti.UniformHypergraph k V)
    (E : Finset (Finset V)) :
    (deleteEdges G E).edges = G.edges \ E := by rfl

/-- Single-edge deleted `k`-uniform subhypergraph `G - e := G - {e}`. -/
def deleteEdge [DecidableEq V] (G : TauCeti.UniformHypergraph k V) (e : Finset V) :
    TauCeti.UniformHypergraph k V :=
  deleteEdges G {e}

lemma deleteEdge_def [DecidableEq V] (G : TauCeti.UniformHypergraph k V) (e : Finset V) :
    deleteEdge G e = deleteEdges G {e} := by rfl

/-- A `k`-uniform hypergraph `G` on `V` (`[Fintype V]`) is a *Steiner system* `S(t, k, n)` if its
edge family `G.edges` is a `t`-`(n, k, 1)`-design (`Finset.IsTDesign t n k 1`). -/
def IsSteinerSystem [Fintype V] (t k n : ℕ) (G : TauCeti.UniformHypergraph k V) : Prop :=
  G.edges.IsTDesign t n k 1

lemma isSteinerSystem_def [Fintype V] (t k n : ℕ) (G : TauCeti.UniformHypergraph k V) :
    IsSteinerSystem t k n G ↔ G.edges.IsTDesign t n k 1 := by rfl

@[simp, grind =]
theorem isSteinerSystem_iff [Fintype V] [DecidableEq V] {t k n : ℕ}
    {G : TauCeti.UniformHypergraph k V} :
    IsSteinerSystem t k n G ↔
      Fintype.card V = n ∧ ∀ T : Finset V, #T = t → #(G.edges.filter (T ⊆ ·)) = 1 := by
  rw [isSteinerSystem_def, Finset.isTDesign_iff]
  simp only [zero_lt_one, true_and]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨fun e he ↦ G.edge_card e he, h⟩⟩

/-- The maximum vertex-deleted spectral radius `γ(G) = max_{v ∈ V} ρ(G - v)` on a nonempty finite
vertex type `V`. -/
noncomputable def maxVertexDeletedSpectralRadius [Fintype V] [DecidableEq V] [Nonempty V]
    (G : TauCeti.UniformHypergraph k V) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun v ↦ hypergraphSpectralRadius (deleteVertex G v))

lemma maxVertexDeletedSpectralRadius_def [Fintype V] [DecidableEq V] [Nonempty V]
    (G : TauCeti.UniformHypergraph k V) :
    maxVertexDeletedSpectralRadius G =
      Finset.univ.sup' Finset.univ_nonempty
        (fun v ↦ hypergraphSpectralRadius (deleteVertex G v)) := by rfl

/-- Every vertex-deleted spectral radius `ρ(G - v)` is bounded above by `γ(G)`. -/
theorem hypergraphSpectralRadius_deleteVertex_le [Fintype V] [DecidableEq V] [Nonempty V]
    (G : TauCeti.UniformHypergraph k V) (v : V) :
    hypergraphSpectralRadius (deleteVertex G v) ≤ maxVertexDeletedSpectralRadius G :=
  Finset.le_sup' (fun u ↦ hypergraphSpectralRadius (deleteVertex G u)) (Finset.mem_univ v)

/-- There exists a vertex `v : V` attaining `γ(G) = ρ(G - v)`. -/
theorem exists_hypergraphSpectralRadius_deleteVertex_eq [Fintype V] [DecidableEq V] [Nonempty V]
    (G : TauCeti.UniformHypergraph k V) :
    ∃ v : V, hypergraphSpectralRadius (deleteVertex G v) = maxVertexDeletedSpectralRadius G := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun u ↦ hypergraphSpectralRadius (deleteVertex G u))
  exact ⟨v, hv.symm⟩

/-- A vector `x : V → ℝ` is a *least eigenvector* of `A : Hypermatrix k V ℝ` if `x` lies on the
unit `ℓ_k` sphere `lpNormSphere k V` and is an H-eigenvector associated with `A.minHEigenvalue`. -/
def IsLeastTensorEigenvector [Fintype V] (A : Hypermatrix k V ℝ) (x : V → ℝ) : Prop :=
  x ∈ lpNormSphere k V ∧ A.IsEigenvector A.minHEigenvalue x

lemma isLeastTensorEigenvector_def [Fintype V] (A : Hypermatrix k V ℝ) (x : V → ℝ) :
    IsLeastTensorEigenvector A x ↔ x ∈ lpNormSphere k V ∧ A.IsEigenvector A.minHEigenvalue x := by
  rfl

@[simp, grind =]
theorem isLeastTensorEigenvector_iff [Fintype V] (A : Hypermatrix k V ℝ) (x : V → ℝ) :
    IsLeastTensorEigenvector A x ↔ x ∈ lpNormSphere k V ∧ A.IsEigenvector A.minHEigenvalue x := by
  rfl

/-- A vector `x : V → ℝ` is a *least eigenvector* of a `k`-uniform hypergraph `G` if it is a least
eigenvector of `adjTensor G`. -/
def IsLeastEigenvector [Fintype V] (G : TauCeti.UniformHypergraph k V) (x : V → ℝ) : Prop :=
  IsLeastTensorEigenvector (adjTensor G) x

lemma isLeastEigenvector_def [Fintype V] (G : TauCeti.UniformHypergraph k V) (x : V → ℝ) :
    IsLeastEigenvector G x ↔ IsLeastTensorEigenvector (adjTensor G) x := by rfl

@[simp, grind =]
theorem isLeastEigenvector_iff [Fintype V] (G : TauCeti.UniformHypergraph k V) (x : V → ℝ) :
    IsLeastEigenvector G x ↔
      x ∈ lpNormSphere k V ∧ (adjTensor G).IsEigenvector (hypergraphMinHEigenvalue G) x := by rfl

/-- The largest coordinate `c_max(G)` among all least eigenvectors of `G`. -/
noncomputable def maxLeastEigenvectorCoord [Fintype V] (G : TauCeti.UniformHypergraph k V) : ℝ :=
  sSup {t : ℝ | ∃ x : V → ℝ, IsLeastEigenvector G x ∧ ∃ i : V, x i = t}

lemma maxLeastEigenvectorCoord_def [Fintype V] (G : TauCeti.UniformHypergraph k V) :
    maxLeastEigenvectorCoord G =
      sSup {t : ℝ | ∃ x : V → ℝ, IsLeastEigenvector G x ∧ ∃ i : V, x i = t} := by rfl

/-- An even-order `k`-uniform hypergraph `G` on `V` (`[Fintype V] [DecidableEq V]`) is
*odd-bipartite* if `V` can be partitioned into two disjoint subsets `V₁` and `V₂` such that every
hyperedge `e ∈ G.edges` intersects both `V₁` and `V₂` in an odd number of vertices. -/
def IsOddBipartite [Fintype V] [DecidableEq V] (G : TauCeti.UniformHypergraph k V) : Prop :=
  ∃ V₁ V₂ : Finset V, Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Finset.univ ∧
    ∀ e ∈ G.edges, Odd #(e ∩ V₁) ∧ Odd #(e ∩ V₂)

lemma isOddBipartite_def [Fintype V] [DecidableEq V] (G : TauCeti.UniformHypergraph k V) :
    IsOddBipartite G ↔
      ∃ V₁ V₂ : Finset V, Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Finset.univ ∧
        ∀ e ∈ G.edges, Odd #(e ∩ V₁) ∧ Odd #(e ∩ V₂) := by rfl

@[simp, grind =]
theorem isOddBipartite_iff [Fintype V] [DecidableEq V] (G : TauCeti.UniformHypergraph k V) :
    IsOddBipartite G ↔
      ∃ V₁ V₂ : Finset V, Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Finset.univ ∧
        ∀ e ∈ G.edges, Odd #(e ∩ V₁) ∧ Odd #(e ∩ V₂) := by rfl

end HypergraphDefs

end Papers.arxiv_2306_14244
