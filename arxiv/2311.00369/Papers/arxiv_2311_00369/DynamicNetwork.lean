module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Victor Galvão da Mata, Anders Hansson,
   Martin S. Andersen, "Direct System Identification of Dynamical Networks with Partial
   Measurements: a Maximum Likelihood Approach", arXiv:2311.00369 (v1),
   https://arxiv.org/abs/2311.00369, DOI: https://doi.org/10.23919/ECC64448.2024.10590797.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Toeplitz.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Dynamic Networks as Singular Linear-Gaussian Models

This module formalizes Section 4 ("Dynamic Networks", eq. (11) and the unnumbered `align*`
displays) of Galvão da Mata, Hansson, and Andersen (`arXiv:2311.00369v1`) under standard Lean
axioms:

1. **Causal lower-triangular Toeplitz matrices**: `causalToeplitz N coeff` built on
   `Matrix.toeplitz`, its Toeplitz and lower-triangular structure, first-column characterization,
   determinant `(coeff 0) ^ N`, and unit criterion `coeff 0 ≠ 0 → IsUnit (causalToeplitz N coeff)`.
2. **ARMAX node dynamics (eq. (11))**: `ARMAXNodeParams`, zero-padded causal sequences `aSeq`,
   `bSeq`, `cSeq`, time-domain predicate `SatisfiesARMAXRecursion`, Toeplitz operator equivalence
   `T_{a^i} y^i = T_{b^i} u^i + T_{c^i} e^i`, normalized operators `nodeTy = T_{c^i}⁻¹ T_{a^i}` and
   `nodeTu = T_{c^i}⁻¹ T_{b^i}`, invertibility of `nodeTy`, and `nodeTy *ᵥ y - nodeTu *ᵥ u = e`.
3. **Kronecker network interconnection**: `SatisfiesNetworkInterconnection` (`u_k = Λ y_k + Ω r_k`)
   and its Kronecker-product equivalence `u = (Λ ⊗ₖ I_N) *ᵥ y + (Ω ⊗ₖ I_N) *ᵥ r`.
4. **Block-diagonal singular-Gaussian system (Section 4 unnumbered `align*` display)**:
   block-diagonal operators `networkTy` and `networkTu`, observed/missing permutation matrix
   `permMat σ`, system matrix `networkSystemMatrix`, exogenous offset `networkSystemOffset`,
   equivalence `dynamicNetwork_iff_singularSystem`, and Schur-complement nonsingularity equivalence
   `isUnit_networkSystemMatrix_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_00369

open scoped Matrix Kronecker

/-! ### 1. Causal Lower-Triangular Toeplitz Matrices -/

section CausalToeplitz

/-- Causal lower-triangular `N × N` Toeplitz matrix whose `(i, j)` entry is `coeff (i - j)` for
`j ≤ i` and `0` for `i < j`. -/
def causalToeplitz (N : ℕ) (coeff : ℕ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.toeplitz N (fun d : ℤ ↦ if 0 ≤ d then coeff d.toNat else 0)

/-- Definitional expansion of `causalToeplitz`. -/
theorem causalToeplitz_def (N : ℕ) (coeff : ℕ → ℝ) :
    causalToeplitz N coeff =
      Matrix.toeplitz N (fun d : ℤ ↦ if 0 ≤ d then coeff d.toNat else 0) := by
  unfold causalToeplitz
  rfl

/-- Every `causalToeplitz N coeff` is Toeplitz. -/
theorem isToeplitz_causalToeplitz (N : ℕ) (coeff : ℕ → ℝ) :
    (causalToeplitz N coeff).IsToeplitz :=
  Matrix.isToeplitz_toeplitz N _

/-- Entry formula for `causalToeplitz`. -/
@[simp]
theorem causalToeplitz_apply (N : ℕ) (coeff : ℕ → ℝ) (i j : Fin N) :
    causalToeplitz N coeff i j = if j ≤ i then coeff (i - j) else 0 := by
  rw [causalToeplitz_def, Matrix.toeplitz_apply]
  split_ifs with h1 h2 h2
  · congr 1
    omega
  · have hle : j ≤ i := Fin.le_iff_val_le_val.mpr (by omega)
    exact absurd hle h2
  · have hle : (j : ℕ) ≤ i := Fin.le_iff_val_le_val.mp h2
    omega
  · rfl

/-- Strict upper-triangular entries of `causalToeplitz` vanish. -/
theorem causalToeplitz_apply_of_lt {N : ℕ} (coeff : ℕ → ℝ) {i j : Fin N} (hij : i < j) :
    causalToeplitz N coeff i j = 0 := by
  rw [causalToeplitz_apply, ite_eq_right_iff]
  intro hle
  exact absurd hle (not_le.mpr hij)

/-- Lower-triangular entries of `causalToeplitz` equal `coeff (i - j)`. -/
theorem causalToeplitz_apply_of_ge {N : ℕ} (coeff : ℕ → ℝ) {i j : Fin N} (hij : j ≤ i) :
    causalToeplitz N coeff i j = coeff (i - j) := by
  rw [causalToeplitz_apply, ite_eq_left_iff]
  intro hnot
  exact absurd hij hnot

/-- Diagonal entries of `causalToeplitz` equal `coeff 0`. -/
theorem causalToeplitz_apply_self {N : ℕ} (coeff : ℕ → ℝ) (i : Fin N) :
    causalToeplitz N coeff i i = coeff 0 := by
  rw [causalToeplitz_apply_of_ge coeff le_rfl]
  simp

/-- The first column of `causalToeplitz N coeff` is `(coeff 0, coeff 1, ..., coeff (N - 1))ᵀ`. -/
theorem causalToeplitz_col_zero {N : ℕ} (coeff : ℕ → ℝ) (i : Fin N) :
    causalToeplitz N coeff i ⟨0, i.pos⟩ = coeff i := by
  rw [causalToeplitz_apply_of_ge coeff (Fin.le_iff_val_le_val.mpr (Nat.zero_le i.1))]
  simp

/-- Every `causalToeplitz N coeff` is lower triangular. -/
theorem isLowerTriangular_causalToeplitz (N : ℕ) (coeff : ℕ → ℝ) :
    (causalToeplitz N coeff).IsLowerTriangular :=
  fun _ _ hij ↦ causalToeplitz_apply_of_lt coeff hij

/-- The determinant of `causalToeplitz N coeff` equals `(coeff 0) ^ N`. -/
theorem det_causalToeplitz (N : ℕ) (coeff : ℕ → ℝ) :
    (causalToeplitz N coeff).det = coeff 0 ^ N := by
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_causalToeplitz N coeff)]
  simp

/-- A causal lower-triangular Toeplitz matrix with nonzero diagonal `coeff 0 ≠ 0` is invertible. -/
theorem isUnit_causalToeplitz_of_diag_ne_zero (N : ℕ) {coeff : ℕ → ℝ} (h0 : coeff 0 ≠ 0) :
    IsUnit (causalToeplitz N coeff) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_causalToeplitz]
  exact IsUnit.mk0 _ (pow_ne_zero N h0)

/-- Convolution formula for `causalToeplitz N coeff *ᵥ v`. -/
theorem causalToeplitz_mulVec {N : ℕ} (coeff : ℕ → ℝ) (v : Fin N → ℝ) (k : Fin N) :
    (causalToeplitz N coeff *ᵥ v) k =
      ∑ j ∈ Finset.range (k.1 + 1), coeff j * v ⟨k.1 - j, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct]
  have hsplit : (∑ m : Fin N, causalToeplitz N coeff k m * v m) =
      ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m ≤ k), coeff (k.1 - m.1) * v m := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin N ↦ m ≤ k)]
    have hzero : (∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ ¬m ≤ k),
        causalToeplitz N coeff k m * v m) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hlt : k < m := not_le.mp (Finset.mem_filter.mp hm).2
      rw [causalToeplitz_apply_of_lt coeff hlt, zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [causalToeplitz_apply_of_ge coeff (Finset.mem_filter.mp hm).2]
  rw [hsplit]
  symm
  refine Finset.sum_bij (fun (j : ℕ) (hj : j ∈ Finset.range (k.1 + 1)) ↦
      (⟨k.1 - j, by simp only [Finset.mem_range] at hj; omega⟩ : Fin N)) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
    omega
  · intro j₁ hj₁ j₂ hj₂ hEq
    simp only [Finset.mem_range] at hj₁ hj₂
    have hval := congrArg Fin.val hEq
    dsimp at hval
    omega
  · intro m hm
    have hmk : m.1 ≤ k.1 := Fin.le_iff_val_le_val.mp (Finset.mem_filter.mp hm).2
    refine ⟨k.1 - m.1, Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
    dsimp
    omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    congr 2
    dsimp
    omega

end CausalToeplitz

/-! ### 2. ARMAX Node Dynamics and Normalized Toeplitz Operators (Eq. (11)) -/

section ARMAXNode

/-- Parameters `(nₐ, nᵦ, n𝒸, a, b, c)` of a single-input single-output ARMAX node (eq. (11)):
`a : Fin nₐ → ℝ` stores `(a₁, ..., a_{nₐ})`, `b : Fin (nᵦ + 1) → ℝ` stores `(b₀, ..., b_{nᵦ})`,
and `c : Fin n𝒸 → ℝ` stores `(c₁, ..., c_{n𝒸})`. -/
structure ARMAXNodeParams where
  /-- Autoregressive order `nₐ`. -/
  nₐ : ℕ
  /-- Exogenous input order `nᵦ`. -/
  nᵦ : ℕ
  /-- Moving-average noise order `n𝒸`. -/
  n𝒸 : ℕ
  /-- Autoregressive coefficients `(a₁, ..., a_{nₐ})`. -/
  a : Fin nₐ → ℝ
  /-- Input feedthrough and lag coefficients `(b₀, ..., b_{nᵦ})`. -/
  b : Fin (nᵦ + 1) → ℝ
  /-- Moving-average coefficients `(c₁, ..., c_{n𝒸})`. -/
  c : Fin n𝒸 → ℝ

/-- Zero-padded causal AR sequence `(1, a₁, ..., a_{nₐ}, 0, ...)` forming the first column of
`T_{a^i}`. -/
def aSeq (p : ARMAXNodeParams) (d : ℕ) : ℝ :=
  if d = 0 then 1 else if h : d - 1 < p.nₐ then p.a ⟨d - 1, h⟩ else 0

/-- Zero-padded causal input sequence `(b₀, ..., b_{nᵦ}, 0, ...)` forming the first column of
`T_{b^i}`. -/
def bSeq (p : ARMAXNodeParams) (d : ℕ) : ℝ :=
  if h : d < p.nᵦ + 1 then p.b ⟨d, h⟩ else 0

/-- Zero-padded causal MA sequence `(1, c₁, ..., c_{n𝒸}, 0, ...)` forming the first column of
`T_{c^i}`. -/
def cSeq (p : ARMAXNodeParams) (d : ℕ) : ℝ :=
  if d = 0 then 1 else if h : d - 1 < p.n𝒸 then p.c ⟨d - 1, h⟩ else 0

@[simp]
theorem aSeq_zero (p : ARMAXNodeParams) : aSeq p 0 = 1 := by
  unfold aSeq
  rfl

theorem aSeq_succ_of_lt (p : ARMAXNodeParams) {j : ℕ} (hj : j < p.nₐ) :
    aSeq p (j + 1) = p.a ⟨j, hj⟩ := by
  simp [aSeq, hj]

theorem aSeq_of_gt (p : ARMAXNodeParams) {d : ℕ} (hd : p.nₐ < d) :
    aSeq p d = 0 := by
  unfold aSeq
  split_ifs <;> first | omega | rfl

theorem bSeq_of_lt (p : ARMAXNodeParams) {d : ℕ} (hd : d < p.nᵦ + 1) :
    bSeq p d = p.b ⟨d, hd⟩ := by
  simp [bSeq, hd]

theorem bSeq_of_ge (p : ARMAXNodeParams) {d : ℕ} (hd : p.nᵦ + 1 ≤ d) :
    bSeq p d = 0 := by
  unfold bSeq
  split_ifs <;> first | omega | rfl

@[simp]
theorem cSeq_zero (p : ARMAXNodeParams) : cSeq p 0 = 1 := by
  unfold cSeq
  rfl

theorem cSeq_succ_of_lt (p : ARMAXNodeParams) {j : ℕ} (hj : j < p.n𝒸) :
    cSeq p (j + 1) = p.c ⟨j, hj⟩ := by
  simp [cSeq, hj]

theorem cSeq_of_gt (p : ARMAXNodeParams) {d : ℕ} (hd : p.n𝒸 < d) :
    cSeq p d = 0 := by
  unfold cSeq
  split_ifs <;> first | omega | rfl

private lemma sum_fin_ite_le_eq_sum_range (m K : ℕ) (g : ℕ → ℝ) :
    (∑ j : Fin m, if j.1 ≤ K then g j.1 else 0) =
      ∑ x ∈ Finset.range (K + 1), if x < m then g x else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun (x : ℕ) (hx : x ∈ (Finset.range (K + 1)).filter (· < m)) ↦
      (⟨x, (Finset.mem_filter.mp hx).2⟩ : Fin m)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro x₁ _ x₂ _ hEq
    exact congrArg Fin.val hEq
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), j.isLt⟩, Fin.ext rfl⟩
  · intro _ _
    rfl

private lemma causalToeplitz_coeff_mulVec {N m : ℕ} (coeff : ℕ → ℝ) (f : Fin m → ℝ)
    (hlt : ∀ {j : ℕ} (hj : j < m), coeff j = f ⟨j, hj⟩)
    (hge : ∀ {d : ℕ}, m ≤ d → coeff d = 0) (v : Fin N → ℝ) (k : Fin N) :
    (causalToeplitz N coeff *ᵥ v) k =
      ∑ j : Fin m, f j * if h : j.1 ≤ k.1 then v ⟨k.1 - j.1, by omega⟩ else 0 := by
  rw [causalToeplitz_mulVec]
  let g : ℕ → ℝ := fun x ↦
    if hx : x < m then
      if h : x ≤ k.1 then f ⟨x, hx⟩ * v ⟨k.1 - x, by omega⟩ else 0
    else 0
  have hlhs : (∑ x ∈ Finset.range (k.1 + 1), coeff x * v ⟨k.1 - x, by omega⟩) =
      ∑ x ∈ Finset.range (k.1 + 1), if x < m then g x else 0 := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp only [Finset.mem_range] at hx
    dsimp only [g]
    split_ifs with h1 h2
    · rw [hlt h1]
    · omega
    · rw [hge (not_lt.mp h1), zero_mul]
  have hrhs : (∑ j : Fin m, f j * if h : j.1 ≤ k.1 then v ⟨k.1 - j.1, by omega⟩ else 0) =
      ∑ j : Fin m, if j.1 ≤ k.1 then g j.1 else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : j.1 ≤ k.1
    · dsimp only [g]
      split_ifs <;> first | rfl | exact absurd j.isLt (by assumption)
    · simp [hjk]
  rw [hlhs, hrhs, sum_fin_ite_le_eq_sum_range m k.1 g]

private lemma causalToeplitz_monic_mulVec {N m : ℕ} (coeff : ℕ → ℝ) (f : Fin m → ℝ)
    (h0 : coeff 0 = 1) (hsucc : ∀ {j : ℕ} (hj : j < m), coeff (j + 1) = f ⟨j, hj⟩)
    (hgt : ∀ {d : ℕ}, m < d → coeff d = 0) (v : Fin N → ℝ) (k : Fin N) :
    (causalToeplitz N coeff *ᵥ v) k =
      v k + ∑ j : Fin m, f j * if h : j.1 + 1 ≤ k.1 then v ⟨k.1 - (j.1 + 1), by omega⟩ else 0 := by
  rw [causalToeplitz_mulVec, Finset.sum_range_succ']
  have hk : (⟨k.1 - 0, by omega⟩ : Fin N) = k := Fin.ext (by simp)
  rw [h0, one_mul, hk, add_comm]
  congr 1
  rcases k with ⟨_ | K, hkLt⟩
  · simp
  · let vShift : Fin (K + 1) → ℝ := fun t ↦ v ⟨t.1, by omega⟩
    have hprev := causalToeplitz_coeff_mulVec (fun d ↦ coeff (d + 1)) f hsucc
      (fun hd ↦ hgt (by omega)) vShift ⟨K, Nat.lt_succ_self K⟩
    rw [causalToeplitz_mulVec] at hprev
    have hmatch : (∑ x ∈ Finset.range (K + 1), coeff (x + 1) * v ⟨K + 1 - (x + 1), by omega⟩) =
        ∑ x ∈ Finset.range (K + 1), coeff (x + 1) * vShift ⟨K - x, by omega⟩ := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp only [Finset.mem_range] at hx
      dsimp only [vShift]
      congr 2
      ext
      dsimp
      omega
    rw [hmatch, hprev]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjK : j.1 ≤ K
    · have hjLt : j.1 + 1 ≤ K + 1 := by omega
      simp [vShift, hjK, hjLt]
    · have hjLt : ¬(j.1 + 1 ≤ K + 1) := by omega
      simp [hjK, hjLt]

/-- Time-domain ARMAX recursion (eq. (11)) on `Fin N` with zero initial conditions (`x_k = 0` for
`k ≤ 0`):
`y_k = -∑_{j=1}^{nₐ} a_j y_{k-j} + ∑_{j=0}^{nᵦ} b_j u_{k-j} + e_k + ∑_{j=1}^{n𝒸} c_j e_{k-j}`. -/
def SatisfiesARMAXRecursion (p : ARMAXNodeParams) {N : ℕ} (y u e : Fin N → ℝ) : Prop :=
  ∀ k : Fin N,
    y k =
      -(∑ j : Fin p.nₐ, p.a j *
          if h : j.1 + 1 ≤ k.1 then y ⟨k.1 - (j.1 + 1), by omega⟩ else 0) +
        (∑ j : Fin (p.nᵦ + 1), p.b j *
          if h : j.1 ≤ k.1 then u ⟨k.1 - j.1, by omega⟩ else 0) +
        e k +
        (∑ j : Fin p.n𝒸, p.c j *
          if h : j.1 + 1 ≤ k.1 then e ⟨k.1 - (j.1 + 1), by omega⟩ else 0)

/-- Equivalence between the time-domain ARMAX recursion (eq. (11)) and the Toeplitz matrix equation
`T_{a^i} y^i = T_{b^i} u^i + T_{c^i} e^i`. -/
theorem satisfiesARMAXRecursion_iff_toeplitz (p : ARMAXNodeParams) {N : ℕ} (y u e : Fin N → ℝ) :
    SatisfiesARMAXRecursion p y u e ↔
      causalToeplitz N (aSeq p) *ᵥ y =
        causalToeplitz N (bSeq p) *ᵥ u + causalToeplitz N (cSeq p) *ᵥ e := by
  have ha : ∀ k : Fin N, (causalToeplitz N (aSeq p) *ᵥ y) k =
      y k + ∑ j : Fin p.nₐ, p.a j *
        if h : j.1 + 1 ≤ k.1 then y ⟨k.1 - (j.1 + 1), by omega⟩ else 0 :=
    causalToeplitz_monic_mulVec (aSeq p) p.a (aSeq_zero p) (aSeq_succ_of_lt p) (aSeq_of_gt p) y
  have hb : ∀ k : Fin N, (causalToeplitz N (bSeq p) *ᵥ u) k =
      ∑ j : Fin (p.nᵦ + 1), p.b j *
        if h : j.1 ≤ k.1 then u ⟨k.1 - j.1, by omega⟩ else 0 :=
    causalToeplitz_coeff_mulVec (bSeq p) p.b (bSeq_of_lt p) (bSeq_of_ge p) u
  have hc : ∀ k : Fin N, (causalToeplitz N (cSeq p) *ᵥ e) k =
      e k + ∑ j : Fin p.n𝒸, p.c j *
        if h : j.1 + 1 ≤ k.1 then e ⟨k.1 - (j.1 + 1), by omega⟩ else 0 :=
    causalToeplitz_monic_mulVec (cSeq p) p.c (cSeq_zero p) (cSeq_succ_of_lt p) (cSeq_of_gt p) e
  constructor
  · intro h
    ext k
    simp only [Pi.add_apply, ha k, hb k, hc k]
    have hk := h k
    linarith
  · intro h k
    have hk := congrFun h k
    simp only [Pi.add_apply, ha k, hb k, hc k] at hk
    linarith

/-- Normalized output Toeplitz operator `T_{y^i} = T_{c^i}⁻¹ T_{a^i}` of node `p` on horizon `N`. -/
def nodeTy (p : ARMAXNodeParams) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (causalToeplitz N (cSeq p))⁻¹ * causalToeplitz N (aSeq p)

/-- Normalized input Toeplitz operator `T_{u^i} = T_{c^i}⁻¹ T_{b^i}` of node `p` on horizon `N`. -/
def nodeTu (p : ARMAXNodeParams) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (causalToeplitz N (cSeq p))⁻¹ * causalToeplitz N (bSeq p)

/-- The AR Toeplitz matrix `T_{a^i}` is invertible. -/
theorem isUnit_causalToeplitz_aSeq (p : ARMAXNodeParams) (N : ℕ) :
    IsUnit (causalToeplitz N (aSeq p)) :=
  isUnit_causalToeplitz_of_diag_ne_zero N (by simp)

/-- The MA Toeplitz matrix `T_{c^i}` is invertible. -/
theorem isUnit_causalToeplitz_cSeq (p : ARMAXNodeParams) (N : ℕ) :
    IsUnit (causalToeplitz N (cSeq p)) :=
  isUnit_causalToeplitz_of_diag_ne_zero N (by simp)

/-- The normalized output operator `T_{y^i} = T_{c^i}⁻¹ T_{a^i}` is invertible for every ARMAX node
and horizon `N`. -/
theorem isUnit_nodeTy (p : ARMAXNodeParams) (N : ℕ) : IsUnit (nodeTy p N) := by
  unfold nodeTy
  exact (Matrix.isUnit_nonsing_inv_iff.mpr (isUnit_causalToeplitz_cSeq p N)).mul
    (isUnit_causalToeplitz_aSeq p N)

/-- Equivalence between the ARMAX recursion (eq. (11)) and the disturbance-normalized form
`T_{y^i} y^i - T_{u^i} u^i = e^i`. -/
theorem satisfiesARMAXRecursion_iff_normalized (p : ARMAXNodeParams) {N : ℕ} (y u e : Fin N → ℝ) :
    SatisfiesARMAXRecursion p y u e ↔ nodeTy p N *ᵥ y - nodeTu p N *ᵥ u = e := by
  rw [satisfiesARMAXRecursion_iff_toeplitz]
  have hTc : IsUnit (causalToeplitz N (cSeq p)) := isUnit_causalToeplitz_cSeq p N
  have hTcDet : IsUnit (causalToeplitz N (cSeq p)).det := (Matrix.isUnit_iff_isUnit_det _).mp hTc
  constructor
  · intro h
    have hmul : (causalToeplitz N (cSeq p))⁻¹ *ᵥ (causalToeplitz N (aSeq p) *ᵥ y) =
        (causalToeplitz N (cSeq p))⁻¹ *ᵥ
          (causalToeplitz N (bSeq p) *ᵥ u + causalToeplitz N (cSeq p) *ᵥ e) :=
      congrArg ((causalToeplitz N (cSeq p))⁻¹ *ᵥ ·) h
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hTcDet, Matrix.one_mulVec] at hmul
    change nodeTy p N *ᵥ y = nodeTu p N *ᵥ u + e at hmul
    exact sub_eq_of_eq_add (hmul.trans (add_comm _ _))
  · intro h
    have hmul : causalToeplitz N (cSeq p) *ᵥ (nodeTy p N *ᵥ y - nodeTu p N *ᵥ u) =
        causalToeplitz N (cSeq p) *ᵥ e :=
      congrArg (causalToeplitz N (cSeq p) *ᵥ ·) h
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hmul
    have h1 : causalToeplitz N (cSeq p) * nodeTy p N = causalToeplitz N (aSeq p) := by
      rw [nodeTy, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hTcDet, Matrix.one_mul]
    have h2 : causalToeplitz N (cSeq p) * nodeTu p N = causalToeplitz N (bSeq p) := by
      rw [nodeTu, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hTcDet, Matrix.one_mul]
    rw [h1, h2] at hmul
    exact (sub_eq_iff_eq_add.mp hmul).trans (add_comm _ _)

end ARMAXNode

/-! ### 3. Network Interconnection via Kronecker Product -/

section NetworkInterconnection

/-- Time-stepwise dynamic network interconnection `u_k = Λ y_k + Ω r_k` for `k = 1, ..., N`. -/
def SatisfiesNetworkInterconnection {M N Q : ℕ}
    (Λ : Matrix (Fin M) (Fin M) ℝ) (Ω : Matrix (Fin M) (Fin Q) ℝ)
    (y u : Fin M × Fin N → ℝ) (r : Fin Q × Fin N → ℝ) : Prop :=
  ∀ k : Fin N,
    (fun i : Fin M ↦ u (i, k)) =
      Λ *ᵥ (fun j : Fin M ↦ y (j, k)) + Ω *ᵥ (fun q : Fin Q ↦ r (q, k))

private lemma kronecker_one_mulVec {P R N : ℕ} (W : Matrix (Fin P) (Fin R) ℝ)
    (v : Fin R × Fin N → ℝ) (i : Fin P) (k : Fin N) :
    ((W ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ v) (i, k) =
      (W *ᵥ (fun j : Fin R ↦ v (j, k))) i := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.kronecker_apply, Matrix.one_apply]
  have hinner : ∀ j : Fin R,
      (∑ k' : Fin N, W i j * (if k = k' then (1 : ℝ) else 0) * v (j, k')) = W i j * v (j, k) := by
    intro j
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      simp [Ne.symm hk']
    · intro hnot
      exact absurd (Finset.mem_univ k) hnot
  simp_rw [hinner]
  rfl

/-- Equivalence between the time-stepwise interconnection `u_k = Λ y_k + Ω r_k` and the stacked
Kronecker-product equation `u = (Λ ⊗ₖ I_N) *ᵥ y + (Ω ⊗ₖ I_N) *ᵥ r`. -/
theorem satisfiesNetworkInterconnection_iff_kronecker {M N Q : ℕ}
    (Λ : Matrix (Fin M) (Fin M) ℝ) (Ω : Matrix (Fin M) (Fin Q) ℝ)
    (y u : Fin M × Fin N → ℝ) (r : Fin Q × Fin N → ℝ) :
    SatisfiesNetworkInterconnection Λ Ω y u r ↔
      u = (Λ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ y +
            (Ω ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ r := by
  constructor
  · intro h
    ext ⟨i, k⟩
    simp only [Pi.add_apply, kronecker_one_mulVec]
    exact congrFun (h k) i
  · intro h k
    ext i
    have hik := congrFun h (i, k)
    simp only [Pi.add_apply, kronecker_one_mulVec] at hik
    exact hik

end NetworkInterconnection

/-! ### 4. Block-Diagonal Network System & Schur-Complement Invertibility (Section 4 Unnumbered
Display) -/

section SingularSystem

/-- Block-diagonal network output operator `T_y = blkdiag(T_{y^1}, ..., T_{y^M})` acting on
`Fin M × Fin N → ℝ`. -/
def networkTy {M : ℕ} (nodes : Fin M → ARMAXNodeParams) (N : ℕ) :
    Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ :=
  Matrix.reindex (Equiv.prodComm (Fin N) (Fin M)) (Equiv.prodComm (Fin N) (Fin M))
    (Matrix.blockDiagonal fun i ↦ nodeTy (nodes i) N)

/-- Block-diagonal network input operator `T_u = blkdiag(T_{u^1}, ..., T_{u^M})` acting on
`Fin M × Fin N → ℝ`. -/
def networkTu {M : ℕ} (nodes : Fin M → ARMAXNodeParams) (N : ℕ) :
    Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ :=
  Matrix.reindex (Equiv.prodComm (Fin N) (Fin M)) (Equiv.prodComm (Fin N) (Fin M))
    (Matrix.blockDiagonal fun i ↦ nodeTu (nodes i) N)

@[simp]
theorem networkTy_apply {M : ℕ} (nodes : Fin M → ARMAXNodeParams) (N : ℕ)
    (ik jk : Fin M × Fin N) :
    networkTy nodes N ik jk = if ik.1 = jk.1 then nodeTy (nodes ik.1) N ik.2 jk.2 else 0 := by
  unfold networkTy
  rfl

@[simp]
theorem networkTu_apply {M : ℕ} (nodes : Fin M → ARMAXNodeParams) (N : ℕ)
    (ik jk : Fin M × Fin N) :
    networkTu nodes N ik jk = if ik.1 = jk.1 then nodeTu (nodes ik.1) N ik.2 jk.2 else 0 := by
  unfold networkTu
  rfl

theorem networkTy_mulVec {M : ℕ} (nodes : Fin M → ARMAXNodeParams) (N : ℕ)
    (y : Fin M × Fin N → ℝ) (i : Fin M) (k : Fin N) :
    (networkTy nodes N *ᵥ y) (i, k) = (nodeTy (nodes i) N *ᵥ fun k' ↦ y (i, k')) k := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [networkTy_apply]
  rw [Finset.sum_eq_single i]
  · simp [Matrix.mulVec, dotProduct]
  · intro j _ hji
    simp [Ne.symm hji]
  · intro hnot
    exact absurd (Finset.mem_univ i) hnot

theorem networkTu_mulVec {M : ℕ} (nodes : Fin M → ARMAXNodeParams) (N : ℕ)
    (u : Fin M × Fin N → ℝ) (i : Fin M) (k : Fin N) :
    (networkTu nodes N *ᵥ u) (i, k) = (nodeTu (nodes i) N *ᵥ fun k' ↦ u (i, k')) k := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [networkTu_apply]
  rw [Finset.sum_eq_single i]
  · simp [Matrix.mulVec, dotProduct]
  · intro j _ hji
    simp [Ne.symm hji]
  · intro hnot
    exact absurd (Finset.mem_univ i) hnot

private lemma reindex_prodComm_mul {M N : ℕ}
    (A B : Matrix (Fin N × Fin M) (Fin N × Fin M) ℝ) :
    Matrix.reindex (Equiv.prodComm (Fin N) (Fin M)) (Equiv.prodComm (Fin N) (Fin M)) A *
      Matrix.reindex (Equiv.prodComm (Fin N) (Fin M)) (Equiv.prodComm (Fin N) (Fin M)) B =
      Matrix.reindex (Equiv.prodComm (Fin N) (Fin M)) (Equiv.prodComm (Fin N) (Fin M)) (A * B) := by
  ext ⟨i, k⟩ ⟨i', k'⟩
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Equiv.prodComm_symm]
  exact Equiv.sum_comp (Equiv.prodComm (Fin M) (Fin N)) fun p ↦ A (k, i) p * B p (k', i')

private lemma reindex_prodComm_one (M N : ℕ) :
    Matrix.reindex (Equiv.prodComm (Fin N) (Fin M)) (Equiv.prodComm (Fin N) (Fin M))
      (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℝ) = 1 := by
  ext ⟨i, k⟩ ⟨i', k'⟩
  simp [Matrix.reindex_apply, Matrix.one_apply, and_comm]

/-- The block-diagonal operator `T_y = blkdiag(T_{y^1}, ..., T_{y^M})` is invertible. -/
theorem isUnit_networkTy {M : ℕ} (nodes : Fin M → ARMAXNodeParams) (N : ℕ) :
    IsUnit (networkTy nodes N) := by
  let invTy : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ :=
    Matrix.reindex (Equiv.prodComm (Fin N) (Fin M)) (Equiv.prodComm (Fin N) (Fin M))
      (Matrix.blockDiagonal fun i ↦ (nodeTy (nodes i) N)⁻¹)
  have hdet : ∀ i : Fin M, IsUnit (nodeTy (nodes i) N).det :=
    fun i ↦ (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_nodeTy (nodes i) N)
  refine ⟨⟨networkTy nodes N, invTy, ?_, ?_⟩, rfl⟩
  · unfold networkTy
    dsimp only [invTy]
    rw [reindex_prodComm_mul, ← Matrix.blockDiagonal_mul]
    have hdiag : (fun i : Fin M ↦ nodeTy (nodes i) N * (nodeTy (nodes i) N)⁻¹) = 1 :=
      funext fun i ↦ Matrix.mul_nonsing_inv _ (hdet i)
    rw [hdiag, Matrix.blockDiagonal_one, reindex_prodComm_one]
  · unfold networkTy
    dsimp only [invTy]
    rw [reindex_prodComm_mul, ← Matrix.blockDiagonal_mul]
    have hdiag : (fun i : Fin M ↦ (nodeTy (nodes i) N)⁻¹ * nodeTy (nodes i) N) = 1 :=
      funext fun i ↦ Matrix.nonsing_inv_mul _ (hdet i)
    rw [hdiag, Matrix.blockDiagonal_one, reindex_prodComm_one]

/-- Permutation matrix `Π_σ` associated with an observed/missing partition equivalence
`σ : (Fin M × Fin N) ⊕ (Fin M × Fin N) ≃ Fin nₒ ⊕ Fin nₘ` (corresponding to `P ⊗ I_N` in
the unnumbered stacked-system display of Section 4). -/
def permMat {M N nₒ nₘ : ℕ}
    (σ : (Fin M × Fin N) ⊕ (Fin M × Fin N) ≃ Fin nₒ ⊕ Fin nₘ) :
    Matrix ((Fin M × Fin N) ⊕ (Fin M × Fin N)) (Fin nₒ ⊕ Fin nₘ) ℝ :=
  Matrix.of fun idx col ↦ if σ idx = col then 1 else 0

@[simp]
theorem permMat_apply {M N nₒ nₘ : ℕ}
    (σ : (Fin M × Fin N) ⊕ (Fin M × Fin N) ≃ Fin nₒ ⊕ Fin nₘ)
    (idx : (Fin M × Fin N) ⊕ (Fin M × Fin N)) (col : Fin nₒ ⊕ Fin nₘ) :
    permMat σ idx col = if σ idx = col then 1 else 0 := by
  unfold permMat
  rfl

theorem permMat_mul_transpose {M N nₒ nₘ : ℕ}
    (σ : (Fin M × Fin N) ⊕ (Fin M × Fin N) ≃ Fin nₒ ⊕ Fin nₘ) :
    permMat σ * (permMat σ)ᵀ = 1 := by
  ext idx₁ idx₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permMat_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ idx₁)]
  · by_cases h : idx₁ = idx₂
    · subst h
      simp
    · have hne : σ idx₂ ≠ σ idx₁ := fun hEq ↦ h (σ.injective hEq.symm)
      simp [h, hne]
  · intro col _ hcol
    simp [Ne.symm hcol]
  · intro hnot
    exact absurd (Finset.mem_univ (σ idx₁)) hnot

theorem transpose_mul_permMat {M N nₒ nₘ : ℕ}
    (σ : (Fin M × Fin N) ⊕ (Fin M × Fin N) ≃ Fin nₒ ⊕ Fin nₘ) :
    (permMat σ)ᵀ * permMat σ = 1 := by
  ext col₁ col₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permMat_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ.symm col₁)]
  · by_cases h : col₁ = col₂
    · subst h
      simp
    · simp [h]
  · intro idx _ hidx
    have hne : σ idx ≠ col₁ := fun hEq ↦ hidx (σ.eq_symm_apply.mpr hEq)
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_univ (σ.symm col₁)) hnot

/-- Permuted state vector `x = Π_σᵀ *ᵥ [y; u]` partitioning `(y, u)` into observed (`Fin nₒ`)
and missing (`Fin nₘ`) components (Section 4 unnumbered stacked-system display). -/
def permutedState {M N nₒ nₘ : ℕ}
    (σ : (Fin M × Fin N) ⊕ (Fin M × Fin N) ≃ Fin nₒ ⊕ Fin nₘ)
    (y u : Fin M × Fin N → ℝ) : Fin nₒ ⊕ Fin nₘ → ℝ :=
  (permMat σ)ᵀ *ᵥ Sum.elim y u

/-- Unpermuted `2MN × 2MN` network system matrix
`[[T_y, -T_u], [-Λ ⊗ I_N, I_{MN}]]` (Section 4 unnumbered stacked-system display). -/
def unpermutedNetworkMatrix {M N : ℕ} (nodes : Fin M → ARMAXNodeParams)
    (Λ : Matrix (Fin M) (Fin M) ℝ) :
    Matrix ((Fin M × Fin N) ⊕ (Fin M × Fin N)) ((Fin M × Fin N) ⊕ (Fin M × Fin N)) ℝ :=
  Matrix.fromBlocks
    (networkTy nodes N)
    (-networkTu nodes N)
    (-(Λ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)))
    (1 : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ)

/-- Permuted singular-Gaussian network system matrix
`A = [[T_y, -T_u], [-Λ ⊗ I_N, I_{MN}]] Π_σ` (Section 4 unnumbered stacked-system display). -/
def networkSystemMatrix {M N nₒ nₘ : ℕ} (nodes : Fin M → ARMAXNodeParams)
    (Λ : Matrix (Fin M) (Fin M) ℝ)
    (σ : (Fin M × Fin N) ⊕ (Fin M × Fin N) ≃ Fin nₒ ⊕ Fin nₘ) :
    Matrix ((Fin M × Fin N) ⊕ (Fin M × Fin N)) (Fin nₒ ⊕ Fin nₘ) ℝ :=
  unpermutedNetworkMatrix nodes Λ * permMat σ

/-- Exogenous offset vector `b = -[0; (Ω ⊗ I_N) r]` in the Section 4 unnumbered stacked-system
display. -/
def networkSystemOffset {M N Q : ℕ} (Ω : Matrix (Fin M) (Fin Q) ℝ)
    (r : Fin Q × Fin N → ℝ) :
    (Fin M × Fin N) ⊕ (Fin M × Fin N) → ℝ :=
  Sum.elim 0 (-((Ω ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ r))

@[simp]
theorem networkSystemMatrix_submatrix_right {M N nₒ nₘ : ℕ}
    (nodes : Fin M → ARMAXNodeParams) (Λ : Matrix (Fin M) (Fin M) ℝ)
    (σ : (Fin M × Fin N) ⊕ (Fin M × Fin N) ≃ Fin nₒ ⊕ Fin nₘ) :
    (networkSystemMatrix nodes Λ σ).submatrix id σ = unpermutedNetworkMatrix nodes Λ := by
  ext idx₁ idx₂
  rw [Matrix.submatrix_apply, id_eq, networkSystemMatrix, Matrix.mul_apply,
    Finset.sum_eq_single idx₂]
  · simp
  · intro j _ hj
    have hne : σ j ≠ σ idx₂ := fun hEq ↦ hj (σ.injective hEq)
    simp [permMat_apply, hne]
  · intro hnot
    exact absurd (Finset.mem_univ idx₂) hnot

/-- Reduction of the dynamic network equations (eq. (11) and `u_k = Λ y_k + Ω r_k`) to the
singular linear-Gaussian system `A x + b = [e; 0]` of the Section 4 unnumbered stacked-system
display, where `x = permutedState σ y u = (permMat σ)ᵀ *ᵥ Sum.elim y u`. -/
theorem dynamicNetwork_iff_singularSystem {M N Q nₒ nₘ : ℕ}
    (nodes : Fin M → ARMAXNodeParams) (Λ : Matrix (Fin M) (Fin M) ℝ)
    (Ω : Matrix (Fin M) (Fin Q) ℝ)
    (σ : (Fin M × Fin N) ⊕ (Fin M × Fin N) ≃ Fin nₒ ⊕ Fin nₘ)
    (y u e : Fin M × Fin N → ℝ) (r : Fin Q × Fin N → ℝ) :
    ((∀ i : Fin M,
        SatisfiesARMAXRecursion (nodes i) (fun k ↦ y (i, k)) (fun k ↦ u (i, k))
          (fun k ↦ e (i, k))) ∧
      SatisfiesNetworkInterconnection Λ Ω y u r) ↔
      networkSystemMatrix nodes Λ σ *ᵥ permutedState σ y u +
        networkSystemOffset Ω r = Sum.elim e 0 := by
  have hperm : permMat σ *ᵥ permutedState σ y u = Sum.elim y u := by
    rw [permutedState, Matrix.mulVec_mulVec, permMat_mul_transpose, Matrix.one_mulVec]
  have hAx : networkSystemMatrix nodes Λ σ *ᵥ permutedState σ y u =
      Sum.elim (networkTy nodes N *ᵥ y - networkTu nodes N *ᵥ u)
        (u - (Λ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ y) := by
    rw [networkSystemMatrix, ← Matrix.mulVec_mulVec, hperm, unpermutedNetworkMatrix,
      Matrix.fromBlocks_mulVec]
    simp [Matrix.neg_mulVec, sub_eq_add_neg, add_comm]
  have hsum : networkSystemMatrix nodes Λ σ *ᵥ permutedState σ y u + networkSystemOffset Ω r =
      Sum.elim (networkTy nodes N *ᵥ y - networkTu nodes N *ᵥ u)
        (u - (Λ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ y +
          -((Ω ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ r)) := by
    rw [hAx, networkSystemOffset]
    ext (ik | ik) <;> simp
  rw [hsum]
  have hleft : (∀ i : Fin M,
      SatisfiesARMAXRecursion (nodes i) (fun k ↦ y (i, k)) (fun k ↦ u (i, k))
        (fun k ↦ e (i, k))) ↔
      networkTy nodes N *ᵥ y - networkTu nodes N *ᵥ u = e := by
    simp_rw [satisfiesARMAXRecursion_iff_normalized]
    constructor
    · intro h
      ext ⟨i, k⟩
      simp only [Pi.sub_apply, networkTy_mulVec, networkTu_mulVec]
      exact congrFun (h i) k
    · intro h i
      ext k
      have hik := congrFun h (i, k)
      simp only [Pi.sub_apply, networkTy_mulVec, networkTu_mulVec] at hik
      exact hik
  have hright : SatisfiesNetworkInterconnection Λ Ω y u r ↔
      u - (Λ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ y +
        -((Ω ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ r) = 0 := by
    rw [satisfiesNetworkInterconnection_iff_kronecker]
    constructor
    · intro h
      rw [h]
      abel
    · intro h
      ext ik
      have hik := congrFun h ik
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hik ⊢
      linarith
  rw [hleft, hright]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
  · intro h
    exact ⟨congrArg (· ∘ Sum.inl) h, congrArg (· ∘ Sum.inr) h⟩

/-- Schur-complement nonsingularity criterion (Section 4): the square network system matrix
`A = [[T_y, -T_u], [-Λ ⊗ I_N, I_{MN}]] Π_σ` (viewed on `(Fin M × Fin N) ⊕ (Fin M × Fin N)`) is
invertible if and only if `T_y - T_u (Λ ⊗ I_N)` is invertible. -/
theorem isUnit_networkSystemMatrix_iff {M N nₒ nₘ : ℕ}
    (nodes : Fin M → ARMAXNodeParams) (Λ : Matrix (Fin M) (Fin M) ℝ)
    (σ : (Fin M × Fin N) ⊕ (Fin M × Fin N) ≃ Fin nₒ ⊕ Fin nₘ) :
    IsUnit ((networkSystemMatrix nodes Λ σ).submatrix id σ) ↔
      IsUnit (networkTy nodes N - networkTu nodes N * (Λ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ))) := by
  rw [networkSystemMatrix_submatrix_right, unpermutedNetworkMatrix]
  let : Invertible (1 : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ) := invertibleOne
  rw [Matrix.isUnit_fromBlocks_iff_of_invertible₂₂]
  simp

/-- Well-posedness loop-gain corollary: `A` is invertible if and only if
`I - T_y⁻¹ T_u (Λ ⊗ I_N)` is invertible. -/
theorem isUnit_networkSystemMatrix_iff_one_sub {M N nₒ nₘ : ℕ}
    (nodes : Fin M → ARMAXNodeParams) (Λ : Matrix (Fin M) (Fin M) ℝ)
    (σ : (Fin M × Fin N) ⊕ (Fin M × Fin N) ≃ Fin nₒ ⊕ Fin nₘ) :
    IsUnit ((networkSystemMatrix nodes Λ σ).submatrix id σ) ↔
      IsUnit (1 - (networkTy nodes N)⁻¹ * networkTu nodes N *
        (Λ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ))) := by
  rw [isUnit_networkSystemMatrix_iff]
  have hTy : IsUnit (networkTy nodes N) := isUnit_networkTy nodes N
  have hTyDet : IsUnit (networkTy nodes N).det := (Matrix.isUnit_iff_isUnit_det _).mp hTy
  have hfac : networkTy nodes N - networkTu nodes N * (Λ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) =
      networkTy nodes N *
        (1 - (networkTy nodes N)⁻¹ * networkTu nodes N *
          (Λ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ))) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hTyDet, Matrix.one_mul]
  rw [hfac]
  obtain ⟨u, hu⟩ := hTy
  rw [← hu]
  exact ⟨fun h ↦ by simpa [mul_assoc] using (Units.isUnit u⁻¹).mul h, fun h ↦ u.isUnit.mul h⟩

end SingularSystem

end Papers.arxiv_2311_00369
