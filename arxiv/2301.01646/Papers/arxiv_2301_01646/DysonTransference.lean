module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oleg N. German, "An analogue of Mahler's transference theorem for multiplicative Diophantine
approximation", arXiv:2301.01646 (2023-01-04), https://arxiv.org/abs/2301.01646. Original paper
copyright (c) 2023 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.NumberTheory.GeometryOfNumbers.PseudocompoundTransference
public import Papers.arxiv_2301_01646.Basic

import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet

/-!
# Dyson's Transference Theorem via Mahler's Pseudocompound Transference

This module formalizes Section 2 of Oleg N. German's *An analogue of Mahler's transference theorem
for multiplicative Diophantine approximation* (`arXiv:2301.01646v1`), deriving Dyson's linear
Diophantine transference inequality from the German–Evdokimov pseudocompound formulation of
Mahler's transference theorem (`ZLattice.mahler_pseudocompound_transference`).

## Main declarations

* `primalLatticeMatrix`, `dualLatticeMatrix`, `det_primalLatticeMatrix`,
  `det_dualLatticeMatrix`, `primalLatticeMatrix_mulVec`,
  `dualLatticeMatrix_mulVec`: the unimodular block-triangular generating matrices for the
  primal and dual Diophantine approximation lattices.
* `primalLattice`, `dualLattice`, `mem_primalLattice_iff`,
  `mem_dualLattice_iff`, `covolume_primalLattice`, `covolume_dualLattice`,
  `dual_primalLattice_eq`: the full unit-covolume lattices $\Lambda(\Theta)$ and
  $\Lambda^\ast(\Theta)$ in $\mathbb{R}^{m+n}$, together with the duality identity
  $\Lambda(\Theta)^\vee = \Lambda^\ast(\Theta)$.
* `dysonPrimalBox`, `dysonDualBox`,
  `mem_dysonPrimalBox`, `mem_dysonDualBox`: the
  symmetric coordinate parallelepipeds $\mathcal{P}(t, \gamma)$ and $\mathcal{Q}(s, \delta)$.
* `diophantineExponent_eq_iSup_dysonPrimalBox`,
  `diophantineExponent_transpose_eq_iSup_dysonDualBox`: lattice-parallelepiped
  characterizations of $\omega(\Theta)$ and $\omega(\Theta^\intercal)$.
* `dysonDualBox_eq_pseudocompound`: the exact pseudocompound identity
  $\mathcal{Q}(s, \delta) = \mathcal{P}(t, \gamma)^\ast$ for $t = s^{((n-1)\delta + n)/(m+n-1)}$
  and $\gamma = (m\delta + m - 1) / ((n - 1)\delta + n)$.
* `dyson_transference_transpose_le`, `dyson_transference`: Dyson's transference
  inequality $\omega(\Theta^\intercal) \ge \frac{n\,\omega(\Theta) + n - 1}{(m - 1)\,\omega(\Theta)
  + m}$ for all $m, n \ge 1$ with $m + n \ge 3$.
* `diophantineExponent_transpose_sqrtTwoZero`,
  `dysonTransference_sqrtTwoZero_witness`: non-vacuity and sharpness witnesses on the
  $1 \times 2$ matrix $(\sqrt{2}, 0)$ and its $2 \times 1$ transpose.

## Source correspondence

Corresponds to Section 2 of `arXiv:2301.01646v1` (`main.tex` lines 256–365):
* `\label{def:pseudo_compound}` (`\eqref{eq:pseudo_compound}`): `EuclideanSpace.coordBox`,
  `EuclideanSpace.pseudocompoundWeights`, `EuclideanSpace.pseudocompound`
  (from `PaperLib.NumberTheory.GeometryOfNumbers.PseudocompoundTransference`).
* `\label{t:mahler_reformulated}`: `ZLattice.mahler_pseudocompound_transference`
  (from `PaperLib.NumberTheory.GeometryOfNumbers.PseudocompoundTransference`).
* `\eqref{eq:lattices_arbitrary_nm}`: `primalLatticeMatrix`, `dualLatticeMatrix`,
  `primalLattice`, `dualLattice`, `covolume_primalLattice`,
  `covolume_dualLattice`, `dual_primalLattice_eq`.
* `\eqref{eq:t_gamma_family_arbitrary_nm}`: `dysonPrimalBox`.
* `\eqref{eq:s_delta_family_arbitrary_nm}`: `dysonDualBox`.
* `\eqref{eq:omega_vs_parallelepipeds_arbitrary_nm}`:
  `diophantineExponent_eq_iSup_dysonPrimalBox`,
  `diophantineExponent_transpose_eq_iSup_dysonDualBox`.
* `\eqref{eq:Q_is_P_star_arbitrary_nm}`: `dysonDualBox_eq_pseudocompound`.
* `\eqref{eq:dyson_transference}`: `dyson_transference_transpose_le`,
  `dyson_transference`.

## Formalization Notes

* Minor typographical slip (`main.tex` line 362): the display prints
  $\omega(m\Theta^\intercal) + m - 1$ instead of $m\,\omega(\Theta^\intercal) + m - 1$
  (whereas lines 358 and 242 state the intended factor $m\,\omega(\Theta^\intercal)$).
-/

open Filter MeasureTheory Module Set Submodule
open scoped ENNReal BigOperators Pointwise RealInnerProductSpace

public section

namespace Papers.arxiv_2301_01646

open scoped Matrix

/-! ### 1. Primal and Dual Diophantine Lattices -/


/-- The unimodular lower block-triangular matrix
$\begin{pmatrix} \mathbf{I}_m & 0 \\ -\Theta & \mathbf{I}_n \end{pmatrix}$
generating the primal Diophantine lattice $\Lambda(\Theta) \subseteq \mathbb{R}^{m+n}$. -/
def primalLatticeMatrix {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 1 0 (-Θ) 1

/-- Definitional unfolding of `primalLatticeMatrix`. -/
theorem primalLatticeMatrix_def {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ) :
    primalLatticeMatrix Θ = Matrix.fromBlocks 1 0 (-Θ) 1 :=
  (rfl)

/-- The unimodular upper block-triangular matrix
$\begin{pmatrix} \mathbf{I}_m & \Theta^\intercal \\ 0 & \mathbf{I}_n \end{pmatrix}$
generating the dual Diophantine lattice $\Lambda^\ast(\Theta) \subseteq \mathbb{R}^{m+n}$. -/
def dualLatticeMatrix {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 1 Θᵀ 0 1

/-- Definitional unfolding of `dualLatticeMatrix`. -/
theorem dualLatticeMatrix_def {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ) :
    dualLatticeMatrix Θ = Matrix.fromBlocks 1 Θᵀ 0 1 :=
  (rfl)

/-- The primal lattice matrix `primalLatticeMatrix Θ` has determinant `1`. -/
@[simp]
theorem det_primalLatticeMatrix {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ) :
    (primalLatticeMatrix Θ).det = 1 := by
  rw [primalLatticeMatrix_def, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one,
    one_mul]

/-- The dual lattice matrix `dualLatticeMatrix Θ` has determinant `1`. -/
@[simp]
theorem det_dualLatticeMatrix {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ) :
    (dualLatticeMatrix Θ).det = 1 := by
  rw [dualLatticeMatrix_def, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one,
    one_mul]

/-- Action of `primalLatticeMatrix Θ` on a vector in `Fin m ⊕ Fin n → ℝ`. -/
@[simp, grind =]
theorem primalLatticeMatrix_mulVec {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ)
    (v : Fin m ⊕ Fin n → ℝ) :
    primalLatticeMatrix Θ *ᵥ v =
      Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr - Θ *ᵥ (v ∘ Sum.inl)) := by
  rw [primalLatticeMatrix_def, Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec,
    add_zero, Matrix.one_mulVec, Matrix.neg_mulVec, neg_add_eq_sub]

/-- Action of `dualLatticeMatrix Θ` on a vector in `Fin m ⊕ Fin n → ℝ`. -/
@[simp, grind =]
theorem dualLatticeMatrix_mulVec {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ)
    (v : Fin m ⊕ Fin n → ℝ) :
    dualLatticeMatrix Θ *ᵥ v =
      Sum.elim (v ∘ Sum.inl + Θᵀ *ᵥ (v ∘ Sum.inr)) (v ∘ Sum.inr) := by
  rw [dualLatticeMatrix_def, Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec,
    zero_add, Matrix.one_mulVec]

private lemma primalLatticeMatrix_mul_inv {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ) :
    primalLatticeMatrix Θ * Matrix.fromBlocks 1 0 Θ 1 = 1 := by
  rw [primalLatticeMatrix_def, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

private lemma primalLatticeMatrix_inv_mul {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ) :
    Matrix.fromBlocks 1 0 Θ 1 * primalLatticeMatrix Θ = 1 := by
  rw [primalLatticeMatrix_def, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

private lemma dualLatticeMatrix_mul_inv {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ) :
    dualLatticeMatrix Θ * Matrix.fromBlocks 1 (-Θᵀ) 0 1 = 1 := by
  rw [dualLatticeMatrix_def, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

private lemma dualLatticeMatrix_inv_mul {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ) :
    Matrix.fromBlocks 1 (-Θᵀ) 0 1 * dualLatticeMatrix Θ = 1 := by
  rw [dualLatticeMatrix_def, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

private lemma transpose_dualLatticeMatrix_mul_primalLatticeMatrix {n m : ℕ}
    (Θ : Matrix (Fin n) (Fin m) ℝ) :
    (dualLatticeMatrix Θ)ᵀ * primalLatticeMatrix Θ = 1 := by
  rw [dualLatticeMatrix_def, primalLatticeMatrix_def, Matrix.fromBlocks_transpose,
    Matrix.transpose_one, Matrix.transpose_zero, Matrix.transpose_transpose,
    Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

private noncomputable def mulVecEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N : Matrix ι ι ℝ) (hMN : M * N = 1) (hNM : N * M = 1) :
    EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun x := WithLp.toLp 2 (M *ᵥ x.ofLp)
  invFun x := WithLp.toLp 2 (N *ᵥ x.ofLp)
  map_add' x y := by ext i; simp [Matrix.mulVec_add]
  map_smul' c x := by ext i; simp [Matrix.mulVec_smul]
  left_inv x := by ext i; simp [Matrix.mulVec_mulVec, hNM]
  right_inv x := by ext i; simp [Matrix.mulVec_mulVec, hMN]

private noncomputable def matrixBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N : Matrix ι ι ℝ) (hMN : M * N = 1) (hNM : N * M = 1) :
    Basis ι ℝ (EuclideanSpace ℝ ι) :=
  (EuclideanSpace.basisFun ι ℝ).toBasis.map (mulVecEquiv M N hMN hNM)

private lemma matrixBasis_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N : Matrix ι ι ℝ) (hMN : M * N = 1) (hNM : N * M = 1) (j : ι) :
    matrixBasis M N hMN hNM j = WithLp.toLp 2 (M.col j) := by
  ext i
  simp [matrixBasis, mulVecEquiv, EuclideanSpace.basisFun_apply]

private lemma span_range_matrixBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N : Matrix ι ι ℝ) (hMN : M * N = 1) (hNM : N * M = 1) :
    Submodule.span ℤ (Set.range fun j ↦ WithLp.toLp 2 (M.col j)) =
      Submodule.span ℤ (Set.range (matrixBasis M N hMN hNM)) := by
  congr 1
  ext x
  simp [matrixBasis_apply]

private lemma covolume_span_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N : Matrix ι ι ℝ) (hMN : M * N = 1) (hNM : N * M = 1) (hdet : M.det = 1) :
    ZLattice.covolume (Submodule.span ℤ (Set.range fun j ↦ WithLp.toLp 2 (M.col j))) = 1 := by
  let b := matrixBasis M N hMN hNM
  let o := EuclideanSpace.basisFun ι ℝ
  have hspan : Submodule.span ℤ (Set.range fun j ↦ WithLp.toLp 2 (M.col j)) =
      Submodule.span ℤ (Set.range b) := span_range_matrixBasis M N hMN hNM
  have hmat : o.toBasis.toMatrix ((↑) ∘ b.restrictScalars ℤ) = M := by
    ext i j
    simp [Basis.toMatrix_apply, o, b, matrixBasis_apply, Matrix.col_apply]
  rw [hspan, ZLattice.covolume_eq_det_mul_measureReal (Submodule.span ℤ (Set.range b)) volume
    (b.restrictScalars ℤ) o.toBasis, o.volume_real_fundamentalDomain, mul_one, Basis.det_apply,
    hmat, hdet, abs_one]

private lemma mem_span_matrix_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N : Matrix ι ι ℝ) (hMN : M * N = 1) (hNM : N * M = 1)
    {z : EuclideanSpace ℝ ι} :
    z ∈ Submodule.span ℤ (Set.range fun j ↦ WithLp.toLp 2 (M.col j)) ↔
      ∃ c : ι → ℤ, z = WithLp.toLp 2 (M *ᵥ fun j ↦ (c j : ℝ)) := by
  let b := matrixBasis M N hMN hNM
  rw [span_range_matrixBasis M N hMN hNM, b.mem_span_iff_repr_mem ℤ]
  constructor
  · intro h
    choose c hc using fun j ↦ h j
    refine ⟨c, ?_⟩
    apply b.repr.injective
    ext j
    have hrepr : b.repr (WithLp.toLp 2 (M *ᵥ fun i ↦ (c i : ℝ))) j = (c j : ℝ) := by
      simp [b, matrixBasis, mulVecEquiv, Matrix.mulVec_mulVec, hNM]
    rw [hrepr]
    exact (hc j).symm
  · rintro ⟨c, rfl⟩ j
    refine ⟨c j, ?_⟩
    simp [b, matrixBasis, mulVecEquiv, Matrix.mulVec_mulVec, hNM]

/-- The primal Diophantine lattice
$\Lambda(\Theta) = \begin{pmatrix} \mathbf{I}_m & 0 \\ -\Theta & \mathbf{I}_n \end{pmatrix}
\mathbb{Z}^{m+n}$ in `EuclideanSpace ℝ (Fin m ⊕ Fin n)`. -/
noncomputable def primalLattice {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin m ⊕ Fin n)) :=
  Submodule.span ℤ (Set.range fun j ↦ WithLp.toLp 2 ((primalLatticeMatrix Θ).col j))

/-- Definitional unfolding of `primalLattice`. -/
theorem primalLattice_def {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ) :
    primalLattice Θ =
      Submodule.span ℤ (Set.range fun j ↦ WithLp.toLp 2 ((primalLatticeMatrix Θ).col j)) :=
  (rfl)

/-- Membership in `primalLattice Θ`: `z` belongs to $\Lambda(\Theta)$ if and only if
$z = (\vec x, \vec y - \Theta \vec x)$ for integer vectors $\vec x \in \mathbb{Z}^m$ and
$\vec y \in \mathbb{Z}^n$. -/
theorem mem_primalLattice_iff {n m : ℕ} {Θ : Matrix (Fin n) (Fin m) ℝ}
    {z : EuclideanSpace ℝ (Fin m ⊕ Fin n)} :
    z ∈ primalLattice Θ ↔
      ∃ (x : Fin m → ℤ) (y : Fin n → ℤ),
        (∀ j, z (Sum.inl j) = x j) ∧ (∀ i, z (Sum.inr i) = y i - ∑ j, Θ i j * x j) := by
  rw [primalLattice_def, mem_span_matrix_iff _ _ (primalLatticeMatrix_mul_inv Θ)
    (primalLatticeMatrix_inv_mul Θ)]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun j ↦ c (Sum.inl j), fun i ↦ c (Sum.inr i), fun j ↦ ?_, fun i ↦ ?_⟩
    · rw [PiLp.toLp_apply, primalLatticeMatrix_mulVec]
      simp
    · rw [PiLp.toLp_apply, primalLatticeMatrix_mulVec]
      simp [Matrix.mulVec, dotProduct]
  · rintro ⟨x, y, hx, hy⟩
    refine ⟨Sum.elim x y, ?_⟩
    ext (j | i)
    · rw [PiLp.toLp_apply, primalLatticeMatrix_mulVec]
      simpa using hx j
    · rw [PiLp.toLp_apply, primalLatticeMatrix_mulVec]
      simpa [Matrix.mulVec, dotProduct] using hy i

/-- `primalLattice Θ` has the discrete topology. -/
instance instDiscreteTopologyPrimalLattice {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ) :
    DiscreteTopology (primalLattice Θ) := by
  rw [primalLattice_def, span_range_matrixBasis _ _ (primalLatticeMatrix_mul_inv Θ)
    (primalLatticeMatrix_inv_mul Θ)]
  infer_instance

/-- `primalLattice Θ` is a full `ℤ`-lattice in `EuclideanSpace ℝ (Fin m ⊕ Fin n)`. -/
instance instIsZLatticePrimalLattice {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ) :
    IsZLattice ℝ (primalLattice Θ) where
  span_top := by
    rw [primalLattice_def, span_range_matrixBasis _ _ (primalLatticeMatrix_mul_inv Θ)
      (primalLatticeMatrix_inv_mul Θ)]
    exact IsZLattice.span_top

/-- The primal Diophantine lattice `primalLattice Θ` has covolume `1`. -/
@[simp]
theorem covolume_primalLattice {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ) :
    ZLattice.covolume (primalLattice Θ) = 1 := by
  rw [primalLattice_def]
  exact covolume_span_matrix _ _ (primalLatticeMatrix_mul_inv Θ)
    (primalLatticeMatrix_inv_mul Θ) (det_primalLatticeMatrix Θ)

/-- The dual Diophantine lattice
$\Lambda^\ast(\Theta) = \begin{pmatrix} \mathbf{I}_m & \Theta^\intercal \\ 0 & \mathbf{I}_n
\end{pmatrix} \mathbb{Z}^{m+n}$ in `EuclideanSpace ℝ (Fin m ⊕ Fin n)`. -/
noncomputable def dualLattice {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin m ⊕ Fin n)) :=
  Submodule.span ℤ (Set.range fun j ↦ WithLp.toLp 2 ((dualLatticeMatrix Θ).col j))

/-- Definitional unfolding of `dualLattice`. -/
theorem dualLattice_def {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ) :
    dualLattice Θ =
      Submodule.span ℤ (Set.range fun j ↦ WithLp.toLp 2 ((dualLatticeMatrix Θ).col j)) :=
  (rfl)

/-- Membership in `dualLattice Θ`: `z` belongs to $\Lambda^\ast(\Theta)$ if and only if
$z = (\vec x + \Theta^\intercal \vec y, \vec y)$ for integer vectors $\vec x \in \mathbb{Z}^m$ and
$\vec y \in \mathbb{Z}^n$. -/
theorem mem_dualLattice_iff {n m : ℕ} {Θ : Matrix (Fin n) (Fin m) ℝ}
    {z : EuclideanSpace ℝ (Fin m ⊕ Fin n)} :
    z ∈ dualLattice Θ ↔
      ∃ (x : Fin m → ℤ) (y : Fin n → ℤ),
        (∀ j, z (Sum.inl j) = x j + ∑ i, Θᵀ j i * y i) ∧ (∀ i, z (Sum.inr i) = y i) := by
  rw [dualLattice_def, mem_span_matrix_iff _ _ (dualLatticeMatrix_mul_inv Θ)
    (dualLatticeMatrix_inv_mul Θ)]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun j ↦ c (Sum.inl j), fun i ↦ c (Sum.inr i), fun j ↦ ?_, fun i ↦ ?_⟩
    · rw [PiLp.toLp_apply, dualLatticeMatrix_mulVec]
      simp [Matrix.mulVec, dotProduct]
    · rw [PiLp.toLp_apply, dualLatticeMatrix_mulVec]
      simp
  · rintro ⟨x, y, hx, hy⟩
    refine ⟨Sum.elim x y, ?_⟩
    ext (j | i)
    · rw [PiLp.toLp_apply, dualLatticeMatrix_mulVec]
      simpa [Matrix.mulVec, dotProduct] using hx j
    · rw [PiLp.toLp_apply, dualLatticeMatrix_mulVec]
      simpa using hy i

/-- `dualLattice Θ` has the discrete topology. -/
instance instDiscreteTopologyDualLattice {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ) :
    DiscreteTopology (dualLattice Θ) := by
  rw [dualLattice_def, span_range_matrixBasis _ _ (dualLatticeMatrix_mul_inv Θ)
    (dualLatticeMatrix_inv_mul Θ)]
  infer_instance

/-- `dualLattice Θ` is a full `ℤ`-lattice in `EuclideanSpace ℝ (Fin m ⊕ Fin n)`. -/
instance instIsZLatticeDualLattice {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ) :
    IsZLattice ℝ (dualLattice Θ) where
  span_top := by
    rw [dualLattice_def, span_range_matrixBasis _ _ (dualLatticeMatrix_mul_inv Θ)
      (dualLatticeMatrix_inv_mul Θ)]
    exact IsZLattice.span_top

/-- The dual Diophantine lattice `dualLattice Θ` has covolume `1`. -/
@[simp]
theorem covolume_dualLattice {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ) :
    ZLattice.covolume (dualLattice Θ) = 1 := by
  rw [dualLattice_def]
  exact covolume_span_matrix _ _ (dualLatticeMatrix_mul_inv Θ)
    (dualLatticeMatrix_inv_mul Θ) (det_dualLatticeMatrix Θ)

/-- The Euclidean dual lattice of `primalLattice Θ` is `dualLattice Θ`. -/
@[simp]
theorem dual_primalLattice_eq {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ) :
    ZLattice.dual (primalLattice Θ) = dualLattice Θ := by
  let b := matrixBasis (primalLatticeMatrix Θ) (Matrix.fromBlocks 1 0 Θ 1)
    (primalLatticeMatrix_mul_inv Θ) (primalLatticeMatrix_inv_mul Θ)
  let d := matrixBasis (dualLatticeMatrix Θ) (Matrix.fromBlocks 1 (-Θᵀ) 0 1)
    (dualLatticeMatrix_mul_inv Θ) (dualLatticeMatrix_inv_mul Θ)
  have hinner : ∀ i j : Fin m ⊕ Fin n, ⟪d i, b j⟫ = if j = i then 1 else 0 := by
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [d, b, matrixBasis_apply, WithLp.ofLp_toLp]
    have hdot :
        (primalLatticeMatrix Θ).col j ⬝ᵥ star ((dualLatticeMatrix Θ).col i) =
          ((dualLatticeMatrix Θ)ᵀ * primalLatticeMatrix Θ) i j := by
      simp [dotProduct, Matrix.mul_apply, Matrix.col_apply, mul_comm]
    rw [hdot, transpose_dualLatticeMatrix_mul_primalLatticeMatrix, Matrix.one_apply]
    simp only [@eq_comm _ i j]
  have hdb :
      LinearMap.BilinForm.dualBasis (innerₗ (EuclideanSpace ℝ (Fin m ⊕ Fin n)))
        TauCeti.nondegenerate_inner b = ⇑d := by
    rw [LinearMap.BilinForm.dualBasis_eq_iff]
    intro i j
    simpa [innerₗ_apply_apply] using hinner i j
  rw [primalLattice_def, dualLattice_def,
    span_range_matrixBasis _ _ (primalLatticeMatrix_mul_inv Θ) (primalLatticeMatrix_inv_mul Θ),
    span_range_matrixBasis _ _ (dualLatticeMatrix_mul_inv Θ) (dualLatticeMatrix_inv_mul Θ),
    ZLattice.dual_span_basis, hdb]


/-! ### 2. Dyson Parallelepipeds and Lattice Equivalence -/


/-- The primal Dyson coordinate parallelepiped
$\mathcal{P}(t, \gamma) = \{\vec z \in \mathbb{R}^{m+n} \mid |z_j| \le t \ (j < m),\ |z_{m+i}|
\le t^{-\gamma} \ (i < n)\}$. -/
noncomputable def dysonPrimalBox {m n : ℕ} (t γ : ℝ) : Set (EuclideanSpace ℝ (Fin m ⊕ Fin n)) :=
  EuclideanSpace.coordBox (Sum.elim (fun _ ↦ t) (fun _ ↦ t ^ (-γ)))

/-- Definitional unfolding of `dysonPrimalBox`. -/
theorem dysonPrimalBox_def {m n : ℕ} (t γ : ℝ) :
    dysonPrimalBox (m := m) (n := n) t γ =
      EuclideanSpace.coordBox (Sum.elim (fun _ ↦ t) (fun _ ↦ t ^ (-γ))) :=
  (rfl)

/-- Membership in `dysonPrimalBox t γ`. -/
@[simp, grind =]
theorem mem_dysonPrimalBox {m n : ℕ} {t γ : ℝ} {z : EuclideanSpace ℝ (Fin m ⊕ Fin n)} :
    z ∈ dysonPrimalBox t γ ↔
      (∀ j : Fin m, |z (Sum.inl j)| ≤ t) ∧ (∀ i : Fin n, |z (Sum.inr i)| ≤ t ^ (-γ)) := by
  rw [dysonPrimalBox_def, EuclideanSpace.mem_coordBox, Sum.forall]
  simp

/-- The dual Dyson coordinate parallelepiped
$\mathcal{Q}(s, \delta) = \{\vec z \in \mathbb{R}^{m+n} \mid |z_j| \le s^{-\delta} \ (j < m),\
|z_{m+i}| \le s \ (i < n)\}$. -/
noncomputable def dysonDualBox {m n : ℕ} (s δ : ℝ) : Set (EuclideanSpace ℝ (Fin m ⊕ Fin n)) :=
  EuclideanSpace.coordBox (Sum.elim (fun _ ↦ s ^ (-δ)) (fun _ ↦ s))

/-- Definitional unfolding of `dysonDualBox`. -/
theorem dysonDualBox_def {m n : ℕ} (s δ : ℝ) :
    dysonDualBox (m := m) (n := n) s δ =
      EuclideanSpace.coordBox (Sum.elim (fun _ ↦ s ^ (-δ)) (fun _ ↦ s)) :=
  (rfl)

/-- Membership in `dysonDualBox s δ`. -/
@[simp, grind =]
theorem mem_dysonDualBox {m n : ℕ} {s δ : ℝ} {z : EuclideanSpace ℝ (Fin m ⊕ Fin n)} :
    z ∈ dysonDualBox s δ ↔
      (∀ j : Fin m, |z (Sum.inl j)| ≤ s ^ (-δ)) ∧ (∀ i : Fin n, |z (Sum.inr i)| ≤ s) := by
  rw [dysonDualBox_def, EuclideanSpace.mem_coordBox, Sum.forall]
  simp



private lemma diophantineApproximationBound_div {n m : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Θ : Matrix (Fin n) (Fin m) ℝ) : diophantineApproximationBound Θ ((m : ℝ) / n) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [diophantineApproximationBound_def]
  intro t₀
  set t : ℝ := max t₀ 1 + 1
  have ht₀ : t₀ < t := by simp only [t]; linarith [le_max_left t₀ 1]
  have ht₁ : 1 < t := by simp only [t]; linarith [le_max_right t₀ 1]
  obtain ⟨x, y, hx, hxt, hyt⟩ := Θ.dirichlet_linearForms ht₁
  refine ⟨t, ht₀, x, y, hx, hxt, fun i ↦ ?_⟩
  simpa [Fintype.card_fin, neg_div] using hyt i

private lemma exists_dysonPrimalBox_of_diophantineApproximationBound {n m : ℕ}
    {Θ : Matrix (Fin n) (Fin m) ℝ} {γ : ℝ} (hγ : diophantineApproximationBound Θ γ) :
    ∀ t₀ : ℝ, ∃ t > t₀, ∃ z ∈ dysonPrimalBox (m := m) (n := n) t γ ∩ primalLattice Θ, z ≠ 0 := by
  rw [diophantineApproximationBound_def] at hγ
  intro t₀
  obtain ⟨t, ht₀, x, y, hx, hxt, hyt⟩ := hγ t₀
  refine ⟨t, ht₀, WithLp.toLp 2 (Sum.elim (fun j ↦ (x j : ℝ))
    (fun i ↦ (y i : ℝ) - ∑ j, Θ i j * x j)), ⟨?_, ?_⟩, ?_⟩
  · rw [mem_dysonPrimalBox]
    refine ⟨fun j ↦ by simpa using hxt j, fun i ↦ ?_⟩
    simpa [abs_sub_comm] using hyt i
  · rw [SetLike.mem_coe, mem_primalLattice_iff]
    exact ⟨x, y, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · intro h0
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin m ⊕ Fin n) ↦ v (Sum.inl j)) h0
    simp only [Sum.elim_inl, PiLp.zero_apply, Int.cast_eq_zero] at hcoord
    exact hj hcoord

private lemma diophantineApproximationBound_of_dysonPrimalBox {n m : ℕ}
    (hm : 0 < m) (hn : 0 < n) {Θ : Matrix (Fin n) (Fin m) ℝ} {γ : ℝ}
    (hγ_min : (m : ℝ) / n ≤ γ)
    (hbox : ∀ t₀ : ℝ, ∃ t > t₀,
      ∃ z ∈ dysonPrimalBox (m := m) (n := n) t γ ∩ primalLattice Θ, z ≠ 0) :
    diophantineApproximationBound Θ γ := by
  rw [diophantineApproximationBound_def]
  intro t₀
  obtain ⟨t, ht₁, z, ⟨hz_box, hz_lat⟩, hz0⟩ := hbox (max t₀ 1)
  have ht₀ : t₀ < t := (le_max_left t₀ 1).trans_lt ht₁
  have h1_lt_t : 1 < t := (le_max_right t₀ 1).trans_lt ht₁
  rw [mem_dysonPrimalBox] at hz_box
  rw [SetLike.mem_coe, mem_primalLattice_iff] at hz_lat
  obtain ⟨x, y, hzx, hzy⟩ := hz_lat
  have hx : x ≠ 0 := by
    intro hx0
    have hy0 : y = 0 := by
      ext i
      have hγ_pos : 0 < γ :=
        lt_of_lt_of_le (div_pos (Nat.cast_pos.2 hm) (Nat.cast_pos.2 hn)) hγ_min
      have hpow_lt : t ^ (-γ) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg h1_lt_t (neg_lt_zero.2 hγ_pos)
      have hyi : |(y i : ℝ)| < 1 := by
        have hzi := hzy i
        simp only [hx0, Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero,
          sub_zero] at hzi
        calc
          |(y i : ℝ)| = |z (Sum.inr i)| := by rw [hzi]
          _ ≤ t ^ (-γ) := hz_box.2 i
          _ < 1 := hpow_lt
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast hyi)
    apply hz0
    ext (j | i)
    · simp [hzx j, hx0]
    · simp [hzy i, hx0, hy0]
  refine ⟨t, ht₀, x, y, hx, fun j ↦ ?_, fun i ↦ ?_⟩
  · simpa [hzx j] using hz_box.1 j
  · simpa [abs_sub_comm, hzy i] using hz_box.2 i

private lemma exists_dysonDualBox_of_diophantineApproximationBound {n m : ℕ}
    {Θ : Matrix (Fin n) (Fin m) ℝ} {δ : ℝ} (hδ : diophantineApproximationBound Θᵀ δ) :
    ∀ s₀ : ℝ, ∃ s > s₀, ∃ z ∈ dysonDualBox (m := m) (n := n) s δ ∩ dualLattice Θ, z ≠ 0 := by
  rw [diophantineApproximationBound_def] at hδ
  intro s₀
  obtain ⟨s, hs₀, y, x, hy, hys, hxs⟩ := hδ s₀
  refine ⟨s, hs₀, WithLp.toLp 2 (Sum.elim (fun j ↦ ((-x) j : ℝ) + ∑ i, Θᵀ j i * y i)
    (fun i ↦ (y i : ℝ))), ⟨?_, ?_⟩, ?_⟩
  · rw [mem_dysonDualBox]
    refine ⟨fun j ↦ ?_, fun i ↦ by simpa using hys i⟩
    have heq : ((-x) j : ℝ) + ∑ i, Θᵀ j i * y i = ∑ i, Θᵀ j i * y i - x j := by
      simp only [Pi.neg_apply, Int.cast_neg]
      ring
    rw [PiLp.toLp_apply, Sum.elim_inl, heq]
    exact hxs j
  · rw [SetLike.mem_coe, mem_dualLattice_iff]
    exact ⟨-x, y, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · intro h0
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin m ⊕ Fin n) ↦ v (Sum.inr i)) h0
    simp only [Sum.elim_inr, PiLp.zero_apply, Int.cast_eq_zero] at hcoord
    exact hi hcoord

private lemma diophantineApproximationBound_of_dysonDualBox {n m : ℕ}
    (hm : 0 < m) (hn : 0 < n) {Θ : Matrix (Fin n) (Fin m) ℝ} {δ : ℝ}
    (hδ_min : (n : ℝ) / m ≤ δ)
    (hbox : ∀ s₀ : ℝ, ∃ s > s₀,
      ∃ z ∈ dysonDualBox (m := m) (n := n) s δ ∩ dualLattice Θ, z ≠ 0) :
    diophantineApproximationBound Θᵀ δ := by
  rw [diophantineApproximationBound_def]
  intro s₀
  obtain ⟨s, hs₁, z, ⟨hz_box, hz_lat⟩, hz0⟩ := hbox (max s₀ 1)
  have hs₀ : s₀ < s := (le_max_left s₀ 1).trans_lt hs₁
  have h1_lt_s : 1 < s := (le_max_right s₀ 1).trans_lt hs₁
  rw [mem_dysonDualBox] at hz_box
  rw [SetLike.mem_coe, mem_dualLattice_iff] at hz_lat
  obtain ⟨x, y, hzx, hzy⟩ := hz_lat
  have hy : y ≠ 0 := by
    intro hy0
    have hx0 : x = 0 := by
      ext j
      have hδ_pos : 0 < δ :=
        lt_of_lt_of_le (div_pos (Nat.cast_pos.2 hn) (Nat.cast_pos.2 hm)) hδ_min
      have hpow_lt : s ^ (-δ) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg h1_lt_s (neg_lt_zero.2 hδ_pos)
      have hxj : |(x j : ℝ)| < 1 := by
        have hzj := hzx j
        simp only [hy0, Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero,
          add_zero] at hzj
        calc
          |(x j : ℝ)| = |z (Sum.inl j)| := by rw [hzj]
          _ ≤ s ^ (-δ) := hz_box.1 j
          _ < 1 := hpow_lt
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast hxj)
    apply hz0
    ext (j | i)
    · simp [hzx j, hx0, hy0]
    · simp [hzy i, hy0]
  refine ⟨s, hs₀, y, -x, hy, fun i ↦ ?_, fun j ↦ ?_⟩
  · simpa [hzy i] using hz_box.2 i
  · have heq : ∑ i, Θᵀ j i * y i - ((-x) j : ℝ) = z (Sum.inl j) := by
      rw [hzx j]
      simp [sub_eq_add_neg, add_comm]
    rw [heq]
    exact hz_box.1 j

/-- Parallelepiped-lattice characterization of the ordinary Diophantine exponent $\omega(\Theta)$:
$\omega(\Theta) = \sup\{\gamma \ge m/n \mid \forall t_0 \in \mathbb{R},\ \exists t > t_0:\
\mathcal{P}(t, \gamma) \cap \Lambda(\Theta) \neq \{\vec 0\}\}$. -/
theorem diophantineExponent_eq_iSup_dysonPrimalBox {n m : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Θ : Matrix (Fin n) (Fin m) ℝ) :
    diophantineExponent Θ =
      ⨆ (γ : ℝ) (_ : (m : ℝ) / n ≤ γ ∧
        ∀ t₀ : ℝ, ∃ t > t₀, ∃ z ∈ dysonPrimalBox (m := m) (n := n) t γ ∩ primalLattice Θ, z ≠ 0),
        ENNReal.ofReal γ := by
  refine le_antisymm ?_ ?_
  · refine diophantineExponent_le_iff.2 fun γ hγ ↦ ?_
    rcases le_or_gt ((m : ℝ) / n) γ with hge | hlt
    · exact le_iSup_of_le γ
        (le_iSup_of_le ⟨hge, exists_dysonPrimalBox_of_diophantineApproximationBound hγ⟩ le_rfl)
    · have hmin : (m : ℝ) / n ≤ (m : ℝ) / n := le_rfl
      have hbox := exists_dysonPrimalBox_of_diophantineApproximationBound
        (diophantineApproximationBound_div hm hn Θ)
      exact (ENNReal.ofReal_le_ofReal hlt.le).trans
        (le_iSup_of_le ((m : ℝ) / n) (le_iSup_of_le ⟨hmin, hbox⟩ le_rfl))
  · refine iSup₂_le fun γ ⟨hge, hbox⟩ ↦ ?_
    exact le_diophantineExponent (diophantineApproximationBound_of_dysonPrimalBox hm hn hge hbox)

/-- Parallelepiped-lattice characterization of the transposed Diophantine exponent
$\omega(\Theta^\intercal)$:
$\omega(\Theta^\intercal) = \sup\{\delta \ge n/m \mid \forall s_0 \in \mathbb{R},\ \exists s > s_0:\
\mathcal{Q}(s, \delta) \cap \Lambda^\ast(\Theta) \neq \{\vec 0\}\}$. -/
theorem diophantineExponent_transpose_eq_iSup_dysonDualBox {n m : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Θ : Matrix (Fin n) (Fin m) ℝ) :
    diophantineExponent Θᵀ =
      ⨆ (δ : ℝ) (_ : (n : ℝ) / m ≤ δ ∧
        ∀ s₀ : ℝ, ∃ s > s₀, ∃ z ∈ dysonDualBox (m := m) (n := n) s δ ∩ dualLattice Θ, z ≠ 0),
        ENNReal.ofReal δ := by
  refine le_antisymm ?_ ?_
  · refine diophantineExponent_le_iff.2 fun δ hδ ↦ ?_
    rcases le_or_gt ((n : ℝ) / m) δ with hge | hlt
    · exact le_iSup_of_le δ
        (le_iSup_of_le ⟨hge, exists_dysonDualBox_of_diophantineApproximationBound hδ⟩ le_rfl)
    · have hmin : (n : ℝ) / m ≤ (n : ℝ) / m := le_rfl
      have hbox := exists_dysonDualBox_of_diophantineApproximationBound
        (diophantineApproximationBound_div hn hm Θᵀ)
      exact (ENNReal.ofReal_le_ofReal hlt.le).trans
        (le_iSup_of_le ((n : ℝ) / m) (le_iSup_of_le ⟨hmin, hbox⟩ le_rfl))
  · refine iSup₂_le fun δ ⟨hge, hbox⟩ ↦ ?_
    exact le_diophantineExponent (diophantineApproximationBound_of_dysonDualBox hm hn hge hbox)


/-! ### 3. Pseudocompound Identity and Dyson's Transference Theorem -/


/-- **Pseudocompound identification**: for $m, n \ge 1$ with $m + n \ge 3$, $s > 0$, and
$\delta \ge 0$, setting $t = s^{((n - 1)\delta + n) / (m + n - 1)}$ and
$\gamma = (m\delta + m - 1) / ((n - 1)\delta + n)$, the dual Dyson parallelepiped
$\mathcal{Q}(s, \delta)$ equals the pseudocompound $\mathcal{P}(t, \gamma)^\ast$. -/
theorem dysonDualBox_eq_pseudocompound {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : 3 ≤ m + n)
    {s δ : ℝ} (hs : 0 < s) (hδ : 0 ≤ δ) :
    let t := s ^ ((((n : ℝ) - 1) * δ + n) / ((m : ℝ) + n - 1))
    let γ := ((m : ℝ) * δ + m - 1) / (((n : ℝ) - 1) * δ + n)
    dysonDualBox (m := m) (n := n) s δ =
      EuclideanSpace.pseudocompound (Sum.elim (fun _ ↦ t) (fun _ ↦ t ^ (-γ))) := by
  intro t γ
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmn1 : (3 : ℝ) ≤ m + n := by exact_mod_cast hmn
  have hA_pos : 0 < ((n : ℝ) - 1) * δ + n := by nlinarith [mul_nonneg (sub_nonneg.2 hn1) hδ]
  have hD_pos : 0 < (m : ℝ) + n - 1 := by linarith
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hs _
  let η : Fin m ⊕ Fin n → ℝ := Sum.elim (fun _ ↦ t) (fun _ ↦ t ^ (-γ))
  have hprod : ∏ k : Fin m ⊕ Fin n, η k = t ^ ((m : ℝ) - n * γ) := by
    rw [Fintype.prod_sum_type]
    simp only [η, Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Real.rpow_natCast t m, ← Real.rpow_natCast (t ^ (-γ)) n,
      ← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos, sub_eq_add_neg, neg_mul, mul_comm γ n]
  have hw : EuclideanSpace.pseudocompoundWeights η = Sum.elim (fun _ ↦ s ^ (-δ)) (fun _ ↦ s) := by
    ext k
    rw [EuclideanSpace.pseudocompoundWeights_apply, hprod]
    cases k with
    | inl j =>
      simp only [η, Sum.elim_inl]
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht_pos]
      have hexp :
          ((((n : ℝ) - 1) * δ + n) / ((m : ℝ) + n - 1)) * (-1 + ((m : ℝ) - n * γ)) = -δ := by
        dsimp [γ]
        field_simp [hA_pos.ne', hD_pos.ne']
        ring
      rw [← Real.rpow_mul hs.le, hexp]
    | inr i =>
      simp only [η, Sum.elim_inr]
      rw [← Real.rpow_neg ht_pos.le, neg_neg, ← Real.rpow_add ht_pos]
      have hexp :
          ((((n : ℝ) - 1) * δ + n) / ((m : ℝ) + n - 1)) * (γ + ((m : ℝ) - n * γ)) = 1 := by
        dsimp [γ]
        field_simp [hA_pos.ne', hD_pos.ne']
        ring
      rw [← Real.rpow_mul hs.le, hexp, Real.rpow_one]
  rw [dysonDualBox_def, EuclideanSpace.pseudocompound_def, hw]



/-- **Dyson's transference theorem (dual-to-primal form)**: for every $n \times m$ real matrix
$\Theta$ with $m, n \ge 1$ and $m + n \ge 3$,
$$\frac{m\,\omega(\Theta^\intercal) + m - 1}{(n - 1)\,\omega(\Theta^\intercal) + n} \le
  \omega(\Theta).$$ -/
theorem dyson_transference_transpose_le {n m : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : 3 ≤ m + n)
    (Θ : Matrix (Fin n) (Fin m) ℝ) :
    dysonTransferenceMap n m (diophantineExponent Θᵀ) ≤ diophantineExponent Θ := by
  refine dysonTransferenceMap_le_of_forall_lt hn hm (div_le_diophantineExponent hm hn Θ)
    fun δ hδ_min hδ_lt ↦ ?_
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmn1 : (3 : ℝ) ≤ m + n := by exact_mod_cast hmn
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hn_pos hm_pos) hδ_min
  have hA_pos : 0 < ((n : ℝ) - 1) * δ + n := by nlinarith [mul_nonneg (sub_nonneg.2 hn1) hδ_pos.le]
  have hD_pos : 0 < (m : ℝ) + n - 1 := by linarith
  set γ : ℝ := ((m : ℝ) * δ + m - 1) / (((n : ℝ) - 1) * δ + n)
  have hγ_ge : (m : ℝ) / n ≤ γ := by
    rw [div_le_div_iff₀ hn_pos hA_pos]
    have hmul : (n : ℝ) ≤ m * δ := (div_le_iff₀ hm_pos).1 hδ_min |>.trans_eq (mul_comm δ m)
    nlinarith
  have hγ_pos : 0 < γ := (div_pos hm_pos hn_pos).trans_le hγ_ge
  have hbound_T : diophantineApproximationBound Θᵀ δ := exists_diophantineApprox_of_lt hδ_lt
  have hQ_exists := exists_dysonDualBox_of_diophantineApproximationBound hbound_T
  refine ofReal_le_diophantineExponent_of_forall_lt fun γ' hγ' ↦ ?_
  rw [diophantineApproximationBound_def]
  intro t₀
  set ε : ℝ := γ - γ'
  have hε_pos : 0 < ε := sub_pos.2 hγ'
  set c : ℝ := Real.sqrt (m + n) ^ ((1 : ℝ) / ((m : ℝ) + n - 1))
  have hsqrt_gt : 1 < Real.sqrt (m + n) := by
    simpa using Real.sqrt_lt_sqrt zero_le_one (by linarith : (1 : ℝ) < m + n)
  have hc_gt : 1 < c := Real.one_lt_rpow hsqrt_gt (one_div_pos.2 hD_pos)
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt
  set T₀ : ℝ := max (max t₀ 1) (max (c ^ ((1 + γ) / ε)) (c ^ (1 / γ)))
  have hT₀_pos : 0 < T₀ := by
    have : 1 ≤ T₀ := (le_max_right t₀ 1).trans (le_max_left _ _)
    linarith
  set α : ℝ := (((n : ℝ) - 1) * δ + n) / ((m : ℝ) + n - 1)
  have hα_pos : 0 < α := div_pos hA_pos hD_pos
  obtain ⟨s, hs, w, ⟨hw_box, hw_lat⟩, hw0⟩ := hQ_exists (max 1 (T₀ ^ (1 / α)))
  have hs_gt1 : 1 < s := (le_max_left 1 _).trans_lt hs
  have hs_pos : 0 < s := zero_lt_one.trans hs_gt1
  have hs_pow : T₀ ^ (1 / α) < s := (le_max_right 1 _).trans_lt hs
  set t : ℝ := s ^ α
  have ht_gt_T₀ : T₀ < t := by
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hT₀_pos.le _) hs_pow hα_pos
    rwa [← Real.rpow_mul hT₀_pos.le, one_div_mul_cancel hα_pos.ne', Real.rpow_one] at hpow
  have ht_pos : 0 < t := hT₀_pos.trans ht_gt_T₀
  have hw_pseudo :
      w ∈ EuclideanSpace.pseudocompound (Sum.elim (fun _ ↦ t) (fun _ ↦ t ^ (-γ))) := by
    rwa [← dysonDualBox_eq_pseudocompound hm hn hmn hs_pos hδ_pos.le]
  have hw_dual : w ∈ ZLattice.dual (primalLattice Θ) := by
    rwa [dual_primalLattice_eq]
  have hd_card : 2 ≤ Fintype.card (Fin m ⊕ Fin n) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  have hη_pos : ∀ k : Fin m ⊕ Fin n, 0 < Sum.elim (fun _ ↦ t) (fun _ ↦ t ^ (-γ)) k := by
    intro k
    cases k with
    | inl _ => exact ht_pos
    | inr _ => exact Real.rpow_pos_of_pos ht_pos _
  obtain ⟨z, hz_lat, hz0, hz_box⟩ := ZLattice.mahler_pseudocompound_transference hd_card
    (primalLattice Θ) (covolume_primalLattice Θ) hη_pos ⟨w, hw_dual, hw0, hw_pseudo⟩
  have hc_eq :
      Real.sqrt (Fintype.card (Fin m ⊕ Fin n)) ^
        ((1 : ℝ) / ((Fintype.card (Fin m ⊕ Fin n) : ℝ) - 1)) = c := by
    simp only [c, Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  rw [hc_eq, ← dysonPrimalBox_def, dysonPrimalBox_def, EuclideanSpace.smul_coordBox _ hc_pos,
    EuclideanSpace.mem_coordBox, Sum.forall] at hz_box
  simp only [Sum.elim_inl, Sum.elim_inr] at hz_box
  rw [mem_primalLattice_iff] at hz_lat
  obtain ⟨x, y, hzx, hzy⟩ := hz_lat
  have hct_lt_one : c * t ^ (-γ) < 1 := by
    have hT₀_c : c ^ (1 / γ) ≤ T₀ := (le_max_right _ _).trans (le_max_right _ _)
    have ht_c : c ^ (1 / γ) < t := hT₀_c.trans_lt ht_gt_T₀
    have hpow : c < t ^ γ := by
      have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hc_pos.le _) ht_c hγ_pos
      rwa [← Real.rpow_mul hc_pos.le, one_div_mul_cancel hγ_pos.ne', Real.rpow_one] at h1
    rw [Real.rpow_neg ht_pos.le, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos ht_pos γ)]
    exact hpow
  have hx0 : x ≠ 0 := by
    intro hx_zero
    have hy0 : y = 0 := by
      ext i
      have hzi := hzy i
      simp only [hx_zero, Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero,
        sub_zero] at hzi
      have hyi : |(y i : ℝ)| < 1 := by
        calc
          |(y i : ℝ)| = |z (Sum.inr i)| := by rw [hzi]
          _ ≤ c * t ^ (-γ) := hz_box.2 i
          _ < 1 := hct_lt_one
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast hyi)
    apply hz0
    ext (j | i)
    · simp [hzx j, hx_zero]
    · simp [hzy i, hx_zero, hy0]
  set t' : ℝ := c * t
  have ht'_gt_t : t < t' := lt_mul_of_one_lt_left ht_pos hc_gt
  have ht'_gt_T₀ : T₀ < t' := ht_gt_T₀.trans ht'_gt_t
  have ht'_gt_t₀ : t₀ < t' := ((le_max_left t₀ 1).trans (le_max_left _ _)).trans_lt ht'_gt_T₀
  have ht'_pos : 0 < t' := mul_pos hc_pos ht_pos
  have herror_le : c * t ^ (-γ) ≤ t' ^ (-γ') := by
    have htc : t = t' / c := by simp [t', ne_of_gt hc_pos]
    have hrewrite : c * t ^ (-γ) = c ^ (1 + γ) * t' ^ (-γ) := by
      rw [htc, Real.div_rpow ht'_pos.le hc_pos.le, div_eq_mul_inv, ← Real.rpow_neg hc_pos.le,
        neg_neg, Real.rpow_add hc_pos, Real.rpow_one]
      ring
    have hcpow : c ^ (1 + γ) ≤ t' ^ ε := by
      have hT₀_eps : c ^ ((1 + γ) / ε) ≤ T₀ := (le_max_left _ _).trans (le_max_right _ _)
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hc_pos.le _)
        (hT₀_eps.trans ht'_gt_T₀.le) hε_pos.le
      rwa [← Real.rpow_mul hc_pos.le, div_mul_cancel₀ _ hε_pos.ne'] at hpow
    calc
      c * t ^ (-γ) = c ^ (1 + γ) * t' ^ (-γ) := hrewrite
      _ ≤ t' ^ ε * t' ^ (-γ) := mul_le_mul_of_nonneg_right hcpow (Real.rpow_nonneg ht'_pos.le _)
      _ = t' ^ (-γ') := by
          rw [← Real.rpow_add ht'_pos]
          congr 1
          simp [ε]
          ring
  refine ⟨t', ht'_gt_t₀, x, y, hx0, fun j ↦ ?_, fun i ↦ ?_⟩
  · simpa [hzx j] using hz_box.1 j
  · calc
      |∑ j, Θ i j * x j - y i| = |z (Sum.inr i)| := by rw [abs_sub_comm, hzy i]
      _ ≤ c * t ^ (-γ) := hz_box.2 i
      _ ≤ t' ^ (-γ') := herror_le

/-- **Dyson's transference theorem**: for every $n \times m$ real matrix $\Theta$ with
$m, n \ge 1$ and $m + n \ge 3$,
$$\frac{n\,\omega(\Theta) + n - 1}{(m - 1)\,\omega(\Theta) + m} \le \omega(\Theta^\intercal).$$ -/
theorem dyson_transference {n m : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : 3 ≤ m + n)
    (Θ : Matrix (Fin n) (Fin m) ℝ) :
    dysonTransferenceMap m n (diophantineExponent Θ) ≤ diophantineExponent Θᵀ := by
  have h := dyson_transference_transpose_le hn hm (by omega) Θᵀ
  rwa [Matrix.transpose_transpose] at h

/-! ### 4. Concrete $1 \times 2$ Witness and Sharpness Check -/

/-- The ordinary Diophantine exponent of the $1 \times 2$ matrix
`sqrtTwoZeroᵀ = (√2, 0)` is `⊤`. -/
theorem diophantineExponent_transpose_sqrtTwoZero : diophantineExponent sqrtTwoZeroᵀ = ⊤ := by
  refine top_unique ?_
  rw [← ENNReal.iSup_natCast]
  refine iSup_le fun k ↦ ?_
  rw [← ENNReal.ofReal_natCast, diophantineExponent_def]
  refine le_iSup_of_le (k : ℝ) (le_iSup_of_le ?_ le_rfl)
  rw [diophantineApproximationBound_def]
  intro t₀
  set t : ℝ := max t₀ 1 + 1
  have ht₀ : t₀ < t := by simp only [t]; linarith [le_max_left t₀ 1]
  have ht₁ : 1 ≤ t := by simp only [t]; linarith [le_max_right t₀ 1]
  refine ⟨t, ht₀, ![0, 1], ![0], ?_, fun j ↦ ?_, fun i ↦ ?_⟩
  · intro h
    have h1 := congrFun h 1
    simp at h1
  · fin_cases j <;> simp <;> linarith
  · fin_cases i
    simp only [Fin.isValue, Fin.sum_univ_two, Matrix.transpose_apply, sqrtTwoZero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_zero, mul_zero,
      Int.cast_one, mul_one, add_zero, sub_self, abs_zero]
    exact Real.rpow_nonneg (zero_le_one.trans ht₁) _

/-- Non-vacuous witness for `dyson_transference` on the $1 \times 2$ matrix
`sqrtTwoZeroᵀ = (√2, 0)` (attaining equality `1 = 1` in Dyson's inequality) and its $2 \times 1$
transpose `sqrtTwoZero` (exhibiting strict inequality `3 < ⊤`), together with unit covolume and
duality of `primalLattice` and `dualLattice`. -/
theorem dysonTransference_sqrtTwoZero_witness :
    diophantineExponent (sqrtTwoZeroᵀ : Matrix (Fin 1) (Fin 2) ℝ) = ⊤ ∧
      diophantineExponent ((sqrtTwoZeroᵀ : Matrix (Fin 1) (Fin 2) ℝ)ᵀ) = 1 ∧
      dysonTransferenceMap 2 1
          (diophantineExponent (sqrtTwoZeroᵀ : Matrix (Fin 1) (Fin 2) ℝ)) =
        diophantineExponent ((sqrtTwoZeroᵀ : Matrix (Fin 1) (Fin 2) ℝ)ᵀ) ∧
      dysonTransferenceMap 2 1
          (diophantineExponent (sqrtTwoZeroᵀ : Matrix (Fin 1) (Fin 2) ℝ)) ≤
        diophantineExponent ((sqrtTwoZeroᵀ : Matrix (Fin 1) (Fin 2) ℝ)ᵀ) ∧
      dysonTransferenceMap 1 2 (diophantineExponent sqrtTwoZero) = 3 ∧
      dysonTransferenceMap 1 2 (diophantineExponent sqrtTwoZero) <
        diophantineExponent sqrtTwoZeroᵀ ∧
      ZLattice.covolume (primalLattice (sqrtTwoZeroᵀ : Matrix (Fin 1) (Fin 2) ℝ)) = 1 ∧
      ZLattice.dual (primalLattice (sqrtTwoZeroᵀ : Matrix (Fin 1) (Fin 2) ℝ)) =
        dualLattice (sqrtTwoZeroᵀ : Matrix (Fin 1) (Fin 2) ℝ) := by
  have h1 := dyson_transference (by decide : 0 < 2) (by decide : 0 < 1) (by decide : 3 ≤ 2 + 1)
    (sqrtTwoZeroᵀ : Matrix (Fin 1) (Fin 2) ℝ)
  have h2 := dysonTransferenceMap_one_left (by decide : 0 < 2) (1 : ℝ≥0∞)
  have htop := diophantineExponent_transpose_sqrtTwoZero
  have hbase := diophantineExponent_sqrtTwoZero
  refine ⟨htop, by simpa using hbase, ?_, h1, ?_, ?_, covolume_primalLattice _,
    dual_primalLattice_eq _⟩
  · rw [htop, dysonTransferenceMap_top, Matrix.transpose_transpose, hbase]
    norm_num
  · rw [hbase, h2]
    norm_num
  · rw [hbase, h2, htop]
    norm_num


end Papers.arxiv_2301_01646
