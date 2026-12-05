module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Dorchain, Riccardo Muolo, Timoteo
   Carletti, "Pattern reconstruction through generalized eigenvectors on defective networks",
   arXiv:2305.12930 (v1), https://arxiv.org/abs/2305.12930, DOI:
   https://doi.org/10.1209/0295-5075/acfbad. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Linearization and Kronecker–Jordan Reduction on Defective Directed Networks

This module formalizes the analytical Turing instability framework for two-species
reaction–diffusion systems on directed networks whose Laplacian matrix may be defective.

## Main declarations

- `directedLaplacian`: the in-degree directed network Laplacian
  $L_{ij} = A_{ij} - \delta_{ij} \sum_k A_{ik}$, connected to `Matrix.outLaplacian`.
- `reactionDiffusionRHS`: the coupled reaction–diffusion vector field on a directed network.
- `homogeneousEquilibrium_isFixedPoint`: constancy of any homogeneous root of $(f, g)$ under
  directed diffusion ($\sum_j L_{ij} = 0$).
- `reactionJacobian`, `diffusionMatrix`, `turingOperator`: the $2 \times 2$ reaction Jacobian
  $\mathbf{J}_0$, diagonal diffusion matrix $\mathbf{D} = \mathrm{diag}(D_u, D_v)$, and
  Kronecker operator $\mathbf{I}_n \otimes \mathbf{J}_0 + \mathbf{L} \otimes \mathbf{D}$.
- `turingOperator_mulVec_eq` and `hasDerivAt_reactionDiffusion_linearization`: equivalence between
  the nodewise linearized equations and the Kronecker matrix-vector system, together with the
  exact directional derivative at a homogeneous equilibrium.
- `lowerJordanBlock` and `kronecker_jordan_conj`: similarity reduction of the linearized system
  via $\mathbf{Q} = \mathbf{P} \otimes \mathbf{I}_2$ into Jordan blocks.
- `dispersionMatrix`, `charpoly_turingOperator_lowerJordanBlock`,
  `charpoly_turingOperator_zero_block`: characteristic polynomial identity
  $\chi(\mathbf{I}_m \otimes \mathbf{J}_0 + \mathbf{B}_j \otimes \mathbf{D}) =
  \chi(\mathbf{J}_0 + \Lambda^{(j)} \mathbf{D})^m$,
  proving spectral stability of the $\Lambda^{(1)} = 0$ Jordan block and eigenvalue matching for
  all blocks $\Lambda^{(j)}$.
- `jordanChainMode` and `hasDerivAt_jordanChainMode`: exact exponential-polynomial solutions of
  the cascaded Jordan-block linear ODE system, exhibiting exponential growth when
  $\Re \mu > 0$ and polynomial $t^k e^{\mu t}$ transient amplification for defective blocks.

## Source correspondence

- `CarlettiEtAlV2.tex:72-81`: `directedLaplacian`, `reactionDiffusionRHS`.
- `CarlettiEtAlV2.tex:82-115`:
  `homogeneousEquilibrium_isFixedPoint`, `reactionJacobian`, `diffusionMatrix`, `turingOperator`,
  `turingOperator_mulVec_eq`, `hasDerivAt_reactionDiffusion_linearization`.
- `CarlettiEtAlV2.tex:119-141`:
  `lowerJordanBlock`, `kronecker_jordan_conj`, `turingOperator_blockDiagonal`.
- `CarlettiEtAlV2.tex:143-225` (`\label{eq:lincompactJordan1}`,
  `\label{eq:lincompactJordanj1}`–`\label{eq:lincompactJordanjmj}`): `dispersionMatrix`,
  `charpoly_turingOperator_lowerJordanBlock`, `charpoly_turingOperator_zero_block`,
  `jordanChainMode`, `hasDerivAt_jordanChainMode`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2305_12930

open scoped Kronecker Matrix

@[expose] public section

section NetworkLaplacian

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]

/-- The in-degree directed Laplacian $L_{ij} = A_{ij} - \delta_{ij} \sum_k A_{ik}$, where $A_{ij}$
denotes the weight of the directed link pointing from node $j$ to node $i$. -/
def directedLaplacian (A : Matrix ι ι R) : Matrix ι ι R :=
  A - Matrix.diagonal (fun i ↦ ∑ j, A i j)

/-- Definitional unfolding of `directedLaplacian`. -/
theorem directedLaplacian_def (A : Matrix ι ι R) :
    directedLaplacian A = A - Matrix.diagonal (fun i ↦ ∑ j, A i j) := rfl

/-- Entrywise evaluation of `directedLaplacian`. -/
@[simp, grind =]
theorem directedLaplacian_apply (A : Matrix ι ι R) (i j : ι) :
    directedLaplacian A i j = A i j - if i = j then ∑ k, A i k else 0 := by
  simp [directedLaplacian, Matrix.diagonal_apply]

/-- Relation to `Matrix.outLaplacian` from `PaperLib.Combinatorics.Digraph.WeightedLaplacian`:
under the convention that $A_{ij}$ is the weight from $j$ to $i$, `directedLaplacian A` is the
negation of `A.outLaplacian`. -/
theorem directedLaplacian_eq_neg_outLaplacian (A : Matrix ι ι R) :
    directedLaplacian A = -A.outLaplacian := by
  ext i j
  simp [Matrix.outLaplacian_apply, Matrix.outWeight_def, sub_eq_add_neg, add_comm]

/-- Each row of `directedLaplacian A` sums to zero. -/
theorem sum_directedLaplacian_row (A : Matrix ι ι R) (i : ι) :
    ∑ j, directedLaplacian A i j = 0 := by
  simp [directedLaplacian_apply, Finset.sum_sub_distrib]

/-- The constant all-ones vector lies in the right kernel of `directedLaplacian A`. -/
@[simp]
theorem directedLaplacian_mulVec_one (A : Matrix ι ι R) :
    directedLaplacian A *ᵥ (fun _ ↦ (1 : R)) = 0 := by
  ext i
  simp [Matrix.mulVec, dotProduct]

/-- Multiplying `directedLaplacian A` by any spatially constant vector yields zero. -/
theorem directedLaplacian_mulVec_const (A : Matrix ι ι R) (c : R) :
    directedLaplacian A *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  simp [Matrix.mulVec, dotProduct, ← Finset.sum_mul]

end NetworkLaplacian

section ReactionDiffusion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Right-hand side of the two-species reaction–diffusion system on a directed network with
adjacency matrix $A$, local reaction kinetics $(f, g)$, and diffusion coefficients $(D_u, D_v)$. -/
def reactionDiffusionRHS (f g : ℝ → ℝ → ℝ) (D_u D_v : ℝ) (A : Matrix ι ι ℝ)
    (u v : ι → ℝ) : (ι → ℝ) × (ι → ℝ) :=
  (fun i ↦ f (u i) (v i) + D_u * ∑ j, directedLaplacian A i j * u j,
   fun i ↦ g (u i) (v i) + D_v * ∑ j, directedLaplacian A i j * v j)

/-- Definitional unfolding of `reactionDiffusionRHS`. -/
theorem reactionDiffusionRHS_def (f g : ℝ → ℝ → ℝ) (D_u D_v : ℝ) (A : Matrix ι ι ℝ)
    (u v : ι → ℝ) :
    reactionDiffusionRHS f g D_u D_v A u v =
      (fun i ↦ f (u i) (v i) + D_u * ∑ j, directedLaplacian A i j * u j,
       fun i ↦ g (u i) (v i) + D_v * ∑ j, directedLaplacian A i j * v j) := rfl

/-- First-component evaluation of `reactionDiffusionRHS`. -/
@[simp, grind =]
theorem reactionDiffusionRHS_fst (f g : ℝ → ℝ → ℝ) (D_u D_v : ℝ) (A : Matrix ι ι ℝ)
    (u v : ι → ℝ) (i : ι) :
    (reactionDiffusionRHS f g D_u D_v A u v).1 i =
      f (u i) (v i) + D_u * ∑ j, directedLaplacian A i j * u j := rfl

/-- Second-component evaluation of `reactionDiffusionRHS`. -/
@[simp, grind =]
theorem reactionDiffusionRHS_snd (f g : ℝ → ℝ → ℝ) (D_u D_v : ℝ) (A : Matrix ι ι ℝ)
    (u v : ι → ℝ) (i : ι) :
    (reactionDiffusionRHS f g D_u D_v A u v).2 i =
      g (u i) (v i) + D_v * ∑ j, directedLaplacian A i j * v j := rfl

/-- Any homogeneous equilibrium $(u_*, v_*)$ satisfying $f(u_*, v_*) = g(u_*, v_*) = 0$ is a
stationary point of the full networked reaction–diffusion system. -/
theorem homogeneousEquilibrium_isFixedPoint {f g : ℝ → ℝ → ℝ} {u_star v_star : ℝ}
    (hf : f u_star v_star = 0) (hg : g u_star v_star = 0)
    (D_u D_v : ℝ) (A : Matrix ι ι ℝ) :
    reactionDiffusionRHS f g D_u D_v A (fun _ ↦ u_star) (fun _ ↦ v_star) = (0, 0) := by
  ext i <;> simp [hf, hg, ← Finset.sum_mul]

end ReactionDiffusion

section KroneckerMatrices

/-- The $2 \times 2$ reaction Jacobian matrix
$\mathbf{J}_0 = \begin{pmatrix} \partial_u f & \partial_v f \\
\partial_u g & \partial_v g \end{pmatrix}$. -/
def reactionJacobian {R : Type*} (df_du df_dv dg_du dg_dv : R) :
    Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => df_du
    | 0, 1 => df_dv
    | 1, 0 => dg_du
    | 1, 1 => dg_dv

/-- Entrywise evaluation of `reactionJacobian`. -/
@[simp, grind =]
theorem reactionJacobian_apply {R : Type*} (df_du df_dv dg_du dg_dv : R) (i j : Fin 2) :
    reactionJacobian df_du df_dv dg_du dg_dv i j =
      match i, j with
      | 0, 0 => df_du
      | 0, 1 => df_dv
      | 1, 0 => dg_du
      | 1, 1 => dg_dv := rfl

/-- The $2 \times 2$ diagonal diffusion matrix $\mathbf{D} = \mathrm{diag}(D_u, D_v)$. -/
def diffusionMatrix {R : Type*} [Zero R] (D_u D_v : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.diagonal ![D_u, D_v]

/-- Entrywise evaluation of `diffusionMatrix`. -/
@[simp, grind =]
theorem diffusionMatrix_apply {R : Type*} [Zero R] (D_u D_v : R) (i j : Fin 2) :
    diffusionMatrix D_u D_v i j =
      if i = j then (if i = 0 then D_u else D_v) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [diffusionMatrix]

/-- Equivalence between the stacked perturbation vector
$\delta\mathbf{x} \in R^{\iota \times \mathrm{Fin}\,2}$ and the pair of species perturbation
fields $(\delta u, \delta v) \in R^\iota \times R^\iota$. -/
def packPerturbation {R : Type*} (ι : Type*) : ((ι → R) × (ι → R)) ≃ (ι × Fin 2 → R) where
  toFun p ij := if ij.2 = 0 then p.1 ij.1 else p.2 ij.1
  invFun x := (fun i ↦ x (i, 0), fun i ↦ x (i, 1))
  left_inv p := by ext <;> rfl
  right_inv x := by
    funext ⟨i, k⟩
    fin_cases k <;> rfl

/-- Evaluation of `packPerturbation` on node $i$ and species index $k$. -/
@[simp, grind =]
theorem packPerturbation_apply {R : Type*} {ι : Type*} (du dv : ι → R) (i : ι) (k : Fin 2) :
    packPerturbation ι (du, dv) (i, k) = if k = 0 then du i else dv i := rfl

/-- Evaluation of `(packPerturbation ι).symm` on a stacked vector. -/
@[simp, grind =]
theorem packPerturbation_symm_apply {R : Type*} {ι : Type*} (x : ι × Fin 2 → R) :
    (packPerturbation ι).symm x = (fun i ↦ x (i, 0), fun i ↦ x (i, 1)) := rfl

end KroneckerMatrices

section KroneckerLinearization

variable {R : Type*} [CommRing R]

/-- The compact Kronecker-product Turing operator
$\mathbf{I}_n \otimes \mathbf{J}_0 + \mathbf{L} \otimes \mathbf{D}$ on
$\iota \times \mathrm{Fin}\,2$. -/
def turingOperator {ι : Type*} [DecidableEq ι] (L : Matrix ι ι R)
    (J₀ D : Matrix (Fin 2) (Fin 2) R) : Matrix (ι × Fin 2) (ι × Fin 2) R :=
  (1 : Matrix ι ι R) ⊗ₖ J₀ + L ⊗ₖ D

/-- Definitional unfolding of `turingOperator`. -/
theorem turingOperator_def {ι : Type*} [DecidableEq ι] (L : Matrix ι ι R)
    (J₀ D : Matrix (Fin 2) (Fin 2) R) :
    turingOperator L J₀ D = (1 : Matrix ι ι R) ⊗ₖ J₀ + L ⊗ₖ D := rfl

/-- The Kronecker matrix-vector product `(turingOperator L J₀ D) *ᵥ packPerturbation ι (du, dv)`
agrees entrywise with the nodewise linearized reaction–diffusion equations. -/
theorem turingOperator_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι R) (df_du df_dv dg_du dg_dv D_u D_v : R) (du dv : ι → R) :
    (packPerturbation ι).symm
      (turingOperator L (reactionJacobian df_du df_dv dg_du dg_dv)
        (diffusionMatrix D_u D_v) *ᵥ packPerturbation ι (du, dv)) =
    (fun i ↦ df_du * du i + df_dv * dv i + D_u * ∑ j, L i j * du j,
     fun i ↦ dg_du * du i + dg_dv * dv i + D_v * ∑ j, L i j * dv j) := by
  ext i <;>
    · simp only [turingOperator, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        packPerturbation_symm_apply, packPerturbation_apply, Matrix.add_apply,
        Matrix.kronecker_apply, Matrix.one_apply, reactionJacobian_apply, diffusionMatrix_apply,
        Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, one_mul, mul_ite, mul_zero,
        ite_mul, zero_mul, add_zero, zero_add, add_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, Finset.mul_sum]
      simp only [mul_comm, mul_left_comm]

/-- Directional derivative of `reactionDiffusionRHS` along a perturbation `(du, dv)` at a
differentiable homogeneous equilibrium `(u_*, v_*)`. -/
theorem hasDerivAt_reactionDiffusion_linearization {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : ℝ → ℝ → ℝ} {u_star v_star df_du df_dv dg_du dg_dv : ℝ}
    (du dv : ι → ℝ) (D_u D_v : ℝ) (A : Matrix ι ι ℝ)
    (hf_deriv : ∀ i : ι,
      HasDerivAt (fun ε ↦ f (u_star + ε * du i) (v_star + ε * dv i))
        (df_du * du i + df_dv * dv i) 0)
    (hg_deriv : ∀ i : ι,
      HasDerivAt (fun ε ↦ g (u_star + ε * du i) (v_star + ε * dv i))
        (dg_du * du i + dg_dv * dv i) 0) :
    HasDerivAt
      (fun ε ↦ reactionDiffusionRHS f g D_u D_v A
        (fun i ↦ u_star + ε * du i) (fun i ↦ v_star + ε * dv i))
      ((packPerturbation ι).symm
        (turingOperator (directedLaplacian A) (reactionJacobian df_du df_dv dg_du dg_dv)
          (diffusionMatrix D_u D_v) *ᵥ packPerturbation ι (du, dv))) 0 := by
  rw [turingOperator_mulVec_eq, hasDerivAt_iff_tendsto_slope_zero]
  refine Filter.Tendsto.prodMk_nhds ?_ ?_
  · rw [tendsto_pi_nhds]
    intro i
    have hdiff : HasDerivAt
        (fun ε ↦ D_u * ∑ j, directedLaplacian A i j * (u_star + ε * du j))
        (D_u * ∑ j, directedLaplacian A i j * du j) 0 := by
      have hsum : HasDerivAt
          (fun ε ↦ ∑ j, directedLaplacian A i j * (u_star + ε * du j))
          (∑ j, directedLaplacian A i j * du j) 0 := by
        simpa using HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
          ((hasDerivAt_id (0 : ℝ)).mul_const (du j) |>.const_add u_star |>.const_mul
            (directedLaplacian A i j))
      simpa using hsum.const_mul D_u
    have htot := ((hf_deriv i).add hdiff).tendsto_slope_zero
    simpa [reactionDiffusionRHS_fst] using htot
  · rw [tendsto_pi_nhds]
    intro i
    have hdiff : HasDerivAt
        (fun ε ↦ D_v * ∑ j, directedLaplacian A i j * (v_star + ε * dv j))
        (D_v * ∑ j, directedLaplacian A i j * dv j) 0 := by
      have hsum : HasDerivAt
          (fun ε ↦ ∑ j, directedLaplacian A i j * (v_star + ε * dv j))
          (∑ j, directedLaplacian A i j * dv j) 0 := by
        simpa using HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
          ((hasDerivAt_id (0 : ℝ)).mul_const (dv j) |>.const_add v_star |>.const_mul
            (directedLaplacian A i j))
      simpa using hsum.const_mul D_v
    have htot := ((hg_deriv i).add hdiff).tendsto_slope_zero
    simpa [reactionDiffusionRHS_snd] using htot

/-- **Kronecker–Jordan similarity reduction**: if
$\mathbf{P}^{-1} \mathbf{L} \mathbf{P} = \mathbf{B}$, then conjugating `turingOperator L J₀ D` by
$\mathbf{Q} = \mathbf{P} \otimes \mathbf{I}_2$ yields `turingOperator B J₀ D`. -/
theorem kronecker_jordan_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L B P Pinv : Matrix ι ι R) (J₀ D : Matrix (Fin 2) (Fin 2) R)
    (hPP : Pinv * P = 1) (hconj : Pinv * L * P = B) :
    (Pinv ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) R)) * turingOperator L J₀ D *
      (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) R)) =
    turingOperator B J₀ D := by
  simp only [turingOperator, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, hPP, hconj]

/-- **Block-diagonal decoupling**: when $\mathbf{B} = \mathrm{diag}(\mathbf{B}_1, \dots,
\mathbf{B}_\ell)$, reindexing `turingOperator B J₀ D` along `Equiv.sigmaProdDistrib` produces the
block diagonal matrix
$\mathrm{diag}(\mathbf{I}_{m_j} \otimes \mathbf{J}_0 + \mathbf{B}_j \otimes \mathbf{D})$. -/
theorem turingOperator_blockDiagonal {κ : Type*} [DecidableEq κ] {m : κ → Type*}
    [∀ j, DecidableEq (m j)] (blk : ∀ j, Matrix (m j) (m j) R)
    (J₀ D : Matrix (Fin 2) (Fin 2) R) :
    (turingOperator (Matrix.blockDiagonal' blk) J₀ D).reindex
      (Equiv.sigmaProdDistrib m (Fin 2)) (Equiv.sigmaProdDistrib m (Fin 2)) =
    Matrix.blockDiagonal' (fun j ↦ turingOperator (blk j) J₀ D) := by
  ext ⟨j₁, i₁, k₁⟩ ⟨j₂, i₂, k₂⟩
  by_cases hj : j₁ = j₂
  · subst hj
    simp [turingOperator, Matrix.blockDiagonal'_apply, Matrix.one_apply]
  · simp [turingOperator, Matrix.blockDiagonal'_apply, hj]

end KroneckerLinearization

section JordanSpectralStability

variable {R : Type*} [CommRing R]

/-- The $m \times m$ lower-bidiagonal Jordan block with eigenvalue $\lambda$ on the diagonal and $1$
on the immediate subdiagonal ($i = j + 1$). -/
def lowerJordanBlock (lam : R) (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦
    if i = j then lam else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0

/-- Entrywise evaluation of `lowerJordanBlock`. -/
@[simp, grind =]
theorem lowerJordanBlock_apply (lam : R) (m : ℕ) (i j : Fin m) :
    lowerJordanBlock lam m i j =
      if i = j then lam else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := rfl

/-- The $2 \times 2$ dispersion matrix $\mathbf{M}(\zeta) = \mathbf{J}_0 + \zeta \mathbf{D}$. -/
def dispersionMatrix (J₀ D : Matrix (Fin 2) (Fin 2) R) (ζ : R) : Matrix (Fin 2) (Fin 2) R :=
  J₀ + ζ • D

/-- Definitional unfolding of `dispersionMatrix`. -/
theorem dispersionMatrix_def (J₀ D : Matrix (Fin 2) (Fin 2) R) (ζ : R) :
    dispersionMatrix J₀ D ζ = J₀ + ζ • D := rfl

/-- Entrywise evaluation of `dispersionMatrix`. -/
@[simp, grind =]
theorem dispersionMatrix_apply (J₀ D : Matrix (Fin 2) (Fin 2) R) (ζ : R) (i j : Fin 2) :
    dispersionMatrix J₀ D ζ i j = J₀ i j + ζ * D i j := rfl

private def finSuccProdEquiv (m : ℕ) : Fin (m + 1) × Fin 2 ≃ Fin 2 ⊕ (Fin m × Fin 2) where
  toFun pk := Fin.cases (Sum.inl pk.2) (fun i ↦ Sum.inr (i, pk.2)) pk.1
  invFun s := match s with
    | Sum.inl k => (0, k)
    | Sum.inr ik => (ik.1.succ, ik.2)
  left_inv := by
    rintro ⟨i, k⟩
    refine Fin.cases ?_ ?_ i <;> simp
  right_inv := by
    rintro (k | ⟨i, k⟩) <;> simp

private lemma reindex_turingOperator_lowerJordanBlock_succ (lam : R) (m : ℕ)
    (J₀ D : Matrix (Fin 2) (Fin 2) R) :
    (turingOperator (lowerJordanBlock lam (m + 1)) J₀ D).reindex
      (finSuccProdEquiv m) (finSuccProdEquiv m) =
    Matrix.fromBlocks (dispersionMatrix J₀ D lam) 0
      (Matrix.of fun (ik : Fin m × Fin 2) (k' : Fin 2) ↦
        if (ik.1 : ℕ) = 0 then D ik.2 k' else 0)
      (turingOperator (lowerJordanBlock lam m) J₀ D) := by
  ext (k₁ | ⟨i₁, k₁⟩) (k₂ | ⟨i₂, k₂⟩)
  · simp [finSuccProdEquiv, turingOperator, dispersionMatrix]
  · simp [finSuccProdEquiv, turingOperator, (Fin.succ_ne_zero i₂).symm]
  · simp [finSuccProdEquiv, turingOperator, Fin.succ_ne_zero i₁]
  · simp [finSuccProdEquiv, turingOperator, Matrix.one_apply, Fin.ext_iff]

/-- **Characteristic polynomial of a Jordan-block Turing operator**: for every $m \in \mathbb{N}$
and $\Lambda \in R$,
$$\det\bigl(X \mathbf{I}_{2m} - (\mathbf{I}_m \otimes \mathbf{J}_0 + \mathbf{B}_m(\Lambda) \otimes
\mathbf{D})\bigr) = \det\bigl(X \mathbf{I}_2 - (\mathbf{J}_0 + \Lambda \mathbf{D})\bigr)^m.$$ -/
theorem charpoly_turingOperator_lowerJordanBlock (lam : R) (m : ℕ)
    (J₀ D : Matrix (Fin 2) (Fin 2) R) :
    (turingOperator (lowerJordanBlock lam m) J₀ D).charpoly =
      (dispersionMatrix J₀ D lam).charpoly ^ m := by
  induction m with
  | zero =>
    rw [pow_zero]
    have hempty : IsEmpty (Fin 0 × Fin 2) := inferInstance
    rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_isEmpty]
  | succ m ih =>
    rw [← Matrix.charpoly_reindex (finSuccProdEquiv m)
      (turingOperator (lowerJordanBlock lam (m + 1)) J₀ D)]
    rw [reindex_turingOperator_lowerJordanBlock_succ, Matrix.charpoly_fromBlocks_zero₁₂, ih,
      pow_succ']

/-- **Stability of the $\Lambda^{(1)} = 0$ Jordan block**: when $\Lambda^{(1)} = 0$ has algebraic
multiplicity $m_1$, the characteristic polynomial of the $\Lambda^{(1)}$ block equals
$\chi(\mathbf{J}_0)^{m_1}$, so its eigenvalues coincide with those of the isolated reaction
Jacobian $\mathbf{J}_0$. -/
theorem charpoly_turingOperator_zero_block (m₁ : ℕ) (J₀ D : Matrix (Fin 2) (Fin 2) R) :
    (turingOperator (lowerJordanBlock 0 m₁) J₀ D).charpoly = J₀.charpoly ^ m₁ := by
  rw [charpoly_turingOperator_lowerJordanBlock]
  simp [dispersionMatrix]

/-- Over a field, $\mu$ is an eigenvalue (root of the characteristic polynomial) of the Jordan-block
Turing operator of size $m \ge 1$ if and only if $\mu$ is an eigenvalue of the $2 \times 2$
dispersion matrix $\mathbf{M}(\Lambda) = \mathbf{J}_0 + \Lambda \mathbf{D}$. -/
theorem isRoot_charpoly_turingOperator_iff {K : Type*} [Field K] (lam μ : K) {m : ℕ}
    (hm : 0 < m) (J₀ D : Matrix (Fin 2) (Fin 2) K) :
    (turingOperator (lowerJordanBlock lam m) J₀ D).charpoly.IsRoot μ ↔
      (dispersionMatrix J₀ D lam).charpoly.IsRoot μ := by
  rw [charpoly_turingOperator_lowerJordanBlock, Polynomial.IsRoot.def, Polynomial.eval_pow,
    pow_eq_zero_iff (Nat.ne_of_gt hm), Polynomial.IsRoot.def]

end JordanSpectralStability

section CascadedJordanDynamics

/-- Explicit rank-$k$ Jordan chain mode
$y_k(t) = e^{\mu t} \sum_{r=0}^k \frac{t^r}{r!} c_{k, r}$ solving the cascaded linear ODE
system $y_0' = \mathbf{M} y_0$, $y_{k+1}' = \mathbf{M} y_{k+1} + \mathbf{D} y_k$. -/
noncomputable def jordanChainMode (μ : ℂ) (c : ℕ → ℕ → (Fin 2 → ℂ)) (k : ℕ) (t : ℝ) :
    Fin 2 → ℂ :=
  Complex.exp (μ * (t : ℂ)) •
    ∑ r ∈ Finset.range (k + 1), (((t : ℂ) ^ r) / (Nat.factorial r : ℂ)) • c k r

/-- Evaluation of `jordanChainMode` at $k = 0$: $y_0(t) = e^{\mu t} c_{0, 0}$. -/
@[simp]
theorem jordanChainMode_zero (μ : ℂ) (c : ℕ → ℕ → (Fin 2 → ℂ)) (t : ℝ) :
    jordanChainMode μ c 0 t = Complex.exp (μ * (t : ℂ)) • c 0 0 := by
  simp [jordanChainMode]

/-- Evaluation of `jordanChainMode` at $k = 1$: $y_1(t) = e^{\mu t}(c_{1, 0} + t c_{1, 1})$. -/
theorem jordanChainMode_one (μ : ℂ) (c : ℕ → ℕ → (Fin 2 → ℂ)) (t : ℝ) :
    jordanChainMode μ c 1 t =
      Complex.exp (μ * (t : ℂ)) • (c 1 0 + (t : ℂ) • c 1 1) := by
  simp [jordanChainMode, Finset.sum_range_succ]

private lemma hasDerivAt_poly_scalar (r : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((s : ℂ) ^ (r + 1)) / (Nat.factorial (r + 1) : ℂ))
      (((t : ℂ) ^ r) / (Nat.factorial r : ℂ)) t := by
  have hofReal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t :=
    Complex.ofRealCLM.hasDerivAt (x := t)
  have hpow : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (r + 1))
      (((r + 1 : ℕ) : ℂ) * (t : ℂ) ^ r) t := by
    convert hofReal.pow (r + 1) using 1
    simp
  convert hpow.div_const (Nat.factorial (r + 1) : ℂ) using 1
  have hfac : (Nat.factorial (r + 1) : ℂ) = ((r + 1 : ℕ) : ℂ) * (Nat.factorial r : ℂ) := by
    exact_mod_cast Nat.factorial_succ r
  have hne : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
  rw [hfac]
  field_simp [hne]

/-- **Exact ODE verification for the cascaded Jordan system**: if
$\mathbf{M} c_{k+1, k+1} = \mu c_{k+1, k+1}$ and
$\mathbf{M} c_{k+1, r} + \mathbf{D} c_{k, r} = \mu c_{k+1, r} + c_{k+1, r+1}$ for $0 \le r \le k$,
then $y_{k+1}'(t) = \mathbf{M} y_{k+1}(t) + \mathbf{D} y_k(t)$ for all $k \in \mathbb{N}$. -/
theorem hasDerivAt_jordanChainMode (M D : Matrix (Fin 2) (Fin 2) ℂ) (μ : ℂ)
    (c : ℕ → ℕ → (Fin 2 → ℂ))
    (hctop : ∀ k : ℕ, M *ᵥ c (k + 1) (k + 1) = μ • c (k + 1) (k + 1))
    (hcrec : ∀ k r : ℕ, r ≤ k →
      M *ᵥ c (k + 1) r + D *ᵥ c k r = μ • c (k + 1) r + c (k + 1) (r + 1))
    (k : ℕ) (t : ℝ) :
    HasDerivAt (jordanChainMode μ c (k + 1))
      (M *ᵥ jordanChainMode μ c (k + 1) t + D *ᵥ jordanChainMode μ c k t) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_pi_nhds]
  intro i
  suffices h : HasDerivAt (fun s ↦ jordanChainMode μ c (k + 1) s i)
      ((M *ᵥ jordanChainMode μ c (k + 1) t + D *ᵥ jordanChainMode μ c k t) i) t by
    simpa using h.tendsto_slope_zero
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (μ * (s : ℂ)))
      (Complex.exp (μ * (t : ℂ)) * μ) t := by
    simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul μ).cexp
  let P : ℝ → ℂ := fun s ↦
    ∑ r ∈ Finset.range (k + 2), (((s : ℂ) ^ r) / (Nat.factorial r : ℂ)) * c (k + 1) r i
  have hP : HasDerivAt P
      (∑ r ∈ Finset.range (k + 1), (((t : ℂ) ^ r) / (Nat.factorial r : ℂ)) * c (k + 1) (r + 1) i)
      t := by
    have hsplit : P = fun s : ℝ ↦ c (k + 1) 0 i +
        ∑ r ∈ Finset.range (k + 1),
          (((s : ℂ) ^ (r + 1)) / (Nat.factorial (r + 1) : ℂ)) * c (k + 1) (r + 1) i := by
      funext s
      simp [P, Finset.sum_range_succ', add_comm]
    rw [hsplit]
    simpa using (hasDerivAt_const t (c (k + 1) 0 i)).fun_add
      (HasDerivAt.fun_sum fun r (_ : r ∈ Finset.range (k + 1)) ↦
        (hasDerivAt_poly_scalar r t).mul_const (c (k + 1) (r + 1) i))
  have hprod : HasDerivAt (fun s ↦ jordanChainMode μ c (k + 1) s i)
      ((Complex.exp (μ * (t : ℂ)) * μ) * P t +
        Complex.exp (μ * (t : ℂ)) *
          ∑ r ∈ Finset.range (k + 1),
            (((t : ℂ) ^ r) / (Nat.factorial r : ℂ)) * c (k + 1) (r + 1) i) t := by
    simpa only [jordanChainMode, P, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] using
      hexp.fun_mul hP
  refine hprod.congr_deriv ?_
  have hrhs : (M *ᵥ jordanChainMode μ c (k + 1) t + D *ᵥ jordanChainMode μ c k t) i =
      Complex.exp (μ * (t : ℂ)) *
        (∑ r ∈ Finset.range (k + 2),
          (((t : ℂ) ^ r) / (Nat.factorial r : ℂ)) * (M *ᵥ c (k + 1) r) i +
         ∑ r ∈ Finset.range (k + 1),
          (((t : ℂ) ^ r) / (Nat.factorial r : ℂ)) * (D *ᵥ c k r) i) := by
    simp only [Pi.add_apply, jordanChainMode, Matrix.mulVec_smul, Matrix.mulVec_sum,
      Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_add]
  rw [hrhs]
  have hsplitM :
      ∑ r ∈ Finset.range (k + 2),
        (((t : ℂ) ^ r) / (Nat.factorial r : ℂ)) * (M *ᵥ c (k + 1) r) i =
      (∑ r ∈ Finset.range (k + 1),
        (((t : ℂ) ^ r) / (Nat.factorial r : ℂ)) * (M *ᵥ c (k + 1) r) i) +
      (((t : ℂ) ^ (k + 1)) / (Nat.factorial (k + 1) : ℂ)) * (M *ᵥ c (k + 1) (k + 1)) i := by
    rw [Finset.sum_range_succ]
  rw [hsplitM, hctop, add_right_comm, ← Finset.sum_add_distrib]
  have hterm : ∀ r ∈ Finset.range (k + 1),
      (((t : ℂ) ^ r) / (Nat.factorial r : ℂ)) * (M *ᵥ c (k + 1) r) i +
      (((t : ℂ) ^ r) / (Nat.factorial r : ℂ)) * (D *ᵥ c k r) i =
      (((t : ℂ) ^ r) / (Nat.factorial r : ℂ)) *
        (μ * c (k + 1) r i + c (k + 1) (r + 1) i) := by
    intro r hr
    have hrle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hrec_i := congr_fun (hcrec k r hrle) i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hrec_i
    rw [← mul_add, hrec_i]
  rw [Finset.sum_congr rfl hterm]
  simp only [mul_add, Finset.sum_add_distrib, P, Finset.mul_sum]
  rw [Finset.sum_range_succ]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm, add_assoc]
  abel

/-- **Exponential instability propagation**: when $\Re \mu > 0$ and $c_{0, 0} \ne 0$, the leading
Jordan mode $y_0(t) = e^{\mu t} c_{0, 0}$ grows without bound as $t \to +\infty$
($\|y_0(t)\| = e^{(\Re \mu) t} \|c_{0, 0}\|$). -/
theorem norm_jordanChainMode_zero_eq (μ : ℂ) (c : ℕ → ℕ → (Fin 2 → ℂ)) (t : ℝ) :
    ‖jordanChainMode μ c 0 t‖ = Real.exp (μ.re * t) * ‖c 0 0‖ := by
  simp [jordanChainMode, norm_smul, Complex.norm_exp]

end CascadedJordanDynamics

end

end Papers.arxiv_2305_12930
