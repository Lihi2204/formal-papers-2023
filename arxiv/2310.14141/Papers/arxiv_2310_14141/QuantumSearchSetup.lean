module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro H. G. Lugão, Renato Portugal,
   "Quantum search by continuous-time quantum walk on t-designs", arXiv:2310.14141 (v1),
   https://arxiv.org/abs/2310.14141v1, DOI: https://doi.org/10.1007/s11128-024-04355-4. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralProjection
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Matrix.Normed

/-!
# Continuous-Time Quantum Search Setup and Weinstein–Aronszajn Secular Reduction

This module formalizes the continuous-time quantum search setup and Weinstein–Aronszajn secular
matrix reduction from Section 3 of Lugão and Portugal ("Quantum search by continuous-time quantum
walk on t-designs", arXiv:2310.14141v1).

## Main declarations

- **Quantum search Hamiltonian, unitary evolution, and success probability**:
  `markedProjMatrix`, `markedProjMatrix_def`, `markedProjMatrix_apply`,
  `markedProjMatrix_isSymm`, `markedProjMatrix_mul_self`, `markedProjMatrix_mulVec`,
  `searchHamiltonian`, `searchHamiltonian_def`, `searchHamiltonian_apply`,
  `searchHamiltonian_isSymm`, `searchHamiltonianC`, `searchHamiltonianC_def`,
  `searchHamiltonianC_apply`, `isHermitian_map_ofReal`, `searchHamiltonianC_isHermitian`,
  `searchUnitary`, `searchUnitary_def`, `exp_neg_I_smul_add`, `exp_neg_I_smul_conjTranspose`,
  `searchUnitary_zero`, `searchUnitary_add`, `searchUnitary_conjTranspose`,
  `searchUnitary_mul_conjTranspose`, `searchUnitary_conjTranspose_mul`,
  `uniformInitialState`, `uniformInitialState_def`, `uniformInitialState_apply`,
  `uniformInitialStateC`, `uniformInitialStateC_def`, `uniformInitialStateC_apply`,
  `searchState`, `searchState_def`, `searchState_apply`,
  `searchVertexProb`, `searchVertexProb_def`, `searchVertexProb_nonneg`,
  `searchSuccessProb`, `searchSuccessProb_def`, `sum_norm_sq_unitary_mulVec`,
  `sum_norm_sq_searchState_eq_one`, `searchSuccessProb_nonneg`, `searchSuccessProb_le_one`.
- **Four-eigenvalue spectral family & Weinstein–Aronszajn secular reduction**:
  `extendByZero`, `extendByZero_def`, `extendByZero_mem`, `extendByZero_notMem`,
  `extendByZero_coe`, `IsSpectralDecomp4`, `isSpectralDecomp4_def`,
  `isSpectralDecomp4_spectralProj`, `secularMatrix`, `secularMatrix_def`,
  `secularMatrix_apply`, `secularSumOne`, `secularSumOne_def`, `secularSumTwo`,
  `secularSumTwo_def`, `secularSecondOrder`, `secularSecondOrder_def`,
  `secularSecondOrder_apply`, `mem_ker_secularMatrix_iff`,
  `ker_secularMatrix_equiv_eigenspace`, `ker_secularMatrix_equiv_eigenspace_apply`,
  `ker_secularMatrix_equiv_eigenspace_symm_apply`, `det_sub_searchHamiltonian_eq_mul`,
  `det_sub_searchHamiltonian_eq`, `trace_eq_finrank_range`,
  `det_sub_searchHamiltonian_eq_of_trace`, `overlap_eigenvector_uniform`,
  `abs_secularMatrix_sub_secularSecondOrder_le`,
  `abs_secularMatrix_sub_secularSecondOrder_le_of_decomp`.

## Source correspondence

Corresponds to Section 3 of `sn-article.tex`:
- Search Hamiltonian `H = -\gamma A - \sum_{w \in W} \ket{w}\bra{w}`, evolution operator
  `U(t) = e^{-i H t}`, uniform initial state `\ket{\psi(0)}`, and success probability
  `\sum_{w \in W} |\langle w | \psi(t) \rangle|^2`.
- Weinstein–Aronszajn secular determinant `\det(\Lambda_\lambda) = 0` and second-order expansion
  `\Lambda_\epsilon` in `\epsilon`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_14141

open scoped Matrix ComplexConjugate

/-! ### 1. Continuous-Time Quantum Search Setup -/

section SearchSetup

/-- Diagonal projector matrix `∑ w ∈ W, |w⟩⟨w|` onto a subset `W : Finset V` of marked vertices. -/
def markedProjMatrix (V : Type*) [DecidableEq V] (W : Finset V) :
    Matrix V V ℝ :=
  Matrix.diagonal fun u ↦ if u ∈ W then 1 else 0

/-- Definitional expansion of `markedProjMatrix`. -/
theorem markedProjMatrix_def (V : Type*) [DecidableEq V] (W : Finset V) :
    markedProjMatrix V W = Matrix.diagonal fun u ↦ if u ∈ W then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `markedProjMatrix`. -/
@[simp, grind =]
theorem markedProjMatrix_apply (V : Type*) [DecidableEq V] (W : Finset V)
    (u v : V) :
    markedProjMatrix V W u v = if u = v then (if u ∈ W then 1 else 0) else 0 := by
  rw [markedProjMatrix_def, Matrix.diagonal_apply]

/-- `markedProjMatrix V W` is symmetric. -/
theorem markedProjMatrix_isSymm (V : Type*) [DecidableEq V] (W : Finset V) :
    (markedProjMatrix V W).IsSymm :=
  Matrix.isSymm_diagonal _

/-- `markedProjMatrix V W` is idempotent. -/
@[simp]
theorem markedProjMatrix_mul_self (V : Type*) [Fintype V] [DecidableEq V] (W : Finset V) :
    markedProjMatrix V W * markedProjMatrix V W = markedProjMatrix V W := by
  rw [markedProjMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1; funext u; split_ifs <;> simp

/-- Action of `markedProjMatrix V W` on a vector `x : V → ℝ`. -/
theorem markedProjMatrix_mulVec (V : Type*) [Fintype V] [DecidableEq V] (W : Finset V)
    (x : V → ℝ) (u : V) :
    (markedProjMatrix V W *ᵥ x) u = if u ∈ W then x u else 0 := by
  rw [markedProjMatrix_def, Matrix.mulVec_diagonal]
  split_ifs <;> simp

/-- The continuous-time quantum search Hamiltonian `H = -γ A - ∑ w ∈ W, |w⟩⟨w|`. -/
def searchHamiltonian {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) (W : Finset V) : Matrix V V ℝ :=
  (-γ) • G.adjMatrix ℝ - markedProjMatrix V W

/-- Definitional expansion of `searchHamiltonian`. -/
theorem searchHamiltonian_def {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) (W : Finset V) :
    searchHamiltonian G γ W = (-γ) • G.adjMatrix ℝ - markedProjMatrix V W :=
  rfl

/-- Entrywise evaluation of `searchHamiltonian`. -/
@[simp, grind =]
theorem searchHamiltonian_apply {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) (W : Finset V) (u v : V) :
    searchHamiltonian G γ W u v =
      (-γ) * G.adjMatrix ℝ u v - markedProjMatrix V W u v :=
  rfl

/-- The real search Hamiltonian `searchHamiltonian G γ W` is symmetric. -/
theorem searchHamiltonian_isSymm {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) (W : Finset V) :
    (searchHamiltonian G γ W).IsSymm :=
  (G.isSymm_adjMatrix.smul (-γ)).sub (markedProjMatrix_isSymm V W)

/-- Complexification of `searchHamiltonian G γ W` via `Complex.ofRealHom`. -/
noncomputable def searchHamiltonianC {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) (W : Finset V) : Matrix V V ℂ :=
  (searchHamiltonian G γ W).map Complex.ofRealHom

/-- Definitional expansion of `searchHamiltonianC`. -/
theorem searchHamiltonianC_def {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) (W : Finset V) :
    searchHamiltonianC G γ W = (searchHamiltonian G γ W).map Complex.ofRealHom :=
  rfl

/-- Entrywise evaluation of `searchHamiltonianC`. -/
@[simp, grind =]
theorem searchHamiltonianC_apply {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) (W : Finset V) (u v : V) :
    searchHamiltonianC G γ W u v = (searchHamiltonian G γ W u v : ℂ) :=
  rfl

/-- Real symmetric matrices complexify to Hermitian matrices. -/
lemma isHermitian_map_ofReal {m : Type*} (A : Matrix m m ℝ) (hA : A.IsSymm) :
    (A.map Complex.ofRealHom).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    RCLike.star_def, Complex.conj_ofReal]
  exact congrArg Complex.ofReal (congrFun (congrFun hA j) i).symm

/-- `searchHamiltonianC G γ W` is Hermitian. -/
theorem searchHamiltonianC_isHermitian {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) (W : Finset V) :
    (searchHamiltonianC G γ W).IsHermitian :=
  isHermitian_map_ofReal (searchHamiltonian G γ W) (searchHamiltonian_isSymm G γ W)

/-- Continuous-time quantum walk evolution operator `U(t) = exp(-i t H)`. -/
noncomputable def searchUnitary {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) (W : Finset V) (t : ℝ) :
    Matrix V V ℂ :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • searchHamiltonianC G γ W)

/-- Definitional expansion of `searchUnitary`. -/
theorem searchUnitary_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) (W : Finset V) (t : ℝ) :
    searchUnitary G γ W t =
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • searchHamiltonianC G γ W) :=
  rfl

/-- Additive group law for `exp(-i t H)` on finite complex matrices. -/
lemma exp_neg_I_smul_add {m : Type*} [Fintype m] [DecidableEq m]
    (H : Matrix m m ℂ) (s t : ℝ) :
    NormedSpace.exp ((-Complex.I * ((s + t : ℝ) : ℂ)) • H) =
      NormedSpace.exp ((-Complex.I * (s : ℂ)) • H) *
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) := by
  have hsmul : (-Complex.I * ((s + t : ℝ) : ℂ)) • H =
      (-Complex.I * (s : ℂ)) • H + (-Complex.I * (t : ℂ)) • H := by
    push_cast; rw [← add_smul]; congr 1; ring
  rw [hsmul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl H).smul_left _).smul_right _)

/-- Conjugate transpose of `exp(-i t H)` for a Hermitian matrix `H`. -/
lemma exp_neg_I_smul_conjTranspose {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H))ᴴ =
      NormedSpace.exp ((-Complex.I * ((-t : ℝ) : ℂ)) • H) := by
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
  congr 1; simp [mul_comm]

/-- At `t = 0`, `searchUnitary G γ W 0 = 1`. -/
@[simp]
theorem searchUnitary_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) (W : Finset V) :
    searchUnitary G γ W 0 = 1 := by
  simp [searchUnitary_def]

/-- Semigroup law `U(s + t) = U(s) * U(t)` for `searchUnitary`. -/
theorem searchUnitary_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) (W : Finset V) (s t : ℝ) :
    searchUnitary G γ W (s + t) = searchUnitary G γ W s * searchUnitary G γ W t :=
  exp_neg_I_smul_add (searchHamiltonianC G γ W) s t

/-- Adjoint identity `U(t)ᴴ = U(-t)` for `searchUnitary`. -/
@[simp]
theorem searchUnitary_conjTranspose {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) (W : Finset V) (t : ℝ) :
    (searchUnitary G γ W t)ᴴ = searchUnitary G γ W (-t) :=
  exp_neg_I_smul_conjTranspose (searchHamiltonianC_isHermitian G γ W) t

/-- Unitarity `U(t) * U(t)ᴴ = 1` of `searchUnitary`. -/
theorem searchUnitary_mul_conjTranspose {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) (W : Finset V) (t : ℝ) :
    searchUnitary G γ W t * (searchUnitary G γ W t)ᴴ = 1 := by
  rw [searchUnitary_conjTranspose, ← searchUnitary_add, add_neg_cancel, searchUnitary_zero]

/-- Unitarity `U(t)ᴴ * U(t) = 1` of `searchUnitary`. -/
theorem searchUnitary_conjTranspose_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) (W : Finset V) (t : ℝ) :
    (searchUnitary G γ W t)ᴴ * searchUnitary G γ W t = 1 := by
  rw [searchUnitary_conjTranspose, ← searchUnitary_add, neg_add_cancel, searchUnitary_zero]

/-- Uniform superposition initial state `|ψ(0)⟩ = |V|⁻¹/² ∑ u, |u⟩` over `V`. -/
noncomputable def uniformInitialState (V : Type*) [Fintype V] : V → ℝ :=
  fun _ ↦ (Real.sqrt (Fintype.card V))⁻¹

/-- Definitional expansion of `uniformInitialState`. -/
theorem uniformInitialState_def (V : Type*) [Fintype V] :
    uniformInitialState V = fun _ ↦ (Real.sqrt (Fintype.card V))⁻¹ :=
  rfl

/-- Entrywise evaluation of `uniformInitialState`. -/
@[simp, grind =]
theorem uniformInitialState_apply (V : Type*) [Fintype V] (u : V) :
    uniformInitialState V u = (Real.sqrt (Fintype.card V))⁻¹ :=
  rfl

/-- Complexified uniform superposition initial state over `V`. -/
noncomputable def uniformInitialStateC (V : Type*) [Fintype V] : V → ℂ :=
  fun u ↦ (uniformInitialState V u : ℂ)

/-- Definitional expansion of `uniformInitialStateC`. -/
theorem uniformInitialStateC_def (V : Type*) [Fintype V] :
    uniformInitialStateC V = fun u ↦ (uniformInitialState V u : ℂ) :=
  rfl

/-- Entrywise evaluation of `uniformInitialStateC`. -/
@[simp, grind =]
theorem uniformInitialStateC_apply (V : Type*) [Fintype V] (u : V) :
    uniformInitialStateC V u = (((Real.sqrt (Fintype.card V))⁻¹ : ℝ) : ℂ) :=
  rfl

/-- Quantum walk state `|ψ(t)⟩ = U(t) |ψ(0)⟩` at time `t`. -/
noncomputable def searchState {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) (W : Finset V) (t : ℝ) : V → ℂ :=
  searchUnitary G γ W t *ᵥ uniformInitialStateC V

/-- Definitional expansion of `searchState`. -/
theorem searchState_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) (W : Finset V) (t : ℝ) :
    searchState G γ W t = searchUnitary G γ W t *ᵥ uniformInitialStateC V :=
  rfl

/-- Entrywise evaluation of `searchState`. -/
theorem searchState_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) (W : Finset V) (t : ℝ) (u : V) :
    searchState G γ W t u = (searchUnitary G γ W t *ᵥ uniformInitialStateC V) u :=
  rfl

/-- Probability `p_w(t) = |⟨w | ψ(t)⟩|²` of finding the walker on vertex `w` at time `t`. -/
noncomputable def searchVertexProb {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) (W : Finset V) (t : ℝ) (w : V) : ℝ :=
  ‖searchState G γ W t w‖ ^ 2

/-- Definitional expansion of `searchVertexProb`. -/
theorem searchVertexProb_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) (W : Finset V) (t : ℝ) (w : V) :
    searchVertexProb G γ W t w = ‖searchState G γ W t w‖ ^ 2 :=
  rfl

/-- Nonnegativity of vertex detection probabilities. -/
theorem searchVertexProb_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) (W : Finset V) (t : ℝ) (w : V) :
    0 ≤ searchVertexProb G γ W t w :=
  sq_nonneg _

/-- Total marked-set success probability `∑ w ∈ W, p_w(t)` at time `t`. -/
noncomputable def searchSuccessProb {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) (W : Finset V) (t : ℝ) : ℝ :=
  ∑ w ∈ W, searchVertexProb G γ W t w

/-- Definitional expansion of `searchSuccessProb`. -/
theorem searchSuccessProb_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) (W : Finset V) (t : ℝ) :
    searchSuccessProb G γ W t = ∑ w ∈ W, searchVertexProb G γ W t w :=
  rfl

/-- Isometric `ℓ²` norm preservation under multiplication by an isometric/unitary matrix `U`. -/
lemma sum_norm_sq_unitary_mulVec {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : Uᴴ * U = 1) (x : m → ℂ) :
    ∑ i : m, ‖(U *ᵥ x) i‖ ^ 2 = ∑ i : m, ‖x i‖ ^ 2 := by
  have hsum : (∑ i : m, star ((U *ᵥ x) i) * (U *ᵥ x) i) = ∑ i : m, star (x i) * x i := by
    calc
      ∑ i : m, star ((U *ᵥ x) i) * (U *ᵥ x) i
          = ∑ i : m, (∑ j : m, star (U i j) * star (x j)) * ∑ k : m, U i k * x k := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Matrix.mulVec, dotProduct, mul_comm]
      _ = ∑ j : m, ∑ k : m, star (x j) * (∑ i : m, (Uᴴ) j i * U i k) * x k := by
            conv_lhs =>
              arg 2; ext i
              rw [Finset.sum_mul]
              arg 2; ext j
              rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Matrix.conjTranspose_apply]
            ring
      _ = ∑ j : m, ∑ k : m, star (x j) * (if j = k then (1 : ℂ) else 0) * x k := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            have hjk := congrFun (congrFun hU j) k
            simp only [Matrix.mul_apply, Matrix.one_apply] at hjk
            rw [hjk]
      _ = ∑ j : m, star (x j) * x j := by
            refine Finset.sum_congr rfl fun j _ ↦ by simp
  have hcast : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
  simp_rw [hcast] at hsum
  exact_mod_cast hsum

/-- Total probability conservation: on any nonempty vertex type, `∑ u : V, ‖ψ(t)_u‖² = 1`. -/
theorem sum_norm_sq_searchState_eq_one {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) (W : Finset V) (t : ℝ) :
    ∑ u : V, ‖searchState G γ W t u‖ ^ 2 = 1 := by
  rw [searchState_def, sum_norm_sq_unitary_mulVec (searchUnitary_conjTranspose_mul G γ W t)]
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  simp only [uniformInitialStateC_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hcard.le,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ hcard.ne'

/-- Nonnegativity of `searchSuccessProb`. -/
theorem searchSuccessProb_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) (W : Finset V) (t : ℝ) :
    0 ≤ searchSuccessProb G γ W t :=
  Finset.sum_nonneg fun w _ ↦ searchVertexProb_nonneg G γ W t w

/-- Upper bound `searchSuccessProb G γ W t ≤ 1` for all finite graphs `G` and subsets `W`. -/
theorem searchSuccessProb_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) (W : Finset V) (t : ℝ) :
    searchSuccessProb G γ W t ≤ 1 := by
  by_cases hV : Nonempty V
  · rw [searchSuccessProb_def]
    calc
      ∑ w ∈ W, searchVertexProb G γ W t w
          ≤ ∑ u : V, searchVertexProb G γ W t u :=
            Finset.sum_le_univ_sum_of_nonneg fun u ↦ searchVertexProb_nonneg G γ W t u
      _ = 1 := sum_norm_sq_searchState_eq_one G γ W t
  · have hEmpty : IsEmpty V := not_nonempty_iff.mp hV
    have hW : W = ∅ := Finset.eq_empty_of_isEmpty W
    simp [searchSuccessProb_def, hW]

end SearchSetup

/-! ### 2. Four-Eigenvalue Spectral Family & Weinstein–Aronszajn Secular Reduction -/

section WeinsteinAronszajn

/-- Extends a vector `u : W → ℝ` on a finite subset `W : Finset V` to `V` by zero outside `W`. -/
def extendByZero {V : Type*} [DecidableEq V] (W : Finset V) (u : W → ℝ) (v : V) : ℝ :=
  if hv : v ∈ W then u ⟨v, hv⟩ else 0

/-- Definitional expansion of `extendByZero`. -/
theorem extendByZero_def {V : Type*} [DecidableEq V] (W : Finset V) (u : W → ℝ) (v : V) :
    extendByZero W u v = if hv : v ∈ W then u ⟨v, hv⟩ else 0 :=
  rfl

/-- Evaluation of `extendByZero` inside `W`. -/
@[simp, grind =]
theorem extendByZero_mem {V : Type*} [DecidableEq V] (W : Finset V) (u : W → ℝ)
    {v : V} (hv : v ∈ W) :
    extendByZero W u v = u ⟨v, hv⟩ := by
  simp [extendByZero_def, hv]

/-- Evaluation of `extendByZero` outside `W`. -/
@[simp, grind =]
theorem extendByZero_notMem {V : Type*} [DecidableEq V] (W : Finset V) (u : W → ℝ)
    {v : V} (hv : v ∉ W) :
    extendByZero W u v = 0 := by
  simp [extendByZero_def, hv]

/-- Evaluation of `extendByZero` at a subtype element `w : W`. -/
theorem extendByZero_coe {V : Type*} [DecidableEq V] (W : Finset V) (u : W → ℝ) (w : W) :
    extendByZero W u w.1 = u w :=
  extendByZero_mem W u w.2

private lemma dotProduct_extendByZero {V : Type*} [Fintype V] [DecidableEq V]
    (W : Finset V) (x : V → ℝ) (u : W → ℝ) :
    x ⬝ᵥ extendByZero W u = ∑ w : W, x w.1 * u w := by
  rw [dotProduct]
  have hsub : ∑ v : V, x v * extendByZero W u v = ∑ v ∈ W, x v * extendByZero W u v :=
    (Finset.sum_subset (Finset.subset_univ W) fun v _ hv ↦ by simp [hv]).symm
  rw [hsub, ← Finset.sum_coe_sort W]
  refine Finset.sum_congr rfl fun w _ ↦ by simp

private lemma markedProjMatrix_mulVec_eq_extendByZero {V : Type*} [Fintype V] [DecidableEq V]
    (W : Finset V) (x : V → ℝ) :
    markedProjMatrix V W *ᵥ x = extendByZero W (fun w : W ↦ x w.1) := by
  ext v
  rw [markedProjMatrix_mulVec, extendByZero_def]
  split_ifs <;> rfl

/-- Orthogonal 4-eigenvalue spectral decomposition `(φ, E)` of the adjacency matrix of `G`. -/
structure IsSpectralDecomp4 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : Fin 4 → ℝ) (E : Fin 4 → Matrix V V ℝ) : Prop where
  symm : ∀ l, (E l).IsSymm
  idem : ∀ l, E l * E l = E l
  ortho : ∀ ⦃k l⦄, k ≠ l → E k * E l = 0
  sum_eq_one : ∑ l, E l = 1
  adj_eq : G.adjMatrix ℝ = ∑ l, φ l • E l

/-- Unfolding characterization of `IsSpectralDecomp4`. -/
theorem isSpectralDecomp4_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (φ : Fin 4 → ℝ) (E : Fin 4 → Matrix V V ℝ) :
    IsSpectralDecomp4 G φ E ↔
      (∀ l, (E l).IsSymm) ∧ (∀ l, E l * E l = E l) ∧ (∀ ⦃k l⦄, k ≠ l → E k * E l = 0) ∧
        (∑ l, E l = 1) ∧ (G.adjMatrix ℝ = ∑ l, φ l • E l) :=
  ⟨fun h ↦ ⟨h.symm, h.idem, h.ortho, h.sum_eq_one, h.adj_eq⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Canonical `IsSpectralDecomp4` instance from `SimpleGraph.spectralProj` whenever the spectrum
of `G` is covered by an injective tuple `φ : Fin 4 → ℝ`. -/
theorem isSpectralDecomp4_spectralProj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (φ : Fin 4 → ℝ)
    (hinj : Function.Injective φ)
    (hspec : ((G.adjMatrix ℝ).charpoly).roots.toFinset ⊆ Finset.image φ Finset.univ) :
    IsSpectralDecomp4 G φ (fun l ↦ G.spectralProj (φ l)) where
  symm l := G.spectralProj_isSymm (φ l)
  idem l := G.spectralProj_mul_self (φ l)
  ortho _ _ hne := G.spectralProj_mul_spectralProj_of_ne (hinj.ne hne)
  sum_eq_one := by
    rw [← Finset.sum_image (f := fun θ ↦ G.spectralProj θ) (fun x _ y _ h ↦ hinj h),
      ← G.sum_spectralProj_eq_one]
    exact (Finset.sum_subset hspec fun θ _ hnot ↦ G.spectralProj_eq_zero_of_notMem hnot).symm
  adj_eq := by
    rw [← Finset.sum_image (f := fun θ ↦ θ • G.spectralProj θ) (fun x _ y _ h ↦ hinj h),
      ← G.sum_smul_spectralProj_eq_adjMatrix]
    refine Finset.sum_subset hspec fun θ _ hnot ↦ ?_
    rw [G.spectralProj_eq_zero_of_notMem hnot, smul_zero]

/-- The `|W| × |W|` Weinstein–Aronszajn secular matrix
`(Λ_λ)_{w, w'} = δ_{w, w'} + ∑ l, (E_l)_{w, w'} / (λ + γ φ_l)`. -/
noncomputable def secularMatrix {V : Type*} [DecidableEq V] (φ : Fin 4 → ℝ)
    (E : Fin 4 → Matrix V V ℝ) (γ lam : ℝ) (W : Finset V) : Matrix W W ℝ :=
  Matrix.of fun w w' ↦
    (if w = w' then 1 else 0) + ∑ l : Fin 4, E l w.1 w'.1 / (lam + γ * φ l)

/-- Definitional expansion of `secularMatrix`. -/
theorem secularMatrix_def {V : Type*} [DecidableEq V] (φ : Fin 4 → ℝ)
    (E : Fin 4 → Matrix V V ℝ) (γ lam : ℝ) (W : Finset V) :
    secularMatrix φ E γ lam W =
      Matrix.of fun w w' ↦
        (if w = w' then 1 else 0) + ∑ l : Fin 4, E l w.1 w'.1 / (lam + γ * φ l) :=
  rfl

/-- Entrywise evaluation of `secularMatrix`. -/
@[simp, grind =]
theorem secularMatrix_apply {V : Type*} [DecidableEq V] (φ : Fin 4 → ℝ)
    (E : Fin 4 → Matrix V V ℝ) (γ lam : ℝ) (W : Finset V) (w w' : W) :
    secularMatrix φ E γ lam W w w' =
      (if w = w' then 1 else 0) + ∑ l : Fin 4, E l w.1 w'.1 / (lam + γ * φ l) :=
  rfl

/-- First-order resolvent sum `S^{(1)}_{w, w'} = ∑ l ∈ {1, 2, 3}, (E_l)_{w, w'} / (φ_0 - φ_l)`. -/
noncomputable def secularSumOne {V : Type*} (φ : Fin 4 → ℝ) (E : Fin 4 → Matrix V V ℝ)
    (w w' : V) : ℝ :=
  ∑ l : Fin 3, E l.succ w w' / (φ 0 - φ l.succ)

/-- Definitional expansion of `secularSumOne`. -/
theorem secularSumOne_def {V : Type*} (φ : Fin 4 → ℝ) (E : Fin 4 → Matrix V V ℝ)
    (w w' : V) :
    secularSumOne φ E w w' = ∑ l : Fin 3, E l.succ w w' / (φ 0 - φ l.succ) :=
  rfl

/-- Second-order resolvent sum `S^{(2)}_{w, w'} = ∑ l ∈ {1, 2, 3}, (E_l)_{w, w'} / (φ_0 - φ_l)²`. -/
noncomputable def secularSumTwo {V : Type*} (φ : Fin 4 → ℝ) (E : Fin 4 → Matrix V V ℝ)
    (w w' : V) : ℝ :=
  ∑ l : Fin 3, E l.succ w w' / (φ 0 - φ l.succ) ^ 2

/-- Definitional expansion of `secularSumTwo`. -/
theorem secularSumTwo_def {V : Type*} (φ : Fin 4 → ℝ) (E : Fin 4 → Matrix V V ℝ)
    (w w' : V) :
    secularSumTwo φ E w w' = ∑ l : Fin 3, E l.succ w w' / (φ 0 - φ l.succ) ^ 2 :=
  rfl

/-- Second-order asymptotic expansion `Λ_ε` of the secular matrix around `λ = -γ φ_0 + sgn · ε`. -/
noncomputable def secularSecondOrder {V : Type*} [DecidableEq V] (φ : Fin 4 → ℝ)
    (E : Fin 4 → Matrix V V ℝ) (γ eps sgn : ℝ) (W : Finset V) : Matrix W W ℝ :=
  Matrix.of fun w w' ↦
    sgn * (E 0 w.1 w'.1 / eps) + (if w = w' then 1 else 0) -
      secularSumOne φ E w.1 w'.1 / γ -
      sgn * (eps * secularSumTwo φ E w.1 w'.1 / γ ^ 2)

/-- Definitional expansion of `secularSecondOrder`. -/
theorem secularSecondOrder_def {V : Type*} [DecidableEq V] (φ : Fin 4 → ℝ)
    (E : Fin 4 → Matrix V V ℝ) (γ eps sgn : ℝ) (W : Finset V) :
    secularSecondOrder φ E γ eps sgn W =
      Matrix.of fun w w' ↦
        sgn * (E 0 w.1 w'.1 / eps) + (if w = w' then 1 else 0) -
          secularSumOne φ E w.1 w'.1 / γ -
          sgn * (eps * secularSumTwo φ E w.1 w'.1 / γ ^ 2) :=
  rfl

/-- Entrywise evaluation of `secularSecondOrder`. -/
@[simp, grind =]
theorem secularSecondOrder_apply {V : Type*} [DecidableEq V] (φ : Fin 4 → ℝ)
    (E : Fin 4 → Matrix V V ℝ) (γ eps sgn : ℝ) (W : Finset V) (w w' : W) :
    secularSecondOrder φ E γ eps sgn W w w' =
      sgn * (E 0 w.1 w'.1 / eps) + (if w = w' then 1 else 0) -
        secularSumOne φ E w.1 w'.1 / γ -
        sgn * (eps * secularSumTwo φ E w.1 w'.1 / γ ^ 2) :=
  rfl

private noncomputable abbrev resolventMatrix {V : Type*}
    (φ : Fin 4 → ℝ) (E : Fin 4 → Matrix V V ℝ) (γ lam : ℝ) : Matrix V V ℝ :=
  ∑ l : Fin 4, (lam + γ * φ l)⁻¹ • E l

private lemma unperturbed_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {φ : Fin 4 → ℝ} {E : Fin 4 → Matrix V V ℝ}
    (hdecomp : IsSpectralDecomp4 G φ E) (γ lam : ℝ) :
    lam • (1 : Matrix V V ℝ) + γ • G.adjMatrix ℝ = ∑ k : Fin 4, (lam + γ * φ k) • E k := by
  rw [← hdecomp.sum_eq_one, hdecomp.adj_eq, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, ← add_smul]

private lemma resolventMatrix_mul_unperturbed {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {φ : Fin 4 → ℝ} {E : Fin 4 → Matrix V V ℝ}
    (hdecomp : IsSpectralDecomp4 G φ E) {γ lam : ℝ} (hreg : ∀ l : Fin 4, lam + γ * φ l ≠ 0) :
    resolventMatrix φ E γ lam * (lam • 1 + γ • G.adjMatrix ℝ) = 1 := by
  rw [resolventMatrix, unperturbed_eq_sum hdecomp γ lam, Finset.sum_mul]
  have hterm : ∀ l : Fin 4,
      ((lam + γ * φ l)⁻¹ • E l) * ∑ k : Fin 4, (lam + γ * φ k) • E k = E l := by
    intro l
    rw [Matrix.mul_sum, Finset.sum_eq_single l]
    · rw [smul_mul_assoc, Matrix.mul_smul, smul_smul, hdecomp.idem l,
        inv_mul_cancel₀ (hreg l), one_smul]
    · intro k _ hkl
      rw [smul_mul_assoc, Matrix.mul_smul, hdecomp.ortho hkl.symm, smul_zero, smul_zero]
    · intro hl
      exact absurd (Finset.mem_univ l) hl
  rw [Finset.sum_congr rfl fun l _ ↦ hterm l, hdecomp.sum_eq_one]

private lemma unperturbed_mul_resolventMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {φ : Fin 4 → ℝ} {E : Fin 4 → Matrix V V ℝ}
    (hdecomp : IsSpectralDecomp4 G φ E) {γ lam : ℝ} (hreg : ∀ l : Fin 4, lam + γ * φ l ≠ 0) :
    (lam • 1 + γ • G.adjMatrix ℝ) * resolventMatrix φ E γ lam = 1 := by
  rw [resolventMatrix, unperturbed_eq_sum hdecomp γ lam, Finset.sum_mul]
  have hterm : ∀ k : Fin 4,
      ((lam + γ * φ k) • E k) * ∑ l : Fin 4, (lam + γ * φ l)⁻¹ • E l = E k := by
    intro k
    rw [Matrix.mul_sum, Finset.sum_eq_single k]
    · rw [smul_mul_assoc, Matrix.mul_smul, smul_smul, hdecomp.idem k,
        mul_inv_cancel₀ (hreg k), one_smul]
    · intro l _ hlk
      rw [smul_mul_assoc, Matrix.mul_smul, hdecomp.ortho hlk.symm, smul_zero, smul_zero]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, hdecomp.sum_eq_one]

private lemma secularMatrix_mulVec_eq {V : Type*} [Fintype V] [DecidableEq V]
    (φ : Fin 4 → ℝ) (E : Fin 4 → Matrix V V ℝ) (γ lam : ℝ) (W : Finset V)
    (u : W → ℝ) (w : W) :
    (secularMatrix φ E γ lam W *ᵥ u) w =
      u w + (resolventMatrix φ E γ lam *ᵥ extendByZero W u) w.1 := by
  rw [Matrix.mulVec, dotProduct]
  have hsplit : ∑ x : W, secularMatrix φ E γ lam W w x * u x =
      u w + ∑ x : W, (∑ l : Fin 4, E l w.1 x.1 / (lam + γ * φ l)) * u x := by
    simp only [secularMatrix_apply, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single w]
    · simp
    · intro x _ hxw; simp [Ne.symm hxw]
    · intro hw; exact absurd (Finset.mem_univ w) hw
  rw [hsplit]
  congr 1
  rw [Matrix.mulVec, dotProduct_extendByZero]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  rw [resolventMatrix, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

private lemma searchHamiltonian_mulVec_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ lam : ℝ) (W : Finset V) (ψ : V → ℝ) :
    searchHamiltonian G γ W *ᵥ ψ = lam • ψ ↔
      (lam • 1 + γ • G.adjMatrix ℝ) *ᵥ ψ = -(markedProjMatrix V W *ᵥ ψ) := by
  have hid : searchHamiltonian G γ W *ᵥ ψ - lam • ψ =
      -((lam • 1 + γ • G.adjMatrix ℝ) *ᵥ ψ + markedProjMatrix V W *ᵥ ψ) := by
    ext v
    simp only [searchHamiltonian_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
      Matrix.one_mulVec, Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [← sub_eq_zero, hid, neg_eq_zero, add_eq_zero_iff_eq_neg]

/-- **Weinstein–Aronszajn eigenvector correspondence**: away from the unperturbed poles
`λ = -γ φ_l`, `u : W → ℝ` lies in the kernel of `secularMatrix φ E γ lam W` if and only if
`ψ := -(∑ l, (lam + γ * φ l)⁻¹ • E l) *ᵥ extendByZero W u` is a `lam`-eigenvector of
`searchHamiltonian G γ W`. -/
theorem mem_ker_secularMatrix_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {φ : Fin 4 → ℝ} {E : Fin 4 → Matrix V V ℝ}
    (hdecomp : IsSpectralDecomp4 G φ E) {γ lam : ℝ} (hreg : ∀ l : Fin 4, lam + γ * φ l ≠ 0)
    (W : Finset V) (u : W → ℝ) :
    secularMatrix φ E γ lam W *ᵥ u = 0 ↔
      searchHamiltonian G γ W *ᵥ
          (-(∑ l : Fin 4, (lam + γ * φ l)⁻¹ • E l) *ᵥ extendByZero W u) =
        lam • (-(∑ l : Fin 4, (lam + γ * φ l)⁻¹ • E l) *ᵥ extendByZero W u) := by
  rw [Matrix.neg_mulVec]
  change secularMatrix φ E γ lam W *ᵥ u = 0 ↔
    searchHamiltonian G γ W *ᵥ (-(resolventMatrix φ E γ lam *ᵥ extendByZero W u)) =
      lam • (-(resolventMatrix φ E γ lam *ᵥ extendByZero W u))
  rw [searchHamiltonian_mulVec_eq_iff]
  have hunp : (lam • 1 + γ • G.adjMatrix ℝ) *ᵥ (-(resolventMatrix φ E γ lam *ᵥ extendByZero W u)) =
      -extendByZero W u := by
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, unperturbed_mul_resolventMatrix hdecomp hreg,
      Matrix.one_mulVec]
  rw [hunp, neg_inj, markedProjMatrix_mulVec_eq_extendByZero]
  constructor
  · intro hu
    ext v
    by_cases hv : v ∈ W
    · simp only [extendByZero_mem _ _ hv, Pi.neg_apply]
      have hw := congrFun hu ⟨v, hv⟩
      rw [Pi.zero_apply, secularMatrix_mulVec_eq] at hw
      linarith
    · simp [extendByZero_notMem _ _ hv]
  · intro hψ
    ext w
    rw [Pi.zero_apply, secularMatrix_mulVec_eq]
    have hw := congrFun hψ w.1
    simp only [extendByZero_coe, Pi.neg_apply] at hw
    linarith

private lemma eigenspace_vec_recover {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {φ : Fin 4 → ℝ} {E : Fin 4 → Matrix V V ℝ}
    (hdecomp : IsSpectralDecomp4 G φ E) {γ lam : ℝ} (hreg : ∀ l : Fin 4, lam + γ * φ l ≠ 0)
    (W : Finset V) {ψ : V → ℝ} (hψ : searchHamiltonian G γ W *ᵥ ψ = lam • ψ) :
    ψ = -(resolventMatrix φ E γ lam *ᵥ extendByZero W (fun w : W ↦ ψ w.1)) := by
  rw [searchHamiltonian_mulVec_eq_iff, markedProjMatrix_mulVec_eq_extendByZero] at hψ
  calc
    ψ = (1 : Matrix V V ℝ) *ᵥ ψ := (Matrix.one_mulVec ψ).symm
    _ = (resolventMatrix φ E γ lam * (lam • 1 + γ • G.adjMatrix ℝ)) *ᵥ ψ := by
          rw [resolventMatrix_mul_unperturbed hdecomp hreg]
    _ = resolventMatrix φ E γ lam *ᵥ ((lam • 1 + γ • G.adjMatrix ℝ) *ᵥ ψ) :=
          (Matrix.mulVec_mulVec _ _ _).symm
    _ = -(resolventMatrix φ E γ lam *ᵥ extendByZero W (fun w : W ↦ ψ w.1)) := by
          rw [hψ, Matrix.mulVec_neg]

/-- Linear equivalence between `ker (secularMatrix φ E γ lam W)` and the `lam`-eigenspace of
`searchHamiltonian G γ W` when `∀ l, lam + γ * φ l ≠ 0`. -/
noncomputable def ker_secularMatrix_equiv_eigenspace {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {φ : Fin 4 → ℝ} {E : Fin 4 → Matrix V V ℝ}
    (hdecomp : IsSpectralDecomp4 G φ E) {γ lam : ℝ} (hreg : ∀ l : Fin 4, lam + γ * φ l ≠ 0)
    (W : Finset V) :
    LinearMap.ker (Matrix.toLin' (secularMatrix φ E γ lam W)) ≃ₗ[ℝ]
      Module.End.eigenspace (Matrix.toLin' (searchHamiltonian G γ W)) lam where
  toFun u := ⟨-(∑ l : Fin 4, (lam + γ * φ l)⁻¹ • E l) *ᵥ extendByZero W u.1, by
    rw [Module.End.mem_eigenspace_iff]
    exact (mem_ker_secularMatrix_iff hdecomp hreg W u.1).mp u.2⟩
  invFun ψ := ⟨fun w : W ↦ ψ.1 w.1, by
    have hψ : searchHamiltonian G γ W *ᵥ ψ.1 = lam • ψ.1 :=
      Module.End.mem_eigenspace_iff.mp ψ.2
    have hrec := eigenspace_vec_recover hdecomp hreg W hψ
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, mem_ker_secularMatrix_iff hdecomp hreg W]
    rw [Matrix.neg_mulVec]
    change searchHamiltonian G γ W *ᵥ
      (-(resolventMatrix φ E γ lam *ᵥ extendByZero W (fun w : W ↦ ψ.1 w.1))) =
      lam • (-(resolventMatrix φ E γ lam *ᵥ extendByZero W (fun w : W ↦ ψ.1 w.1)))
    rw [← hrec]
    exact hψ⟩
  left_inv u := by
    ext w
    have hw := congrFun u.2 w
    rw [Matrix.toLin'_apply, Pi.zero_apply, secularMatrix_mulVec_eq] at hw
    simp only [Matrix.neg_mulVec, Pi.neg_apply]
    linarith
  right_inv ψ := by
    ext v
    dsimp only
    rw [Matrix.neg_mulVec]
    have hψ : searchHamiltonian G γ W *ᵥ ψ.1 = lam • ψ.1 :=
      Module.End.mem_eigenspace_iff.mp ψ.2
    exact congrFun (eigenspace_vec_recover hdecomp hreg W hψ).symm v
  map_add' u₁ u₂ := by
    ext v
    have hext : extendByZero W (u₁.1 + u₂.1) = extendByZero W u₁.1 + extendByZero W u₂.1 := by
      ext x; by_cases hx : x ∈ W <;> simp [hx]
    simp [hext, Matrix.mulVec_add]
  map_smul' c u := by
    ext v
    have hext : extendByZero W (c • u.1) = c • extendByZero W u.1 := by
      ext x; by_cases hx : x ∈ W <;> simp [hx]
    simp [hext, Matrix.mulVec_smul]

/-- Forward action of `ker_secularMatrix_equiv_eigenspace`. -/
@[simp]
theorem ker_secularMatrix_equiv_eigenspace_apply {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {φ : Fin 4 → ℝ} {E : Fin 4 → Matrix V V ℝ}
    (hdecomp : IsSpectralDecomp4 G φ E) {γ lam : ℝ} (hreg : ∀ l : Fin 4, lam + γ * φ l ≠ 0)
    (W : Finset V) (u : LinearMap.ker (Matrix.toLin' (secularMatrix φ E γ lam W))) :
    (ker_secularMatrix_equiv_eigenspace hdecomp hreg W u).1 =
      -(∑ l : Fin 4, (lam + γ * φ l)⁻¹ • E l) *ᵥ extendByZero W u.1 :=
  rfl

/-- Inverse action of `ker_secularMatrix_equiv_eigenspace`. -/
@[simp]
theorem ker_secularMatrix_equiv_eigenspace_symm_apply {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {φ : Fin 4 → ℝ} {E : Fin 4 → Matrix V V ℝ}
    (hdecomp : IsSpectralDecomp4 G φ E) {γ lam : ℝ} (hreg : ∀ l : Fin 4, lam + γ * φ l ≠ 0)
    (W : Finset V) (ψ : Module.End.eigenspace (Matrix.toLin' (searchHamiltonian G γ W)) lam)
    (w : W) :
    ((ker_secularMatrix_equiv_eigenspace hdecomp hreg W).symm ψ).1 w = ψ.1 w.1 :=
  rfl

private lemma det_one_add_mul_comm {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (A : Matrix V W ℝ) (B : Matrix W V ℝ) :
    (1 + A * B).det = (1 + B * A).det := by
  have h1 : Matrix.fromBlocks (1 : Matrix V V ℝ) A 0 1 *
      Matrix.fromBlocks (1 + A * B) 0 (-B) 1 =
      Matrix.fromBlocks (1 : Matrix V V ℝ) A (-B) 1 := by
    rw [Matrix.fromBlocks_multiply]; simp
  have h2 : Matrix.fromBlocks (1 : Matrix V V ℝ) 0 (-B) 1 *
      Matrix.fromBlocks 1 A 0 (1 + B * A) =
      Matrix.fromBlocks (1 : Matrix V V ℝ) A (-B) 1 := by
    rw [Matrix.fromBlocks_multiply]; simp
  have hd1 := congrArg Matrix.det h1
  have hd2 := congrArg Matrix.det h2
  simp only [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, one_mul, mul_one] at hd1 hd2
  exact hd1.trans hd2.symm

/-- **Weinstein–Aronszajn determinant factorization** (unperturbed factor form):
`det(λ I - H) = det(λ I + γ A) · det(Λ_λ)`. -/
theorem det_sub_searchHamiltonian_eq_mul {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {φ : Fin 4 → ℝ} {E : Fin 4 → Matrix V V ℝ}
    (hdecomp : IsSpectralDecomp4 G φ E) {γ lam : ℝ} (hreg : ∀ l : Fin 4, lam + γ * φ l ≠ 0)
    (W : Finset V) :
    (lam • (1 : Matrix V V ℝ) - searchHamiltonian G γ W).det =
      (lam • (1 : Matrix V V ℝ) + γ • G.adjMatrix ℝ).det *
        (secularMatrix φ E γ lam W).det := by
  let iota : Matrix V W ℝ := Matrix.of fun u (w : W) ↦ if u = w.1 then 1 else 0
  let pi : Matrix W V ℝ := Matrix.of fun (w : W) v ↦ if w.1 = v then 1 else 0
  have hP : iota * pi = markedProjMatrix V W := by
    ext u v
    rw [Matrix.mul_apply, markedProjMatrix_apply]
    simp only [iota, pi, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    by_cases huv : u = v
    · subst huv
      by_cases hu : u ∈ W
      · simp only [↓reduceIte, hu]
        rw [Finset.sum_eq_single ⟨u, hu⟩]
        · simp
        · intro w _ hwu
          have hne : u ≠ w.1 := fun h ↦ hwu (Subtype.ext h.symm)
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp only [↓reduceIte, hu]
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        have hne : u ≠ w.1 := fun h ↦ hu (h ▸ w.2)
        simp [hne]
    · simp only [huv, ↓reduceIte]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases huw : u = w.1
      · subst huw; simp [huv]
      · simp [huw]
  have hsec : 1 + pi * (resolventMatrix φ E γ lam * iota) = secularMatrix φ E γ lam W := by
    ext w w'
    rw [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, secularMatrix_apply]
    congr 1
    rw [Finset.sum_eq_single w.1]
    · simp only [pi, Matrix.of_apply, ↓reduceIte, one_mul]
      change (∑ v : V, resolventMatrix φ E γ lam w.1 v * iota v w') = _
      rw [Finset.sum_eq_single w'.1]
      · simp only [iota, Matrix.of_apply, ↓reduceIte, mul_one, Matrix.sum_apply,
          Matrix.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        ring
      · intro v _ hvw; simp [iota, hvw]
      · intro hw'; exact absurd (Finset.mem_univ _) hw'
    · intro u _ huw; simp [pi, huw.symm]
    · intro hw; exact absurd (Finset.mem_univ _) hw
  have hmat : lam • (1 : Matrix V V ℝ) - searchHamiltonian G γ W =
      (lam • (1 : Matrix V V ℝ) + γ • G.adjMatrix ℝ) *
        (1 + (resolventMatrix φ E γ lam * iota) * pi) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      unperturbed_mul_resolventMatrix hdecomp hreg, Matrix.one_mul, hP]
    ext u v
    simp [searchHamiltonian_def]
    ring
  rw [hmat, Matrix.det_mul, det_one_add_mul_comm, hsec]

private lemma spectralDecompBasis_li {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {φ : Fin 4 → ℝ} {E : Fin 4 → Matrix V V ℝ}
    (hdecomp : IsSpectralDecomp4 G φ E) :
    LinearIndependent ℝ (fun p : (l : Fin 4) ×
      Fin (Module.finrank ℝ (LinearMap.range (Matrix.toLin' (E l)))) ↦
      (Module.finBasis ℝ (LinearMap.range (Matrix.toLin' (E p.1))) p.2).1) := by
  let S : Fin 4 → Submodule ℝ (V → ℝ) := fun l ↦ LinearMap.range (Matrix.toLin' (E l))
  let b : ∀ l, Module.Basis (Fin (Module.finrank ℝ (S l))) ℝ (S l) :=
    fun l ↦ Module.finBasis ℝ (S l)
  let v : ((l : Fin 4) × Fin (Module.finrank ℝ (S l))) → (V → ℝ) := fun p ↦ (b p.1 p.2).1
  have hv_mem : ∀ l x, x ∈ S l → E l *ᵥ x = x := by
    intro l x ⟨y, hy⟩
    rw [← hy, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hdecomp.idem l]
  rw [Fintype.linearIndependent_iff]
  intro a ha p
  have happ := congrArg (fun x ↦ E p.1 *ᵥ x) ha
  rw [Matrix.mulVec_zero, Matrix.mulVec_sum] at happ
  have hsum : ∑ q : (l : Fin 4) × Fin (Module.finrank ℝ (S l)),
      a q • (E p.1 *ᵥ v q) = ∑ i : Fin (Module.finrank ℝ (S p.1)), a ⟨p.1, i⟩ • v ⟨p.1, i⟩ := by
    rw [Fintype.sum_sigma, Finset.sum_eq_single p.1]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hv_mem p.1 (v ⟨p.1, i⟩) (b p.1 i).2]
    · intro l _ hlp
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h1 : E p.1 *ᵥ v ⟨l, i⟩ = 0 := by
        rw [← hv_mem l (v ⟨l, i⟩) (b l i).2, Matrix.mulVec_mulVec,
          hdecomp.ortho hlp.symm, Matrix.zero_mulVec]
      rw [h1, smul_zero]
    · intro hp; exact absurd (Finset.mem_univ p.1) hp
  have hcomb : (∑ i : Fin (Module.finrank ℝ (S p.1)), a ⟨p.1, i⟩ • b p.1 i) = 0 := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, SetLike.val_smul]
    simp_rw [Matrix.mulVec_smul] at happ
    exact hsum.symm.trans happ
  exact Fintype.linearIndependent_iff.mp (b p.1).linearIndependent _ hcomb p.2

private lemma spectralDecompBasis_span {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {φ : Fin 4 → ℝ} {E : Fin 4 → Matrix V V ℝ}
    (hdecomp : IsSpectralDecomp4 G φ E) :
    ⊤ ≤ Submodule.span ℝ (Set.range (fun p : (l : Fin 4) ×
      Fin (Module.finrank ℝ (LinearMap.range (Matrix.toLin' (E l)))) ↦
      (Module.finBasis ℝ (LinearMap.range (Matrix.toLin' (E p.1))) p.2).1)) := by
  let S : Fin 4 → Submodule ℝ (V → ℝ) := fun l ↦ LinearMap.range (Matrix.toLin' (E l))
  let b : ∀ l, Module.Basis (Fin (Module.finrank ℝ (S l))) ℝ (S l) :=
    fun l ↦ Module.finBasis ℝ (S l)
  intro x _
  have hx : x = ∑ l : Fin 4, E l *ᵥ x := by
    conv_lhs => rw [← Matrix.one_mulVec x, ← hdecomp.sum_eq_one, Matrix.sum_mulVec]
  rw [hx]
  refine Submodule.sum_mem _ fun l _ ↦ ?_
  have hmem : E l *ᵥ x ∈ S l := ⟨x, rfl⟩
  have h1 := congrArg Subtype.val ((b l).sum_repr ⟨E l *ᵥ x, hmem⟩)
  simp only [Submodule.coe_sum, SetLike.val_smul] at h1
  rw [← h1]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨⟨l, i⟩, rfl⟩)

private noncomputable def spectralDecompBasis {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {φ : Fin 4 → ℝ} {E : Fin 4 → Matrix V V ℝ}
    (hdecomp : IsSpectralDecomp4 G φ E) :
    Module.Basis ((l : Fin 4) × Fin (Module.finrank ℝ (LinearMap.range (Matrix.toLin' (E l)))))
      ℝ (V → ℝ) :=
  Module.Basis.mk (spectralDecompBasis_li hdecomp) (spectralDecompBasis_span hdecomp)

private lemma toMatrix_spectralDecompBasis {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {φ : Fin 4 → ℝ} {E : Fin 4 → Matrix V V ℝ}
    (hdecomp : IsSpectralDecomp4 G φ E) (c : Fin 4 → ℝ) :
    LinearMap.toMatrix (spectralDecompBasis hdecomp) (spectralDecompBasis hdecomp)
        (Matrix.toLin' (∑ l : Fin 4, c l • E l)) =
      Matrix.diagonal (fun p ↦ c p.1) := by
  let B := spectralDecompBasis hdecomp
  ext p q
  rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
  have hcol : Matrix.toLin' (∑ l : Fin 4, c l • E l) (B q) = c q.1 • B q := by
    have hBq : B q ∈ LinearMap.range (Matrix.toLin' (E q.1)) := by
      dsimp only [B, spectralDecompBasis]
      rw [Module.Basis.mk_apply]
      exact (Module.finBasis ℝ (LinearMap.range (Matrix.toLin' (E q.1))) q.2).2
    obtain ⟨y, hy⟩ := hBq
    rw [Matrix.toLin'_apply, Matrix.sum_mulVec, Finset.sum_eq_single q.1]
    · rw [Matrix.smul_mulVec, ← hy, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
        hdecomp.idem q.1]
    · intro l _ hlq
      rw [Matrix.smul_mulVec, ← hy, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
        hdecomp.ortho hlq, Matrix.zero_mulVec, smul_zero]
    · intro hq; exact absurd (Finset.mem_univ q.1) hq
  rw [hcol, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_apply]
  by_cases hpq : p = q
  · subst hpq; simp
  · simp [hpq, Ne.symm hpq]

/-- **Weinstein–Aronszajn determinant identity** in explicit spectral multiplicity form:
`det(λ I - H) = (∏ l, (λ + γ φ_l) ^ dim(range E_l)) · det(Λ_λ)`. -/
theorem det_sub_searchHamiltonian_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {φ : Fin 4 → ℝ} {E : Fin 4 → Matrix V V ℝ}
    (hdecomp : IsSpectralDecomp4 G φ E) {γ lam : ℝ} (hreg : ∀ l : Fin 4, lam + γ * φ l ≠ 0)
    (W : Finset V) :
    (lam • (1 : Matrix V V ℝ) - searchHamiltonian G γ W).det =
      (∏ l : Fin 4, (lam + γ * φ l) ^
        Module.finrank ℝ (LinearMap.range (Matrix.toLin' (E l)))) *
        (secularMatrix φ E γ lam W).det := by
  rw [det_sub_searchHamiltonian_eq_mul hdecomp hreg W]
  congr 1
  rw [unperturbed_eq_sum hdecomp γ lam, ← LinearMap.det_toLin',
    ← LinearMap.det_toMatrix (spectralDecompBasis hdecomp),
    toMatrix_spectralDecompBasis hdecomp, Matrix.det_diagonal, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  simp

/-- For an idempotent matrix family `IsSpectralDecomp4 G φ E`, `trace (E l)` equals the
dimension `Module.finrank ℝ (LinearMap.range (Matrix.toLin' (E l)))`. -/
theorem trace_eq_finrank_range {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {φ : Fin 4 → ℝ} {E : Fin 4 → Matrix V V ℝ}
    (hdecomp : IsSpectralDecomp4 G φ E) (l : Fin 4) :
    (E l).trace = (Module.finrank ℝ (LinearMap.range (Matrix.toLin' (E l))) : ℝ) := by
  let B := spectralDecompBasis hdecomp
  rw [← Matrix.trace_toLin'_eq (E l), LinearMap.trace_eq_matrix_trace ℝ B]
  have hEl : E l = ∑ k : Fin 4, (if k = l then (1 : ℝ) else 0) • E k := by simp
  conv_lhs => rw [hEl]
  rw [toMatrix_spectralDecompBasis hdecomp, Matrix.trace_diagonal, Fintype.sum_sigma,
    Finset.sum_eq_single l]
  · simp
  · intro k _ hkl; simp [hkl]
  · intro hl; exact absurd (Finset.mem_univ l) hl

/-- **Weinstein–Aronszajn determinant identity** indexed by integer trace multiplicities `d l`. -/
theorem det_sub_searchHamiltonian_eq_of_trace {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {φ : Fin 4 → ℝ} {E : Fin 4 → Matrix V V ℝ}
    (hdecomp : IsSpectralDecomp4 G φ E) {γ lam : ℝ} (hreg : ∀ l : Fin 4, lam + γ * φ l ≠ 0)
    (W : Finset V) (d : Fin 4 → ℕ) (hd : ∀ l, (E l).trace = (d l : ℝ)) :
    (lam • (1 : Matrix V V ℝ) - searchHamiltonian G γ W).det =
      (∏ l : Fin 4, (lam + γ * φ l) ^ d l) * (secularMatrix φ E γ lam W).det := by
  rw [det_sub_searchHamiltonian_eq hdecomp hreg W]
  congr 1
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  have hnat : Module.finrank ℝ (LinearMap.range (Matrix.toLin' (E l))) = d l := by
    exact_mod_cast (trace_eq_finrank_range hdecomp l).symm.trans (hd l)
  rw [hnat]

/-- **Eigenvector overlap & norm identities**: for `ψ := -(∑ l, (lam + γ * φ l)⁻¹ • E l) *ᵥ
extendByZero W u`, when `E 0 = |V|⁻¹ J`, the overlap with `uniformInitialState V` is
`-((|V|⁻¹/²) / (lam + γ * φ 0)) * ∑ w : W, u w`, and `ψ ⬝ᵥ ψ` decomposes orthogonally over
the four spectral projections `E l`. -/
theorem overlap_eigenvector_uniform {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {φ : Fin 4 → ℝ} {E : Fin 4 → Matrix V V ℝ}
    (hdecomp : IsSpectralDecomp4 G φ E)
    (hE0 : E 0 = (Fintype.card V : ℝ)⁻¹ • Matrix.of fun _ _ ↦ 1)
    (γ lam : ℝ) (W : Finset V) (u : W → ℝ) :
    let ψ := -(∑ l : Fin 4, (lam + γ * φ l)⁻¹ • E l) *ᵥ extendByZero W u
    uniformInitialState V ⬝ᵥ ψ =
        -((Real.sqrt (Fintype.card V))⁻¹ / (lam + γ * φ 0)) * ∑ w : W, u w ∧
      ψ ⬝ᵥ ψ =
        ∑ l : Fin 4, (lam + γ * φ l)⁻¹ ^ 2 * (extendByZero W u ⬝ᵥ (E l *ᵥ extendByZero W u)) := by
  intro ψ
  let s₀ := uniformInitialState V
  let x := extendByZero W u
  have hsym_dot : ∀ (l : Fin 4) (a b : V → ℝ), a ⬝ᵥ (E l *ᵥ b) = (E l *ᵥ a) ⬝ᵥ b := by
    intro l a b
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (hdecomp.symm l).eq]
  constructor
  · by_cases hV : Nonempty V
    · have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hE0s : E 0 *ᵥ s₀ = s₀ := by
        ext v
        rw [hE0, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
        simp only [Matrix.of_apply, one_mul, s₀, uniformInitialState_apply, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
      have hEls : ∀ l : Fin 4, l ≠ 0 → E l *ᵥ s₀ = 0 := by
        intro l hl
        rw [← hE0s, Matrix.mulVec_mulVec, hdecomp.ortho hl, Matrix.zero_mulVec]
      have hsx : s₀ ⬝ᵥ x = (Real.sqrt (Fintype.card V))⁻¹ * ∑ w : W, u w := by
        rw [dotProduct_extendByZero]
        simp only [s₀, uniformInitialState_apply, ← Finset.mul_sum]
      calc
        s₀ ⬝ᵥ ψ
            = -(∑ l : Fin 4, (lam + γ * φ l)⁻¹ * (s₀ ⬝ᵥ (E l *ᵥ x))) := by
              simp only [ψ, x, Matrix.neg_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
                dotProduct_neg, dotProduct_sum, dotProduct_smul, smul_eq_mul]
        _ = -(∑ l : Fin 4, (lam + γ * φ l)⁻¹ * ((E l *ᵥ s₀) ⬝ᵥ x)) := by
              congr 1; refine Finset.sum_congr rfl fun l _ ↦ by rw [hsym_dot]
        _ = -((lam + γ * φ 0)⁻¹ * (s₀ ⬝ᵥ x)) := by
              congr 1
              rw [Finset.sum_eq_single 0]
              · rw [hE0s]
              · intro l _ hl; rw [hEls l hl, zero_dotProduct, mul_zero]
              · intro h0; exact absurd (Finset.mem_univ 0) h0
        _ = -((Real.sqrt (Fintype.card V))⁻¹ / (lam + γ * φ 0)) * ∑ w : W, u w := by
              rw [hsx]; ring
    · have hEmpty : IsEmpty V := not_nonempty_iff.mp hV
      simp [ψ]
  · calc
      ψ ⬝ᵥ ψ
          = ((∑ k : Fin 4, (lam + γ * φ k)⁻¹ • E k) *ᵥ x) ⬝ᵥ
              ((∑ l : Fin 4, (lam + γ * φ l)⁻¹ • E l) *ᵥ x) := by
            simp only [ψ, x, Matrix.neg_mulVec, neg_dotProduct, dotProduct_neg, neg_neg]
      _ = ∑ k : Fin 4, ∑ l : Fin 4,
            (lam + γ * φ k)⁻¹ * (lam + γ * φ l)⁻¹ * (x ⬝ᵥ ((E k * E l) *ᵥ x)) := by
            simp_rw [Matrix.sum_mulVec, Matrix.smul_mulVec, sum_dotProduct,
              dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
            rw [← hsym_dot k x (E l *ᵥ x), Matrix.mulVec_mulVec]
            ring
      _ = ∑ l : Fin 4, (lam + γ * φ l)⁻¹ ^ 2 * (x ⬝ᵥ (E l *ᵥ x)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.sum_eq_single l]
            · rw [hdecomp.idem l, sq]
            · intro k _ hkl; rw [hdecomp.ortho hkl, Matrix.zero_mulVec, dotProduct_zero, mul_zero]
            · intro hl; exact absurd (Finset.mem_univ l) hl

private lemma inv_resolvent_remainder_eq {E d γ s : ℝ} (hd : d ≠ 0) (hγ : γ ≠ 0)
    (hden : γ * d - s ≠ 0) :
    E / (-γ * d + s) - (-E / (d * γ) - s * E / (d ^ 2 * γ ^ 2)) =
      -(s ^ 2 * E) / (γ ^ 2 * d ^ 2 * (γ * d - s)) := by
  have h1 : -γ * d + s = -(γ * d - s) := by ring
  rw [h1]; field_simp; ring

/-- **Second-order resolvent error bound**: for `λ = -γ φ_0 + sgn · ε` with `sgn² = 1` and
`|sgn · ε| ≤ (1 / 2) γ |φ_0 - φ_l|` (`l ∈ {1, 2, 3}`), the entrywise difference between
`secularMatrix` and `secularSecondOrder` is `O(ε²)`. -/
theorem abs_secularMatrix_sub_secularSecondOrder_le {V : Type*} [DecidableEq V] (φ : Fin 4 → ℝ)
    (E : Fin 4 → Matrix V V ℝ) {γ eps sgn : ℝ} (hsgn : sgn ^ 2 = 1) (heps : eps ≠ 0)
    (hγ : 0 < γ) (hgap : ∀ l : Fin 3, |sgn * eps| ≤ (1 / 2) * γ * |φ 0 - φ l.succ|)
    (W : Finset V) (w w' : W) :
    |(secularMatrix φ E γ (-γ * φ 0 + sgn * eps) W - secularSecondOrder φ E γ eps sgn W) w w'| ≤
      2 * eps ^ 2 * ∑ l : Fin 3, |E l.succ w.1 w'.1| / (γ ^ 3 * |φ 0 - φ l.succ| ^ 3) := by
  let s := sgn * eps
  have hs_pos : 0 < |s| := abs_pos.mpr (mul_ne_zero (fun h ↦ by simp [h] at hsgn) heps)
  have hs_sq : s ^ 2 = eps ^ 2 := by calc s ^ 2 = sgn ^ 2 * eps ^ 2 := by ring
    _ = eps ^ 2 := by rw [hsgn, one_mul]
  have hsgn_inv : sgn⁻¹ = sgn := inv_eq_of_mul_eq_one_right (by simpa [sq] using hsgn)
  have h0 : E 0 w.1 w'.1 / (-γ * φ 0 + s + γ * φ 0) = sgn * (E 0 w.1 w'.1 / eps) := by
    have hsum0 : -γ * φ 0 + s + γ * φ 0 = s := by ring
    rw [hsum0, div_eq_mul_inv, mul_inv, hsgn_inv]; ring
  have hdiff : (secularMatrix φ E γ (-γ * φ 0 + s) W - secularSecondOrder φ E γ eps sgn W) w w' =
      ∑ l : Fin 3, -(s ^ 2 * E l.succ w.1 w'.1) /
        (γ ^ 2 * (φ 0 - φ l.succ) ^ 2 * (γ * (φ 0 - φ l.succ) - s)) := by
    rw [Matrix.sub_apply, secularMatrix_apply, secularSecondOrder_apply, Fin.sum_univ_succ,
      secularSumOne_def, secularSumTwo_def]
    have hlin : (if w = w' then (1 : ℝ) else 0) +
        (E 0 w.1 w'.1 / (-γ * φ 0 + s + γ * φ 0) +
          ∑ l : Fin 3, E l.succ w.1 w'.1 / (-γ * φ 0 + s + γ * φ l.succ)) -
        (sgn * (E 0 w.1 w'.1 / eps) + (if w = w' then 1 else 0) -
          (∑ l : Fin 3, E l.succ w.1 w'.1 / (φ 0 - φ l.succ)) / γ -
          sgn * (eps * (∑ l : Fin 3, E l.succ w.1 w'.1 / (φ 0 - φ l.succ) ^ 2) / γ ^ 2)) =
        ∑ l : Fin 3, (E l.succ w.1 w'.1 / (-γ * φ 0 + s + γ * φ l.succ) -
          (-E l.succ w.1 w'.1 / ((φ 0 - φ l.succ) * γ) -
            s * E l.succ w.1 w'.1 / ((φ 0 - φ l.succ) ^ 2 * γ ^ 2))) := by
      rw [h0]
      have hcancel : (if w = w' then (1 : ℝ) else 0) +
          (sgn * (E 0 w.1 w'.1 / eps) +
            ∑ l : Fin 3, E l.succ w.1 w'.1 / (-γ * φ 0 + s + γ * φ l.succ)) -
          (sgn * (E 0 w.1 w'.1 / eps) + (if w = w' then 1 else 0) -
            (∑ l : Fin 3, E l.succ w.1 w'.1 / (φ 0 - φ l.succ)) / γ -
            sgn * (eps * (∑ l : Fin 3, E l.succ w.1 w'.1 / (φ 0 - φ l.succ) ^ 2) / γ ^ 2)) =
          (∑ l : Fin 3, E l.succ w.1 w'.1 / (-γ * φ 0 + s + γ * φ l.succ)) +
            (∑ l : Fin 3, E l.succ w.1 w'.1 / (φ 0 - φ l.succ)) / γ +
            s * (∑ l : Fin 3, E l.succ w.1 w'.1 / (φ 0 - φ l.succ) ^ 2) / γ ^ 2 := by
        simp only [s]; ring
      rw [hcancel, Finset.sum_div, Finset.mul_sum, Finset.sum_div,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [div_div, ← mul_div_assoc, div_div, neg_div]
      ring
    rw [hlin]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hl_gap := hgap l
    have hd_pos : 0 < |φ 0 - φ l.succ| :=
      pos_of_mul_pos_right (by linarith : 0 < γ * |φ 0 - φ l.succ|) hγ.le
    have hden_ge : (1 / 2) * γ * |φ 0 - φ l.succ| ≤ |γ * (φ 0 - φ l.succ) - s| := by
      have habs := abs_sub_abs_le_abs_sub (γ * (φ 0 - φ l.succ)) s
      rw [abs_mul, abs_of_pos hγ] at habs; linarith
    have hden_ne : γ * (φ 0 - φ l.succ) - s ≠ 0 :=
      abs_pos.mp ((by positivity : 0 < (1 / 2) * γ * |φ 0 - φ l.succ|).trans_le hden_ge)
    have harg : -γ * φ 0 + s + γ * φ l.succ = -γ * (φ 0 - φ l.succ) + s := by ring
    rw [harg]
    exact inv_resolvent_remainder_eq (abs_pos.mp hd_pos) hγ.ne' hden_ne
  rw [hdiff]
  calc
    |∑ l : Fin 3, -(s ^ 2 * E l.succ w.1 w'.1) /
        (γ ^ 2 * (φ 0 - φ l.succ) ^ 2 * (γ * (φ 0 - φ l.succ) - s))|
        ≤ ∑ l : Fin 3, |-(s ^ 2 * E l.succ w.1 w'.1) /
            (γ ^ 2 * (φ 0 - φ l.succ) ^ 2 * (γ * (φ 0 - φ l.succ) - s))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l : Fin 3, 2 * eps ^ 2 *
          (|E l.succ w.1 w'.1| / (γ ^ 3 * |φ 0 - φ l.succ| ^ 3)) := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          have hl_gap := hgap l
          have hd_pos : 0 < |φ 0 - φ l.succ| :=
            pos_of_mul_pos_right (by linarith : 0 < γ * |φ 0 - φ l.succ|) hγ.le
          have hd_ne : φ 0 - φ l.succ ≠ 0 := abs_pos.mp hd_pos
          have hden_ge : (1 / 2) * γ * |φ 0 - φ l.succ| ≤ |γ * (φ 0 - φ l.succ) - s| := by
            have habs := abs_sub_abs_le_abs_sub (γ * (φ 0 - φ l.succ)) s
            rw [abs_mul, abs_of_pos hγ] at habs; linarith
          rw [abs_div, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg s), hs_sq,
            abs_mul, abs_mul, abs_of_nonneg (sq_nonneg γ), abs_sq]
          have hnum : 0 ≤ eps ^ 2 * |E l.succ w.1 w'.1| := by positivity
          have hdenom_le : γ ^ 2 * (φ 0 - φ l.succ) ^ 2 * ((1 / 2) * γ * |φ 0 - φ l.succ|) ≤
              γ ^ 2 * (φ 0 - φ l.succ) ^ 2 * |γ * (φ 0 - φ l.succ) - s| := by gcongr
          have hdiv := div_le_div_of_nonneg_left hnum
            (by positivity : 0 < γ ^ 2 * (φ 0 - φ l.succ) ^ 2 * ((1 / 2) * γ * |φ 0 - φ l.succ|))
            hdenom_le
          have heq : eps ^ 2 * |E l.succ w.1 w'.1| /
              (γ ^ 2 * (φ 0 - φ l.succ) ^ 2 * ((1 / 2) * γ * |φ 0 - φ l.succ|)) =
              2 * eps ^ 2 * (|E l.succ w.1 w'.1| / (γ ^ 3 * |φ 0 - φ l.succ| ^ 3)) := by
            rw [← sq_abs (φ 0 - φ l.succ)]
            field_simp [hγ.ne', hd_pos.ne']
          exact hdiv.trans_eq heq
    _ = 2 * eps ^ 2 * ∑ l : Fin 3, |E l.succ w.1 w'.1| / (γ ^ 3 * |φ 0 - φ l.succ| ^ 3) :=
          (Finset.mul_sum _ _ _).symm

private lemma abs_proj_entry_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {φ : Fin 4 → ℝ} {E : Fin 4 → Matrix V V ℝ}
    (hdecomp : IsSpectralDecomp4 G φ E) (l : Fin 4) (u v : V) :
    |E l u v| ≤ 1 := by
  have hsym : ∀ (k : Fin 4) (a b : V), E k a b = E k b a := fun k a b ↦
    congrFun (congrFun (hdecomp.symm k) b) a
  have hdiag_nonneg : ∀ (k : Fin 4) (x : V), 0 ≤ E k x x := by
    intro k x
    have hxx := congrFun (congrFun (hdecomp.idem k) x) x
    rw [Matrix.mul_apply] at hxx; rw [← hxx]
    refine Finset.sum_nonneg fun y _ ↦ ?_
    rw [hsym k y x, ← sq]; exact sq_nonneg _
  have hdiag_le : ∀ x : V, E l x x ≤ 1 := by
    intro x
    have hsum := congrFun (congrFun hdecomp.sum_eq_one x) x
    simp only [Matrix.sum_apply, Matrix.one_apply_eq] at hsum
    rw [← hsum]
    exact Finset.single_le_sum (f := fun k : Fin 4 ↦ E k x x)
      (fun k _ ↦ hdiag_nonneg k x) (Finset.mem_univ l)
  have huv_sq : (E l u v) ^ 2 ≤ E l u u * E l v v := by
    have huu := congrFun (congrFun (hdecomp.idem l) u) u
    have hvv := congrFun (congrFun (hdecomp.idem l) v) v
    have huv := congrFun (congrFun (hdecomp.idem l) u) v
    rw [Matrix.mul_apply] at huu hvv huv
    simp_rw [hsym l u, ← sq] at huu
    simp_rw [hsym l v, ← sq] at hvv
    simp_rw [hsym l u] at huv
    have hvu : E l v u = E l u v := hsym l v u
    rw [hvu] at huv
    rw [← huu, ← hvv, ← huv]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y ↦ E l y u) (fun y ↦ E l y v)
  have hmul_le : E l u u * E l v v ≤ 1 := by
    simpa using mul_le_mul (hdiag_le u) (hdiag_le v) (hdiag_nonneg l v) zero_le_one
  have hsq_le : (E l u v) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [one_pow]; exact huv_sq.trans hmul_le
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le zero_le_one)

/-- Simplified `O(ε²)` secular remainder bound when `(φ, E)` is an orthogonal spectral family
(`|(E_l)_{w, w'}| ≤ 1`). -/
theorem abs_secularMatrix_sub_secularSecondOrder_le_of_decomp {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {φ : Fin 4 → ℝ}
    {E : Fin 4 → Matrix V V ℝ} (hdecomp : IsSpectralDecomp4 G φ E) {γ eps sgn : ℝ}
    (hsgn : sgn ^ 2 = 1) (heps : eps ≠ 0) (hγ : 0 < γ)
    (hgap : ∀ l : Fin 3, |sgn * eps| ≤ (1 / 2) * γ * |φ 0 - φ l.succ|)
    (W : Finset V) (w w' : W) :
    |(secularMatrix φ E γ (-γ * φ 0 + sgn * eps) W - secularSecondOrder φ E γ eps sgn W) w w'| ≤
      2 * eps ^ 2 * ∑ l : Fin 3, 1 / (γ ^ 3 * |φ 0 - φ l.succ| ^ 3) := by
  refine (abs_secularMatrix_sub_secularSecondOrder_le φ E hsgn heps hγ hgap W w w').trans ?_
  gcongr
  exact abs_proj_entry_le_one hdecomp _ _ _

end WeinsteinAronszajn

end Papers.arxiv_2310_14141

