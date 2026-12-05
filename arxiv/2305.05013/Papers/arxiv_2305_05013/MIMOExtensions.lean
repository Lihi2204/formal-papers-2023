/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Shanpu Shen, Hongyu Li,
   Bruno Clerckx, "Beyond Diagonal Reconfigurable Intelligent Surfaces Utilizing Graph Theory:
   Modeling, Architecture Design, and Optimization", arXiv:2305.05013 (v2),
   https://arxiv.org/abs/2305.05013v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05013.TreeOptimization
public import Papers.arxiv_2305_05013.Architectures
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Moore–Penrose Pseudoinverse Bridge, Complexity Bounds, and MIMO / MU-MISO Extensions

This module extends the Section IV tree-connected optimization results of Nerini, Shen, Li, and
Clerckx (`arXiv:2305.05013v2`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* **Moore–Penrose pseudoinverse bridge (`main.tex:780-781`)**: equivalence between the closed-form
  normal-equations inverse $(\mathbf{A}^T\mathbf{A})^{-1}\mathbf{A}^T$ for `treeSystemMatrix` and
  `LinearMap.moorePenroseInverse` from `TauCeti.Analysis.InnerProductSpace.MoorePenrose`.
* **Computational complexity bounds (`main.tex:794-795`, `main.tex:913-914`)**: matrix dimension
  and cubic complexity bounds for Algorithm 1 (`(2N - 1)^3 ≤ 8 N^3`) and Algorithm 2
  (`G (2 N_G - 1)^3 ≤ 8 (G N_G) N_G^2`).
* **Singular pair adjoint identity and SU-MIMO single-stream optimality (`main.tex:790-791`)**:
  adjoint relation $\mathbf{H}^H \mathbf{g} = \|\mathbf{H}\|_2 \mathbf{v}$, spectral-norm upper
  bound, global optimality and uniqueness of Algorithm 1 for SU-MIMO, and a concrete non-vacuity
  witness on `tridiagonalGraph 2`.
* **Multi-user MISO sum-power optimality (`main.tex:791-793`)**: stacked channel
  $\mathbf{G}_{RI}$, sum-power identity and upper bound, global optimality and uniqueness of
  Algorithm 1 for MU-MISO (`algBDesign_multiUserMISO_optimal` and
  `algBDesign_multiUserMISO_optimal_chosen`), and a concrete non-vacuity witness on
  `tridiagonalGraph 2`.
-/

public section

namespace Papers.arxiv_2305_05013

open Complex Matrix SimpleGraph

section Helpers

private lemma vecNormSq_nonneg {K : Type*} [Fintype K] (v : K → ℂ) : 0 ≤ vecNormSq v := by
  rw [vecNormSq_def]; exact Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

private lemma vecNormSq_smul {K : Type*} [Fintype K] (c : ℂ) (v : K → ℂ) :
    vecNormSq (c • v) = Complex.normSq c * vecNormSq v := by
  rw [vecNormSq_def, vecNormSq_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul]

private lemma vecNormSq_add_eq {K : Type*} [Fintype K] (a b : K → ℂ) :
    vecNormSq (a + b) = vecNormSq a + 2 * (star a ⬝ᵥ b).re + vecNormSq b := by
  rw [vecNormSq_def, vecNormSq_def, vecNormSq_def, dotProduct, Complex.re_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Complex.normSq_apply, Complex.mul_re]; ring

private lemma star_dotProduct_self_eq {K : Type*} [Fintype K] (v : K → ℂ) :
    star v ⬝ᵥ v = (vecNormSq v : ℂ) := by
  rw [dotProduct, vecNormSq_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Pi.star_apply, mul_comm, star_def, Complex.mul_conj]

private lemma vecNormSq_unitary_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    {Θ : Matrix V V ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup V ℂ) (v : V → ℂ) :
    vecNormSq (Θ *ᵥ v) = vecNormSq v := by
  have hdot : star (Θ *ᵥ v) ⬝ᵥ (Θ *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hΘ, Matrix.vecMul_one]
  have h1 := congrArg Complex.re hdot
  rw [star_dotProduct_self_eq, star_dotProduct_self_eq, Complex.ofReal_re,
    Complex.ofReal_re] at h1
  exact h1

private lemma vecNormSq_mulVec_le_opNorm_sq {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq W] (A : Matrix V W ℂ) (v : W → ℂ) :
    vecNormSq (A *ᵥ v) ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * vecNormSq v := by
  let vE : EuclideanSpace ℂ W := WithLp.toLp 2 v
  let T := A.toEuclideanLin.toContinuousLinearMap
  have hlin : WithLp.toLp 2 (A *ᵥ v) = T vE := by ext i; simp [vE, T, Matrix.toEuclideanLin]
  have hv : ‖vE‖ ^ 2 = vecNormSq v := by
    rw [EuclideanSpace.norm_sq_eq, vecNormSq_def]; simp [vE, Complex.normSq_eq_norm_sq]
  have hTv : ‖T vE‖ ^ 2 = vecNormSq (A *ᵥ v) := by
    rw [← hlin, EuclideanSpace.norm_sq_eq, vecNormSq_def]; simp [Complex.normSq_eq_norm_sq]
  have hle := ContinuousLinearMap.le_opNorm T vE
  rw [← hTv, ← hv]; nlinarith [norm_nonneg (T vE), norm_nonneg T, norm_nonneg vE]

private lemma opNorm_conjTranspose_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) :
    ‖Aᴴ.toEuclideanLin.toContinuousLinearMap‖ = ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_toContinuousLinearMap,
    LinearIsometryEquiv.norm_map]

end Helpers

section MoorePenroseBridge

/-- The normal-equations pseudoinverse $(\mathbf{A}^T \mathbf{A})^{-1} \mathbf{A}^T$ of the
tree linear system matrix $\mathbf{A}(T, \boldsymbol{\alpha})$ satisfies the four Moore–Penrose
equations as a map between Euclidean spaces (`main.tex:780-781`). -/
theorem treeSystemMatrix_pinv_isMoorePenrose {N : ℕ} (hN : 0 < N)
    {T : SimpleGraph (Fin N)} [DecidableRel T.Adj] (hT : T.IsTree)
    {α : Fin N → ℂ} (hnc : TreeEdgeNonCollinear T α) :
    let A := treeSystemMatrix T α
    let A_pinv := (Aᵀ * A)⁻¹ * Aᵀ
    LinearMap.IsMoorePenroseInverse A.toEuclideanLin A_pinv.toEuclideanLin := by
  intro A A_pinv
  have hAtA_unit : IsUnit (Aᵀ * A).det :=
    (exists_unique_treeSystem_solution hN hT hnc
      (by simp : ∑ k : Fin N, (star (α k) * (0 : Fin N → ℂ) k).im = 0)).1
  have hpinvA : A_pinv * A = 1 := by
    simp only [A_pinv, Matrix.mul_assoc]; exact Matrix.nonsing_inv_mul _ hAtA_unit
  have h1 : A * A_pinv * A = A := by rw [Matrix.mul_assoc, hpinvA, Matrix.mul_one]
  have h2 : A_pinv * A * A_pinv = A_pinv := by rw [hpinvA, Matrix.one_mul]
  have hAtA_trans : (Aᵀ * A)ᵀ = Aᵀ * A := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hApinv_trans : (A * A_pinv)ᵀ = A * A_pinv := by
    simp only [A_pinv, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
      Matrix.transpose_transpose, hAtA_trans, Matrix.mul_assoc]
  have h3 : (A * A_pinv).IsHermitian := by
    ext i j; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hApinv_trans i) j
  have h4 : (A_pinv * A).IsHermitian := by rw [hpinvA]; exact Matrix.isHermitian_one
  exact Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose h1 h2 h3 h4

/-- Equality of Euclidean linear maps between $(\mathbf{A}^T \mathbf{A})^{-1} \mathbf{A}^T$ and
`LinearMap.moorePenroseInverse` for `treeSystemMatrix` (`main.tex:780-781`). -/
theorem treeSystemMatrix_pinv_eq_moorePenroseInverse {N : ℕ} (hN : 0 < N)
    {T : SimpleGraph (Fin N)} [DecidableRel T.Adj] (hT : T.IsTree)
    {α : Fin N → ℂ} (hnc : TreeEdgeNonCollinear T α) :
    (((treeSystemMatrix T α)ᵀ * treeSystemMatrix T α)⁻¹ * (treeSystemMatrix T α)ᵀ).toEuclideanLin =
      (treeSystemMatrix T α).toEuclideanLin.moorePenroseInverse :=
  (LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse _).mp
    (treeSystemMatrix_pinv_isMoorePenrose hN hT hnc)

end MoorePenroseBridge

section ComplexityBounds

/-- Column dimension of `treeSystemMatrix` on an $N$-vertex tree and the cubic complexity bound
$(2N - 1)^3 \le 8 N^3$ for Algorithm 1 (`main.tex:794-795`). -/
theorem algBDesign_matrix_dim_cube {N : ℕ} (hN : 0 < N) {T : SimpleGraph (Fin N)}
    (hT : T.IsTree) :
    have := Classical.decRel T.Adj
    Fintype.card (Fin N ⊕ T.edgeSet) = 2 * N - 1 ∧
      (Fintype.card (Fin N ⊕ T.edgeSet)) ^ 3 ≤ 8 * N ^ 3 := by
  classical
  have hcard : Fintype.card (Fin N ⊕ T.edgeSet) = 2 * N - 1 := by
    have htree := (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin] at htree
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  refine ⟨hcard, ?_⟩
  rw [hcard]
  calc (2 * N - 1) ^ 3 ≤ (2 * N) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ = 8 * N ^ 3 := by ring

/-- Per-iteration cubic complexity bound $G (2 N_G - 1)^3 \le 8 (G N_G) N_G^2$ for Algorithm 2 on
$G$ trees of size $N_G$ (`main.tex:913-914`). -/
theorem algBDesignForest_complexity_cube (G_cnt N_G : ℕ) :
    G_cnt * (2 * N_G - 1) ^ 3 ≤ 8 * (G_cnt * N_G) * N_G ^ 2 := by
  calc G_cnt * (2 * N_G - 1) ^ 3
      ≤ G_cnt * (2 * N_G) ^ 3 := Nat.mul_le_mul_left G_cnt (Nat.pow_le_pow_left (by omega) 3)
    _ = 8 * (G_cnt * N_G) * N_G ^ 2 := by ring

end ComplexityBounds

section SingularPairAdjoint

private lemma star_dotProduct_mulVec_eq_zero_of_singularPair {R N : ℕ}
    (H : Matrix (Fin R) (Fin N) ℂ) {v : Fin N → ℂ} {g : Fin R → ℂ}
    (hv : vecNormSq v = 1) (hg : vecNormSq g = 1)
    (hsing : H *ᵥ v = (‖H.toEuclideanLin.toContinuousLinearMap‖ : ℂ) • g)
    (hσ : ‖H.toEuclideanLin.toContinuousLinearMap‖ ≠ 0)
    {y : Fin N → ℂ} (hy : star v ⬝ᵥ y = 0) :
    star g ⬝ᵥ (H *ᵥ y) = 0 := by
  set σ : ℝ := ‖H.toEuclideanLin.toContinuousLinearMap‖
  set z : ℂ := star (H *ᵥ v) ⬝ᵥ (H *ᵥ y)
  have hre_zero : ∀ ω : ℂ, Complex.normSq ω = 1 → (ω * z).re = 0 := by
    intro ω hω
    set a : ℝ := (ω * z).re
    set b : ℝ := vecNormSq (H *ᵥ y) - σ ^ 2 * vecNormSq y
    have hquad : ∀ t : ℝ, 2 * t * a + t ^ 2 * b ≤ 0 := fun t ↦ by
      let c : ℂ := (t : ℂ) * ω
      have hc : Complex.normSq c = t ^ 2 := by
        simp [c, Complex.normSq_mul, Complex.normSq_ofReal, hω, sq]
      have hv1 : vecNormSq (v + c • y) = 1 + t ^ 2 * vecNormSq y := by
        rw [vecNormSq_add_eq, dotProduct_smul, hy, smul_zero, Complex.zero_re, mul_zero,
          add_zero, hv, vecNormSq_smul, hc]
      have hHv : vecNormSq (H *ᵥ v) = σ ^ 2 := by
        rw [hsing, vecNormSq_smul, hg, mul_one, Complex.normSq_ofReal, sq]
      have hdot : (star (H *ᵥ v) ⬝ᵥ (c • (H *ᵥ y))).re = t * a := by
        rw [dotProduct_smul, smul_eq_mul]
        change ((t : ℂ) * ω * z).re = t * (ω * z).re
        rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hHvc : vecNormSq (H *ᵥ (v + c • y)) =
          σ ^ 2 + 2 * t * a + t ^ 2 * vecNormSq (H *ᵥ y) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, vecNormSq_add_eq, hHv, hdot, vecNormSq_smul,
          hc]; ring
      have hle := vecNormSq_mulVec_le_opNorm_sq H (v + c • y)
      rw [hHvc, hv1] at hle; dsimp only [b]; linarith
    by_contra ha
    let M0 : ℝ := |b| + 1
    have hM0 : 0 < M0 := by positivity
    have hb_ge : -M0 ≤ b := by have := neg_abs_le b; dsimp only [M0]; linarith
    let t0 : ℝ := a / (2 * M0)
    have h1 : 2 * t0 * a = a ^ 2 / M0 := by dsimp only [t0]; field_simp
    have h2 : -(a ^ 2 / (4 * M0)) ≤ t0 ^ 2 * b := by
      have ht2 : t0 ^ 2 = a ^ 2 / (4 * M0 ^ 2) := by dsimp only [t0]; field_simp; norm_num
      rw [ht2]
      have hmul := mul_le_mul_of_nonneg_left hb_ge (by positivity : 0 ≤ a ^ 2 / (4 * M0 ^ 2))
      have heq : a ^ 2 / (4 * M0 ^ 2) * (-M0) = -(a ^ 2 / (4 * M0)) := by field_simp
      linarith
    have hpos : 0 < 3 * a ^ 2 / (4 * M0) := by have := sq_pos_of_ne_zero ha; positivity
    have hdiff : a ^ 2 / M0 - a ^ 2 / (4 * M0) = 3 * a ^ 2 / (4 * M0) := by
      field_simp; norm_num
    linarith [hquad t0, hdiff]
  have hz0 : z = 0 := Complex.ext (by simpa using hre_zero 1 (by simp))
    (by simpa [Complex.mul_re] using hre_zero Complex.I (by simp))
  have hscale : (σ : ℂ) * (star g ⬝ᵥ (H *ᵥ y)) = 0 := by
    have hstar : star (H *ᵥ v) = (σ : ℂ) • star g := by ext i; simp [hsing]
    rw [← smul_eq_mul, ← smul_dotProduct, ← hstar]; exact hz0
  exact (mul_eq_zero.mp hscale).resolve_left (Complex.ofReal_ne_zero.mpr hσ)

/-- Dominant singular pair adjoint identity (`main.tex:790-791`): if unit vectors
$(\mathbf{v}, \mathbf{g})$ satisfy $\mathbf{H}\mathbf{v} = \|\mathbf{H}\|_2 \mathbf{g}$, then
$\mathbf{H}^H \mathbf{g} = \|\mathbf{H}\|_2 \mathbf{v}$. -/
theorem conjTranspose_mulVec_of_dominantSingularPair {R N : ℕ}
    (H : Matrix (Fin R) (Fin N) ℂ) {v : Fin N → ℂ} {g : Fin R → ℂ}
    (hv : vecNormSq v = 1) (hg : vecNormSq g = 1)
    (hsing : H *ᵥ v = (‖H.toEuclideanLin.toContinuousLinearMap‖ : ℂ) • g) :
    Hᴴ *ᵥ g = (‖H.toEuclideanLin.toContinuousLinearMap‖ : ℂ) • v := by
  set σ : ℝ := ‖H.toEuclideanLin.toContinuousLinearMap‖
  by_cases hσ : σ = 0
  · have hT0 : H.toEuclideanLin.toContinuousLinearMap = 0 := norm_eq_zero.mp hσ
    have hH0 : H = 0 := by
      ext i j
      have hx := congrFun (congrArg WithLp.ofLp
        (congrFun (congrArg DFunLike.coe hT0) (WithLp.toLp 2 (Pi.single j (1 : ℂ))))) i
      simpa [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Pi.single_apply] using hx
    simp [hH0, hσ]
  · have hvv : star v ⬝ᵥ v = 1 := by rw [star_dotProduct_self_eq, hv, Complex.ofReal_one]
    have hgg : star g ⬝ᵥ g = 1 := by rw [star_dotProduct_self_eq, hg, Complex.ofReal_one]
    have hpair : ∀ z : Fin N → ℂ, star (Hᴴ *ᵥ g) ⬝ᵥ z = star ((σ : ℂ) • v) ⬝ᵥ z := by
      intro z
      let c : ℂ := star v ⬝ᵥ z
      let y : Fin N → ℂ := z - c • v
      have hy : star v ⬝ᵥ y = 0 := by
        dsimp only [y, c]; rw [dotProduct_sub, dotProduct_smul, hvv, smul_eq_mul, mul_one, sub_self]
      have hz : z = c • v + y := by dsimp only [y]; abel
      have horth := star_dotProduct_mulVec_eq_zero_of_singularPair H hv hg hsing hσ hy
      have hvec : star (Hᴴ *ᵥ g) = star g ᵥ* H := by
        ext j; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, mul_comm]
      have hlhs : star (Hᴴ *ᵥ g) ⬝ᵥ z = (σ : ℂ) * c := by
        rw [hvec, ← Matrix.dotProduct_mulVec, hz, Matrix.mulVec_add, Matrix.mulVec_smul,
          dotProduct_add, dotProduct_smul, horth, add_zero, hsing, dotProduct_smul, hgg,
          smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
      have hrhs : star ((σ : ℂ) • v) ⬝ᵥ z = (σ : ℂ) * c := by
        have hst : star ((σ : ℂ) • v) = (σ : ℂ) • star v := by ext j; simp
        rw [hst, smul_dotProduct, smul_eq_mul]
      exact hlhs.trans hrhs.symm
    ext k
    have hk := hpair (Pi.single k 1)
    simp only [dotProduct, Pi.star_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hk
    exact star_injective hk

end SingularPairAdjoint

section MIMOSingleStream

/-- Overall single-user MIMO channel $\mathbf{H} = \mathbf{H}_{RI} \boldsymbol{\Theta}
\mathbf{H}_{IT} \in \mathbb{C}^{R \times W}$ (`main.tex:790-791`). -/
@[expose] def mimoChannel {R V W : Type*} [Fintype V]
    (HRI : Matrix R V ℂ) (Θ : Matrix V V ℂ) (HIT : Matrix V W ℂ) : Matrix R W ℂ :=
  HRI * Θ * HIT

/-- Unfolding lemma for `mimoChannel`. -/
theorem mimoChannel_def {R V W : Type*} [Fintype V]
    (HRI : Matrix R V ℂ) (Θ : Matrix V V ℂ) (HIT : Matrix V W ℂ) :
    mimoChannel HRI Θ HIT = HRI * Θ * HIT := rfl

/-- Single-stream MIMO received signal power
$P_R = P_T |\mathbf{g}^H \mathbf{H}_{RI} \boldsymbol{\Theta} \mathbf{H}_{IT} \mathbf{w}|^2$
(`main.tex:790-791`). -/
@[expose] noncomputable def mimoSingleStreamPower {R V W : Type*} [Fintype R] [Fintype V]
    [Fintype W] (PT : ℝ) (HRI : Matrix R V ℂ) (Θ : Matrix V V ℂ) (HIT : Matrix V W ℂ)
    (g : R → ℂ) (w : W → ℂ) : ℝ :=
  PT * Complex.normSq (star g ⬝ᵥ ((mimoChannel HRI Θ HIT) *ᵥ w))

/-- Unfolding lemma for `mimoSingleStreamPower`. -/
theorem mimoSingleStreamPower_def {R V W : Type*} [Fintype R] [Fintype V] [Fintype W]
    (PT : ℝ) (HRI : Matrix R V ℂ) (Θ : Matrix V V ℂ) (HIT : Matrix V W ℂ)
    (g : R → ℂ) (w : W → ℂ) :
    mimoSingleStreamPower PT HRI Θ HIT g w =
      PT * Complex.normSq (star g ⬝ᵥ ((mimoChannel HRI Θ HIT) *ᵥ w)) := rfl

/-- Spectral-norm MIMO upper bound
$\bar{P}_R = P_T \|\mathbf{H}_{RI}\|_2^2 \|\mathbf{H}_{IT}\|_2^2$ (`main.tex:790-791`). -/
@[expose] noncomputable def mimoUpperBound {R V W : Type*} [Fintype R] [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (PT : ℝ) (HRI : Matrix R V ℂ) (HIT : Matrix V W ℂ) : ℝ :=
  PT * ‖HRI.toEuclideanLin.toContinuousLinearMap‖ ^ 2 *
    ‖HIT.toEuclideanLin.toContinuousLinearMap‖ ^ 2

/-- Unfolding lemma for `mimoUpperBound`. -/
theorem mimoUpperBound_def {R V W : Type*} [Fintype R] [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (PT : ℝ) (HRI : Matrix R V ℂ) (HIT : Matrix V W ℂ) :
    mimoUpperBound PT HRI HIT =
      PT * ‖HRI.toEuclideanLin.toContinuousLinearMap‖ ^ 2 *
        ‖HIT.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := rfl

/-- Sub-multiplicativity upper bound for single-stream MIMO: for $P_T \ge 0$, unitary
$\boldsymbol{\Theta} \in U(V)$, and unit-norm combiner/precoder vectors
$\|\mathbf{g}\|_2 = \|\mathbf{w}\|_2 = 1$, $P_R \le \bar{P}_R$. -/
theorem mimoSingleStreamPower_le_upperBound {R V W : Type*} [Fintype R] [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {PT : ℝ} (hPT : 0 ≤ PT) (HRI : Matrix R V ℂ)
    {Θ : Matrix V V ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup V ℂ) (HIT : Matrix V W ℂ)
    {g : R → ℂ} (hg : vecNormSq g = 1) {w : W → ℂ} (hw : vecNormSq w = 1) :
    mimoSingleStreamPower PT HRI Θ HIT g w ≤ mimoUpperBound PT HRI HIT := by
  let gE : EuclideanSpace ℂ R := WithLp.toLp 2 g
  let y : R → ℂ := HRI *ᵥ (Θ *ᵥ (HIT *ᵥ w))
  let yE : EuclideanSpace ℂ R := WithLp.toLp 2 y
  have hinner : @inner ℂ _ _ gE yE = star g ⬝ᵥ ((mimoChannel HRI Θ HIT) *ᵥ w) := by
    simp only [gE, yE, y, EuclideanSpace.inner_eq_star_dotProduct, mimoChannel_def,
      Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    exact dotProduct_comm _ _
  have hcs := norm_inner_le_norm (𝕜 := ℂ) gE yE
  have hgE : ‖gE‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [gE, vecNormSq_def, Complex.normSq_eq_norm_sq] using hg
  have hyE : ‖yE‖ ^ 2 = vecNormSq y := by
    rw [EuclideanSpace.norm_sq_eq, vecNormSq_def]; simp [yE, Complex.normSq_eq_norm_sq]
  have hcs_sq : Complex.normSq (star g ⬝ᵥ ((mimoChannel HRI Θ HIT) *ᵥ w)) ≤ vecNormSq y := by
    rw [← hinner, ← Complex.sq_norm, ← hyE]
    nlinarith [norm_nonneg (@inner ℂ _ _ gE yE), norm_nonneg gE, norm_nonneg yE]
  have hy_le : vecNormSq y ≤
      ‖HRI.toEuclideanLin.toContinuousLinearMap‖ ^ 2 *
        ‖HIT.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
    calc vecNormSq (HRI *ᵥ (Θ *ᵥ (HIT *ᵥ w)))
        ≤ ‖HRI.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * vecNormSq (Θ *ᵥ (HIT *ᵥ w)) :=
          vecNormSq_mulVec_le_opNorm_sq HRI _
      _ = ‖HRI.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * vecNormSq (HIT *ᵥ w) := by
          rw [vecNormSq_unitary_mulVec hΘ]
      _ ≤ ‖HRI.toEuclideanLin.toContinuousLinearMap‖ ^ 2 *
            (‖HIT.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * vecNormSq w) :=
          mul_le_mul_of_nonneg_left (vecNormSq_mulVec_le_opNorm_sq HIT w) (sq_nonneg _)
      _ = ‖HRI.toEuclideanLin.toContinuousLinearMap‖ ^ 2 *
            ‖HIT.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by rw [hw, mul_one]
  rw [mimoSingleStreamPower_def, mimoUpperBound_def, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hcs_sq.trans hy_le) hPT

/-- Global optimality and uniqueness of Algorithm 1 for single-user single-stream MIMO
(`main.tex:790-791`): given any dominant singular pairs $(\mathbf{v}_{RI}, \mathbf{g}_{RI})$ of
$\mathbf{H}_{RI}$ and $(\mathbf{w}_{IT}, \mathbf{u}_{IT})$ of $\mathbf{H}_{IT}$ satisfying
`TreeEdgeNonCollinear`, `algBDesign T Z0 uIT vRI` is symmetric, $T$-supported, unique, and
achieves `mimoUpperBound`. -/
theorem algBDesign_mimo_optimal {N M R : ℕ} (hN : 0 < N)
    {T : SimpleGraph (Fin N)} [DecidableRel T.Adj] (hT : T.IsTree) (Z0 : ℝ)
    (HRI : Matrix (Fin R) (Fin N) ℂ) (HIT : Matrix (Fin N) (Fin M) ℂ)
    {vRI : Fin N → ℂ} {gRI : Fin R → ℂ}
    (hvRI : vecNormSq vRI = 1) (hgRI : vecNormSq gRI = 1)
    (hsingRI : HRI *ᵥ vRI = (‖HRI.toEuclideanLin.toContinuousLinearMap‖ : ℂ) • gRI)
    {wIT : Fin M → ℂ} {uIT : Fin N → ℂ}
    (hwIT : vecNormSq wIT = 1) (huIT : vecNormSq uIT = 1)
    (hsingIT : HIT *ᵥ wIT = (‖HIT.toEuclideanLin.toContinuousLinearMap‖ : ℂ) • uIT)
    (hnc : TreeEdgeNonCollinear T ((Complex.I * (Z0 : ℂ)) • (uIT + vRI))) :
    let B := algBDesign T Z0 uIT vRI
    B.IsSymm ∧ B.IsGraphSupported T ∧
      cayleyScattering Z0 B *ᵥ uIT = vRI ∧
      (∀ PT : ℝ, 0 ≤ PT →
        mimoSingleStreamPower PT HRI (cayleyScattering Z0 B) HIT gRI wIT =
          mimoUpperBound PT HRI HIT) ∧
      (∀ B' : Matrix (Fin N) (Fin N) ℝ, B'.IsSymm → B'.IsGraphSupported T →
        cayleyScattering Z0 B' *ᵥ uIT = vRI → B' = B) := by
  intro B
  have hnorm : vecNormSq uIT = vecNormSq vRI := huIT.trans hvRI.symm
  have hBsymm : B.IsSymm := algBDesign_isSymm T Z0 uIT vRI
  have hΘu : cayleyScattering Z0 B *ᵥ uIT = vRI := algBDesign_cayley_mulVec hN hT Z0 hnorm hnc
  refine ⟨hBsymm, algBDesign_isGraphSupported T Z0 uIT vRI, hΘu, ?_,
    fun B' hB' hsupp' hΘ' ↦ algBDesign_unique hN hT Z0 hnorm hnc hB' hsupp' hΘ'⟩
  intro PT hPT
  refine le_antisymm
    (mimoSingleStreamPower_le_upperBound hPT HRI
      (cayleyScattering_mem_unitaryGroup Z0 hBsymm) HIT hgRI hwIT) ?_
  set σRI : ℝ := ‖HRI.toEuclideanLin.toContinuousLinearMap‖
  set σIT : ℝ := ‖HIT.toEuclideanLin.toContinuousLinearMap‖
  have hch : (mimoChannel HRI (cayleyScattering Z0 B) HIT) *ᵥ wIT =
      ((σIT * σRI : ℝ) : ℂ) • gRI := by
    calc (mimoChannel HRI (cayleyScattering Z0 B) HIT) *ᵥ wIT
        = HRI *ᵥ (cayleyScattering Z0 B *ᵥ (HIT *ᵥ wIT)) := by
          simp only [mimoChannel_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      _ = (σIT : ℂ) • (HRI *ᵥ vRI) := by
          rw [hsingIT, Matrix.mulVec_smul, hΘu, Matrix.mulVec_smul]
      _ = ((σIT * σRI : ℝ) : ℂ) • gRI := by rw [hsingRI, smul_smul, Complex.ofReal_mul]
  have hdot : star gRI ⬝ᵥ ((mimoChannel HRI (cayleyScattering Z0 B) HIT) *ᵥ wIT) =
      ((σIT * σRI : ℝ) : ℂ) := by
    rw [hch, dotProduct_smul, star_dotProduct_self_eq, hgRI, Complex.ofReal_one, smul_eq_mul,
      mul_one]
  rw [mimoSingleStreamPower_def, mimoUpperBound_def, hdot, Complex.normSq_ofReal]
  exact le_of_eq (by ring)

/-- Canonical singular-vector specialization of `algBDesign_mimo_optimal` using
`dominantLeftSingularVec` and `dominantRightSingularVec` of $\mathbf{H}_{RI}^H$ and
$\mathbf{H}_{IT}$ (`main.tex:790-791`). -/
theorem algBDesign_mimo_optimal_chosen {N M R : ℕ} (hN : 0 < N) (hM : 0 < M) (hR : 0 < R)
    {T : SimpleGraph (Fin N)} [DecidableRel T.Adj] (hT : T.IsTree) (Z0 : ℝ)
    (HRI : Matrix (Fin R) (Fin N) ℂ) (HIT : Matrix (Fin N) (Fin M) ℂ)
    (hnc : TreeEdgeNonCollinear T ((Complex.I * (Z0 : ℂ)) •
      (dominantLeftSingularVec hN hM HIT + dominantLeftSingularVec hN hR HRIᴴ))) :
    let uIT := dominantLeftSingularVec hN hM HIT
    let wIT := dominantRightSingularVec hN hM HIT
    let vRI := dominantLeftSingularVec hN hR HRIᴴ
    let gRI := dominantRightSingularVec hN hR HRIᴴ
    let B := algBDesign T Z0 uIT vRI
    B.IsSymm ∧ B.IsGraphSupported T ∧
      cayleyScattering Z0 B *ᵥ uIT = vRI ∧
      (∀ PT : ℝ, 0 ≤ PT →
        mimoSingleStreamPower PT HRI (cayleyScattering Z0 B) HIT gRI wIT =
          mimoUpperBound PT HRI HIT) ∧
      (∀ B' : Matrix (Fin N) (Fin N) ℝ, B'.IsSymm → B'.IsGraphSupported T →
        cayleyScattering Z0 B' *ᵥ uIT = vRI → B' = B) := by
  have hsingRI_conj := mulVec_dominantRightSingularVec hN hR HRIᴴ
  have hsingRI : HRI *ᵥ dominantLeftSingularVec hN hR HRIᴴ =
      (‖HRI.toEuclideanLin.toContinuousLinearMap‖ : ℂ) •
        dominantRightSingularVec hN hR HRIᴴ := by
    have hadj := conjTranspose_mulVec_of_dominantSingularPair HRIᴴ
      (vecNormSq_dominantRightSingularVec hN hR HRIᴴ)
      (vecNormSq_dominantLeftSingularVec hN hR HRIᴴ) hsingRI_conj
    simpa [Matrix.conjTranspose_conjTranspose, opNorm_conjTranspose_eq] using hadj
  exact algBDesign_mimo_optimal hN hT Z0 HRI HIT
    (vecNormSq_dominantLeftSingularVec hN hR HRIᴴ)
    (vecNormSq_dominantRightSingularVec hN hR HRIᴴ) hsingRI
    (vecNormSq_dominantRightSingularVec hN hM HIT)
    (vecNormSq_dominantLeftSingularVec hN hM HIT)
    (mulVec_dominantRightSingularVec hN hM HIT) hnc

private noncomputable def witnessV0 : Fin 2 → ℂ := ![(3 / 5 : ℂ), (4 / 5 : ℂ) * Complex.I]

private noncomputable def witnessV1 : Fin 2 → ℂ := ![(4 / 5 : ℂ), -(3 / 5 : ℂ) * Complex.I]

private def witnessE0 : Fin 2 → ℂ := ![1, 0]

private def witnessHIT : Matrix (Fin 2) (Fin 2) ℂ := !![2, 0; 0, 1]

private noncomputable def witnessHRI : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun r j ↦ if r = 0 then 2 * star (witnessV0 j) else star (witnessV1 j)

private lemma witnessV0_normSq : vecNormSq witnessV0 = 1 := by
  rw [vecNormSq_def, Fin.sum_univ_two]; simp [witnessV0, Complex.normSq_apply]; norm_num

private lemma witnessE0_normSq : vecNormSq witnessE0 = 1 := by
  rw [vecNormSq_def, Fin.sum_univ_two]; simp [witnessE0]

private lemma witnessHRI_mulVec_normSq (x : Fin 2 → ℂ) :
    vecNormSq (witnessHRI *ᵥ x) =
      4 * Complex.normSq (star witnessV0 ⬝ᵥ x) + Complex.normSq (star witnessV1 ⬝ᵥ x) := by
  have h0 : (witnessHRI *ᵥ x) 0 = 2 * (star witnessV0 ⬝ᵥ x) := by
    simp only [witnessHRI, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two,
      ↓reduceIte, Pi.star_apply]; ring
  have h1 : (witnessHRI *ᵥ x) 1 = star witnessV1 ⬝ᵥ x := by
    simp [witnessHRI, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [vecNormSq_def, Fin.sum_univ_two, h0, h1, Complex.normSq_mul]; norm_num

private lemma witnessV0_V1_parseval (x : Fin 2 → ℂ) :
    Complex.normSq (star witnessV0 ⬝ᵥ x) + Complex.normSq (star witnessV1 ⬝ᵥ x) =
      vecNormSq x := by
  rw [vecNormSq_def, Fin.sum_univ_two]
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, witnessV0, witnessV1,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp [Complex.normSq_apply]; ring

private lemma witnessHRI_injective : Function.Injective witnessHRI.mulVec := by
  intro x y hxy
  have hsub : witnessHRI *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have hnorm0 : vecNormSq (witnessHRI *ᵥ (x - y)) = 0 := by simp [hsub, vecNormSq_def]
  have hle : vecNormSq (x - y) ≤ vecNormSq (witnessHRI *ᵥ (x - y)) := by
    rw [witnessHRI_mulVec_normSq, ← witnessV0_V1_parseval]
    linarith [Complex.normSq_nonneg (star witnessV0 ⬝ᵥ (x - y))]
  rw [hnorm0] at hle
  have heq0 : vecNormSq (x - y) = 0 := le_antisymm hle (vecNormSq_nonneg _)
  rw [vecNormSq_def] at heq0; ext i
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp heq0 i
      (Finset.mem_univ i)))

private lemma witnessHIT_injective : Function.Injective witnessHIT.mulVec := by
  intro x y hxy
  have h0 := congrFun hxy 0
  have h1 := congrFun hxy 1
  simp [witnessHIT, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  ext i; fin_cases i <;> simp [h0, h1]

private lemma witnessHRI_mulVec_v0 : witnessHRI *ᵥ witnessV0 = (2 : ℂ) • witnessE0 := by
  ext r
  fin_cases r
  · simp [witnessHRI, witnessV0, witnessE0, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_ofNat]
    ring_nf; simp [Complex.I_sq]; norm_num
  · simp [witnessHRI, witnessV0, witnessV1, witnessE0, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, map_ofNat]
    ring_nf; simp [Complex.I_sq]

private lemma witnessHIT_mulVec_e0 : witnessHIT *ᵥ witnessE0 = (2 : ℂ) • witnessE0 := by
  ext r
  fin_cases r <;> simp [witnessHIT, witnessE0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma witness_opNorm_eq_two (A : Matrix (Fin 2) (Fin 2) ℂ) (v u : Fin 2 → ℂ)
    (hv : vecNormSq v = 1) (hu : vecNormSq u = 1) (hmul : A *ᵥ v = (2 : ℂ) • u)
    (hle : ∀ x : Fin 2 → ℂ, vecNormSq (A *ᵥ x) ≤ 4 * vecNormSq x) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ = 2 := by
  let T := A.toEuclideanLin.toContinuousLinearMap
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound T (by norm_num) fun xE ↦ ?_) ?_
  · let x : Fin 2 → ℂ := xE.ofLp
    have hx_sq : ‖xE‖ ^ 2 = vecNormSq x := by
      rw [EuclideanSpace.norm_sq_eq, vecNormSq_def]; simp [x, Complex.normSq_eq_norm_sq]
    have hTx_eq : WithLp.toLp 2 (A *ᵥ x) = T xE := by ext i; simp [x, T, Matrix.toEuclideanLin]
    have hTx_sq : ‖T xE‖ ^ 2 = vecNormSq (A *ᵥ x) := by
      rw [← hTx_eq, EuclideanSpace.norm_sq_eq, vecNormSq_def]; simp [Complex.normSq_eq_norm_sq]
    have hbd := hle x
    rw [← hx_sq, ← hTx_sq] at hbd
    nlinarith [norm_nonneg (T xE), norm_nonneg xE]
  · let vE : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 v
    have hvE_norm : ‖vE‖ = 1 := by
      have hsq : ‖vE‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simpa [vE, vecNormSq_def,
          Complex.normSq_eq_norm_sq] using hv
      nlinarith [norm_nonneg vE]
    have hTvE : T vE = (2 : ℂ) • WithLp.toLp 2 u := by
      ext i; simpa [T, vE, Matrix.toEuclideanLin] using congrFun hmul i
    have huE_norm : ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin 2))‖ = 1 := by
      have hsq : ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simpa [vecNormSq_def, Complex.normSq_eq_norm_sq] using hu
      nlinarith [norm_nonneg (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin 2))]
    have hop := ContinuousLinearMap.le_opNorm T vE
    rw [hTvE, norm_smul, Complex.norm_ofNat, huE_norm, mul_one, hvE_norm, mul_one] at hop
    exact hop

private lemma witnessHRI_opNorm : ‖witnessHRI.toEuclideanLin.toContinuousLinearMap‖ = 2 := by
  refine witness_opNorm_eq_two witnessHRI witnessV0 witnessE0 witnessV0_normSq witnessE0_normSq
    witnessHRI_mulVec_v0 fun x ↦ ?_
  rw [witnessHRI_mulVec_normSq, ← witnessV0_V1_parseval]
  linarith [Complex.normSq_nonneg (star witnessV1 ⬝ᵥ x)]

private lemma witnessHIT_opNorm : ‖witnessHIT.toEuclideanLin.toContinuousLinearMap‖ = 2 := by
  refine witness_opNorm_eq_two witnessHIT witnessE0 witnessE0 witnessE0_normSq witnessE0_normSq
    witnessHIT_mulVec_e0 fun x ↦ ?_
  have h0 : (witnessHIT *ᵥ x) 0 = 2 * x 0 := by
    simp [witnessHIT, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : (witnessHIT *ᵥ x) 1 = x 1 := by
    simp [witnessHIT, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [vecNormSq_def, vecNormSq_def, Fin.sum_univ_two, Fin.sum_univ_two, h0, h1, Complex.normSq_mul]
  have h4 : Complex.normSq (2 : ℂ) = 4 := by norm_num
  rw [h4]; linarith [Complex.normSq_nonneg (x 1)]

private lemma witness_treeEdgeNonCollinear :
    TreeEdgeNonCollinear (tridiagonalGraph 2)
      ((Complex.I * (z0Standard : ℂ)) • (witnessE0 + witnessV0)) := by
  set α : Fin 2 → ℂ := (Complex.I * (z0Standard : ℂ)) • (witnessE0 + witnessV0)
  have hα0 : α 0 = 80 * Complex.I := by
    simp only [α, Pi.smul_apply, Pi.add_apply, smul_eq_mul, z0Standard_def, witnessE0,
      witnessV0, Matrix.cons_val_zero, Complex.ofReal_ofNat]
    ring
  have hα1 : α 1 = -40 := by
    simp only [α, Pi.smul_apply, Pi.add_apply, smul_eq_mul, z0Standard_def, witnessE0,
      witnessV0, Matrix.cons_val_one, Complex.ofReal_ofNat]
    calc Complex.I * 50 * (0 + 4 / 5 * Complex.I) = 40 * (Complex.I * Complex.I) := by ring
      _ = -40 := by rw [Complex.I_mul_I]; ring
  refine ⟨Fin.forall_fin_two.mpr ⟨by rw [hα0]; exact mul_ne_zero (by norm_num) Complex.I_ne_zero,
    by rw [hα1]; norm_num⟩, ?_⟩
  rw [Fin.forall_fin_two]
  refine ⟨Fin.forall_fin_two.mpr
    ⟨fun hadj ↦ False.elim ((tridiagonalGraph 2).loopless.irrefl 0 hadj),
     fun _ ↦ by rw [hα0, hα1]; simp [star_mul', Complex.conj_I]⟩,
    Fin.forall_fin_two.mpr
      ⟨fun _ ↦ by rw [hα1, hα0]; simp,
       fun hadj ↦ False.elim ((tridiagonalGraph 2).loopless.irrefl 1 hadj)⟩⟩

/-- Unconditional non-vacuity witness for single-user single-stream MIMO optimality
(`algBDesign_mimo_optimal`) with $R = N = M = 2$, $T = P_2$ (`tridiagonalGraph 2`),
$Z_0 = 50\,\Omega$, injective channels $\mathbf{H}_{RI}, \mathbf{H}_{IT}$, and explicit
dominant singular pairs satisfying `TreeEdgeNonCollinear`. -/
theorem nonvacuous_mimo_treeOptimal :
    ∃ (HRI : Matrix (Fin 2) (Fin 2) ℂ) (HIT : Matrix (Fin 2) (Fin 2) ℂ)
      (vRI gRI wIT uIT : Fin 2 → ℂ),
      Function.Injective HRI.mulVec ∧
      Function.Injective HIT.mulVec ∧
      vecNormSq vRI = 1 ∧ vecNormSq gRI = 1 ∧
      HRI *ᵥ vRI = (‖HRI.toEuclideanLin.toContinuousLinearMap‖ : ℂ) • gRI ∧
      vecNormSq wIT = 1 ∧ vecNormSq uIT = 1 ∧
      HIT *ᵥ wIT = (‖HIT.toEuclideanLin.toContinuousLinearMap‖ : ℂ) • uIT ∧
      TreeEdgeNonCollinear (tridiagonalGraph 2)
        ((Complex.I * (z0Standard : ℂ)) • (uIT + vRI)) := by
  refine ⟨witnessHRI, witnessHIT, witnessV0, witnessE0, witnessE0, witnessE0,
    witnessHRI_injective, witnessHIT_injective, witnessV0_normSq, witnessE0_normSq, ?_,
    witnessE0_normSq, witnessE0_normSq, ?_, witness_treeEdgeNonCollinear⟩
  · rw [witnessHRI_opNorm]; exact witnessHRI_mulVec_v0
  · rw [witnessHIT_opNorm]; exact witnessHIT_mulVec_e0

end MIMOSingleStream

section MultiUserMISO

/-- Stacked multi-user RIS-to-receiver channel matrix
$\mathbf{G}_{RI} = [\mathbf{h}_{RI,1}^H, \dots, \mathbf{h}_{RI,U}^H]^H \in \mathbb{C}^{U \times V}$
(`main.tex:791-793`). -/
@[expose] def multiUserChannelMat {U V : Type*}
    (hRI : U → Matrix (Fin 1) V ℂ) : Matrix U V ℂ :=
  Matrix.of fun u j ↦ hRI u 0 j

/-- Unfolding lemma for `multiUserChannelMat`. -/
theorem multiUserChannelMat_def {U V : Type*} (hRI : U → Matrix (Fin 1) V ℂ) :
    multiUserChannelMat hRI = Matrix.of fun u j ↦ hRI u 0 j := rfl

/-- Entry evaluation for `multiUserChannelMat`. -/
@[simp]
theorem multiUserChannelMat_apply {U V : Type*} (hRI : U → Matrix (Fin 1) V ℂ) (u : U) (j : V) :
    multiUserChannelMat hRI u j = hRI u 0 j := rfl

/-- Multi-user MISO sum received power
$\sum_{u=1}^U P_T |\mathbf{h}_{RI,u} \boldsymbol{\Theta} \mathbf{H}_{IT} \mathbf{w}|^2$
(`main.tex:791-793`). -/
@[expose] noncomputable def multiUserSumPower {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]
    (PT : ℝ) (hRI : U → Matrix (Fin 1) V ℂ) (Θ : Matrix V V ℂ) (HIT : Matrix V W ℂ)
    (w : W → ℂ) : ℝ :=
  ∑ u : U, receivedPower PT (hRI u) Θ HIT w

/-- Unfolding lemma for `multiUserSumPower`. -/
theorem multiUserSumPower_def {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]
    (PT : ℝ) (hRI : U → Matrix (Fin 1) V ℂ) (Θ : Matrix V V ℂ) (HIT : Matrix V W ℂ)
    (w : W → ℂ) :
    multiUserSumPower PT hRI Θ HIT w = ∑ u : U, receivedPower PT (hRI u) Θ HIT w := rfl

/-- Equivalence between the multi-user sum received power and the squared norm
$P_T \|\mathbf{G}_{RI} \boldsymbol{\Theta} \mathbf{H}_{IT} \mathbf{w}\|_2^2$
(`main.tex:791-793`). -/
theorem multiUserSumPower_eq_normSq {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]
    (PT : ℝ) (hRI : U → Matrix (Fin 1) V ℂ) (Θ : Matrix V V ℂ)
    (HIT : Matrix V W ℂ) (w : W → ℂ) :
    multiUserSumPower PT hRI Θ HIT w =
      PT * vecNormSq ((multiUserChannelMat hRI * Θ * HIT) *ᵥ w) := by
  rw [multiUserSumPower_def, vecNormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [receivedPower_def]; congr 2

/-- Spectral-norm upper bound for multi-user MISO sum received power: for $P_T \ge 0$, unitary
$\boldsymbol{\Theta} \in U(V)$, and unit-norm precoder $\|\mathbf{w}\|_2 = 1$,
$\sum_u P_{R,u} \le P_T \|\mathbf{G}_{RI}\|_2^2 \|\mathbf{H}_{IT}\|_2^2$. -/
theorem multiUserSumPower_le_upperBound {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {PT : ℝ} (hPT : 0 ≤ PT)
    (hRI : U → Matrix (Fin 1) V ℂ) {Θ : Matrix V V ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup V ℂ)
    (HIT : Matrix V W ℂ) {w : W → ℂ} (hw : vecNormSq w = 1) :
    multiUserSumPower PT hRI Θ HIT w ≤ mimoUpperBound PT (multiUserChannelMat hRI) HIT := by
  rw [multiUserSumPower_eq_normSq, mimoUpperBound_def, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hPT
  calc vecNormSq ((multiUserChannelMat hRI * Θ * HIT) *ᵥ w)
      = vecNormSq (multiUserChannelMat hRI *ᵥ (Θ *ᵥ (HIT *ᵥ w))) := by
        simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    _ ≤ ‖(multiUserChannelMat hRI).toEuclideanLin.toContinuousLinearMap‖ ^ 2 *
          vecNormSq (Θ *ᵥ (HIT *ᵥ w)) :=
        vecNormSq_mulVec_le_opNorm_sq (multiUserChannelMat hRI) _
    _ = ‖(multiUserChannelMat hRI).toEuclideanLin.toContinuousLinearMap‖ ^ 2 *
          vecNormSq (HIT *ᵥ w) := by rw [vecNormSq_unitary_mulVec hΘ]
    _ ≤ ‖(multiUserChannelMat hRI).toEuclideanLin.toContinuousLinearMap‖ ^ 2 *
          (‖HIT.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * vecNormSq w) :=
        mul_le_mul_of_nonneg_left (vecNormSq_mulVec_le_opNorm_sq HIT w) (sq_nonneg _)
    _ = ‖(multiUserChannelMat hRI).toEuclideanLin.toContinuousLinearMap‖ ^ 2 *
          ‖HIT.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by rw [hw, mul_one]

/-- Global sum-power optimality and uniqueness of Algorithm 1 for multi-user MISO
(`main.tex:791-793`): given any dominant singular pairs $(\mathbf{t}_{RI}, \mathbf{g}_{RI})$ of
$\mathbf{G}_{RI}$ and $(\mathbf{w}_{IT}, \mathbf{u}_{IT})$ of $\mathbf{H}_{IT}$ satisfying
`TreeEdgeNonCollinear`, `algBDesign T Z0 uIT tRI` is symmetric, $T$-supported, unique, and
achieves $P_T \|\mathbf{G}_{RI}\|_2^2 \|\mathbf{H}_{IT}\|_2^2$. -/
theorem algBDesign_multiUserMISO_optimal {N M U : ℕ} (hN : 0 < N)
    {T : SimpleGraph (Fin N)} [DecidableRel T.Adj] (hT : T.IsTree) (Z0 : ℝ)
    (hRI : Fin U → Matrix (Fin 1) (Fin N) ℂ) (HIT : Matrix (Fin N) (Fin M) ℂ)
    {tRI : Fin N → ℂ} {gRI : Fin U → ℂ}
    (htRI : vecNormSq tRI = 1) (hgRI : vecNormSq gRI = 1)
    (hsingRI :
      multiUserChannelMat hRI *ᵥ tRI =
        (‖(multiUserChannelMat hRI).toEuclideanLin.toContinuousLinearMap‖ : ℂ) • gRI)
    {wIT : Fin M → ℂ} {uIT : Fin N → ℂ}
    (hwIT : vecNormSq wIT = 1) (huIT : vecNormSq uIT = 1)
    (hsingIT : HIT *ᵥ wIT = (‖HIT.toEuclideanLin.toContinuousLinearMap‖ : ℂ) • uIT)
    (hnc : TreeEdgeNonCollinear T ((Complex.I * (Z0 : ℂ)) • (uIT + tRI))) :
    let GRI := multiUserChannelMat hRI
    let B := algBDesign T Z0 uIT tRI
    B.IsSymm ∧ B.IsGraphSupported T ∧
      cayleyScattering Z0 B *ᵥ uIT = tRI ∧
      (∀ PT : ℝ, 0 ≤ PT →
        multiUserSumPower PT hRI (cayleyScattering Z0 B) HIT wIT = mimoUpperBound PT GRI HIT) ∧
      (∀ B' : Matrix (Fin N) (Fin N) ℝ, B'.IsSymm → B'.IsGraphSupported T →
        cayleyScattering Z0 B' *ᵥ uIT = tRI → B' = B) := by
  intro GRI B
  have hnorm : vecNormSq uIT = vecNormSq tRI := huIT.trans htRI.symm
  have hBsymm : B.IsSymm := algBDesign_isSymm T Z0 uIT tRI
  have hΘu : cayleyScattering Z0 B *ᵥ uIT = tRI := algBDesign_cayley_mulVec hN hT Z0 hnorm hnc
  refine ⟨hBsymm, algBDesign_isGraphSupported T Z0 uIT tRI, hΘu, ?_,
    fun B' hB' hsupp' hΘ' ↦ algBDesign_unique hN hT Z0 hnorm hnc hB' hsupp' hΘ'⟩
  intro PT hPT
  refine le_antisymm
    (multiUserSumPower_le_upperBound hPT hRI
      (cayleyScattering_mem_unitaryGroup Z0 hBsymm) HIT hwIT) ?_
  set σRI : ℝ := ‖GRI.toEuclideanLin.toContinuousLinearMap‖
  set σIT : ℝ := ‖HIT.toEuclideanLin.toContinuousLinearMap‖
  have hch : (GRI * cayleyScattering Z0 B * HIT) *ᵥ wIT =
      ((σIT * σRI : ℝ) : ℂ) • gRI := by
    calc (GRI * cayleyScattering Z0 B * HIT) *ᵥ wIT
        = GRI *ᵥ (cayleyScattering Z0 B *ᵥ (HIT *ᵥ wIT)) := by
          simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      _ = (σIT : ℂ) • (GRI *ᵥ tRI) := by
          rw [hsingIT, Matrix.mulVec_smul, hΘu, Matrix.mulVec_smul]
      _ = ((σIT * σRI : ℝ) : ℂ) • gRI := by rw [hsingRI, smul_smul, Complex.ofReal_mul]
  rw [multiUserSumPower_eq_normSq, mimoUpperBound_def, show multiUserChannelMat hRI = GRI from rfl,
    hch, vecNormSq_smul, hgRI, mul_one, Complex.normSq_ofReal]
  exact le_of_eq (by ring)

/-- Canonical singular-vector specialization of `algBDesign_multiUserMISO_optimal` using
`dominantLeftSingularVec` and `dominantRightSingularVec` of $\mathbf{G}_{RI}^H$ and
$\mathbf{H}_{IT}$ (`main.tex:791-793`). -/
theorem algBDesign_multiUserMISO_optimal_chosen {N M U : ℕ} (hN : 0 < N) (hM : 0 < M)
    (hU : 0 < U) {T : SimpleGraph (Fin N)} [DecidableRel T.Adj] (hT : T.IsTree) (Z0 : ℝ)
    (hRI : Fin U → Matrix (Fin 1) (Fin N) ℂ) (HIT : Matrix (Fin N) (Fin M) ℂ)
    (hnc : TreeEdgeNonCollinear T ((Complex.I * (Z0 : ℂ)) •
      (dominantLeftSingularVec hN hM HIT +
        dominantLeftSingularVec hN hU (multiUserChannelMat hRI)ᴴ))) :
    let GRI := multiUserChannelMat hRI
    let uIT := dominantLeftSingularVec hN hM HIT
    let wIT := dominantRightSingularVec hN hM HIT
    let tRI := dominantLeftSingularVec hN hU GRIᴴ
    let B := algBDesign T Z0 uIT tRI
    B.IsSymm ∧ B.IsGraphSupported T ∧
      cayleyScattering Z0 B *ᵥ uIT = tRI ∧
      (∀ PT : ℝ, 0 ≤ PT →
        multiUserSumPower PT hRI (cayleyScattering Z0 B) HIT wIT =
          mimoUpperBound PT GRI HIT) ∧
      (∀ B' : Matrix (Fin N) (Fin N) ℝ, B'.IsSymm → B'.IsGraphSupported T →
        cayleyScattering Z0 B' *ᵥ uIT = tRI → B' = B) := by
  have hsingRI_conj := mulVec_dominantRightSingularVec hN hU (multiUserChannelMat hRI)ᴴ
  have hsingRI : multiUserChannelMat hRI *ᵥ
      dominantLeftSingularVec hN hU (multiUserChannelMat hRI)ᴴ =
      (‖(multiUserChannelMat hRI).toEuclideanLin.toContinuousLinearMap‖ : ℂ) •
        dominantRightSingularVec hN hU (multiUserChannelMat hRI)ᴴ := by
    have hadj := conjTranspose_mulVec_of_dominantSingularPair (multiUserChannelMat hRI)ᴴ
      (vecNormSq_dominantRightSingularVec hN hU (multiUserChannelMat hRI)ᴴ)
      (vecNormSq_dominantLeftSingularVec hN hU (multiUserChannelMat hRI)ᴴ) hsingRI_conj
    simpa [Matrix.conjTranspose_conjTranspose, opNorm_conjTranspose_eq] using hadj
  exact algBDesign_multiUserMISO_optimal hN hT Z0 hRI HIT
    (vecNormSq_dominantLeftSingularVec hN hU (multiUserChannelMat hRI)ᴴ)
    (vecNormSq_dominantRightSingularVec hN hU (multiUserChannelMat hRI)ᴴ) hsingRI
    (vecNormSq_dominantRightSingularVec hN hM HIT)
    (vecNormSq_dominantLeftSingularVec hN hM HIT)
    (mulVec_dominantRightSingularVec hN hM HIT) hnc

/-- Unconditional non-vacuity witness for multi-user MISO sum-power optimality
(`algBDesign_multiUserMISO_optimal`) with $U = N = M = 2$, $T = P_2$ (`tridiagonalGraph 2`),
$Z_0 = 50\,\Omega$, and injective channels $\mathbf{G}_{RI}, \mathbf{H}_{IT}$. -/
theorem nonvacuous_multiUserMISO_treeOptimal :
    ∃ (hRI : Fin 2 → Matrix (Fin 1) (Fin 2) ℂ) (HIT : Matrix (Fin 2) (Fin 2) ℂ)
      (tRI gRI wIT uIT : Fin 2 → ℂ),
      Function.Injective (multiUserChannelMat hRI).mulVec ∧
      Function.Injective HIT.mulVec ∧
      vecNormSq tRI = 1 ∧ vecNormSq gRI = 1 ∧
      multiUserChannelMat hRI *ᵥ tRI =
        (‖(multiUserChannelMat hRI).toEuclideanLin.toContinuousLinearMap‖ : ℂ) • gRI ∧
      vecNormSq wIT = 1 ∧ vecNormSq uIT = 1 ∧
      HIT *ᵥ wIT = (‖HIT.toEuclideanLin.toContinuousLinearMap‖ : ℂ) • uIT ∧
      TreeEdgeNonCollinear (tridiagonalGraph 2)
        ((Complex.I * (z0Standard : ℂ)) • (uIT + tRI)) := by
  let hRI : Fin 2 → Matrix (Fin 1) (Fin 2) ℂ := fun u ↦ Matrix.of fun _ j ↦ witnessHRI u j
  have hmat : multiUserChannelMat hRI = witnessHRI := by ext u j; rfl
  refine ⟨hRI, witnessHIT, witnessV0, witnessE0, witnessE0, witnessE0, ?_, witnessHIT_injective,
    witnessV0_normSq, witnessE0_normSq, ?_, witnessE0_normSq, witnessE0_normSq, ?_,
    witness_treeEdgeNonCollinear⟩
  · rw [hmat]; exact witnessHRI_injective
  · rw [hmat, witnessHRI_opNorm]; exact witnessHRI_mulVec_v0
  · rw [witnessHIT_opNorm]; exact witnessHIT_mulVec_e0

end MultiUserMISO

end Papers.arxiv_2305_05013
