module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Wei Jiang,
   Muwahida Liaquat, Alireza Aghasi, Houman Zarrabi, "Discretized Distributed Optimization over
   Dynamic Digraphs", arXiv:2311.07939, https://arxiv.org/abs/2311.07939. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2311_07939.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Mirror-Laplacian Spectral Gaps and Quadratic/PL Lyapunov Bounds

Proves the finite-dimensional Hilbert-space lift and universal positivity of the mirror-Laplacian
spectral gap `HasSpectralGap W μ` for strongly connected weight-balanced digraphs, together with
the Polyak–Łojasiewicz (PL), quadratic, and cross-term energy inequalities used in the common
Lyapunov convergence analysis.

## Main declarations

* `Papers.«arxiv-2311.07939».sum_nodeDisagreement`,
  `Papers.«arxiv-2311.07939».sum_inner_nodeDisagreement_const`: zero-sum and orthogonality
  properties of the disagreement residual `x_⊥ = x - x̄ 1`.
* `Papers.«arxiv-2311.07939».sum_inner_dirichlet_ge_of_hasSpectralGap`: coordinate-wise lift of
  `HasSpectralGap W μ` to arbitrary finite-dimensional real inner product spaces.
* `Papers.«arxiv-2311.07939».exists_pos_hasSpectralGap`: existence of a strictly positive
  mirror-Laplacian spectral gap `μ > 0` for every nonnegative, weight-balanced, strongly connected
  weight matrix `W`.
* `Papers.«arxiv-2311.07939».pl_inequality_of_stronglyConvex`,
  `Papers.«arxiv-2311.07939».stronglyConvex_sub_min_ge`,
  `Papers.«arxiv-2311.07939».lyapunov_cross_amgm_bound`: quadratic strong-convexity, PL, and
  AM–GM cross-term bounds for the common Lyapunov functional.

## Source correspondence

* `main_dsvm2.tex` (`arXiv:2311.07939`):
  * Section III.C & Theorem 2 (`\label{thm_lyapunov}`, mirror-Laplacian spectral gap and
    disagreement decay): `sum_inner_dirichlet_ge_of_hasSpectralGap`,
    `exists_pos_hasSpectralGap`, `pl_inequality_of_stronglyConvex`,
    `stronglyConvex_sub_min_ge`, `lyapunov_cross_amgm_bound`.
-/

@[expose] public section

open Matrix
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2311_07939

section SpectralGap

variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem sum_nodeDisagreement [Nonempty V] (x : V → E) :
    ∑ i, nodeDisagreement x i = 0 := by
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [nodeDisagreement_def, nodeAvg_def, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hne, one_smul,
    sub_self]

theorem sum_inner_nodeDisagreement_const [Nonempty V] (x : V → E) (c : E) :
    ∑ i, ⟪nodeDisagreement x i, c⟫ = 0 := by
  rw [← sum_inner, sum_nodeDisagreement, inner_zero_left]

/-- Lift the scalar mirror-Laplacian spectral gap of a weight-balanced matrix `W` to any
finite-dimensional real inner product space `E`: for every `z : V → E` with `∑ i, z i = 0`,
`μ * ∑ i, ‖z i‖² ≤ ∑ i, ⟪z i, ∑ j, W i j • (z i - z j)⟫`. -/
theorem sum_inner_dirichlet_ge_of_hasSpectralGap [DecidableEq V] [FiniteDimensional ℝ E]
    {W : Matrix V V ℝ} (hbal : W.IsWeightBalanced) {μ : ℝ} (hgap : HasSpectralGap W μ)
    (z : V → E) (hz : ∑ i, z i = 0) :
    μ * (∑ i, ‖z i‖ ^ 2) ≤ ∑ i, ⟪z i, ∑ j, W i j • (z i - z j)⟫ := by
  set b := stdOrthonormalBasis ℝ E
  have hnorm : ∀ i, ‖z i‖ ^ 2 = ∑ k, (b.repr (z i) k) ^ 2 := by
    intro i
    have h := b.repr.norm_map (z i)
    rw [← h, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ by simp
  have hdir : ∑ i, ⟪z i, ∑ j, W i j • (z i - z j)⟫ =
      ∑ k, (fun i ↦ b.repr (z i) k) ⬝ᵥ W.outLaplacian *ᵥ (fun i ↦ b.repr (z i) k) := by
    rw [Matrix.sum_inner_dirichlet_eq hbal]
    have hnorm_sub : ∀ i j, ‖z i - z j‖ ^ 2 = ∑ k, (b.repr (z i) k - b.repr (z j) k) ^ 2 := by
      intro i j
      have h := b.repr.norm_map (z i - z j)
      rw [← h, map_sub, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ by simp
    simp_rw [hnorm_sub, Finset.mul_sum]
    trans ∑ k, (2 : ℝ)⁻¹ * ∑ i, ∑ j, W i j * (b.repr (z i) k - b.repr (z j) k) ^ 2
    · conv_lhs =>
        arg 2
        ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hdirk := Matrix.dotProduct_outLaplacian_mulVec_eq_dirichlet hbal
        (fun i ↦ b.repr (z i) k)
      linarith
  rw [hdir]
  simp_rw [hnorm]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ hgap (fun i ↦ b.repr (z i) k) ?_
  have hsum_repr : ∑ i, b.repr (z i) = 0 := by rw [← map_sum, hz, map_zero]
  have hk := congrFun (congrArg WithLp.ofLp hsum_repr) k
  simpa using hk

/-- Every nonnegative, weight-balanced, strongly connected matrix `W` on a finite vertex set `V`
admits a strictly positive scalar spectral gap `μ > 0` (`HasSpectralGap W μ`). -/
theorem exists_pos_hasSpectralGap [DecidableEq V] {W : Matrix V V ℝ}
    (hW_nn : W.IsNonnegWeightMatrix) (hW_bal : W.IsWeightBalanced)
    (hW_conn : W.IsStronglyConnected) :
    ∃ μ : ℝ, 0 < μ ∧ HasSpectralGap W μ := by
  by_cases hsub : Subsingleton V
  · refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    have hx0 : ∀ i, x i = 0 := by
      intro i
      have h1 : ∑ j : V, x j = x i := Finset.sum_eq_single i
        (fun j _ hji ↦ absurd (Subsingleton.elim j i) hji)
        (fun hi ↦ absurd (Finset.mem_univ i) hi)
      linarith
    have hx_zero : x = 0 := funext hx0
    simp [hx_zero]
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨B, hB⟩ := Matrix.exists_isDisagreementBasis (ι := V)
    have hquad_fn : ∀ (M : Matrix V V ℝ) (v : Fin (Fintype.card V - 1) → ℝ),
        v ⬝ᵥ (Bᵀ * M * B) *ᵥ v = (B *ᵥ v) ⬝ᵥ M *ᵥ (B *ᵥ v) := fun M v ↦ by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hred_posDef : (Bᵀ * W.symOutLaplacian * B).PosDef := by
      have hsym : (Bᵀ * W.symOutLaplacian * B).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.isSymm_symOutLaplacian W, Matrix.mul_assoc]
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun u hu ↦ ?_
      have hBu_ne : B *ᵥ u ≠ 0 := fun h0 ↦ hu (hB.mulVec_injective (by simpa using h0))
      have hBu_sum : ∑ i, (B *ᵥ u) i = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [← Finset.sum_mul, hB.col_sum_eq_zero j, zero_mul]
      have hquad : star u ⬝ᵥ (Bᵀ * W.symOutLaplacian * B) *ᵥ u =
          (B *ᵥ u) ⬝ᵥ W.outLaplacian *ᵥ (B *ᵥ u) := by
        rw [star_trivial, hquad_fn, Matrix.dotProduct_symOutLaplacian_mulVec]
      rw [hquad]
      exact Matrix.dotProduct_outLaplacian_mulVec_pos_of_sum_eq_zero hW_nn hW_bal hW_conn
        hBu_ne hBu_sum
    have hcard_pos : 0 < Fintype.card V - 1 := by
      have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
      omega
    have : Nonempty (Fin (Fintype.card V - 1)) := Fin.pos_iff_nonempty.mp hcard_pos
    set μ : ℝ := Finset.univ.inf' Finset.univ_nonempty hred_posDef.1.eigenvalues
    have hμ_pos : 0 < μ := by
      rw [Finset.lt_inf'_iff]
      intro k _
      exact hred_posDef.eigenvalues_pos k
    refine ⟨μ, hμ_pos, fun x hx ↦ ?_⟩
    set u : Fin (Fintype.card V - 1) → ℝ := Bᵀ *ᵥ x
    have hx_eq : B *ᵥ u = x := by
      dsimp [u]
      rw [Matrix.mulVec_mulVec, hB.mul_transpose]
      ext i
      rw [Matrix.consensusProjMatrix_mulVec_apply, hx, zero_div, sub_zero]
    have hnorm_eq : ∑ i, (x i) ^ 2 = ∑ k, (u k) ^ 2 := by
      have h1 : x ⬝ᵥ x = u ⬝ᵥ u := by
        rw [← hx_eq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.mulVec_mulVec, hB.transpose_mul_self, Matrix.one_mulVec]
      simpa [dotProduct, sq] using h1
    have hquad_eq : x ⬝ᵥ W.outLaplacian *ᵥ x = u ⬝ᵥ (Bᵀ * W.symOutLaplacian * B) *ᵥ u := by
      rw [← hx_eq, hquad_fn, Matrix.dotProduct_symOutLaplacian_mulVec]
    rw [hnorm_eq, hquad_eq]
    have hray : μ * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Bᵀ * W.symOutLaplacian * B) *ᵥ u := by
      have hspec := hred_posDef.1.spectral_theorem
      set U : Matrix (Fin (Fintype.card V - 1)) (Fin (Fintype.card V - 1)) ℝ :=
        hred_posDef.1.eigenvectorUnitary.1
      set y := Uᵀ *ᵥ u
      have hy_norm : y ⬝ᵥ y = u ⬝ᵥ u := by
        dsimp [y]
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
        have hUU : U * Uᵀ = 1 := by
          have h := Matrix.mem_unitaryGroup_iff.mp hred_posDef.1.eigenvectorUnitary.2
          simpa [U, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_eq_transpose_of_trivial] using h
        rw [hUU, Matrix.one_mulVec]
      have hq : u ⬝ᵥ (Bᵀ * W.symOutLaplacian * B) *ᵥ u =
          ∑ k, hred_posDef.1.eigenvalues k * (y k) ^ 2 := by
        have hM : Bᵀ * W.symOutLaplacian * B =
            U * Matrix.diagonal hred_posDef.1.eigenvalues * Uᵀ := by
          simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
            Unitary.conjStarAlgAut_apply] using hspec
        conv_lhs => rw [hM]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        change y ⬝ᵥ (Matrix.diagonal hred_posDef.1.eigenvalues *ᵥ y) = _
        simp only [Matrix.mulVec_diagonal, dotProduct, sq]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hq, ← hy_norm]
      have hy_sq : y ⬝ᵥ y = ∑ k, (y k) ^ 2 := by simp [dotProduct, sq]
      rw [hy_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ k)) (sq_nonneg (y k))
    simpa [dotProduct, sq] using hray

/-- Polyak–Łojasiewicz (PL) inequality for a sum of `m`-strongly convex functions around a
stationary point `xstar` (`∑ i, g i xstar = 0`):
`∑ i, f i z - ∑ i, f i xstar ≤ (2 * m * n)⁻¹ * ‖∑ i, g i z‖²`. -/
theorem pl_inequality_of_stronglyConvex [Nonempty V]
    {f : V → E → ℝ} {g : V → E → E} {xstar : E} {m : ℝ} (hm : 0 < m)
    (hf_sc : ∀ i x₁ x₂, f i x₁ + ⟪g i x₁, x₂ - x₁⟫ + (m / 2) * ‖x₂ - x₁‖ ^ 2 ≤ f i x₂)
    (z : E) :
    (∑ i, f i z) - (∑ i, f i xstar) ≤
      (2 * m * (Fintype.card V : ℝ))⁻¹ * ‖∑ i, g i z‖ ^ 2 := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hsc_sum : (∑ i, f i z) + ⟪∑ i, g i z, xstar - z⟫ + (m * n / 2) * ‖xstar - z‖ ^ 2 ≤
      ∑ i, f i xstar := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hf_sc i z xstar
    simp only [Finset.sum_add_distrib, ← sum_inner, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at h
    linarith
  have hcs : -⟪∑ i, g i z, xstar - z⟫ ≤ ‖∑ i, g i z‖ * ‖xstar - z‖ := by
    calc -⟪∑ i, g i z, xstar - z⟫ = ⟪∑ i, g i z, -(xstar - z)⟫ := (inner_neg_right _ _).symm
      _ ≤ ‖∑ i, g i z‖ * ‖-(xstar - z)‖ := real_inner_le_norm _ _
      _ = ‖∑ i, g i z‖ * ‖xstar - z‖ := by rw [norm_neg]
  have hsq : 0 ≤ (Real.sqrt (m * n) * ‖xstar - z‖ - (Real.sqrt (m * n))⁻¹ * ‖∑ i, g i z‖) ^ 2 :=
    sq_nonneg _
  have hmn_pos : 0 < m * n := mul_pos hm hn_pos
  have hsq_exp : ‖∑ i, g i z‖ * ‖xstar - z‖ ≤
      (m * n / 2) * ‖xstar - z‖ ^ 2 + (2 * m * n)⁻¹ * ‖∑ i, g i z‖ ^ 2 := by
    have hrt : Real.sqrt (m * n) ^ 2 = m * n := Real.sq_sqrt hmn_pos.le
    have hrt_pos : 0 < Real.sqrt (m * n) := Real.sqrt_pos.mpr hmn_pos
    have hmul : Real.sqrt (m * n) * (Real.sqrt (m * n))⁻¹ = 1 := mul_inv_cancel₀ hrt_pos.ne'
    have hinv_sq : ((Real.sqrt (m * n))⁻¹) ^ 2 = (m * n)⁻¹ := by rw [inv_pow, hrt]
    have hexp : (Real.sqrt (m * n) * ‖xstar - z‖ - (Real.sqrt (m * n))⁻¹ * ‖∑ i, g i z‖) ^ 2 =
        (m * n) * ‖xstar - z‖ ^ 2 - 2 * (‖∑ i, g i z‖ * ‖xstar - z‖) +
          (m * n)⁻¹ * ‖∑ i, g i z‖ ^ 2 := by
      calc (Real.sqrt (m * n) * ‖xstar - z‖ - (Real.sqrt (m * n))⁻¹ * ‖∑ i, g i z‖) ^ 2
          = Real.sqrt (m * n) ^ 2 * ‖xstar - z‖ ^ 2 -
              2 * (Real.sqrt (m * n) * (Real.sqrt (m * n))⁻¹) * (‖∑ i, g i z‖ * ‖xstar - z‖) +
              ((Real.sqrt (m * n))⁻¹) ^ 2 * ‖∑ i, g i z‖ ^ 2 := by ring
        _ = (m * n) * ‖xstar - z‖ ^ 2 - 2 * (‖∑ i, g i z‖ * ‖xstar - z‖) +
              (m * n)⁻¹ * ‖∑ i, g i z‖ ^ 2 := by rw [hrt, hmul, hinv_sq]; ring
    have hdiv : (m * n)⁻¹ * ‖∑ i, g i z‖ ^ 2 = 2 * ((2 * m * n)⁻¹ * ‖∑ i, g i z‖ ^ 2) := by
      field_simp [hm.ne', hn_pos.ne']
    linarith [hexp, hsq, hdiv]
  dsimp only [n] at hsc_sum hsq_exp
  linarith

/-- Quadratic lower bound on the objective suboptimality `(∑ i, f i z) - (∑ i, f i xstar)` for
`m`-strongly convex local functions around a global stationary point `∑ i, g i xstar = 0`. -/
theorem stronglyConvex_sub_min_ge
    {f : V → E → ℝ} {g : V → E → E} {xstar : E} {m : ℝ}
    (hf_sc : ∀ i x₁ x₂, f i x₁ + ⟪g i x₁, x₂ - x₁⟫ + (m / 2) * ‖x₂ - x₁‖ ^ 2 ≤ f i x₂)
    (hxstar : ∑ i, g i xstar = 0) (z : E) :
    (m * (Fintype.card V : ℝ) / 2) * ‖z - xstar‖ ^ 2 ≤ (∑ i, f i z) - (∑ i, f i xstar) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hf_sc i xstar z
  simp only [Finset.sum_add_distrib, ← sum_inner, hxstar, inner_zero_left, add_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  linarith

/-- Weighted Young / AM–GM cross-term bound: for `a > 0`, `b > 0`, `c ≤ 2 * √(a * b)`, and
`x, y ≥ 0`, `c * x * y ≤ a * x ^ 2 + b * y ^ 2`. -/
theorem lyapunov_cross_amgm_bound {a b c x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc_le : c ≤ 2 * Real.sqrt (a * b))
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    c * x * y ≤ a * x ^ 2 + b * y ^ 2 := by
  have hsq : 0 ≤ (Real.sqrt a * x - Real.sqrt b * y) ^ 2 := sq_nonneg _
  have hrt : 2 * Real.sqrt a * Real.sqrt b = 2 * Real.sqrt (a * b) := by
    rw [mul_assoc, ← Real.sqrt_mul ha.le]
  have hsq1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hsq2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  have hexp : (Real.sqrt a * x - Real.sqrt b * y) ^ 2 =
      a * x ^ 2 + b * y ^ 2 - (2 * Real.sqrt (a * b)) * (x * y) := by
    calc (Real.sqrt a * x - Real.sqrt b * y) ^ 2
        = Real.sqrt a ^ 2 * x ^ 2 + Real.sqrt b ^ 2 * y ^ 2 -
            (2 * Real.sqrt a * Real.sqrt b) * (x * y) := by ring
      _ = a * x ^ 2 + b * y ^ 2 - (2 * Real.sqrt (a * b)) * (x * y) := by rw [hsq1, hsq2, hrt]
  have hmul : c * (x * y) ≤ (2 * Real.sqrt (a * b)) * (x * y) :=
    mul_le_mul_of_nonneg_right hc_le (mul_nonneg hx hy)
  linarith

end SpectralGap

end Papers.arxiv_2311_07939
