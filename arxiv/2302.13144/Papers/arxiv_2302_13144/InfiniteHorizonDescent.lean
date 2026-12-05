module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangyuan Zhang, Tamer Başar, "Revisiting
   LQR Control from the Perspective of Receding-Horizon Policy Gradient", arXiv:2302.13144,
   https://arxiv.org/abs/2302.13144. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.Basic
public import PaperLib.Optimization.Control.Riccati.Perturbation
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2302_13144.Formulation
public import Papers.arxiv_2302_13144.InfiniteHorizonLandscape
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.RayleighBound
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Topology.Instances.Matrix

/-!
# Section 2.1 Infinite-Horizon LQR Policy-Gradient Descent Stability & Convergence

Formalization of the Section 2.1 vanilla policy-gradient convergence claims in
`formulation.tex`, line 23 (`arXiv:2302.13144`, Jan. 2024):
starting from any initial stabilizing policy `K₀ ∈ stabilizingPolicies A B`, sufficiently small
constant-stepsize policy gradient descent keeps every iterate (and every step line segment)
strictly inside `interior (stabilizingPolicies A B)` while converging geometrically in cost and in
Frobenius norm toward the unique stationary optimal policy `Matrix.lqrGain A B R Pstar`.

## Main declarations

- `Papers.arxiv_2302_13144.infLqrGdIter`: vanilla policy-gradient sequence
  $K_{t+1} = K_t - \eta \nabla J_\infty(K_t)$.
- `Papers.arxiv_2302_13144.infLqrCost_gd_descent_in_stabilizingPolicies`: stability-ball
  invariance of `interior (stabilizingPolicies A B)` and geometric suboptimality contraction per
  gradient step on any compact sublevel set.
- `Papers.arxiv_2302_13144.tendsto_infLqrPolicy_gd`: all gradient-descent iterates and update
  segments stay in `interior (stabilizingPolicies A B)`, decrease cost geometrically, and converge
  to `Matrix.lqrGain A B R Pstar`.

## Source correspondence

In `formulation.tex` (`arXiv:2302.13144`, Section 2.1, line 23):
invariance of `interior (stabilizingPolicies A B)` under descent steps from `K₀ ∈ 𝒦` and
convergence toward the unique stationary point `Matrix.lqrGain A B R Pstar`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped InnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_2302_13144

section InfiniteHorizonGD

open scoped Matrix.Norms.Frobenius

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

private lemma eigenvalues₀_last_pos_gd [Nonempty n] {W : Matrix n n ℝ} (hW : W.PosDef) :
    0 < hW.isHermitian.eigenvalues₀
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [← hW.isHermitian.eigenvalues_apply_equivOfCardEq]
  exact hW.eigenvalues_pos _

private lemma frobenius_norm_sq_eq {a b : Type*} [Fintype a] [Fintype b] (Z : Matrix a b ℝ) :
    ‖Z‖ ^ 2 = ∑ i : a, ∑ j : b, Z i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [sq]

private lemma frobenius_norm_mul_three {a b c d : Type*} [Fintype a] [Fintype b]
    [Fintype c] [Fintype d] (X : Matrix a b ℝ) (Y : Matrix b c ℝ) (Z : Matrix c d ℝ) :
    ‖X * Y * Z‖ ≤ ‖X‖ * ‖Y‖ * ‖Z‖ :=
  (Matrix.frobenius_norm_mul (X * Y) Z).trans
    (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul X Y) (norm_nonneg Z))

private lemma frobenius_norm_mul_four {a b c d e : Type*} [Fintype a] [Fintype b]
    [Fintype c] [Fintype d] [Fintype e] (W : Matrix a b ℝ) (X : Matrix b c ℝ)
    (Y : Matrix c d ℝ) (Z : Matrix d e ℝ) :
    ‖W * X * Y * Z‖ ≤ ‖W‖ * ‖X‖ * ‖Y‖ * ‖Z‖ :=
  (Matrix.frobenius_norm_mul (W * X * Y) Z).trans
    (mul_le_mul_of_nonneg_right (frobenius_norm_mul_three W X Y) (norm_nonneg Z))

private lemma frobenius_norm_uncurry_mulVec_le (X : Matrix (n × n) (n × n) ℝ)
    (Q : Matrix n n ℝ) :
    ‖Matrix.of (Function.curry (X *ᵥ Function.uncurry (α := n) (β := n) Q))‖ ≤
      ‖X‖ * ‖Q‖ := by
  have hsq : ‖Matrix.of (Function.curry (X *ᵥ Function.uncurry (α := n) (β := n) Q))‖ ^ 2 ≤
      (‖X‖ * ‖Q‖) ^ 2 := by
    have hL : ‖Matrix.of (Function.curry (X *ᵥ Function.uncurry (α := n) (β := n) Q))‖ ^ 2 =
        ∑ ij : n × n, (∑ ab : n × n, X ij ab * Q ab.1 ab.2) ^ 2 := by
      rw [frobenius_norm_sq_eq, Fintype.sum_prod_type]
      simp [Matrix.mulVec, dotProduct, Function.uncurry]
    have hX : ‖X‖ ^ 2 = ∑ ij : n × n, ∑ ab : n × n, X ij ab ^ 2 := frobenius_norm_sq_eq X
    have hQ : ‖Q‖ ^ 2 = ∑ ab : n × n, Q ab.1 ab.2 ^ 2 := by
      rw [frobenius_norm_sq_eq, Fintype.sum_prod_type]
    rw [hL, mul_pow, hX, hQ, Finset.sum_mul]
    exact Finset.sum_le_sum fun ij _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  exact le_of_sq_le_sq hsq (by positivity)

private lemma frobenius_norm_steinOperatorMatrix_sub_le (M₁ M₂ : Matrix n n ℝ) :
    ‖steinOperatorMatrix M₁ - steinOperatorMatrix M₂‖ ≤ √2 * (‖M₁‖ + ‖M₂‖) * ‖M₁ - M₂‖ := by
  have hsq : ‖steinOperatorMatrix M₁ - steinOperatorMatrix M₂‖ ^ 2 ≤
      (√2 * (‖M₁‖ + ‖M₂‖) * ‖M₁ - M₂‖) ^ 2 := by
    have hL : ‖steinOperatorMatrix M₁ - steinOperatorMatrix M₂‖ ^ 2 =
        ∑ ij : n × n, ∑ ab : n × n,
          ((M₂ ab.1 ij.1 - M₁ ab.1 ij.1) * M₂ ab.2 ij.2 +
            M₁ ab.1 ij.1 * (M₂ ab.2 ij.2 - M₁ ab.2 ij.2)) ^ 2 := by
      rw [frobenius_norm_sq_eq]
      refine Finset.sum_congr rfl fun ij _ ↦ Finset.sum_congr rfl fun ab _ ↦ ?_
      simp only [Matrix.sub_apply, steinOperatorMatrix_apply]
      ring_nf
    have hsum_bd : ∀ X Y : Matrix n n ℝ,
        (∑ _ij : n × n, ∑ ab : n × n, (X ab.1 _ij.1 * Y ab.2 _ij.2) ^ 2) =
          ‖X‖ ^ 2 * ‖Y‖ ^ 2 := fun X Y ↦ by
      rw [frobenius_norm_sq_eq X, frobenius_norm_sq_eq Y]
      simp only [Fintype.sum_prod_type, mul_pow]
      calc ∑ i1 : n, ∑ i2 : n, ∑ a1 : n, ∑ a2 : n, X a1 i1 ^ 2 * Y a2 i2 ^ 2
          = ∑ i1 : n, ∑ i2 : n, ∑ a1 : n, X a1 i1 ^ 2 * ∑ a2 : n, Y a2 i2 ^ 2 := by
              simp only [← Finset.mul_sum]
        _ = ∑ i1 : n, ∑ i2 : n, (∑ a1 : n, X a1 i1 ^ 2) * ∑ a2 : n, Y a2 i2 ^ 2 := by
              simp only [← Finset.sum_mul]
        _ = ∑ i1 : n, (∑ a1 : n, X a1 i1 ^ 2) * ∑ i2 : n, ∑ a2 : n, Y a2 i2 ^ 2 := by
              simp only [← Finset.mul_sum]
        _ = (∑ i1 : n, ∑ a1 : n, X a1 i1 ^ 2) * ∑ i2 : n, ∑ a2 : n, Y a2 i2 ^ 2 := by
              simp only [← Finset.sum_mul]
        _ = (∑ a1 : n, ∑ i1 : n, X a1 i1 ^ 2) * ∑ a2 : n, ∑ i2 : n, Y a2 i2 ^ 2 := by
              congr 1 <;> exact Finset.sum_comm
    have h2 : ∑ ij : n × n, ∑ ab : n × n,
        ((M₂ ab.1 ij.1 - M₁ ab.1 ij.1) * M₂ ab.2 ij.2 +
          M₁ ab.1 ij.1 * (M₂ ab.2 ij.2 - M₁ ab.2 ij.2)) ^ 2 ≤
        2 * (‖M₂ - M₁‖ ^ 2 * ‖M₂‖ ^ 2 + ‖M₁‖ ^ 2 * ‖M₂ - M₁‖ ^ 2) := by
      calc ∑ ij : n × n, ∑ ab : n × n,
            ((M₂ ab.1 ij.1 - M₁ ab.1 ij.1) * M₂ ab.2 ij.2 +
              M₁ ab.1 ij.1 * (M₂ ab.2 ij.2 - M₁ ab.2 ij.2)) ^ 2
          ≤ ∑ ij : n × n, ∑ ab : n × n,
              (2 * (((M₂ - M₁) ab.1 ij.1 * M₂ ab.2 ij.2) ^ 2 +
                (M₁ ab.1 ij.1 * (M₂ - M₁) ab.2 ij.2) ^ 2)) := by
              refine Finset.sum_le_sum fun ij _ ↦ Finset.sum_le_sum fun ab _ ↦ ?_
              simp only [Matrix.sub_apply]
              nlinarith [sq_nonneg ((M₂ ab.1 ij.1 - M₁ ab.1 ij.1) * M₂ ab.2 ij.2 -
                M₁ ab.1 ij.1 * (M₂ ab.2 ij.2 - M₁ ab.2 ij.2))]
        _ = 2 * ((∑ ij : n × n, ∑ ab : n × n, ((M₂ - M₁) ab.1 ij.1 * M₂ ab.2 ij.2) ^ 2) +
              (∑ ij : n × n, ∑ ab : n × n, (M₁ ab.1 ij.1 * (M₂ - M₁) ab.2 ij.2) ^ 2)) := by
              simp_rw [← Finset.mul_sum, ← Finset.sum_add_distrib]
        _ = 2 * (‖M₂ - M₁‖ ^ 2 * ‖M₂‖ ^ 2 + ‖M₁‖ ^ 2 * ‖M₂ - M₁‖ ^ 2) := by
              rw [hsum_bd (M₂ - M₁) M₂, hsum_bd M₁ (M₂ - M₁)]
    have hnorm_sub : ‖M₂ - M₁‖ = ‖M₁ - M₂‖ := norm_sub_rev M₂ M₁
    have hsq_rhs : 2 * (‖M₂ - M₁‖ ^ 2 * ‖M₂‖ ^ 2 + ‖M₁‖ ^ 2 * ‖M₂ - M₁‖ ^ 2) ≤
        (√2 * (‖M₁‖ + ‖M₂‖) * ‖M₁ - M₂‖) ^ 2 := by
      rw [hnorm_sub, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      nlinarith [mul_nonneg (norm_nonneg M₁) (norm_nonneg M₂), sq_nonneg ‖M₁ - M₂‖]
    exact hL ▸ h2.trans hsq_rhs
  exact le_of_sq_le_sq hsq (by positivity)

omit [DecidableEq m] in
private lemma exists_lipschitzOn_infLqrGrad_compact
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (S₀ : Matrix n n ℝ) {Kset : Set (Matrix m n ℝ)}
    (hKset_comp : IsCompact Kset) (hKset_sub : Kset ⊆ stabilizingPolicies A B) :
    ∃ L > 0, ∀ K₁ ∈ Kset, ∀ K₂ ∈ Kset,
      ‖infLqrGrad A B Q R S₀ K₁ - infLqrGrad A B Q R S₀ K₂‖ ≤ L * ‖K₁ - K₂‖ := by
  by_cases hne : Kset.Nonempty
  · have hcont_inv1 :
        ContinuousOn (fun K : Matrix m n ℝ ↦ (steinOperatorMatrix (A - B * K))⁻¹) Kset :=
      fun K hK ↦ ((continuous_steinOperatorMatrix.continuousAt.comp
        (continuous_const.sub (continuous_const.matrix_mul continuous_id)).continuousAt).matrix_inv
        (det_steinOperatorMatrix_ne_zero
          (mem_stabilizingPolicies_iff.mp (hKset_sub hK)))).continuousWithinAt
    have hcont_inv2 :
        ContinuousOn (fun K : Matrix m n ℝ ↦ (steinOperatorMatrix (A - B * K)ᵀ)⁻¹) Kset :=
      fun K hK ↦ ((continuous_steinOperatorMatrix.continuousAt.comp
        ((continuous_const.sub
          (continuous_const.matrix_mul continuous_id)).matrix_transpose).continuousAt).matrix_inv
        (det_steinOperatorMatrix_ne_zero
          (mem_stabilizingPolicies_iff.mp (hKset_sub hK)).transpose)).continuousWithinAt
    obtain ⟨B_K, hB_K⟩ := hKset_comp.exists_bound_of_continuousOn continuousOn_id
    obtain ⟨B_inv1, hB_inv1⟩ := hKset_comp.exists_bound_of_continuousOn hcont_inv1
    obtain ⟨B_inv2, hB_inv2⟩ := hKset_comp.exists_bound_of_continuousOn hcont_inv2
    set RK := max B_K 0
    set BI1 := max B_inv1 0
    set BI2 := max B_inv2 0
    set BM := ‖A‖ + ‖B‖ * RK
    have hM_bd : ∀ K ∈ Kset, ‖A - B * K‖ ≤ BM := fun K hK ↦ by
      calc ‖A - B * K‖ ≤ ‖A‖ + ‖B * K‖ := norm_sub_le _ _
        _ ≤ ‖A‖ + ‖B‖ * ‖K‖ := by gcongr; exact Matrix.frobenius_norm_mul B K
        _ ≤ ‖A‖ + ‖B‖ * RK := by gcongr; exact (hB_K K hK).trans (le_max_left _ _)
    have hP_bd : ∀ K ∈ Kset, ‖closedLoopLyap A B Q R K‖ ≤
        BI1 * (‖Q‖ + RK ^ 2 * ‖R‖) := fun K hK ↦ by
      have hstab := mem_stabilizingPolicies_iff.mp (hKset_sub hK)
      rw [closedLoopLyap_def, steinSeries_eq_inv_steinOperatorMatrix hstab]
      have hvec := frobenius_norm_uncurry_mulVec_le
        ((steinOperatorMatrix (A - B * K))⁻¹) (Q + Kᵀ * R * K)
      have h1 : ‖(steinOperatorMatrix (A - B * K))⁻¹‖ ≤ BI1 :=
        (hB_inv1 K hK).trans (le_max_left B_inv1 0)
      have h2 : ‖Q + Kᵀ * R * K‖ ≤ ‖Q‖ + RK ^ 2 * ‖R‖ := by
        have hK_bd : ‖K‖ ≤ RK := (hB_K K hK).trans (le_max_left B_K 0)
        calc ‖Q + Kᵀ * R * K‖ ≤ ‖Q‖ + ‖Kᵀ * R * K‖ := norm_add_le Q (Kᵀ * R * K)
          _ ≤ ‖Q‖ + ‖Kᵀ‖ * ‖R‖ * ‖K‖ :=
              add_le_add le_rfl (frobenius_norm_mul_three Kᵀ R K)
          _ = ‖Q‖ + ‖K‖ ^ 2 * ‖R‖ := by rw [Matrix.frobenius_norm_transpose]; ring
          _ ≤ ‖Q‖ + RK ^ 2 * ‖R‖ := by gcongr
      have hBI1 : 0 ≤ BI1 := le_max_right B_inv1 0
      exact hvec.trans (mul_le_mul h1 h2 (norm_nonneg (Q + Kᵀ * R * K)) hBI1)
    have hSigma_bd : ∀ K ∈ Kset, ‖closedLoopCov A B S₀ K‖ ≤ BI2 * ‖S₀‖ := fun K hK ↦ by
      have hstab := (mem_stabilizingPolicies_iff.mp (hKset_sub hK)).transpose
      rw [closedLoopCov_def, steinSeries_eq_inv_steinOperatorMatrix hstab]
      exact (frobenius_norm_uncurry_mulVec_le _ _).trans
        (mul_le_mul_of_nonneg_right ((hB_inv2 K hK).trans (le_max_left _ _)) (norm_nonneg _))
    set BP := BI1 * (‖Q‖ + RK ^ 2 * ‖R‖)
    set BSigma := BI2 * ‖S₀‖
    set BQ := ‖Q‖ + RK ^ 2 * ‖R‖
    set LM := ‖B‖
    set LQ := 2 * RK * ‖R‖
    set LP := BI1 ^ 2 * (√2 * (2 * BM) * LM) * BQ + BI1 * LQ
    set LSigma := BI2 ^ 2 * (√2 * (2 * BM) * LM) * ‖S₀‖
    set BE := (‖R‖ + ‖B‖ ^ 2 * BP) * RK + ‖B‖ * BP * ‖A‖
    set LE := (‖R‖ + ‖B‖ ^ 2 * BP) + ‖B‖ ^ 2 * RK * LP + ‖B‖ * ‖A‖ * LP
    set LG := 2 * (LE * BSigma + BE * LSigma) + 1
    refine ⟨LG, by positivity, fun K₁ hK₁ K₂ hK₂ ↦ ?_⟩
    have hK₂_bd : ‖K₂‖ ≤ RK := (hB_K K₂ hK₂).trans (le_max_left _ _)
    have hM_lip : ‖(A - B * K₁) - (A - B * K₂)‖ ≤ LM * ‖K₁ - K₂‖ := by
      rw [show (A - B * K₁) - (A - B * K₂) = -(B * (K₁ - K₂)) by rw [Matrix.mul_sub]; abel,
        norm_neg]
      exact Matrix.frobenius_norm_mul B (K₁ - K₂)
    have hinv_diff : ∀ {U V : Matrix (n × n) (n × n) ℝ}, IsUnit U → IsUnit V →
        U⁻¹ - V⁻¹ = U⁻¹ * (V - U) * V⁻¹ := fun {U V} hU hV ↦ by
      have hU1 : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)
      have hV1 : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hV)
      calc U⁻¹ - V⁻¹ = U⁻¹ * (V * V⁻¹) - (U⁻¹ * U) * V⁻¹ := by
            rw [hV1, hU1, Matrix.mul_one, Matrix.one_mul]
        _ = U⁻¹ * (V - U) * V⁻¹ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    have hP_lip : ‖closedLoopLyap A B Q R K₁ - closedLoopLyap A B Q R K₂‖ ≤ LP * ‖K₁ - K₂‖ := by
      have hs1 := mem_stabilizingPolicies_iff.mp (hKset_sub hK₁)
      have hs2 := mem_stabilizingPolicies_iff.mp (hKset_sub hK₂)
      set U₁ := steinOperatorMatrix (A - B * K₁)
      set U₂ := steinOperatorMatrix (A - B * K₂)
      set Q₁ := Q + K₁ᵀ * R * K₁
      set Q₂ := Q + K₂ᵀ * R * K₂
      rw [closedLoopLyap_def, closedLoopLyap_def, steinSeries_eq_inv_steinOperatorMatrix hs1,
        steinSeries_eq_inv_steinOperatorMatrix hs2]
      have hsplit :
          Matrix.of (Function.curry (U₁⁻¹ *ᵥ Function.uncurry (α := n) (β := n) Q₁)) -
            Matrix.of (Function.curry (U₂⁻¹ *ᵥ Function.uncurry (α := n) (β := n) Q₂)) =
          Matrix.of (Function.curry ((U₁⁻¹ - U₂⁻¹) *ᵥ Function.uncurry (α := n) (β := n) Q₁)) +
            Matrix.of (Function.curry
              (U₂⁻¹ *ᵥ Function.uncurry (α := n) (β := n) (Q₁ - Q₂))) := by
        ext i j
        have hq : Function.uncurry (α := n) (β := n) (Q₁ - Q₂) =
            Function.uncurry (α := n) (β := n) Q₁ - Function.uncurry (α := n) (β := n) Q₂ :=
          rfl
        simp [hq, Matrix.sub_mulVec, Matrix.mulVec_sub]
      change ‖Matrix.of (Function.curry (U₁⁻¹ *ᵥ Function.uncurry (α := n) (β := n) Q₁)) -
          Matrix.of (Function.curry (U₂⁻¹ *ᵥ Function.uncurry (α := n) (β := n) Q₂))‖ ≤
        LP * ‖K₁ - K₂‖
      rw [hsplit]
      have hUinv_diff : ‖U₁⁻¹ - U₂⁻¹‖ ≤ BI1 ^ 2 * (√2 * (2 * BM) * LM * ‖K₁ - K₂‖) := by
        rw [hinv_diff (isUnit_steinOperatorMatrix hs1) (isUnit_steinOperatorMatrix hs2)]
        have h3 := frobenius_norm_mul_three U₁⁻¹ (U₂ - U₁) U₂⁻¹
        have hu : ‖U₁⁻¹‖ ≤ BI1 := (hB_inv1 K₁ hK₁).trans (le_max_left _ _)
        have hv : ‖U₂⁻¹‖ ≤ BI1 := (hB_inv1 K₂ hK₂).trans (le_max_left _ _)
        have hm : ‖U₂ - U₁‖ ≤ √2 * (2 * BM) * LM * ‖K₁ - K₂‖ := by
          refine (frobenius_norm_steinOperatorMatrix_sub_le _ _).trans ?_
          calc √2 * (‖A - B * K₂‖ + ‖A - B * K₁‖) * ‖(A - B * K₂) - (A - B * K₁)‖
              ≤ √2 * (BM + BM) * (LM * ‖K₁ - K₂‖) := by
                  gcongr
                  · exact hM_bd K₂ hK₂
                  · exact hM_bd K₁ hK₁
                  · rw [norm_sub_rev]; exact hM_lip
            _ = √2 * (2 * BM) * LM * ‖K₁ - K₂‖ := by ring
        calc ‖U₁⁻¹ * (U₂ - U₁) * U₂⁻¹‖ ≤ ‖U₁⁻¹‖ * ‖U₂ - U₁‖ * ‖U₂⁻¹‖ := h3
          _ ≤ BI1 * (√2 * (2 * BM) * LM * ‖K₁ - K₂‖) * BI1 := by gcongr
          _ = BI1 ^ 2 * (√2 * (2 * BM) * LM * ‖K₁ - K₂‖) := by ring
      have hQ1_bd : ‖Q₁‖ ≤ BQ := by
        have hK₁_bd : ‖K₁‖ ≤ RK := (hB_K K₁ hK₁).trans (le_max_left _ _)
        calc ‖Q + K₁ᵀ * R * K₁‖ ≤ ‖Q‖ + ‖K₁‖ ^ 2 * ‖R‖ := by
              refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
              calc ‖K₁ᵀ * R * K₁‖ ≤ ‖K₁ᵀ‖ * ‖R‖ * ‖K₁‖ := frobenius_norm_mul_three K₁ᵀ R K₁
                _ = ‖K₁‖ ^ 2 * ‖R‖ := by rw [Matrix.frobenius_norm_transpose]; ring
          _ ≤ BQ := by dsimp [BQ]; gcongr
      have hQ_lip : ‖Q₁ - Q₂‖ ≤ LQ * ‖K₁ - K₂‖ := by
        have hK₁_bd : ‖K₁‖ ≤ RK := (hB_K K₁ hK₁).trans (le_max_left _ _)
        have hqeq : Q₁ - Q₂ = (K₁ - K₂)ᵀ * R * K₁ + K₂ᵀ * R * (K₁ - K₂) := by
          dsimp [Q₁, Q₂]; simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
        rw [hqeq]
        calc ‖(K₁ - K₂)ᵀ * R * K₁ + K₂ᵀ * R * (K₁ - K₂)‖
            ≤ ‖(K₁ - K₂)ᵀ * R * K₁‖ + ‖K₂ᵀ * R * (K₁ - K₂)‖ := norm_add_le _ _
          _ ≤ ‖(K₁ - K₂)ᵀ‖ * ‖R‖ * ‖K₁‖ + ‖K₂ᵀ‖ * ‖R‖ * ‖K₁ - K₂‖ :=
              add_le_add (frobenius_norm_mul_three (K₁ - K₂)ᵀ R K₁)
                (frobenius_norm_mul_three K₂ᵀ R (K₁ - K₂))
          _ ≤ ‖K₁ - K₂‖ * ‖R‖ * RK + RK * ‖R‖ * ‖K₁ - K₂‖ := by
              rw [Matrix.frobenius_norm_transpose, Matrix.frobenius_norm_transpose]; gcongr
          _ = LQ * ‖K₁ - K₂‖ := by dsimp [LQ]; ring
      calc ‖Matrix.of (Function.curry ((U₁⁻¹ - U₂⁻¹) *ᵥ Function.uncurry (α := n) (β := n) Q₁)) +
            Matrix.of (Function.curry
              (U₂⁻¹ *ᵥ Function.uncurry (α := n) (β := n) (Q₁ - Q₂)))‖
          ≤ ‖Matrix.of (Function.curry
                ((U₁⁻¹ - U₂⁻¹) *ᵥ Function.uncurry (α := n) (β := n) Q₁))‖ +
              ‖Matrix.of (Function.curry
                (U₂⁻¹ *ᵥ Function.uncurry (α := n) (β := n) (Q₁ - Q₂)))‖ := norm_add_le _ _
        _ ≤ ‖U₁⁻¹ - U₂⁻¹‖ * ‖Q₁‖ + ‖U₂⁻¹‖ * ‖Q₁ - Q₂‖ := add_le_add
              (frobenius_norm_uncurry_mulVec_le _ _) (frobenius_norm_uncurry_mulVec_le _ _)
        _ ≤ (BI1 ^ 2 * (√2 * (2 * BM) * LM * ‖K₁ - K₂‖)) * BQ +
              BI1 * (LQ * ‖K₁ - K₂‖) := by gcongr; exact (hB_inv1 K₂ hK₂).trans (le_max_left _ _)
        _ = LP * ‖K₁ - K₂‖ := by dsimp [LP]; ring
    have hSigma_lip : ‖closedLoopCov A B S₀ K₁ - closedLoopCov A B S₀ K₂‖ ≤ LSigma * ‖K₁ - K₂‖ := by
      have hs1 := (mem_stabilizingPolicies_iff.mp (hKset_sub hK₁)).transpose
      have hs2 := (mem_stabilizingPolicies_iff.mp (hKset_sub hK₂)).transpose
      set V₁ := steinOperatorMatrix (A - B * K₁)ᵀ
      set V₂ := steinOperatorMatrix (A - B * K₂)ᵀ
      rw [closedLoopCov_def, closedLoopCov_def, steinSeries_eq_inv_steinOperatorMatrix hs1,
        steinSeries_eq_inv_steinOperatorMatrix hs2]
      have hsplitC :
          Matrix.of (Function.curry (V₁⁻¹ *ᵥ Function.uncurry (α := n) (β := n) S₀)) -
            Matrix.of (Function.curry (V₂⁻¹ *ᵥ Function.uncurry (α := n) (β := n) S₀)) =
          Matrix.of (Function.curry ((V₁⁻¹ - V₂⁻¹) *ᵥ Function.uncurry (α := n) (β := n) S₀)) := by
        ext i j; simp [Matrix.sub_mulVec]
      change ‖Matrix.of (Function.curry (V₁⁻¹ *ᵥ Function.uncurry (α := n) (β := n) S₀)) -
          Matrix.of (Function.curry (V₂⁻¹ *ᵥ Function.uncurry (α := n) (β := n) S₀))‖ ≤
        LSigma * ‖K₁ - K₂‖
      rw [hsplitC]
      refine (frobenius_norm_uncurry_mulVec_le _ _).trans ?_
      rw [hinv_diff (isUnit_steinOperatorMatrix hs1) (isUnit_steinOperatorMatrix hs2)]
      have h3 := frobenius_norm_mul_three V₁⁻¹ (V₂ - V₁) V₂⁻¹
      have hv1 : ‖V₁⁻¹‖ ≤ BI2 := (hB_inv2 K₁ hK₁).trans (le_max_left _ _)
      have hv2 : ‖V₂⁻¹‖ ≤ BI2 := (hB_inv2 K₂ hK₂).trans (le_max_left _ _)
      have hm : ‖V₂ - V₁‖ ≤ √2 * (2 * BM) * LM * ‖K₁ - K₂‖ := by
        refine (frobenius_norm_steinOperatorMatrix_sub_le _ _).trans ?_
        calc √2 * (‖(A - B * K₂)ᵀ‖ + ‖(A - B * K₁)ᵀ‖) *
              ‖(A - B * K₂)ᵀ - (A - B * K₁)ᵀ‖
            = √2 * (‖A - B * K₂‖ + ‖A - B * K₁‖) *
                ‖(A - B * K₁) - (A - B * K₂)‖ := by
                rw [Matrix.frobenius_norm_transpose, Matrix.frobenius_norm_transpose,
                  ← Matrix.transpose_sub, Matrix.frobenius_norm_transpose,
                  norm_sub_rev (A - B * K₂)]
          _ ≤ √2 * (BM + BM) * (LM * ‖K₁ - K₂‖) := by
              gcongr
              · exact hM_bd K₂ hK₂
              · exact hM_bd K₁ hK₁
          _ = √2 * (2 * BM) * LM * ‖K₁ - K₂‖ := by ring
      calc ‖V₁⁻¹ * (V₂ - V₁) * V₂⁻¹‖ * ‖S₀‖
          ≤ (‖V₁⁻¹‖ * ‖V₂ - V₁‖ * ‖V₂⁻¹‖) * ‖S₀‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
        _ ≤ (BI2 * (√2 * (2 * BM) * LM * ‖K₁ - K₂‖) * BI2) * ‖S₀‖ := by gcongr
        _ = LSigma * ‖K₁ - K₂‖ := by dsimp [LSigma]; ring
    set P₁ := closedLoopLyap A B Q R K₁
    set P₂ := closedLoopLyap A B Q R K₂
    set Sigma1 := closedLoopCov A B S₀ K₁
    set Sigma2 := closedLoopCov A B S₀ K₂
    set E₁ := (R + Bᵀ * P₁ * B) * K₁ - Bᵀ * P₁ * A
    set E₂ := (R + Bᵀ * P₂ * B) * K₂ - Bᵀ * P₂ * A
    have hE₁_bd : ‖E₁‖ ≤ BE := by
      have hP1 := hP_bd K₁ hK₁
      have hK₁_bd : ‖K₁‖ ≤ RK := (hB_K K₁ hK₁).trans (le_max_left _ _)
      calc ‖(R + Bᵀ * P₁ * B) * K₁ - Bᵀ * P₁ * A‖
          ≤ ‖(R + Bᵀ * P₁ * B) * K₁‖ + ‖Bᵀ * P₁ * A‖ := norm_sub_le _ _
        _ ≤ (‖R‖ + ‖Bᵀ‖ * ‖P₁‖ * ‖B‖) * ‖K₁‖ + ‖Bᵀ‖ * ‖P₁‖ * ‖A‖ := by
            refine add_le_add ?_ (frobenius_norm_mul_three Bᵀ P₁ A)
            exact (Matrix.frobenius_norm_mul (R + Bᵀ * P₁ * B) K₁).trans
              (mul_le_mul_of_nonneg_right
                ((norm_add_le R _).trans (add_le_add le_rfl (frobenius_norm_mul_three Bᵀ P₁ B)))
                (norm_nonneg K₁))
        _ ≤ BE := by
            rw [Matrix.frobenius_norm_transpose]
            dsimp [BE]
            have hBP : ‖B‖ * ‖P₁‖ * ‖B‖ ≤ ‖B‖ ^ 2 * BP := by
              calc ‖B‖ * ‖P₁‖ * ‖B‖ = ‖B‖ ^ 2 * ‖P₁‖ := by ring
                _ ≤ ‖B‖ ^ 2 * BP := mul_le_mul_of_nonneg_left hP1 (sq_nonneg ‖B‖)
            exact add_le_add
              (mul_le_mul (add_le_add le_rfl hBP) hK₁_bd (norm_nonneg K₁) (by positivity))
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hP1 (norm_nonneg B)) (norm_nonneg A))
    have hE_lip : ‖E₁ - E₂‖ ≤ LE * ‖K₁ - K₂‖ := by
      have heq : E₁ - E₂ = (R + Bᵀ * P₁ * B) * (K₁ - K₂) +
          Bᵀ * (P₁ - P₂) * B * K₂ - Bᵀ * (P₁ - P₂) * A := by
        dsimp [E₁, E₂]; simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_assoc]; abel
      rw [heq]
      have hP1 := hP_bd K₁ hK₁
      calc ‖(R + Bᵀ * P₁ * B) * (K₁ - K₂) + Bᵀ * (P₁ - P₂) * B * K₂ - Bᵀ * (P₁ - P₂) * A‖
          ≤ ‖(R + Bᵀ * P₁ * B) * (K₁ - K₂)‖ + ‖Bᵀ * (P₁ - P₂) * B * K₂‖ +
              ‖Bᵀ * (P₁ - P₂) * A‖ := (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ (‖R‖ + ‖B‖ ^ 2 * BP) * ‖K₁ - K₂‖ + ‖B‖ ^ 2 * RK * (LP * ‖K₁ - K₂‖) +
              ‖B‖ * ‖A‖ * (LP * ‖K₁ - K₂‖) := by
            refine add_le_add (add_le_add ?_ ?_) ?_
            · calc ‖(R + Bᵀ * P₁ * B) * (K₁ - K₂)‖
                  ≤ (‖R‖ + ‖Bᵀ‖ * ‖P₁‖ * ‖B‖) * ‖K₁ - K₂‖ :=
                    (Matrix.frobenius_norm_mul (R + Bᵀ * P₁ * B) (K₁ - K₂)).trans
                      (mul_le_mul_of_nonneg_right
                        ((norm_add_le R _).trans
                          (add_le_add le_rfl (frobenius_norm_mul_three Bᵀ P₁ B)))
                        (norm_nonneg (K₁ - K₂)))
                _ ≤ (‖R‖ + ‖B‖ ^ 2 * BP) * ‖K₁ - K₂‖ := by
                    rw [Matrix.frobenius_norm_transpose]
                    have hB2P : ‖B‖ * ‖P₁‖ * ‖B‖ ≤ ‖B‖ ^ 2 * BP := by
                      calc ‖B‖ * ‖P₁‖ * ‖B‖ = ‖B‖ ^ 2 * ‖P₁‖ := by ring
                        _ ≤ ‖B‖ ^ 2 * BP := mul_le_mul_of_nonneg_left hP1 (sq_nonneg _)
                    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hB2P)
                      (norm_nonneg (K₁ - K₂))
            · calc ‖Bᵀ * (P₁ - P₂) * B * K₂‖
                  ≤ ‖Bᵀ‖ * ‖P₁ - P₂‖ * ‖B‖ * ‖K₂‖ :=
                    frobenius_norm_mul_four Bᵀ (P₁ - P₂) B K₂
                _ ≤ ‖B‖ ^ 2 * RK * (LP * ‖K₁ - K₂‖) := by
                    rw [Matrix.frobenius_norm_transpose]
                    calc ‖B‖ * ‖P₁ - P₂‖ * ‖B‖ * ‖K₂‖
                        = ‖B‖ ^ 2 * ‖K₂‖ * ‖P₁ - P₂‖ := by ring
                      _ ≤ ‖B‖ ^ 2 * RK * (LP * ‖K₁ - K₂‖) := mul_le_mul
                          (mul_le_mul_of_nonneg_left hK₂_bd (sq_nonneg _)) hP_lip
                          (norm_nonneg (P₁ - P₂)) (by positivity)
            · calc ‖Bᵀ * (P₁ - P₂) * A‖ ≤ ‖Bᵀ‖ * ‖P₁ - P₂‖ * ‖A‖ :=
                    frobenius_norm_mul_three Bᵀ (P₁ - P₂) A
                _ ≤ ‖B‖ * ‖A‖ * (LP * ‖K₁ - K₂‖) := by
                    rw [Matrix.frobenius_norm_transpose]
                    calc ‖B‖ * ‖P₁ - P₂‖ * ‖A‖ = (‖B‖ * ‖A‖) * ‖P₁ - P₂‖ := by ring
                      _ ≤ (‖B‖ * ‖A‖) * (LP * ‖K₁ - K₂‖) :=
                          mul_le_mul_of_nonneg_left hP_lip (by positivity)
        _ = LE * ‖K₁ - K₂‖ := by dsimp [LE]; ring
    have hgrad_diff : infLqrGrad A B Q R S₀ K₁ - infLqrGrad A B Q R S₀ K₂ =
        (2 : ℝ) • ((E₁ - E₂) * Sigma2 + E₁ * (Sigma1 - Sigma2)) := by
      simp only [infLqrGrad_def]; dsimp [E₁, E₂, Sigma1, Sigma2]
      rw [← smul_sub]; congr 1
      simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [hgrad_diff, norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc 2 * ‖(E₁ - E₂) * Sigma2 + E₁ * (Sigma1 - Sigma2)‖
        ≤ 2 * (‖E₁ - E₂‖ * ‖Sigma2‖ + ‖E₁‖ * ‖Sigma1 - Sigma2‖) :=
            mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
              (add_le_add (Matrix.frobenius_norm_mul (E₁ - E₂) Sigma2)
                (Matrix.frobenius_norm_mul E₁ (Sigma1 - Sigma2)))) (by norm_num)
      _ ≤ 2 * ((LE * ‖K₁ - K₂‖) * BSigma + BE * (LSigma * ‖K₁ - K₂‖)) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul hE_lip (hSigma_bd K₂ hK₂) (norm_nonneg Sigma2) (by positivity))
              (mul_le_mul hE₁_bd hSigma_lip (norm_nonneg (Sigma1 - Sigma2)) (by positivity)))
              (by norm_num)
      _ ≤ LG * ‖K₁ - K₂‖ := by dsimp [LG]; nlinarith [norm_nonneg (K₁ - K₂)]
  · exact ⟨1, zero_lt_one, fun K₁ hK₁ ↦ False.elim (hne ⟨K₁, hK₁⟩)⟩

/-- Vanilla policy-gradient iterate sequence $K_{t+1} = K_t - \eta \nabla J_\infty(K_t)$. -/
noncomputable def infLqrGdIter (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (S₀ : Matrix n n ℝ)
    (η : ℝ) (K₀ : Matrix m n ℝ) : ℕ → Matrix m n ℝ
  | 0 => K₀
  | t + 1 =>
      infLqrGdIter A B Q R S₀ η K₀ t - η • infLqrGrad A B Q R S₀ (infLqrGdIter A B Q R S₀ η K₀ t)

/-- **Stability preservation & descent step for infinite-horizon LQR policy gradient**: from any
`K₀ ∈ stabilizingPolicies A B`, there exists a positive maximum stepsize `η_max > 0` such that
for every stepsize `0 < η ≤ η_max` and every point `K` in the initial sublevel set
`{K ∈ stabilizingPolicies A B | J_∞(K) ≤ J_∞(K₀)}`, the entire update segment lies in
`interior (stabilizingPolicies A B)` and decreases suboptimality geometrically. -/
theorem infLqrCost_gd_descent_in_stabilizingPolicies [Nonempty n] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {S₀ Pstar : Matrix n n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hS₀ : S₀.PosDef) (hPstar : Pstar.PosDef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar)
    {K₀ : Matrix m n ℝ} (hK₀ : K₀ ∈ stabilizingPolicies A B) :
    ∃ η_max > 0, ∀ {η : ℝ}, 0 < η → η ≤ η_max →
      ∀ {K : Matrix m n ℝ}, K ∈ stabilizingPolicies A B →
        infLqrCost A B Q R S₀ K ≤ infLqrCost A B Q R S₀ K₀ →
        segment ℝ K (K - η • infLqrGrad A B Q R S₀ K) ⊆ interior (stabilizingPolicies A B) ∧
          infLqrCost A B Q R S₀ (K - η • infLqrGrad A B Q R S₀ K) ≤ infLqrCost A B Q R S₀ K ∧
          infLqrCost A B Q R S₀ (K - η • infLqrGrad A B Q R S₀ K) -
              infLqrCost A B Q R S₀ (Matrix.lqrGain A B R Pstar) ≤
            (1 - η * (2 * (posDef_closedLoopCov hS₀
                  (lqrGain_mem_stabilizingPolicies_of_dare hQ hR hPstar.posSemidef
                    hdare)).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ /
                (4 *
                  hR.isHermitian.eigenvalues₀
                    ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
                  (hS₀.isHermitian.eigenvalues₀
                    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) ^ 2))⁻¹) *
              (infLqrCost A B Q R S₀ K - infLqrCost A B Q R S₀ (Matrix.lqrGain A B R Pstar)) := by
  set S := {K ∈ stabilizingPolicies A B | infLqrCost A B Q R S₀ K ≤ infLqrCost A B Q R S₀ K₀}
  have hS_comp : IsCompact S := isCompact_infLqrCost_sublevel A B hQ hR hS₀ _
  have hcover : ∃ F : Finset (Matrix m n ℝ), ∃ r : Matrix m n ℝ → ℝ,
      (∀ x ∈ F, 0 < r x ∧ Metric.closedBall x (r x) ⊆ stabilizingPolicies A B) ∧
      S ⊆ ⋃ x ∈ F, Metric.ball x (r x / 2) := by
    have hex : ∀ x ∈ stabilizingPolicies A B,
        ∃ rx > 0, Metric.closedBall x rx ⊆ stabilizingPolicies A B := fun x hx ↦ by
      obtain ⟨r₀, hr₀, hsub⟩ := Metric.isOpen_iff.mp (isOpen_stabilizingPolicies A B) x hx
      refine ⟨r₀ / 2, half_pos hr₀, hsub.trans' ?_⟩
      exact Metric.closedBall_subset_ball (by linarith)
    choose! r hr_pos hr_sub using hex
    have hS_sub : S ⊆ ⋃ x ∈ stabilizingPolicies A B, Metric.ball x (r x / 2) := fun x hx ↦
      Set.mem_biUnion hx.1 (Metric.mem_ball_self (half_pos (hr_pos x hx.1)))
    obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := hS_comp.elim_finite_subcover_image
      (fun x _ ↦ Metric.isOpen_ball) hS_sub
    refine ⟨hF_fin.toFinset, r, fun x hx ↦ ?_, by simpa only [hF_fin.mem_toFinset] using hF_cov⟩
    exact ⟨hr_pos x (hF_sub (hF_fin.mem_toFinset.mp hx)),
      hr_sub x (hF_sub (hF_fin.mem_toFinset.mp hx))⟩
  obtain ⟨F, rx, hF_prop, hS_cov⟩ := hcover
  have hK₀_mem : K₀ ∈ S := ⟨hK₀, le_rfl⟩
  have hF_ne : F.Nonempty := by
    obtain ⟨x, hxF, _⟩ := Set.mem_iUnion₂.mp (hS_cov hK₀_mem)
    exact ⟨x, hxF⟩
  set r₀ : ℝ := F.inf' hF_ne fun x ↦ rx x / 2
  have hr₀_pos : 0 < r₀ := (Finset.lt_inf'_iff hF_ne).mpr fun x hx ↦ half_pos (hF_prop x hx).1
  set Kfat := ⋃ x ∈ F, Metric.closedBall x (rx x)
  have hKfat_comp : IsCompact Kfat := F.isCompact_biUnion fun x _ ↦ isCompact_closedBall x (rx x)
  have hKfat_sub : Kfat ⊆ stabilizingPolicies A B :=
    Set.iUnion₂_subset fun x hx ↦ (hF_prop x hx).2
  have hball_sub : ∀ K ∈ S, Metric.closedBall K r₀ ⊆ Kfat := fun K hK Y hY ↦ by
    obtain ⟨x, hxF, hxK⟩ := Set.mem_iUnion₂.mp (hS_cov hK)
    refine Set.mem_biUnion hxF (Metric.mem_closedBall.mpr ?_)
    have hrle : r₀ ≤ rx x / 2 := Finset.inf'_le (fun y ↦ rx y / 2) hxF
    exact (dist_triangle Y K x).trans
      (by linarith [Metric.mem_closedBall.mp hY, Metric.mem_ball.mp hxK, hrle])
  obtain ⟨L, hL_pos, hLip⟩ :=
    exists_lipschitzOn_infLqrGrad_compact A B Q R S₀ hKfat_comp hKfat_sub
  have hgrad_cont : ContinuousOn (infLqrGrad A B Q R S₀) S := by
    intro K hK
    have hKfat : K ∈ Kfat := hball_sub K hK (Metric.mem_closedBall_self hr₀_pos.le)
    refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦
      ⟨ε / L, div_pos hε hL_pos, fun K' hK' hd ↦ ?_⟩
    have hK'fat : K' ∈ Kfat := hball_sub K' hK' (Metric.mem_closedBall_self hr₀_pos.le)
    calc dist (infLqrGrad A B Q R S₀ K') (infLqrGrad A B Q R S₀ K)
        = ‖infLqrGrad A B Q R S₀ K' - infLqrGrad A B Q R S₀ K‖ := dist_eq_norm _ _
      _ ≤ L * ‖K' - K‖ := hLip K' hK'fat K hKfat
      _ < L * (ε / L) := mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hd) hL_pos
      _ = ε := by field_simp [hL_pos.ne']
  obtain ⟨G, hG_bd⟩ := hS_comp.exists_bound_of_continuousOn hgrad_cont
  set BG := max G 1
  set cPL := (posDef_closedLoopCov hS₀
      (lqrGain_mem_stabilizingPolicies_of_dare
        hQ hR hPstar.posSemidef hdare)).isHermitian.eigenvalues₀
    ⟨0, Fintype.card_pos⟩ /
    (4 *
      hR.isHermitian.eigenvalues₀
        ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
      (hS₀.isHermitian.eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) ^ 2)
  have hcPL_pos : 0 < cPL := by
    have hKstar_mem := lqrGain_mem_stabilizingPolicies_of_dare hQ hR hPstar.posSemidef hdare
    have hSigmapos := eigenvalues₀_last_pos_gd (posDef_closedLoopCov hS₀ hKstar_mem)
    have hσ0_pos : 0 < (posDef_closedLoopCov hS₀ hKstar_mem).isHermitian.eigenvalues₀
        ⟨0, Fintype.card_pos⟩ :=
      hSigmapos.trans_le
        ((posDef_closedLoopCov hS₀ hKstar_mem).isHermitian.eigenvalues₀_antitone (Fin.zero_le _))
    have hr0 := eigenvalues₀_last_pos_gd hR
    have hs0 := eigenvalues₀_last_pos_gd hS₀
    exact div_pos hσ0_pos (by positivity)
  set η_max : ℝ := min (min (r₀ / BG) (1 / (2 * L))) (2 * cPL)
  refine ⟨η_max, lt_min (lt_min (div_pos hr₀_pos (by positivity)) (by positivity)) (by positivity),
    fun {η} hη_pos hη_le {K} hK hJK ↦ ?_⟩
  have hKS : K ∈ S := ⟨hK, hJK⟩
  have hG_K : ‖infLqrGrad A B Q R S₀ K‖ ≤ BG := (hG_bd K hKS).trans (le_max_left _ _)
  have hη_r : η ≤ r₀ / BG := hη_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hη_L : η ≤ 1 / (2 * L) := hη_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  set g := infLqrGrad A B Q R S₀ K
  set K' := K - η • g
  have hseg_fat : ∀ t ∈ Set.Icc (0 : ℝ) 1, K + t • (- (η • g)) ∈ Kfat := fun t ht ↦ by
    refine hball_sub K hKS (Metric.mem_closedBall.mpr ?_)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_neg, norm_smul, Real.norm_of_nonneg ht.1,
      Real.norm_of_nonneg hη_pos.le]
    calc t * (η * ‖g‖) ≤ 1 * ((r₀ / BG) * BG) := by gcongr; exact ht.2
      _ = r₀ := by field_simp [(by positivity : (0 : ℝ) < BG).ne']
  have hseg_int : segment ℝ K K' ⊆ interior (stabilizingPolicies A B) := by
    rw [(isOpen_stabilizingPolicies A B).interior_eq]
    intro Z hZ
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hZ
    have hZeq : a • K + b • K' = K + b • (-(η • g)) := by
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq, sub_smul, one_smul]; dsimp [K']; simp only [smul_sub, smul_neg]; abel
    rw [hZeq]
    exact hKfat_sub (hseg_fat b ⟨hb, by linarith⟩)
  have hdiff_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ infLqrCost A B Q R S₀ (K + s • (-(η • g))))
        (⟪infLqrGrad A B Q R S₀ (K + t • (-(η • g))), -(η • g)⟫_ℝ) t := fun t ht ↦ by
    have hK_t : K + t • (-(η • g)) ∈ stabilizingPolicies A B := hKfat_sub (hseg_fat t ht)
    have hf := hasFDerivAt_infLqrCost A B hQ.isHermitian.isSymm hR.isHermitian.isSymm
      hS₀.isHermitian.isSymm hK_t
    have hpath := ((hasDerivAt_id t).smul_const (-(η • g))).const_add K
    have hcomp := hf.comp_hasDerivAt t hpath
    refine hcomp.congr_deriv ?_
    rw [one_smul]
    change ((infLqrGrad A B Q R S₀ (K + t • (-(η • g))))ᵀ * -(η • g)).trace = _
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun s : ℝ ↦ infLqrCost A B Q R S₀ (K + s • (-(η • g))))
    (fun s : ℝ ↦ ⟪infLqrGrad A B Q R S₀ (K + s • (-(η • g))), -(η • g)⟫_ℝ)
    zero_lt_one (fun t ht ↦ (hdiff_seg t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hdiff_seg t (Set.Ioo_subset_Icc_self ht))
  simp only [zero_smul, add_zero, one_smul, sub_zero, div_one] at hslope
  have hK'eq : K + -(η • g) = K' := sub_eq_add_neg K (η • g) |>.symm
  rw [hK'eq] at hslope
  set Kc := K + c • (-(η • g))
  have hKc_fat : Kc ∈ Kfat := hseg_fat c (Set.Ioo_subset_Icc_self hc)
  have hK_fat : K ∈ Kfat := hball_sub K hKS (Metric.mem_closedBall_self hr₀_pos.le)
  have hdescent : infLqrCost A B Q R S₀ K' - infLqrCost A B Q R S₀ K ≤ -(η / 2) * ‖g‖ ^ 2 := by
    have hcs : ⟪infLqrGrad A B Q R S₀ Kc - g, -(η • g)⟫_ℝ ≤
        ‖infLqrGrad A B Q R S₀ Kc - g‖ * ‖-(η • g)‖ := real_inner_le_norm _ _
    have hnorm_c : ‖Kc - K‖ ≤ η * ‖g‖ := by
      rw [show Kc - K = c • (-(η • g)) by dsimp [Kc]; abel, norm_smul, norm_neg, norm_smul,
        Real.norm_of_nonneg hc.1.le, Real.norm_of_nonneg hη_pos.le]
      calc c * (η * ‖g‖) ≤ 1 * (η * ‖g‖) := mul_le_mul_of_nonneg_right hc.2.le (by positivity)
        _ = η * ‖g‖ := one_mul _
    have hgrad_step : ‖infLqrGrad A B Q R S₀ Kc - g‖ * ‖-(η • g)‖ ≤ L * η ^ 2 * ‖g‖ ^ 2 := by
      have h1 := (hLip Kc hKc_fat K hK_fat).trans (mul_le_mul_of_nonneg_left hnorm_c hL_pos.le)
      have h2 : ‖-(η • g)‖ = η * ‖g‖ := by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le]
      calc ‖infLqrGrad A B Q R S₀ Kc - g‖ * ‖-(η • g)‖
          ≤ (L * (η * ‖g‖)) * (η * ‖g‖) := by
            rw [h2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = L * η ^ 2 * ‖g‖ ^ 2 := by ring
    have hslope_eq : ⟪infLqrGrad A B Q R S₀ Kc, -(η • g)⟫_ℝ =
        ⟪g, -(η • g)⟫_ℝ + ⟪infLqrGrad A B Q R S₀ Kc - g, -(η • g)⟫_ℝ := by
      rw [← inner_add_left, add_sub_cancel]
    have hgg : ⟪g, -(η • g)⟫_ℝ = -η * ‖g‖ ^ 2 := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul, frobenius_norm_sq_eq]
      simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      simp_rw [show ∀ a : ℝ, a * -(η * a) = -(η * a ^ 2) from fun _ ↦ by ring,
        Finset.sum_neg_distrib, ← Finset.mul_sum]
      ring
    have hLη : L * η ^ 2 ≤ η / 2 := by
      have h1 : L * η ≤ 1 / 2 := by
        calc L * η ≤ L * (1 / (2 * L)) := mul_le_mul_of_nonneg_left hη_L hL_pos.le
          _ = 1 / 2 := by field_simp [hL_pos.ne']
      nlinarith [hη_pos]
    calc infLqrCost A B Q R S₀ K' - infLqrCost A B Q R S₀ K
        = -η * ‖g‖ ^ 2 + ⟪infLqrGrad A B Q R S₀ Kc - g, -(η • g)⟫_ℝ := by
          rw [← hslope, hslope_eq, hgg]
      _ ≤ -η * ‖g‖ ^ 2 + L * η ^ 2 * ‖g‖ ^ 2 := add_le_add le_rfl (hcs.trans hgrad_step)
      _ ≤ -η * ‖g‖ ^ 2 + (η / 2) * ‖g‖ ^ 2 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hLη (sq_nonneg ‖g‖))
      _ = -(η / 2) * ‖g‖ ^ 2 := by ring
  have hpl := infLqrCost_sub_opt_le_sq_frobenius_norm_grad A B hQ hR hS₀ hPstar hdare hK
  change infLqrCost A B Q R S₀ K - infLqrCost A B Q R S₀ (Matrix.lqrGain A B R Pstar) ≤
    cPL * ‖g‖ ^ 2 at hpl
  refine ⟨hseg_int, by linarith [mul_nonneg (half_pos hη_pos).le (sq_nonneg ‖g‖)], ?_⟩
  have hdiv_pl : (infLqrCost A B Q R S₀ K - infLqrCost A B Q R S₀ (Matrix.lqrGain A B R Pstar)) /
      cPL ≤ ‖g‖ ^ 2 := (div_le_iff₀' hcPL_pos).mpr hpl
  have hrate : -(η / 2) * ‖g‖ ^ 2 ≤
      -(η * (2 * cPL)⁻¹) *
        (infLqrCost A B Q R S₀ K - infLqrCost A B Q R S₀ (Matrix.lqrGain A B R Pstar)) := by
    calc -(η / 2) * ‖g‖ ^ 2
        = -((η / 2) * ‖g‖ ^ 2) := by ring
      _ ≤ -((η / 2) *
            ((infLqrCost A B Q R S₀ K -
              infLqrCost A B Q R S₀ (Matrix.lqrGain A B R Pstar)) / cPL)) :=
          neg_le_neg (mul_le_mul_of_nonneg_left hdiv_pl (half_pos hη_pos).le)
      _ = -(η * (2 * cPL)⁻¹) *
            (infLqrCost A B Q R S₀ K - infLqrCost A B Q R S₀ (Matrix.lqrGain A B R Pstar)) := by
          field_simp [hcPL_pos.ne']
  calc infLqrCost A B Q R S₀ K' - infLqrCost A B Q R S₀ (Matrix.lqrGain A B R Pstar)
      = (infLqrCost A B Q R S₀ K' - infLqrCost A B Q R S₀ K) +
          (infLqrCost A B Q R S₀ K - infLqrCost A B Q R S₀ (Matrix.lqrGain A B R Pstar)) := by
          ring
    _ ≤ -(η * (2 * cPL)⁻¹) *
            (infLqrCost A B Q R S₀ K - infLqrCost A B Q R S₀ (Matrix.lqrGain A B R Pstar)) +
          (infLqrCost A B Q R S₀ K - infLqrCost A B Q R S₀ (Matrix.lqrGain A B R Pstar)) :=
          add_le_add (hdescent.trans hrate) le_rfl
    _ = (1 - η * (2 * cPL)⁻¹) *
          (infLqrCost A B Q R S₀ K - infLqrCost A B Q R S₀ (Matrix.lqrGain A B R Pstar)) := by
          ring
    _ = _ := by dsimp only [cPL]; rw [mul_div_assoc]

/-- **Global convergence of policy gradient descent for infinite-horizon LQR**: from any
`K₀ ∈ stabilizingPolicies A B`, there exists `η_max > 0` such that for any stepsize `0 < η ≤ η_max`,
every gradient-descent iterate `infLqrGdIter A B Q R S₀ η K₀ t` (and step segment) stays in
`interior (stabilizingPolicies A B)`, decreases cost geometrically, and converges in Frobenius norm
to the unique stationary optimal policy `Matrix.lqrGain A B R Pstar`. -/
theorem tendsto_infLqrPolicy_gd [Nonempty n] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {S₀ Pstar : Matrix n n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hS₀ : S₀.PosDef) (hPstar : Pstar.PosDef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar)
    {K₀ : Matrix m n ℝ} (hK₀ : K₀ ∈ stabilizingPolicies A B) :
    ∃ η_max > 0, ∃ μ > 0, ∀ {η : ℝ}, 0 < η → η ≤ η_max →
      (η * μ < 1) ∧
      (∀ t : ℕ, infLqrGdIter A B Q R S₀ η K₀ t ∈ interior (stabilizingPolicies A B) ∧
        segment ℝ (infLqrGdIter A B Q R S₀ η K₀ t) (infLqrGdIter A B Q R S₀ η K₀ (t + 1)) ⊆
          interior (stabilizingPolicies A B) ∧
        infLqrCost A B Q R S₀ (infLqrGdIter A B Q R S₀ η K₀ t) -
            infLqrCost A B Q R S₀ (Matrix.lqrGain A B R Pstar) ≤
          (1 - η * μ) ^ t *
            (infLqrCost A B Q R S₀ K₀ - infLqrCost A B Q R S₀ (Matrix.lqrGain A B R Pstar))) ∧
      Tendsto (infLqrGdIter A B Q R S₀ η K₀) atTop (𝓝 (Matrix.lqrGain A B R Pstar)) := by
  obtain ⟨η₀, hη₀_pos, hstep⟩ :=
    infLqrCost_gd_descent_in_stabilizingPolicies A B hQ hR hS₀ hPstar hdare hK₀
  set cPL := (posDef_closedLoopCov hS₀
      (lqrGain_mem_stabilizingPolicies_of_dare
        hQ hR hPstar.posSemidef hdare)).isHermitian.eigenvalues₀
    ⟨0, Fintype.card_pos⟩ /
    (4 *
      hR.isHermitian.eigenvalues₀
        ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
      (hS₀.isHermitian.eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) ^ 2)
  set μ := (2 * cPL)⁻¹
  have hcPL_pos : 0 < cPL := by
    have hKstar_mem := lqrGain_mem_stabilizingPolicies_of_dare hQ hR hPstar.posSemidef hdare
    have hSigmapos := eigenvalues₀_last_pos_gd (posDef_closedLoopCov hS₀ hKstar_mem)
    have hσ0_pos : 0 < (posDef_closedLoopCov hS₀ hKstar_mem).isHermitian.eigenvalues₀
        ⟨0, Fintype.card_pos⟩ :=
      hSigmapos.trans_le
        ((posDef_closedLoopCov hS₀ hKstar_mem).isHermitian.eigenvalues₀_antitone (Fin.zero_le _))
    have hr0 := eigenvalues₀_last_pos_gd hR
    have hs0 := eigenvalues₀_last_pos_gd hS₀
    exact div_pos hσ0_pos (by positivity)
  have hμ_pos : 0 < μ := by dsimp [μ]; positivity
  refine ⟨min η₀ (1 / (2 * μ)), lt_min hη₀_pos (by positivity), μ, hμ_pos,
    fun {η} hη_pos hη_le ↦ ?_⟩
  have hη_0 : η ≤ η₀ := hη_le.trans (min_le_left _ _)
  have hημ : η * μ ≤ 1 / 2 := by
    calc η * μ ≤ (1 / (2 * μ)) * μ :=
          mul_le_mul_of_nonneg_right (hη_le.trans (min_le_right _ _)) hμ_pos.le
      _ = 1 / 2 := by field_simp [hμ_pos.ne']
  have hημ_lt : η * μ < 1 := by linarith
  have h1_nonneg : 0 ≤ 1 - η * μ := by linarith
  set Kstar := Matrix.lqrGain A B R Pstar
  have hinv : ∀ t : ℕ,
      infLqrGdIter A B Q R S₀ η K₀ t ∈ stabilizingPolicies A B ∧
        infLqrCost A B Q R S₀ (infLqrGdIter A B Q R S₀ η K₀ t) ≤ infLqrCost A B Q R S₀ K₀ ∧
        infLqrCost A B Q R S₀ (infLqrGdIter A B Q R S₀ η K₀ t) - infLqrCost A B Q R S₀ Kstar ≤
          (1 - η * μ) ^ t * (infLqrCost A B Q R S₀ K₀ - infLqrCost A B Q R S₀ Kstar) := by
    intro t
    induction t with
    | zero => exact ⟨hK₀, le_rfl, by simp [infLqrGdIter]⟩
    | succ t ih =>
      obtain ⟨hseg, hdesc, hgeom⟩ := hstep hη_pos hη_0 ih.1 ih.2.1
      have hnext_mem : infLqrGdIter A B Q R S₀ η K₀ (t + 1) ∈ stabilizingPolicies A B :=
        interior_subset (hseg (right_mem_segment ℝ _ _))
      have hnext_cost : infLqrCost A B Q R S₀ (infLqrGdIter A B Q R S₀ η K₀ (t + 1)) ≤
          infLqrCost A B Q R S₀ K₀ := hdesc.trans ih.2.1
      have hnext_geom : infLqrCost A B Q R S₀ (infLqrGdIter A B Q R S₀ η K₀ (t + 1)) -
          infLqrCost A B Q R S₀ Kstar ≤
          (1 - η * μ) ^ (t + 1) *
            (infLqrCost A B Q R S₀ K₀ - infLqrCost A B Q R S₀ Kstar) := by
        calc infLqrCost A B Q R S₀ (infLqrGdIter A B Q R S₀ η K₀ (t + 1)) -
              infLqrCost A B Q R S₀ Kstar
            ≤ (1 - η * μ) *
                (infLqrCost A B Q R S₀ (infLqrGdIter A B Q R S₀ η K₀ t) -
                  infLqrCost A B Q R S₀ Kstar) := by
              have hrate_eq : (2 * (posDef_closedLoopCov hS₀
                  (lqrGain_mem_stabilizingPolicies_of_dare hQ hR hPstar.posSemidef
                    hdare)).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ /
                  (4 * hR.isHermitian.eigenvalues₀
                      ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
                    (hS₀.isHermitian.eigenvalues₀
                      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) ^ 2))⁻¹ =
                  μ := by
                dsimp [μ, cPL]; ring
              rw [hrate_eq] at hgeom
              exact hgeom
          _ ≤ (1 - η * μ) * ((1 - η * μ) ^ t *
                (infLqrCost A B Q R S₀ K₀ - infLqrCost A B Q R S₀ Kstar)) :=
              mul_le_mul_of_nonneg_left ih.2.2 h1_nonneg
          _ = (1 - η * μ) ^ (t + 1) *
                (infLqrCost A B Q R S₀ K₀ - infLqrCost A B Q R S₀ Kstar) := by
              rw [pow_succ']; ring
      exact ⟨hnext_mem, hnext_cost, hnext_geom⟩
  have hmain : ∀ t : ℕ, infLqrGdIter A B Q R S₀ η K₀ t ∈ interior (stabilizingPolicies A B) ∧
      segment ℝ (infLqrGdIter A B Q R S₀ η K₀ t) (infLqrGdIter A B Q R S₀ η K₀ (t + 1)) ⊆
        interior (stabilizingPolicies A B) ∧
      infLqrCost A B Q R S₀ (infLqrGdIter A B Q R S₀ η K₀ t) - infLqrCost A B Q R S₀ Kstar ≤
        (1 - η * μ) ^ t * (infLqrCost A B Q R S₀ K₀ - infLqrCost A B Q R S₀ Kstar) := by
    intro t
    have hi := hinv t
    have hs := (hstep hη_pos hη_0 hi.1 hi.2.1).1
    rw [(isOpen_stabilizingPolicies A B).interior_eq]
    exact ⟨hi.1, (isOpen_stabilizingPolicies A B).interior_eq ▸ hs, hi.2.2⟩
  have hcost_lim : Tendsto (fun t : ℕ ↦ infLqrCost A B Q R S₀ (infLqrGdIter A B Q R S₀ η K₀ t))
      atTop (𝓝 (infLqrCost A B Q R S₀ Kstar)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlt1 : 1 - η * μ < 1 := sub_lt_self 1 (mul_pos hη_pos hμ_pos)
    have hlim_rhs : Tendsto
        (fun t : ℕ ↦ (1 - η * μ) ^ t *
          (infLqrCost A B Q R S₀ K₀ - infLqrCost A B Q R S₀ Kstar))
        atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one h1_nonneg hlt1).mul_const
          (infLqrCost A B Q R S₀ K₀ - infLqrCost A B Q R S₀ Kstar)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hlim_rhs
    have hopt := infLqrCost_opt_le hQ hR hS₀.posSemidef hPstar hdare (hinv t).1
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hopt)]
    exact (hinv t).2.2
  have hiter_ball : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ t ≥ N,
      ‖infLqrGdIter A B Q R S₀ η K₀ t - Kstar‖ < ε := by
    intro ε hε
    set S := {K ∈ stabilizingPolicies A B | infLqrCost A B Q R S₀ K ≤ infLqrCost A B Q R S₀ K₀}
    set U := S \ Metric.ball Kstar ε
    have hU_comp : IsCompact U :=
      (isCompact_infLqrCost_sublevel A B hQ hR hS₀ _).diff Metric.isOpen_ball
    by_cases hU_ne : U.Nonempty
    · have hcont : ContinuousOn (infLqrCost A B Q R S₀) U :=
        fun K hK ↦ (continuousAt_infLqrCost A B Q R S₀ hK.1.1).continuousWithinAt
      obtain ⟨Kmin, hKmin_mem, hKmin⟩ := hU_comp.exists_isMinOn hU_ne hcont
      have hne_opt : Kmin ≠ Kstar := fun heq ↦
        hKmin_mem.2 (by rw [heq]; exact Metric.mem_ball_self hε)
      have hgt : infLqrCost A B Q R S₀ Kstar < infLqrCost A B Q R S₀ Kmin :=
        lt_of_le_of_ne (infLqrCost_opt_le hQ hR hS₀.posSemidef hPstar hdare hKmin_mem.1.1)
          fun heq ↦
            hne_opt ((infLqrCost_eq_opt_iff hQ hR hS₀ hPstar hdare hKmin_mem.1.1).mp heq.symm)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hcost_lim (Iio_mem_nhds hgt))
      refine ⟨N, fun t ht ↦ ?_⟩
      by_contra hnot
      have hnot' : infLqrGdIter A B Q R S₀ η K₀ t ∉ Metric.ball Kstar ε := by
        simpa [Metric.mem_ball, dist_eq_norm] using hnot
      have hmemU : infLqrGdIter A B Q R S₀ η K₀ t ∈ U := ⟨⟨(hinv t).1, (hinv t).2.1⟩, hnot'⟩
      exact not_lt_of_ge (hKmin hmemU) (hN t ht)
    · rw [Set.not_nonempty_iff_eq_empty] at hU_ne
      refine ⟨0, fun t _ ↦ ?_⟩
      by_contra hnot
      have hnot' : infLqrGdIter A B Q R S₀ η K₀ t ∉ Metric.ball Kstar ε := by
        simpa [Metric.mem_ball, dist_eq_norm] using hnot
      have hmemU : infLqrGdIter A B Q R S₀ η K₀ t ∈ U := ⟨⟨(hinv t).1, (hinv t).2.1⟩, hnot'⟩
      rw [hU_ne] at hmemU; exact hmemU
  have hiter_lim : Tendsto (infLqrGdIter A B Q R S₀ η K₀) atTop (𝓝 Kstar) := by
    have hlim_pi : Tendsto (fun t i j ↦ infLqrGdIter A B Q R S₀ η K₀ t i j) atTop
        (@nhds (m → n → ℝ) Pi.topologicalSpace fun i j ↦ Kstar i j) := by
      rw [tendsto_pi_nhds]
      intro i
      rw [tendsto_pi_nhds]
      intro j
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := hiter_ball ε hε
      refine ⟨N, fun t ht ↦ ?_⟩
      rw [Real.dist_eq, ← Matrix.sub_apply]
      have hle : |(infLqrGdIter A B Q R S₀ η K₀ t - Kstar) i j| ≤
          ‖infLqrGdIter A B Q R S₀ η K₀ t - Kstar‖ := by
        simpa [Real.norm_eq_abs] using
          Matrix.norm_apply_le_frobenius_norm (infLqrGdIter A B Q R S₀ η K₀ t - Kstar) i j
      exact hle.trans_lt (hN t ht)
    exact hlim_pi
  exact ⟨hημ_lt, hmain, hiter_lim⟩

end InfiniteHorizonGD

end Papers.arxiv_2302_13144
