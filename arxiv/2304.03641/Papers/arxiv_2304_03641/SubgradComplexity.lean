module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "A Block Coordinate Descent
   Method for Nonsmooth Composite Optimization under Orthogonality Constraints",
   arXiv:2304.03641, https://arxiv.org/abs/2304.03641. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03641.KLFiniteLength

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order

/-!
# Riemannian Subgradient Iteration Complexity (Theorem 4.6)

This module formalizes the repaired full-block statement of Theorem 4.6
(`\label{theorem:global:conv:subg}`, `L881–888`, Appendix F.3 `L3633–3652`) of Ganzhao Yuan,
*"A Block Coordinate Descent Method for Nonsmooth Composite Optimization under Orthogonality
Constraints"* (`arXiv:2304.03641v4`, `iclr2026_conference.tex`).
The Case-2 refutation `counterexample_theorem_global_conv_subg` for $2 \le k < n$ is proved in
`Papers.«arxiv-2304.03641».KLFiniteLength`.

## Main declarations

* `obcdExact_fullBlock_riemSubdiff_iteration_bound`: repaired Theorem 4.6 Riemannian subgradient
  $\mathcal{O}(\varepsilon^{-1})$ iteration-complexity bound for full-block `OBCD-Exact`
  ($k = n \ge 2$).
* `nonvacuity_fullBlock_riemSubdiff_iteration_bound`: concrete $\mathrm{St}(2, 1)$ non-vacuity
  witness instantiating `obcdExact_fullBlock_riemSubdiff_iteration_bound` with nontrivial
  first-step movement.
-/

public section

open Filter
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

namespace Papers.arxiv_2304_03641

attribute [local instance] Matrix.frobeniusInnerProductSpace

/-! ### 1. Repaired Full-Block Theorem 4.6 (`k = n ≥ 2`) -/

section FullBlockSubgradComplexity

private lemma abs_add_abs_ge_one_sc {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : 1 ≤ |a| + |b| := by
  have ha2 : |a| ^ 2 ≤ |a| := by
    have hle : |a| ≤ 1 := (sq_le_sq₀ (abs_nonneg a) zero_le_one).mp
      (by rw [sq_abs]; linarith [sq_nonneg b])
    nlinarith [abs_nonneg a]
  have hb2 : |b| ^ 2 ≤ |b| := by
    have hle : |b| ≤ 1 := (sq_le_sq₀ (abs_nonneg b) zero_le_one).mp
      (by rw [sq_abs]; linarith [sq_nonneg a])
    nlinarith [abs_nonneg b]
  rw [sq_abs] at ha2 hb2
  linarith

private lemma orderEmb_self_eq_id_sc {n : ℕ} (B : Fin n ↪o Fin n) (i : Fin n) : B i = i := by
  have him : Finset.univ.image B = (Finset.univ : Finset (Fin n)) :=
    Finset.eq_univ_of_card _
      (by rw [Finset.card_image_of_injective _ B.injective, Finset.card_univ])
  have hlt : Finset.Iio (B i) = (Finset.Iio i).image B := by
    ext x; simp only [Finset.mem_Iio, Finset.mem_image]
    constructor
    · intro hx
      have hx_im : x ∈ Finset.univ.image B := by rw [him]; exact Finset.mem_univ x
      rcases Finset.mem_image.mp hx_im with ⟨j, _, rfl⟩
      exact ⟨j, B.lt_iff_lt.mp hx, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact B.lt_iff_lt.mpr hj
  have hcard := congrArg Finset.card hlt
  rw [Finset.card_image_of_injective _ B.injective, Fin.card_Iio, Fin.card_Iio] at hcard
  exact Fin.ext hcard

private lemma allKBlocks_self_eq_singleton_sc (n : ℕ) (B : Fin n ↪o Fin n) :
    allKBlocks n n = {B} := by
  have hB : ∀ B' : Fin n ↪o Fin n, B' = B := fun B' ↦ by
    ext i; rw [orderEmb_self_eq_id_sc B' i, orderEmb_self_eq_id_sc B i]
  ext B'; simp only [mem_allKBlocks, Finset.mem_singleton, true_iff]; exact hB B'

private lemma gammaConst_self_eq_one_sc (n : ℕ) : gammaConst n n = 1 := by
  rw [gammaConst_def, Nat.choose_self n, Nat.choose_self (n - 2)]
  norm_num

private lemma coe_finset_sum_ereal_sc {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ((∑ i ∈ s, g i : ℝ) : EReal) = ∑ i ∈ s, (g i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma rowSepPenalty_coe_ne_top_sc {n r : ℕ} (hReal : (Fin r → ℝ) → ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) :
    rowSepPenalty (fun z ↦ (hReal z : EReal)) X ≠ ⊤ := by
  rw [rowSepPenalty_def, ← coe_finset_sum_ereal_sc]; exact EReal.coe_ne_top _

private lemma sum_range_sub_succ_sc (g : ℕ → ℝ) (m : ℕ) :
    ∑ t ∈ Finset.range m, (g t - g (t + 1)) = g 0 - g m := by
  induction m with
  | zero => simp
  | succ m ihm => rw [Finset.sum_range_succ, ihm]; ring

/-- **Repaired Theorem 4.6 (`\label{theorem:global:conv:subg}`, `L881–888`) for full-block
`OBCD-Exact` (`k = n ≥ 2`)**: under `SmoothBlockMajorization f gradf H Lf`, local Lipschitz
continuity of `hReal`, bounded subgradients and Lipschitz `gradf` on $\mathrm{St}(n, r)$, and
objective lower bound `F_low`, any `T`-step (`T ≥ 1`) full-block `OBCD-Exact` sequence finds a
step `t < T` with
$$\mathrm{dist}^2(0, \partial_{\mathcal{M}} F(X^{t+1})) \le
  \frac{\phi^2 \cdot (2 (F(X^0) - F_{\mathrm{low}}) / \theta)}{T},$$
and hence finds an $\varepsilon$-critical point in at most $T$ steps whenever
$T \ge \phi^2 \cdot (2 (F(X^0) - F_{\mathrm{low}}) / \theta) / \varepsilon$. -/
theorem obcdExact_fullBlock_riemSubdiff_iteration_bound {n r T : ℕ} (hn : 2 ≤ n) (hT : 1 ≤ T)
    {f : Matrix (Fin n) (Fin r) ℝ → ℝ}
    {gradf : Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin r) ℝ}
    {H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ} {Lf : ℝ}
    (hf : SmoothBlockMajorization f gradf H Lf)
    {hReal : (Fin r → ℝ) → ℝ} (hLip_h : LocallyLipschitz hReal)
    {lf lh θ : ℝ} (hθ : 0 < θ)
    (hlf : ∀ Y ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r), (gradf Y).spectralNorm ≤ lf)
    (hlh : ∀ Y ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r),
      ∀ Hmat ∈ VariationalAnalysis.innerLimitingSubdiff
        (rowSepPenalty (fun z ↦ (hReal z : EReal))) Y, Hmat.spectralNorm ≤ lh)
    (hLip_grad : ∀ X Y, X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) →
      Y ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) → ‖gradf X - gradf Y‖ ≤ Lf * ‖X - Y‖)
    {X : ℕ → Matrix (Fin n) (Fin r) ℝ} {B : ℕ → Fin n ↪o Fin n}
    {Q : ℕ → Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ}
    {V : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hX₀ : X 0 ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (hQ_symm : ∀ t, (Q t).IsSymm)
    (hQ_psd : ∀ t, (Q t - reducedHessian H (X t) (B t).toEmbedding).PosSemidef)
    (hQ_norm : ∀ t, (Q t).spectralNorm ≤ Lf)
    (hV : ∀ t, V t ∈ exactBlockMinSet (gradf (X t)) (fun z ↦ (hReal z : EReal))
      (X t) (B t).toEmbedding (Q t) θ)
    (hX_succ : ∀ t, X (t + 1) = blockUpdate (X t) (B t).toEmbedding (V t))
    {F_low : ℝ}
    (hlow : ∀ t, F_low ≤ (compositeObj f (fun z ↦ (hReal z : EReal)) (X t)).toReal) :
    let hRow : (Fin r → ℝ) → EReal := fun z ↦ (hReal z : EReal)
    (∃ t < T,
      Metric.infDist (0 : Matrix (Fin n) (Fin r) ℝ)
          (riemSubdiff (compositeObj f hRow) (X (t + 1))) ^ 2 ≤
        (phiConst lf lh Lf θ) ^ 2 *
          (2 * ((compositeObj f hRow (X 0)).toReal - F_low) / θ) / T) ∧
    (∀ ε > (0 : ℝ),
      (phiConst lf lh Lf θ) ^ 2 *
          (2 * ((compositeObj f hRow (X 0)).toReal - F_low) / θ) / ε ≤ T →
      ∃ t < T,
        Metric.infDist (0 : Matrix (Fin n) (Fin r) ℝ)
          (riemSubdiff (compositeObj f hRow) (X (t + 1))) ^ 2 ≤ ε) := by
  intro hRow
  have hbot : ∀ z, hRow z ≠ ⊥ := fun z ↦ EReal.coe_ne_bot _
  have hX_mem : ∀ t, X t ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) := fun t ↦ by
    induction t with
    | zero => exact hX₀
    | succ t ih =>
      rw [hX_succ t]
      exact blockUpdate_mem_stiefelMatrixSet ih (B t).toEmbedding
        (mem_exactBlockMinSet_iff.mp (hV t)).1
  have hphi_nn : 0 ≤ phiConst lf lh Lf θ := by
    obtain ⟨H₀, hH₀, _⟩ := exists_kkt_of_mem_exactBlockMinSet_of_locallyLipschitz
      (gradf (X 0)) hLip_h (X 0) (B 0).toEmbedding (hQ_symm 0) θ (hV 0)
    have hlf0 : 0 ≤ lf := (Matrix.spectralNorm_nonneg _).trans (hlf (X 0) (hX_mem 0))
    have hlh0 : 0 ≤ lh := (Matrix.spectralNorm_nonneg _).trans
      (hlh (X 1) (hX_mem 1) H₀ (by rwa [hX_succ 0]))
    have hLf0 : 0 ≤ Lf := hf.Lf_pos.le
    rw [phiConst_def]; linarith
  have hstep_sq : ∀ t : ℕ,
      Metric.infDist (0 : Matrix (Fin n) (Fin r) ℝ)
          (riemSubdiff (compositeObj f hRow) (X (t + 1))) ^ 2 ≤
        (phiConst lf lh Lf θ) ^ 2 * (2 / θ) *
          ((compositeObj f hRow (X t)).toReal - (compositeObj f hRow (X (t + 1))).toReal) := by
    intro t
    obtain ⟨hVt_st, hVt_min⟩ := mem_exactBlockMinSet_iff.mp (hV t)
    obtain ⟨Hnext, hHnext, hkkt⟩ := exists_kkt_of_mem_exactBlockMinSet_of_locallyLipschitz
      (gradf (X t)) hLip_h (X t) (B t).toEmbedding (hQ_symm t) θ (hV t)
    rw [← hX_succ t] at hHnext
    have hnorm_W := norm_blockRiemSubdiffAtOne_le_phiConst (hRow := hRow)
      (lf := lf) (lh := lh) (Lf := Lf) (hX_mem t) (B t).toEmbedding hθ.le
      (hQ_norm t) hVt_st (by rw [← hX_succ t]; exact hHnext)
      (by rw [← hX_succ t]; exact hlf _ (hX_mem (t + 1)))
      (hlh _ (hX_mem (t + 1)) Hnext hHnext)
      (by rw [← hX_succ t]; exact hLip_grad (X t) (X (t + 1)) (hX_mem t) (hX_mem (t + 1))) hkkt
    dsimp only at hnorm_W
    rw [← hX_succ t] at hnorm_W
    have hG_mem : gradf (X (t + 1)) + Hnext ∈
        VariationalAnalysis.innerLimitingSubdiff (compositeObj f hRow) (X (t + 1)) :=
      (mem_innerLimitingSubdiff_compositeObj_iff hf hRow (X (t + 1)) _).mpr
        (by simpa only [add_sub_cancel_left] using hHnext)
    have hrms := infDist_zero_riemSubdiff_le_rms_block_of_mem (gradf := gradf) hn le_rfl hRow
      (hX_mem (t + 1)) hG_mem
    dsimp only at hrms
    rw [add_sub_cancel_left, allKBlocks_self_eq_singleton_sc n (B t), Finset.card_singleton,
      Finset.sum_singleton, Nat.cast_one, inv_one, one_mul,
      Real.sqrt_sq (norm_nonneg _), gammaConst_self_eq_one_sc n, one_mul] at hrms
    have hdist_le : Metric.infDist (0 : Matrix (Fin n) (Fin r) ℝ)
        (riemSubdiff (compositeObj f hRow) (X (t + 1))) ≤ phiConst lf lh Lf θ * ‖V t - 1‖ :=
      hrms.trans hnorm_W.2
    have hsq_le : Metric.infDist (0 : Matrix (Fin n) (Fin r) ℝ)
          (riemSubdiff (compositeObj f hRow) (X (t + 1))) ^ 2 ≤
        (phiConst lf lh Lf θ) ^ 2 * ‖V t - 1‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ Metric.infDist_nonneg hdist_le 2
    have hdec := obcdExact_sufficient_decrease hf hbot (hX_mem t)
      (rowSepPenalty_coe_ne_top_sc hReal (X t)) (B t).toEmbedding (hQ_psd t) hθ.le
      hVt_st (hVt_min Matrix.isOrthonormalCols_one)
    rw [← hX_succ t] at hdec
    have hV_sq : ‖V t - 1‖ ^ 2 ≤
        (2 / θ) * ((compositeObj f hRow (X t)).toReal -
          (compositeObj f hRow (X (t + 1))).toReal) := by
      exact ((le_div_iff₀' (show (0 : ℝ) < θ / 2 by positivity)).mpr hdec.2.2.2).trans_eq
        (by ring)
    exact hsq_le.trans ((mul_le_mul_of_nonneg_left hV_sq (sq_nonneg _)).trans_eq (by ring))
  let g : ℕ → ℝ := fun t ↦
    Metric.infDist (0 : Matrix (Fin n) (Fin r) ℝ)
      (riemSubdiff (compositeObj f hRow) (X (t + 1))) ^ 2
  have hsum : ∑ t ∈ Finset.range T, g t ≤
      (phiConst lf lh Lf θ) ^ 2 * (2 * ((compositeObj f hRow (X 0)).toReal - F_low) / θ) := by
    calc ∑ t ∈ Finset.range T, g t
        ≤ ∑ t ∈ Finset.range T, ((phiConst lf lh Lf θ) ^ 2 * (2 / θ) *
            ((compositeObj f hRow (X t)).toReal - (compositeObj f hRow (X (t + 1))).toReal)) :=
          Finset.sum_le_sum fun t _ ↦ hstep_sq t
      _ = (phiConst lf lh Lf θ) ^ 2 * (2 / θ) *
            ((compositeObj f hRow (X 0)).toReal - (compositeObj f hRow (X T)).toReal) := by
          rw [← Finset.mul_sum, sum_range_sub_succ_sc (fun t ↦ (compositeObj f hRow (X t)).toReal)]
      _ ≤ (phiConst lf lh Lf θ) ^ 2 * (2 / θ) * ((compositeObj f hRow (X 0)).toReal - F_low) :=
          mul_le_mul_of_nonneg_left (by linarith [hlow T]) (by positivity)
      _ = (phiConst lf lh Lf θ) ^ 2 *
            (2 * ((compositeObj f hRow (X 0)).toReal - F_low) / θ) := by ring
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    Finset.exists_min_image (Finset.range T) g (Finset.nonempty_range_iff.mpr (by omega))
  have ht₀_lt : t₀ < T := Finset.mem_range.mp ht₀_mem
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have ht₀_bound : g t₀ ≤
      (phiConst lf lh Lf θ) ^ 2 * (2 * ((compositeObj f hRow (X 0)).toReal - F_low) / θ) / T := by
    have hmul : (T : ℝ) * g t₀ ≤ ∑ t ∈ Finset.range T, g t := by
      have hc : ((Finset.range T).card : ℝ) = (T : ℝ) := by simp
      rw [← hc, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun t ht ↦ ht₀_min t ht
    rw [le_div_iff₀ hT_pos]
    exact (mul_comm (g t₀) (T : ℝ) ▸ hmul).trans hsum
  refine ⟨⟨t₀, ht₀_lt, ht₀_bound⟩, fun ε hε hT_ge ↦ ⟨t₀, ht₀_lt, ht₀_bound.trans ?_⟩⟩
  rw [div_le_iff₀ hT_pos]
  exact ((div_le_iff₀ hε).mp hT_ge).trans_eq (mul_comm _ _)

end FullBlockSubgradComplexity

/-! ### 3. Concrete Non-Vacuity Witness on `St(2, 1)` -/

section NonVacuity

private lemma continuous_obcdExactEReal_toReal_sc
    (gradfX : Matrix (Fin 2) (Fin 1) ℝ) (X : Matrix (Fin 2) (Fin 1) ℝ)
    (B : Fin 2 ↪ Fin 2) (Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) (θ : ℝ) :
    Continuous (fun V : Matrix (Fin 2) (Fin 2) ℝ ↦
      (obcdExactERealObj gradfX (fun z : Fin 1 → ℝ ↦ ((10 * |z 0| : ℝ) : EReal))
        X B Q θ V).toReal) := by
  let hRow : (Fin 1 → ℝ) → EReal := fun z ↦ ((10 * |z 0| : ℝ) : EReal)
  have heq : (fun V ↦ (obcdExactERealObj gradfX hRow X B Q θ V).toReal) =
      fun V : Matrix (Fin 2) (Fin 2) ℝ ↦
        (∑ i : Fin 2, 10 * |(V * ((blockIndMat B)ᵀ * X)) i 0|) +
          ((1 / 2 : ℝ) * weightedNormSq (Q + θ • 1) (V - 1) +
            ⟪V - 1, (blockIndMat B)ᵀ * (gradfX * Xᵀ) * blockIndMat B⟫_ℝ) := by
    ext V
    rw [obcdExactERealObj_def, rowSepPenalty_def, ← coe_finset_sum_ereal_sc, ← EReal.coe_add,
      EReal.toReal_coe]
  rw [heq]
  have hpen : Continuous (fun V : Matrix (Fin 2) (Fin 2) ℝ ↦
      ∑ i : Fin 2, 10 * |(V * ((blockIndMat B)ᵀ * X)) i 0|) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul ((Continuous.matrix_elem (continuous_id.matrix_mul continuous_const)
        i 0).abs)
  have hquad : Continuous (fun V : Matrix (Fin 2) (Fin 2) ℝ ↦
      weightedNormSq (Q + θ • 1) (V - 1)) := by
    have heq_q : (fun V : Matrix (Fin 2) (Fin 2) ℝ ↦ weightedNormSq (Q + θ • 1) (V - 1)) =
        fun V ↦ ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2,
          (V p.2 p.1 - (1 : Matrix (Fin 2) (Fin 2) ℝ) p.2 p.1) *
            ((Q + θ • 1) p q * (V q.2 q.1 - (1 : Matrix (Fin 2) (Fin 2) ℝ) q.2 q.1)) := by
      ext V
      rw [weightedNormSq_def, dotProduct]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ rfl
    rw [heq_q]
    refine continuous_finsetSum Finset.univ fun p _ ↦
      continuous_finsetSum Finset.univ fun q _ ↦ ?_
    exact ((Continuous.matrix_elem continuous_id p.2 p.1).sub continuous_const).mul
      (continuous_const.mul
        ((Continuous.matrix_elem continuous_id q.2 q.1).sub continuous_const))
  have hlin : Continuous (fun V : Matrix (Fin 2) (Fin 2) ℝ ↦
      ⟪V - 1, (blockIndMat B)ᵀ * (gradfX * Xᵀ) * blockIndMat B⟫_ℝ) := by
    have heq_l : (fun V : Matrix (Fin 2) (Fin 2) ℝ ↦
        ⟪V - 1, (blockIndMat B)ᵀ * (gradfX * Xᵀ) * blockIndMat B⟫_ℝ) =
        fun V ↦ Matrix.frobeniusInnerCLM
          ((blockIndMat B)ᵀ * (gradfX * Xᵀ) * blockIndMat B) (V - 1) := by
      ext V; rw [Matrix.frobeniusInnerCLM_apply, real_inner_comm]
    rw [heq_l]
    exact (Matrix.frobeniusInnerCLM _).continuous.comp (continuous_id.sub continuous_const)
  exact hpen.add ((continuous_const.mul hquad).add hlin)

/-- **Concrete Non-Vacuity Witness on $\mathrm{St}(2, 1)$**: instantiates
`obcdExact_fullBlock_riemSubdiff_iteration_bound` for $n = k = 2$, $r = 1$, $f = 0$,
$h'(z) = 10|z_0|$, $X^0 = [3/5, 4/5]^\top$, $Q^t = 0$, and $\theta = 1$, verifying nontrivial
first-step movement $X^1 \neq X^0$, strict descent $F(X^1) < F(X^0)$, and the global
$\mathcal{O}(\varepsilon^{-1})$ Riemannian subgradient complexity bound for every $T \ge 1$. -/
theorem nonvacuity_fullBlock_riemSubdiff_iteration_bound :
    ∃ (f : Matrix (Fin 2) (Fin 1) ℝ → ℝ)
      (gradf : Matrix (Fin 2) (Fin 1) ℝ → Matrix (Fin 2) (Fin 1) ℝ)
      (H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ) (Lf : ℝ)
      (hReal : (Fin 1 → ℝ) → ℝ)
      (X : ℕ → Matrix (Fin 2) (Fin 1) ℝ) (B : ℕ → Fin 2 ↪o Fin 2)
      (Q : ℕ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
      (V : ℕ → Matrix (Fin 2) (Fin 2) ℝ),
      let hRow : (Fin 1 → ℝ) → EReal := fun z ↦ (hReal z : EReal)
      f = 0 ∧ gradf = 0 ∧ H = 0 ∧ Lf = 1 ∧ hReal = (fun z ↦ 10 * |z 0|) ∧
      SmoothBlockMajorization f gradf H Lf ∧
      (∀ t, X t ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1)) ∧
      (∀ t, V t ∈ exactBlockMinSet (gradf (X t)) hRow (X t) (B t).toEmbedding (Q t) 1) ∧
      (∀ t, X (t + 1) = blockUpdate (X t) (B t).toEmbedding (V t)) ∧
      X 1 ≠ X 0 ∧
      (compositeObj f hRow (X 1)).toReal < (compositeObj f hRow (X 0)).toReal ∧
      ∀ T ≥ 1,
        (∃ t < T,
          Metric.infDist (0 : Matrix (Fin 2) (Fin 1) ℝ)
              (riemSubdiff (compositeObj f hRow) (X (t + 1))) ^ 2 ≤
            (phiConst 0 20 1 1) ^ 2 *
              (2 * ((compositeObj f hRow (X 0)).toReal - 10) / 1) / T) ∧
        (∀ ε > (0 : ℝ),
          (phiConst 0 20 1 1) ^ 2 *
              (2 * ((compositeObj f hRow (X 0)).toReal - 10) / 1) / ε ≤ T →
          ∃ t < T,
            Metric.infDist (0 : Matrix (Fin 2) (Fin 1) ℝ)
              (riemSubdiff (compositeObj f hRow) (X (t + 1))) ^ 2 ≤ ε) := by
  let f : Matrix (Fin 2) (Fin 1) ℝ → ℝ := 0
  let gradf : Matrix (Fin 2) (Fin 1) ℝ → Matrix (Fin 2) (Fin 1) ℝ := 0
  let H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ := 0
  let Lf : ℝ := 1
  let hReal : (Fin 1 → ℝ) → ℝ := fun z ↦ 10 * |z 0|
  let hRow : (Fin 1 → ℝ) → EReal := fun z ↦ (hReal z : EReal)
  have hRow_eq : hRow = l1RowPenalty 10 := by ext z; simp [hRow, hReal, l1RowPenalty_def]
  have hf : SmoothBlockMajorization f gradf H Lf :=
    { contDiff := contDiff_const, continuous_gradf := continuous_const
      hasFDerivAt := fun X ↦ by
        have h0 : Matrix.frobeniusInnerCLM (gradf X) = 0 := by ext Δ; simp [gradf]
        rw [h0]; exact hasFDerivAt_const (0 : ℝ) X
      symm := Matrix.isSymm_zero, posSemidef := Matrix.PosSemidef.zero, Lf_pos := one_pos
      spectralNorm_le := by simp [H, Lf]
      block_majorize := fun _ _ _ _ ↦ by simp [f, gradf, H, weightedNormSq_def] }
  have hLip_h : LocallyLipschitz hReal := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨10, by norm_num⟩) fun z₁ z₂ ↦ ?_).locallyLipschitz
    rw [Real.dist_eq, show hReal z₁ - hReal z₂ = 10 * (|z₁ 0| - |z₂ 0|) by dsimp [hReal]; ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    have h0 : |z₁ 0 - z₂ 0| ≤ dist z₁ z₂ := by
      rw [dist_eq_norm]
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (z₁ - z₂) 0
    exact mul_le_mul_of_nonneg_left ((abs_abs_sub_abs_le_abs_sub _ _).trans h0) (by norm_num)
  have hlf : ∀ Y ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1), (gradf Y).spectralNorm ≤ 0 :=
    fun _ _ ↦ by simp [gradf]
  have hlh : ∀ Y ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1),
      ∀ Hmat ∈ VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow) Y,
        Hmat.spectralNorm ≤ 20 := fun Y _ Hmat hH ↦ by
    rw [hRow_eq, innerLimitingSubdiff_rowSepPenalty_eq_frechet (lowerSemicontinuous_l1RowPenalty 10)
        (l1RowPenalty_ne_bot 10)
        (rowInnerLimitingSubdiff_l1RowPenalty_subset_frechet (by norm_num)) Y,
      mem_innerFrechetSubdiff_rowSepPenalty_iff (l1RowPenalty_ne_bot 10)] at hH
    have hentry : ∀ i : Fin 2, (Hmat i 0) ^ 2 ≤ 121 := fun i ↦ by
      obtain ⟨δ, _, hδ⟩ := (VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.mp
        (mem_rowInnerFrechetSubdiff_iff.mp (hH i))).2.2 (1 / 2) (by positivity)
      have hbd : ∀ s : ℝ, |s| = δ / 2 → Hmat i 0 * s ≤ (21 / 2 : ℝ) * (δ / 2) := fun s hs ↦ by
        let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (Y i) + PiLp.single 2 0 s
        have hyn : ‖y - WithLp.toLp 2 (Y i)‖ = δ / 2 := by simp [y, PiLp.norm_single, hs]
        have hstep := hδ y (by linarith); rw [hyn] at hstep
        simp only [l1RowPenalty_def, Fin.sum_univ_one, EReal.toReal_coe,
          EReal.coe_le_coe_iff, y, add_sub_cancel_left, PiLp.inner_apply, PiLp.single_apply,
          ↓reduceIte, PiLp.add_apply, RCLike.inner_apply, conj_trivial] at hstep
        have := abs_add_le (Y i 0) s; rw [hs] at this; nlinarith
      have h1 := hbd (δ / 2) (abs_of_pos (by positivity))
      have h2 := hbd (-(δ / 2)) (by rw [abs_neg, abs_of_pos (by positivity)])
      nlinarith [show Hmat i 0 ≤ 21 / 2 by nlinarith, show -(21 / 2 : ℝ) ≤ Hmat i 0 by nlinarith]
    refine (Matrix.spectralNorm_le_frobenius_norm Hmat).trans
      ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_)
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp_rw [← sq, Fin.sum_univ_two, Fin.sum_univ_one]
    linarith [hentry 0, hentry 1]
  have hLip_grad : ∀ X₁ Y₁, X₁ ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) →
      Y₁ ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) →
      ‖gradf X₁ - gradf Y₁‖ ≤ Lf * ‖X₁ - Y₁‖ := fun X₁ Y₁ _ _ ↦ by
    simp only [gradf, Pi.zero_apply, sub_self, norm_zero]
    exact mul_nonneg zero_le_one (norm_nonneg _)
  let B₀ : Fin 2 ↪o Fin 2 := RelEmbedding.refl (· ≤ ·)
  let B : ℕ → Fin 2 ↪o Fin 2 := fun _ ↦ B₀
  have hB_one : blockIndMat B₀.toEmbedding = 1 := by
    ext i j
    rw [blockIndMat_apply, RelEmbedding.coe_toEmbedding, orderEmb_self_eq_id_sc B₀ j,
      Matrix.one_apply]
    exact if_congr eq_comm rfl rfl
  have hex_min : ∀ Z : Matrix (Fin 2) (Fin 1) ℝ,
      (exactBlockMinSet (gradf Z) hRow Z B₀.toEmbedding 0 1).Nonempty := fun Z ↦ by
    let g : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun W ↦
      (obcdExactERealObj (gradf Z) hRow Z B₀.toEmbedding 0 1 W).toReal
    have hg_cont : Continuous g :=
      continuous_obcdExactEReal_toReal_sc (gradf Z) Z B₀.toEmbedding 0 1
    obtain ⟨W₀, hW₀_st, hW₀_min⟩ :=
      (Matrix.isCompact_stiefelMatrixSet (Fin 2) (Fin 2)).exists_isMinOn
        ⟨1, Matrix.isOrthonormalCols_one⟩ hg_cont.continuousOn
    refine ⟨W₀, mem_exactBlockMinSet_iff.mpr ⟨hW₀_st, fun W hW ↦ ?_⟩⟩
    change obcdExactERealObj (gradf Z) hRow Z B₀.toEmbedding 0 1 W₀ ≤
      obcdExactERealObj (gradf Z) hRow Z B₀.toEmbedding 0 1 W
    have hcoe : ∀ U, obcdExactERealObj (gradf Z) hRow Z B₀.toEmbedding 0 1 U = (g U : EReal) :=
      fun U ↦ by
      obtain ⟨r, hr⟩ : ∃ r : ℝ, obcdExactERealObj (gradf Z) hRow Z B₀.toEmbedding 0 1 U =
          (r : EReal) :=
        ⟨_, by rw [obcdExactERealObj_def, rowSepPenalty_def, ← coe_finset_sum_ereal_sc,
          ← EReal.coe_add]⟩
      dsimp only [g]; rw [hr, EReal.toReal_coe]
    rw [hcoe W₀, hcoe W, EReal.coe_le_coe_iff]; exact hW₀_min hW
  let stepV : Matrix (Fin 2) (Fin 1) ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun Z ↦ Classical.choose (hex_min Z)
  let X₀ : Matrix (Fin 2) (Fin 1) ℝ := !![(3 / 5 : ℝ); (4 / 5 : ℝ)]
  let X : ℕ → Matrix (Fin 2) (Fin 1) ℝ :=
    Nat.rec X₀ fun _ Z ↦ blockUpdate Z B₀.toEmbedding (stepV Z)
  let Q : ℕ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := fun _ ↦ 0
  let V : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ stepV (X t)
  have hX₀_mem : X 0 ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j; simp [X, X₀, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hV : ∀ t, V t ∈ exactBlockMinSet (gradf (X t)) hRow (X t) (B t).toEmbedding (Q t) 1 :=
    fun t ↦ Classical.choose_spec (hex_min (X t))
  have hX_succ : ∀ t, X (t + 1) = blockUpdate (X t) (B t).toEmbedding (V t) := fun _ ↦ rfl
  have hX_mem : ∀ t, X t ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := fun t ↦ by
    induction t with
    | zero => exact hX₀_mem
    | succ t ih =>
      rw [hX_succ t]
      exact blockUpdate_mem_stiefelMatrixSet ih (B t).toEmbedding
        (mem_exactBlockMinSet_iff.mp (hV t)).1
  have hQ_symm : ∀ t, (Q t).IsSymm := fun _ ↦ Matrix.isSymm_zero
  have hQ_psd : ∀ t, (Q t - reducedHessian H (X t) (B t).toEmbedding).PosSemidef := fun t ↦ by
    simp [Q, H, reducedHessian_def, Matrix.PosSemidef.zero]
  have hQ_norm : ∀ t, (Q t).spectralNorm ≤ Lf := fun _ ↦ by simp [Q, Lf]
  have hlow : ∀ t, (10 : ℝ) ≤ (compositeObj f hRow (X t)).toReal := fun t ↦ by
    have hXtX := Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp (hX_mem t))
    have hsum1 : (X t 0 0) ^ 2 + (X t 1 0) ^ 2 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using congr_fun (congr_fun hXtX 0) 0
    have hl1 : 1 ≤ |X t 0 0| + |X t 1 0| := abs_add_abs_ge_one_sc hsum1
    rw [compositeObj_def, rowSepPenalty_def, ← coe_finset_sum_ereal_sc, ← EReal.coe_add,
      EReal.toReal_coe]
    simp only [f, Pi.zero_apply, zero_add, hReal, Fin.sum_univ_two]
    linarith
  let V_rot : Matrix (Fin 2) (Fin 2) ℝ := !![(4 / 5 : ℝ), (-3 / 5 : ℝ); (3 / 5 : ℝ), (4 / 5 : ℝ)]
  have hV_rot_st : V_rot ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V_rot, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hobj_rot : obcdExactERealObj (gradf (X 0)) hRow (X 0) (B 0).toEmbedding (Q 0) 1 V_rot =
      ((52 / 5 : ℝ) : EReal) := by
    have hpen_rot : rowSepPenalty hRow (V_rot * ((blockIndMat (B 0).toEmbedding)ᵀ * X 0)) =
        (10 : EReal) := by
      rw [show (B 0).toEmbedding = B₀.toEmbedding from rfl, hB_one, Matrix.transpose_one,
        Matrix.one_mul, rowSepPenalty_def, Fin.sum_univ_two]
      have hprod : V_rot * X 0 = !![(0 : ℝ); 1] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [V_rot, X, X₀, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
      rw [hprod]
      simp [hRow, hReal]
      norm_cast
    have hnorm_rot : ‖V_rot - 1‖ ^ 2 = 4 / 5 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two]
      simp [V_rot]; norm_num
    rw [obcdExactERealObj_def, hpen_rot]
    simp only [Q, gradf, Pi.zero_apply, Matrix.zero_mul, Matrix.mul_zero, inner_zero_right,
      zero_add, one_smul, weightedNormSq_one, hnorm_rot]
    rw [show (10 : EReal) = ((10 : ℝ) : EReal) by norm_cast, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    norm_num
  have hX1_ne : X 1 ≠ X 0 := by
    intro heq
    have hmin_rot : obcdExactERealObj (gradf (X 0)) hRow (X 0) (B 0).toEmbedding (Q 0) 1 (V 0) ≤
        obcdExactERealObj (gradf (X 0)) hRow (X 0) (B 0).toEmbedding (Q 0) 1 V_rot :=
      (mem_exactBlockMinSet_iff.mp (hV 0)).2 hV_rot_st
    rw [hobj_rot] at hmin_rot
    have hV0_mul : V 0 * ((blockIndMat (B 0).toEmbedding)ᵀ * X 0) = X 0 := by
      have h1 : X 1 = blockUpdate (X 0) (B 0).toEmbedding (V 0) := hX_succ 0
      rw [heq, blockUpdate_def, show (B 0).toEmbedding = B₀.toEmbedding from rfl, hB_one,
        Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
        add_sub_cancel] at h1
      rw [show (B 0).toEmbedding = B₀.toEmbedding from rfl, hB_one, Matrix.transpose_one,
        Matrix.one_mul]
      exact h1.symm
    have hpen_0 : rowSepPenalty hRow (V 0 * ((blockIndMat (B 0).toEmbedding)ᵀ * X 0)) =
        (14 : EReal) := by
      rw [hV0_mul, rowSepPenalty_def, Fin.sum_univ_two]
      dsimp only [hRow, hReal]
      rw [← EReal.coe_add, show (14 : EReal) = ((14 : ℝ) : EReal) by norm_cast,
        EReal.coe_eq_coe_iff]
      simp [X, X₀]; norm_num
    have hge14 : (14 : EReal) ≤
        obcdExactERealObj (gradf (X 0)) hRow (X 0) (B 0).toEmbedding (Q 0) 1 (V 0) := by
      rw [obcdExactERealObj_def, hpen_0]
      simp only [Q, gradf, Pi.zero_apply, Matrix.zero_mul, Matrix.mul_zero, inner_zero_right,
        zero_add, one_smul, weightedNormSq_one]
      rw [show (14 : EReal) = ((14 : ℝ) : EReal) by norm_cast, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      linarith [sq_nonneg ‖V 0 - 1‖]
    have hlt := hge14.trans hmin_rot
    rw [show (14 : EReal) = ((14 : ℝ) : EReal) by norm_cast, EReal.coe_le_coe_iff] at hlt
    norm_num at hlt
  have hdec0 : (compositeObj f hRow (X 1)).toReal < (compositeObj f hRow (X 0)).toReal := by
    have hV0_ne1 : V 0 ≠ 1 := fun h1 ↦ hX1_ne ((hX_succ 0).trans (by rw [h1, blockUpdate_one]))
    have hnorm_pos : 0 < ‖V 0 - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hV0_ne1)
    obtain ⟨hV0_st, hV0_min⟩ := mem_exactBlockMinSet_iff.mp (hV 0)
    have hbot : ∀ z, hRow z ≠ ⊥ := fun z ↦ EReal.coe_ne_bot _
    have hdec := obcdExact_sufficient_decrease hf hbot (hX_mem 0)
      (rowSepPenalty_coe_ne_top_sc hReal (X 0)) (B 0).toEmbedding (hQ_psd 0) zero_le_one hV0_st
      (hV0_min Matrix.isOrthonormalCols_one)
    rw [← hX_succ 0] at hdec
    have hpos : 0 < ((1 : ℝ) / 2) * ‖V 0 - 1‖ ^ 2 := by positivity
    linarith [hdec.2.2.2]
  refine ⟨f, gradf, H, Lf, hReal, X, B, Q, V, rfl, rfl, rfl, rfl, rfl, hf, hX_mem, hV,
    hX_succ, hX1_ne, hdec0, fun T hT ↦ ?_⟩
  exact obcdExact_fullBlock_riemSubdiff_iteration_bound (by norm_num) hT hf hLip_h one_pos
    hlf hlh hLip_grad hX₀_mem hQ_symm hQ_psd hQ_norm hV hX_succ hlow

end NonVacuity

end Papers.arxiv_2304_03641
