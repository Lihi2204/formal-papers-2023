module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "A Block Coordinate Descent
   Method for Nonsmooth Composite Optimization under Orthogonality Constraints",
   arXiv:2304.03641v4, https://arxiv.org/abs/2304.03641. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03641.KLFiniteLength

import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Full-Block KL Finite-Length Convergence (Theorem 4.7)

This module formalizes the repaired full-block ($k = n \ge 2$) finite-length convergence analysis
of Theorem 4.7 (`\label{theorem:conv:KL}`, Section 4.2 `L947–960` and Appendix F.4
`\ref{app:theorem:conv:KL}` `L3669–3746`) of Ganzhao Yuan, *"A Block Coordinate Descent Method for
Nonsmooth Composite Optimization under Orthogonality Constraints"* (`arXiv:2304.03641v4`,
`iclr2026_conference.tex`), for full-block `OBCD-Exact`.

Together with `counterexample_kl_subg_bridge` (which proves the claimed subgradient-to-step bridge
fails when $k < n$) in `Papers.«arxiv-2304.03641».KLFiniteLength` and the convergence-rate theorems
in `Papers.«arxiv-2304.03641».KLRates`, this completes Theorem 4.7 (`\label{theorem:conv:KL}`) and
Theorem 4.8 (`\label{theorem:conv:KL:KL}`).

## Main declarations

* `obcd_kl_finite_length_fullBlock_of_satisfiesSubdiffKLOn`: conditional finite-length bound from a
  uniform Kurdyka–Łojasiewicz neighborhood `(U, F_bar, η, ψ)` entered at step `t₀ + 1`.
* `obcd_kl_finite_length_fullBlock`: global finite-length convergence, summability of iterates,
  Cauchy convergence on $\mathrm{St}(n, r)$, and convergence to a Stiefel critical point for any
  full-block `OBCD-Exact` sequence under `VariationalAnalysis.IsSubdiffKLFun`.
* `obcd_kl_finite_length_fullBlock_semialgebraic`: specialization to matrix-semialgebraic
  objectives `IsMatrixSemialgebraicEReal (stiefelCompositeObj f hRow)`.

## Source correspondence

Corresponds to `iclr2026_conference.tex` (`arXiv:2304.03641v4`):
* Theorem 4.7 (`\label{theorem:conv:KL}`, `L947–960`, Appendix F.4 `\ref{app:theorem:conv:KL}`
  `L3669–3746`) -> `obcd_kl_finite_length_fullBlock_of_satisfiesSubdiffKLOn`,
  `obcd_kl_finite_length_fullBlock`, `obcd_kl_finite_length_fullBlock_semialgebraic` (for
  $k = n \ge 2$; see `counterexample_kl_subg_bridge` in `KLFiniteLength.lean` for $k < n$).
-/

public section

open Filter
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Topology Kronecker NNReal Pointwise

namespace Papers.arxiv_2304_03641

attribute [local instance] Matrix.frobeniusInnerProductSpace

/-! ### 1. Full-Block Combinatorial and Norm Helpers -/

section FullBlockHelpers

private lemma orderEmb_self_eq_id {n : ℕ} (B : Fin n ↪o Fin n) (i : Fin n) : B i = i := by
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

private lemma allKBlocks_self_eq_singleton (n : ℕ) (B : Fin n ↪o Fin n) :
    allKBlocks n n = {B} := by
  have hB : ∀ B' : Fin n ↪o Fin n, B' = B := fun B' ↦ by
    ext i; rw [orderEmb_self_eq_id B' i, orderEmb_self_eq_id B i]
  ext B'; simp only [mem_allKBlocks, Finset.mem_singleton, true_iff]; exact hB B'

private lemma blockIndMat_orderEmb_self_eq_one {n : ℕ} (B : Fin n ↪o Fin n) :
    blockIndMat B.toEmbedding = 1 := by
  ext i j
  rw [blockIndMat_apply, RelEmbedding.coe_toEmbedding, orderEmb_self_eq_id B j, Matrix.one_apply]
  exact if_congr eq_comm rfl rfl

private lemma gammaConst_self_eq_one (n : ℕ) : gammaConst n n = 1 := by
  rw [gammaConst_def, Nat.choose_self n, Nat.choose_self (n - 2)]
  norm_num

private lemma frobenius_norm_le_spectralNorm_mul_sqrt {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) :
    ‖A‖ ≤ A.spectralNorm * Real.sqrt p := by
  conv_lhs => rw [← Matrix.mul_one A]
  refine (Matrix.frobenius_norm_mul_le_spectralNorm_mul A 1).trans ?_
  have h1 : ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ = Real.sqrt p := by
    simpa [Fintype.card_fin] using
      Matrix.frobenius_norm_of_mem_stiefelMatrixSet (Matrix.isOrthonormalCols_one (n := Fin p))
  rw [h1]

private lemma coe_finset_sum_ereal_fb {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ((∑ i ∈ s, g i : ℝ) : EReal) = ∑ i ∈ s, (g i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma compositeObj_toReal_eq {n r : ℕ} (f : Matrix (Fin n) (Fin r) ℝ → ℝ)
    (hReal : (Fin r → ℝ) → ℝ) (X : Matrix (Fin n) (Fin r) ℝ) :
    (compositeObj f (fun z ↦ (hReal z : EReal)) X).toReal = f X + ∑ i : Fin n, hReal (X i) := by
  rw [compositeObj_def, rowSepPenalty_def, ← coe_finset_sum_ereal_fb, ← EReal.coe_add,
    EReal.toReal_coe]

private lemma rowSepPenalty_coe_ne_top {n r : ℕ} (hReal : (Fin r → ℝ) → ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) :
    rowSepPenalty (fun z ↦ (hReal z : EReal)) X ≠ ⊤ := by
  rw [rowSepPenalty_def, ← coe_finset_sum_ereal_fb]; exact EReal.coe_ne_top _

private lemma stiefelCompositeObj_eq_coe_of_mem {n r : ℕ}
    (f : Matrix (Fin n) (Fin r) ℝ → ℝ) (hReal : (Fin r → ℝ) → ℝ)
    {X : Matrix (Fin n) (Fin r) ℝ} (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) :
    stiefelCompositeObj f (fun z ↦ (hReal z : EReal)) X =
      ((f X + ∑ i : Fin n, hReal (X i) : ℝ) : EReal) := by
  rw [stiefelCompositeObj_of_mem _ _ hX, compositeObj_def, rowSepPenalty_def,
    ← coe_finset_sum_ereal_fb, ← EReal.coe_add]

private lemma nonempty_limitingSubdiff_of_inner_fb {n r : ℕ}
    (Φ : Matrix (Fin n) (Fin r) ℝ → EReal) (X : Matrix (Fin n) (Fin r) ℝ)
    (hne : (VariationalAnalysis.innerLimitingSubdiff Φ X).Nonempty) :
    (VariationalAnalysis.limitingSubdiff Φ X).Nonempty := by
  obtain ⟨G, hG⟩ := hne
  let e := euclMatLIE n r
  let eCLE := e.toContinuousLinearEquiv
  have hG' : e.symm G ∈ VariationalAnalysis.innerLimitingSubdiff (Φ ∘ e) (e.symm X) :=
    (innerLimitingSubdiff_comp_euclMatLIE_iff Φ X G).mp hG
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff] at hG'
  let ψ : Matrix (Fin n) (Fin r) ℝ →L[ℝ] ℝ :=
    (innerSL ℝ (e.symm G)).comp eCLE.symm.toContinuousLinearMap
  have hcomp : ψ.comp eCLE.toContinuousLinearMap = innerSL ℝ (e.symm G) := by
    ext u; change innerSL ℝ (e.symm G) (e.symm (e u)) = ⟪e.symm G, u⟫_ℝ
    rw [e.symm_apply_apply]; rfl
  have hmem := (VariationalAnalysis.mem_limitingSubdiff_comp_continuousLinearEquiv eCLE).mp
    (show ψ.comp eCLE.toContinuousLinearMap ∈
      VariationalAnalysis.limitingSubdiff (Φ ∘ eCLE) (eCLE.symm X) by rw [hcomp]; exact hG')
  rw [eCLE.apply_symm_apply] at hmem
  exact ⟨ψ, hmem⟩

private lemma continuous_innerSL_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Continuous (innerSL ℝ : E → E →L[ℝ] ℝ) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy ↦ ?_⟩
  rw [dist_eq_norm, ← map_sub]
  refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (y - x)) fun v ↦ ?_).trans_lt ?_
  · rw [innerSL_apply_apply]; exact abs_real_inner_le_norm (y - x) v
  · rwa [← dist_eq_norm]

private lemma continuous_compositeObj_toReal {n r : ℕ}
    {f : Matrix (Fin n) (Fin r) ℝ → ℝ} (hf_cont : Continuous f)
    {hReal : (Fin r → ℝ) → ℝ} (hLip_h : LocallyLipschitz hReal) :
    Continuous (fun X : Matrix (Fin n) (Fin r) ℝ ↦
      (compositeObj f (fun z ↦ (hReal z : EReal)) X).toReal) := by
  have heq : (fun X : Matrix (Fin n) (Fin r) ℝ ↦
      (compositeObj f (fun z ↦ (hReal z : EReal)) X).toReal) =
      fun X ↦ f X + ∑ i : Fin n, hReal (X i) := funext fun X ↦ compositeObj_toReal_eq f hReal X
  rw [heq]
  exact hf_cont.add (continuous_finsetSum Finset.univ fun i _ ↦
    hLip_h.continuous.comp (continuous_apply i))

private lemma sum_Ico_add_left_eq_sum_range (g : ℕ → ℝ) (a m : ℕ) :
    ∑ i ∈ Finset.Ico a (m + a), g i = ∑ s ∈ Finset.range m, g (s + a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.succ_add, Finset.sum_Ico_succ_top (by omega)]

private lemma sum_range_sub_succ_fb (g : ℕ → ℝ) (a k : ℕ) :
    ∑ s ∈ Finset.range k, (g (s + a) - g (s + a + 1)) = g a - g (k + a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_add]
    ring

private lemma sum_Ico_sub_succ_fb (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (g i - g (i + 1)) = g a - g b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [add_comm a k, sum_Ico_add_left_eq_sum_range]
  exact sum_range_sub_succ_fb g a k

end FullBlockHelpers

/-! ### 2. Conditional Full-Block KL Finite-Length Bound -/

section ConditionalFullBlockKL

private lemma step_kl_ineq_fullBlock {n r : ℕ} (hn : 2 ≤ n)
    {f : Matrix (Fin n) (Fin r) ℝ → ℝ}
    {gradf : Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin r) ℝ}
    {H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ} {Lf : ℝ}
    (hf : SmoothBlockMajorization f gradf H Lf)
    {hReal : (Fin r → ℝ) → ℝ} (hLip_h : LocallyLipschitz hReal)
    (hreg : ∀ Y ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r),
      VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty (fun z ↦ (hReal z : EReal))) Y ⊆
        VariationalAnalysis.innerFrechetSubdiff (rowSepPenalty (fun z ↦ (hReal z : EReal))) Y)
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
    (hX_mem : ∀ t, X t ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (hQ_symm : ∀ t, (Q t).IsSymm)
    (hQ_psd : ∀ t, (Q t - reducedHessian H (X t) (B t).toEmbedding).PosSemidef)
    (hQ_norm : ∀ t, (Q t).spectralNorm ≤ Lf)
    (hV : ∀ t, V t ∈ exactBlockMinSet (gradf (X t)) (fun z ↦ (hReal z : EReal))
      (X t) (B t).toEmbedding (Q t) θ)
    (hX_succ : ∀ t, X (t + 1) = blockUpdate (X t) (B t).toEmbedding (V t))
    {U : Set (Matrix (Fin n) (Fin r) ℝ)} {F_bar η : ℝ} {ψ : ℝ → ℝ}
    (hKL : VariationalAnalysis.SatisfiesSubdiffKLOn
      (stiefelCompositeObj f (fun z ↦ (hReal z : EReal))) U F_bar η ψ)
    {i : ℕ} (hi_pos : 1 ≤ i) (hiU : X i ∈ U)
    (hlow_i : F_bar ≤ (compositeObj f (fun z ↦ (hReal z : EReal)) (X i)).toReal)
    (hlow_next : F_bar ≤ (compositeObj f (fun z ↦ (hReal z : EReal)) (X (i + 1))).toReal)
    (hlt_i : (compositeObj f (fun z ↦ (hReal z : EReal)) (X i)).toReal < F_bar + η) :
    2 * ‖V i - 1‖ ≤ ‖V (i - 1) - 1‖ +
      (2 * gammaConst n n * phiConst lf lh Lf θ / θ) *
        (ψ ((compositeObj f (fun z ↦ (hReal z : EReal)) (X i)).toReal - F_bar) -
          ψ ((compositeObj f (fun z ↦ (hReal z : EReal)) (X (i + 1))).toReal - F_bar)) := by
  let hRow : (Fin r → ℝ) → EReal := fun z ↦ (hReal z : EReal)
  have hbot : ∀ z, hRow z ≠ ⊥ := fun z ↦ EReal.coe_ne_bot _
  set r_i : ℝ := (compositeObj f hRow (X i)).toReal - F_bar
  set r_next : ℝ := (compositeObj f hRow (X (i + 1))).toReal - F_bar
  have hdesc : (θ / 2 : ℝ) * ‖V i - 1‖ ^ 2 ≤ r_i - r_next := by
    obtain ⟨hVi_st, hVi_min⟩ := mem_exactBlockMinSet_iff.mp (hV i)
    have hdec := obcdExact_sufficient_decrease hf hbot (hX_mem i)
      (rowSepPenalty_coe_ne_top hReal (X i)) (B i).toEmbedding (hQ_psd i) hθ.le
      hVi_st (hVi_min Matrix.isOrthonormalCols_one)
    rw [← hX_succ i] at hdec
    linarith [hdec.2.2.2]
  have hr_next_nn : 0 ≤ r_next := sub_nonneg.mpr hlow_next
  have hr_le : r_next ≤ r_i := by
    have hnn : 0 ≤ (θ / 2 : ℝ) * ‖V i - 1‖ ^ 2 := by positivity
    linarith
  have hr_lt_eta : r_i < η := sub_lt_iff_lt_add'.mpr hlt_i
  have hgamma : gammaConst n n = 1 := gammaConst_self_eq_one n
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  simp only [Nat.succ_sub_succ_eq_sub, tsub_zero]
  have hphi_nn : 0 ≤ phiConst lf lh Lf θ := by
    obtain ⟨H₀, _, _⟩ := exists_kkt_of_mem_exactBlockMinSet_of_locallyLipschitz
      (gradf (X 0)) hLip_h (X 0) (B 0).toEmbedding (hQ_symm 0) θ (hV 0)
    have hlf0 : 0 ≤ lf := (Matrix.spectralNorm_nonneg _).trans (hlf (X 0) (hX_mem 0))
    have hlh0 : 0 ≤ lh := (Matrix.spectralNorm_nonneg _).trans
      (hlh (X 1) (hX_mem 1) H₀ (by rwa [hX_succ 0]))
    have hLf0 : 0 ≤ Lf := hf.Lf_pos.le
    rw [phiConst_def]; linarith
  rcases eq_or_lt_of_le (sub_nonneg.mpr hlow_i) with hr_zero | hr_pos
  · have hsi_zero : ‖V (m + 1) - 1‖ = 0 := by
      have hsq : (θ / 2 : ℝ) * ‖V (m + 1) - 1‖ ^ 2 ≤ 0 := by
        have hr_next0 : r_next = 0 := le_antisymm (hr_le.trans hr_zero.symm.le) hr_next_nn
        dsimp only [r_i, r_next] at hr_zero hr_next0 hdesc; linarith
      have hsq0 : ‖V (m + 1) - 1‖ ^ 2 = 0 := le_antisymm
        ((mul_le_mul_iff_right₀ (by positivity : 0 < θ / 2)).mp (by linarith)) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    have hE_nn : 0 ≤ ψ r_i - ψ r_next := by
      have hr_next0 : r_next = 0 := le_antisymm (hr_le.trans hr_zero.symm.le) hr_next_nn
      dsimp only [r_i, r_next] at hr_zero hr_next0 ⊢; rw [← hr_zero, hr_next0, sub_self]
    rw [hsi_zero, mul_zero]
    exact add_nonneg (norm_nonneg _) (mul_nonneg (by positivity) hE_nn)
  · obtain ⟨hVi_st, _⟩ := mem_exactBlockMinSet_iff.mp (hV m)
    obtain ⟨Hnext, hHnext, hkkt⟩ := exists_kkt_of_mem_exactBlockMinSet_of_locallyLipschitz
      (gradf (X m)) hLip_h (X m) (B m).toEmbedding (hQ_symm m) θ (hV m)
    rw [← hX_succ m] at hHnext
    have hnorm_W := norm_blockRiemSubdiffAtOne_le_phiConst (hRow := hRow)
      (lf := lf) (lh := lh) (Lf := Lf) (hX_mem m) (B m).toEmbedding hθ.le
      (hQ_norm m) hVi_st (by rw [← hX_succ m]; exact hHnext)
      (by rw [← hX_succ m]; exact hlf _ (hX_mem (m + 1)))
      (hlh _ (hX_mem (m + 1)) Hnext hHnext)
      (by rw [← hX_succ m]; exact hLip_grad (X m) (X (m + 1)) (hX_mem m) (hX_mem (m + 1))) hkkt
    dsimp only at hnorm_W
    rw [← hX_succ m] at hnorm_W
    have hG_mem : gradf (X (m + 1)) + Hnext ∈
        VariationalAnalysis.innerLimitingSubdiff (compositeObj f hRow) (X (m + 1)) :=
      (mem_innerLimitingSubdiff_compositeObj_iff hf hRow (X (m + 1)) _).mpr
        (by simpa only [add_sub_cancel_left] using hHnext)
    have hrms := infDist_zero_riemSubdiff_le_rms_block_of_mem (gradf := gradf) hn le_rfl hRow
      (hX_mem (m + 1)) hG_mem
    dsimp only at hrms
    rw [add_sub_cancel_left, allKBlocks_self_eq_singleton n (B m), Finset.card_singleton,
      Finset.sum_singleton, Nat.cast_one, inv_one, one_mul,
      Real.sqrt_sq (norm_nonneg _), hgamma, one_mul] at hrms
    have hdist_riem : Metric.infDist (0 : Matrix (Fin n) (Fin r) ℝ)
        (riemSubdiff (compositeObj f hRow) (X (m + 1))) ≤ phiConst lf lh Lf θ * ‖V m - 1‖ :=
      hrms.trans hnorm_W.2
    have hdist_stiefel : Metric.infDist 0
        (VariationalAnalysis.limitingSubdiff (stiefelCompositeObj f hRow) (X (m + 1))) ≤
        gammaConst n n * phiConst lf lh Lf θ * ‖V m - 1‖ := by
      rw [hgamma, one_mul]
      exact (infDist_zero_limitingSubdiff_stiefelCompositeObj_le hf hbot (hX_mem (m + 1))
        (hreg _ (hX_mem (m + 1))) ⟨Hnext, hHnext⟩).trans hdist_riem
    have hst_ne : (VariationalAnalysis.limitingSubdiff
        (stiefelCompositeObj f hRow) (X (m + 1))).Nonempty := by
      refine nonempty_limitingSubdiff_of_inner_fb _ _ ?_
      refine ⟨gradf (X (m + 1)) + Hnext,
        innerLimitingSubdiff_add_normal_subset_stiefelCompositeObj hf hbot (hX_mem (m + 1))
          (hreg _ (hX_mem (m + 1))) ?_⟩
      exact ⟨gradf (X (m + 1)) + Hnext, hG_mem, 0,
        (Matrix.stiefelNormalSubspace (X (m + 1))).zero_mem, add_zero _⟩
    have hst_eq := stiefelCompositeObj_eq_coe_of_mem f hReal (hX_mem (m + 1))
    have hst_bot : stiefelCompositeObj f hRow (X (m + 1)) ≠ ⊥ := by
      rw [hst_eq]; exact EReal.coe_ne_bot _
    have hst_top : stiefelCompositeObj f hRow (X (m + 1)) ≠ ⊤ := by
      rw [hst_eq]; exact EReal.coe_ne_top _
    have hst_toReal : (stiefelCompositeObj f hRow (X (m + 1))).toReal =
        (compositeObj f hRow (X (m + 1))).toReal := by
      rw [stiefelCompositeObj_of_mem _ _ (hX_mem (m + 1))]
    have hkl_all := hKL.2 (X (m + 1)) hiU hst_bot hst_top
      ⟨by rw [hst_toReal]; linarith [hr_pos], by rw [hst_toReal]; exact hlt_i⟩
    rw [hst_toReal] at hkl_all
    have hderiv_pos : 0 < deriv ψ r_i := hKL.1.deriv_pos ⟨hr_pos, hr_lt_eta⟩
    have hkl_dist : 1 ≤ deriv ψ r_i * Metric.infDist 0
        (VariationalAnalysis.limitingSubdiff (stiefelCompositeObj f hRow) (X (m + 1))) :=
      (VariationalAnalysis.infDist_zero_limitingSubdiff_iff_forall_le hst_ne hderiv_pos.le).mp
        hkl_all
    have hkl_step : 1 ≤ deriv ψ r_i * (gammaConst n n * phiConst lf lh Lf θ * ‖V m - 1‖) :=
      hkl_dist.trans (mul_le_mul_of_nonneg_left hdist_stiefel hderiv_pos.le)
    have hconc : deriv ψ r_i * (r_i - r_next) ≤ ψ r_i - ψ r_next :=
      hKL.1.mul_sub_le_sub hr_next_nn hr_le hr_lt_eta hr_pos
    set E_i : ℝ := ψ r_i - ψ r_next
    have hE_nn : 0 ≤ E_i := le_trans (mul_nonneg hderiv_pos.le (sub_nonneg.mpr hr_le)) hconc
    have hsq_bound : ‖V (m + 1) - 1‖ ^ 2 ≤
        (2 * gammaConst n n * phiConst lf lh Lf θ / θ * E_i) * ‖V m - 1‖ := by
      have h1 : (θ / 2 : ℝ) * ‖V (m + 1) - 1‖ ^ 2 ≤
          (r_i - r_next) * (deriv ψ r_i * (gammaConst n n * phiConst lf lh Lf θ * ‖V m - 1‖)) :=
        hdesc.trans (le_mul_of_one_le_right (sub_nonneg.mpr hr_le) hkl_step)
      let cstep := gammaConst n n * phiConst lf lh Lf θ * ‖V m - 1‖
      have h2 : (r_i - r_next) * (deriv ψ r_i * cstep) ≤ E_i * cstep := by
        rw [show (r_i - r_next) * (deriv ψ r_i * cstep) =
            (deriv ψ r_i * (r_i - r_next)) * cstep by ring]
        exact mul_le_mul_of_nonneg_right hconc (by dsimp [cstep]; rw [hgamma]; positivity)
      have h3 := h1.trans h2
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 / θ)
      have hlhs : (2 / θ) * ((θ / 2 : ℝ) * ‖V (m + 1) - 1‖ ^ 2) = ‖V (m + 1) - 1‖ ^ 2 := by
        field_simp [hθ.ne']
      have hrhs : (2 / θ) * (E_i * (gammaConst n n * phiConst lf lh Lf θ * ‖V m - 1‖)) =
          (2 * gammaConst n n * phiConst lf lh Lf θ / θ * E_i) * ‖V m - 1‖ := by
        ring
      rwa [hlhs, hrhs] at h4
    set a : ℝ := ‖V m - 1‖
    set b : ℝ := 2 * gammaConst n n * phiConst lf lh Lf θ / θ * E_i
    have h4sq : (2 * ‖V (m + 1) - 1‖) ^ 2 ≤ (a + b) ^ 2 := by
      have ham : 4 * (a * b) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
      calc (2 * ‖V (m + 1) - 1‖) ^ 2 = 4 * ‖V (m + 1) - 1‖ ^ 2 := by ring
        _ ≤ 4 * (b * a) := mul_le_mul_of_nonneg_left hsq_bound (by norm_num)
        _ = 4 * (a * b) := by ring
        _ ≤ (a + b) ^ 2 := ham
    have hb_nn : 0 ≤ b := by dsimp [b]; rw [hgamma]; positivity
    exact (sq_le_sq₀ (by positivity) (add_nonneg (norm_nonneg _) hb_nn)).mp h4sq

/-- **Conditional Theorem 4.7** (`\label{theorem:conv:KL}`,
`iclr2026_conference.tex:947–960`, Appendix F.4
`\ref{app:theorem:conv:KL}` `L3669–3746`, `arXiv:2304.03641v4`):
once a full-block ($k = n \ge 2$) `OBCD-Exact` sequence enters a uniform Kurdyka–Łojasiewicz
neighborhood `(U, F_bar, η, ψ)` at step `t₀ + 1`, the step norms and iterates have finite length
with exact bound
$$\sum_{i=t_0+1}^{t} \|X^{i+1} - X^i\|_F \le
  2\sqrt{n} + \frac{4\gamma\phi}{\theta}\psi(F(X^{t_0+1}) - \bar{F})$$
and are summable. -/
theorem obcd_kl_finite_length_fullBlock_of_satisfiesSubdiffKLOn {n r : ℕ} (hn : 2 ≤ n)
    {f : Matrix (Fin n) (Fin r) ℝ → ℝ}
    {gradf : Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin r) ℝ}
    {H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ} {Lf : ℝ}
    (hf : SmoothBlockMajorization f gradf H Lf)
    {hReal : (Fin r → ℝ) → ℝ} (hLip_h : LocallyLipschitz hReal)
    (hreg : ∀ Y ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r),
      VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty (fun z ↦ (hReal z : EReal))) Y ⊆
        VariationalAnalysis.innerFrechetSubdiff (rowSepPenalty (fun z ↦ (hReal z : EReal))) Y)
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
    {U : Set (Matrix (Fin n) (Fin r) ℝ)} {F_bar η : ℝ} {ψ : ℝ → ℝ}
    (hKL : VariationalAnalysis.SatisfiesSubdiffKLOn
      (stiefelCompositeObj f (fun z ↦ (hReal z : EReal))) U F_bar η ψ)
    {t₀ : ℕ} (hU : ∀ t ≥ t₀ + 1, X t ∈ U)
    (hlow : ∀ t, F_bar ≤ (compositeObj f (fun z ↦ (hReal z : EReal)) (X t)).toReal)
    (hlt_eta : ∀ t ≥ t₀ + 1,
      (compositeObj f (fun z ↦ (hReal z : EReal)) (X t)).toReal < F_bar + η) :
    let hRow : (Fin r → ℝ) → EReal := fun z ↦ (hReal z : EReal)
    let phi := phiConst lf lh Lf θ
    let gamma := gammaConst n n
    (∀ t, X t ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) ∧
    (∀ t, ‖X (t + 1) - X t‖ ≤ ‖V t - 1‖) ∧
    (∀ i ≥ t₀ + 1, 2 * ‖V i - 1‖ ≤ ‖V (i - 1) - 1‖ +
      (2 * gamma * phi / θ) *
        (ψ ((compositeObj f hRow (X i)).toReal - F_bar) -
          ψ ((compositeObj f hRow (X (i + 1))).toReal - F_bar))) ∧
    (∀ t, ∑ i ∈ Finset.Ico (t₀ + 1) (t + 1), ‖X (i + 1) - X i‖ ≤
      ∑ i ∈ Finset.Ico (t₀ + 1) (t + 1), ‖V i - 1‖) ∧
    (∀ t, ∑ i ∈ Finset.Ico (t₀ + 1) (t + 1), ‖V i - 1‖ ≤
      2 * Real.sqrt n + (2 * gamma * phi / θ) *
        ψ ((compositeObj f hRow (X (t₀ + 1))).toReal - F_bar)) ∧
    (∀ t, ∑ i ∈ Finset.Ico (t₀ + 1) (t + 1), ‖X (i + 1) - X i‖ ≤
      2 * Real.sqrt n + (4 * gamma * phi / θ) *
        ψ ((compositeObj f hRow (X (t₀ + 1))).toReal - F_bar)) ∧
    Summable (fun t ↦ ‖V t - 1‖) ∧
    Summable (fun t ↦ ‖X (t + 1) - X t‖) := by
  intro hRow phi gamma
  have hX_mem : ∀ t, X t ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) := fun t ↦ by
    induction t with
    | zero => exact hX₀
    | succ t ih =>
      rw [hX_succ t]
      exact blockUpdate_mem_stiefelMatrixSet ih (B t).toEmbedding
        (mem_exactBlockMinSet_iff.mp (hV t)).1
  have hstep_le : ∀ t, ‖X (t + 1) - X t‖ ≤ ‖V t - 1‖ := fun t ↦ by
    rw [hX_succ t]
    have hsq := half_norm_blockUpdate_sub_sq_le (hX_mem t) (B t).toEmbedding (V t)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  have hstep_kl : ∀ i ≥ t₀ + 1, 2 * ‖V i - 1‖ ≤ ‖V (i - 1) - 1‖ +
      (2 * gamma * phi / θ) *
        (ψ ((compositeObj f hRow (X i)).toReal - F_bar) -
          ψ ((compositeObj f hRow (X (i + 1))).toReal - F_bar)) := fun i hi ↦
    step_kl_ineq_fullBlock hn hf hLip_h hreg hθ hlf hlh hLip_grad hX_mem hQ_symm hQ_psd
      hQ_norm hV hX_succ hKL (by omega) (hU i hi) (hlow i) (hlow (i + 1)) (hlt_eta i hi)
  have hsum_X_le_V : ∀ t, ∑ i ∈ Finset.Ico (t₀ + 1) (t + 1), ‖X (i + 1) - X i‖ ≤
      ∑ i ∈ Finset.Ico (t₀ + 1) (t + 1), ‖V i - 1‖ := fun t ↦
    Finset.sum_le_sum fun i _ ↦ hstep_le i
  have hphi_nn : 0 ≤ phi := by
    obtain ⟨H₀, _, _⟩ := exists_kkt_of_mem_exactBlockMinSet_of_locallyLipschitz
      (gradf (X 0)) hLip_h (X 0) (B 0).toEmbedding (hQ_symm 0) θ (hV 0)
    have hlf0 : 0 ≤ lf := (Matrix.spectralNorm_nonneg _).trans (hlf (X 0) (hX_mem 0))
    have hlh0 : 0 ≤ lh := (Matrix.spectralNorm_nonneg _).trans
      (hlh (X 1) (hX_mem 1) H₀ (by rwa [hX_succ 0]))
    have hLf0 : 0 ≤ Lf := hf.Lf_pos.le
    rw [show phi = phiConst lf lh Lf θ from rfl, phiConst_def]; linarith
  have hgamma : gamma = 1 := gammaConst_self_eq_one n
  have hψ_t0_nn : 0 ≤ ψ ((compositeObj f hRow (X (t₀ + 1))).toReal - F_bar) :=
    hKL.1.nonneg ⟨sub_nonneg.mpr (hlow (t₀ + 1)), sub_lt_iff_lt_add'.mpr (hlt_eta (t₀ + 1) le_rfl)⟩
  have hsum_V : ∀ t, ∑ i ∈ Finset.Ico (t₀ + 1) (t + 1), ‖V i - 1‖ ≤
      2 * Real.sqrt n + (2 * gamma * phi / θ) *
        ψ ((compositeObj f hRow (X (t₀ + 1))).toReal - F_bar) := by
    intro t
    by_cases ht : t ≤ t₀
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      rw [hgamma]; positivity
    · have ht_gt : t₀ + 1 ≤ t := by omega
      let s : ℕ → ℝ := fun i ↦ ‖V i - 1‖
      let gψ : ℕ → ℝ := fun i ↦ ψ ((compositeObj f hRow (X i)).toReal - F_bar)
      have hsum2 : 2 * ∑ i ∈ Finset.Ico (t₀ + 1) (t + 1), s i ≤
          ∑ i ∈ Finset.Ico (t₀ + 1) (t + 1), s (i - 1) +
            (2 * gamma * phi / θ) * ∑ i ∈ Finset.Ico (t₀ + 1) (t + 1), (gψ i - gψ (i + 1)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i hi ↦ hstep_kl i (Finset.mem_Ico.mp hi).1
      have hshift : ∑ i ∈ Finset.Ico (t₀ + 1) (t + 1), s (i - 1) =
          s t₀ + ∑ i ∈ Finset.Ico (t₀ + 1) t, s i := by
        have hs1 : Finset.Ico (t₀ + 1) (t + 1) = insert (t₀ + 1) (Finset.Ico (t₀ + 2) (t + 1)) := by
          ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hIco_shift : ∑ i ∈ Finset.Ico (t₀ + 2) (t + 1), s (i - 1) =
            ∑ i ∈ Finset.Ico (t₀ + 1) t, s i := by
          refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
          · intro i₁ hi₁ i₂ hi₂ heq
            simp only [Finset.mem_Ico] at hi₁ hi₂; omega
          · intro j hj; simp only [Finset.mem_Ico] at hj
            exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
        rw [hs1, Finset.sum_insert (by simp), hIco_shift]; simp [s]
      have hsplit_t : ∑ i ∈ Finset.Ico (t₀ + 1) (t + 1), s i =
          ∑ i ∈ Finset.Ico (t₀ + 1) t, s i + s t := by
        rw [Finset.sum_Ico_succ_top ht_gt]
      have htele : ∑ i ∈ Finset.Ico (t₀ + 1) (t + 1), (gψ i - gψ (i + 1)) =
          gψ (t₀ + 1) - gψ (t + 1) :=
        sum_Ico_sub_succ_fb gψ (by omega)
      have hgψ_next_nn : 0 ≤ gψ (t + 1) := by
        refine hKL.1.nonneg ⟨sub_nonneg.mpr (hlow (t + 1)), ?_⟩
        exact sub_lt_iff_lt_add'.mpr (hlt_eta (t + 1) (by omega))
      have hs0 : s t₀ ≤ 2 * Real.sqrt n := by
        have hVt0 : V t₀ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin n) :=
          (mem_exactBlockMinSet_iff.mp (hV t₀)).1
        simpa [s, Fintype.card_fin] using
          Matrix.frobenius_norm_sub_le_two_sqrt_card hVt0 Matrix.isOrthonormalCols_one
      have hsnn : 0 ≤ s t := norm_nonneg _
      have hmain : ∑ i ∈ Finset.Ico (t₀ + 1) (t + 1), s i ≤
          s t₀ + (2 * gamma * phi / θ) * gψ (t₀ + 1) := by
        have hmul_nn : 0 ≤ (2 * gamma * phi / θ) * gψ (t + 1) := by
          rw [hgamma]; exact mul_nonneg (by positivity) hgψ_next_nn
        rw [hshift, htele] at hsum2
        nlinarith [show (2 * gamma * phi / θ) * (gψ (t₀ + 1) - gψ (t + 1)) =
          (2 * gamma * phi / θ) * gψ (t₀ + 1) - (2 * gamma * phi / θ) * gψ (t + 1) by ring]
      linarith
  have hsum_X : ∀ t, ∑ i ∈ Finset.Ico (t₀ + 1) (t + 1), ‖X (i + 1) - X i‖ ≤
      2 * Real.sqrt n + (4 * gamma * phi / θ) *
        ψ ((compositeObj f hRow (X (t₀ + 1))).toReal - F_bar) := fun t ↦ by
    have h24 : (2 * gamma * phi / θ) * ψ ((compositeObj f hRow (X (t₀ + 1))).toReal - F_bar) ≤
        (4 * gamma * phi / θ) * ψ ((compositeObj f hRow (X (t₀ + 1))).toReal - F_bar) := by
      have hfac : 2 * gamma * phi / θ ≤ 4 * gamma * phi / θ := by
        rw [hgamma]; apply div_le_div_of_nonneg_right _ hθ.le; linarith
      exact mul_le_mul_of_nonneg_right hfac hψ_t0_nn
    linarith [hsum_X_le_V t, hsum_V t]
  have hs_V : Summable (fun t ↦ ‖V t - 1‖) := by
    let C := 2 * Real.sqrt n + (2 * gamma * phi / θ) *
      ψ ((compositeObj f hRow (X (t₀ + 1))).toReal - F_bar)
    have hshift_sum : Summable (fun m ↦ ‖V (m + (t₀ + 1)) - 1‖) := by
      refine summable_of_sum_range_le (c := C) (fun _ ↦ norm_nonneg _) fun m ↦ ?_
      rw [← sum_Ico_add_left_eq_sum_range (fun i ↦ ‖V i - 1‖) (t₀ + 1) m]
      exact (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico_right (by omega : m + (t₀ + 1) ≤ (m + t₀ + 1) + 1))
        fun _ _ _ ↦ norm_nonneg _).trans (hsum_V (m + t₀ + 1))
    exact (summable_nat_add_iff (t₀ + 1)).mp hshift_sum
  have hs_X : Summable (fun t ↦ ‖X (t + 1) - X t‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hstep_le hs_V
  exact ⟨hX_mem, hstep_le, hstep_kl, hsum_X_le_V, hsum_V, hsum_X, hs_V, hs_X⟩

end ConditionalFullBlockKL

/-! ### 3. Unconditional Full-Block Theorem 4.7 under `IsSubdiffKLFun` and Semialgebraicity -/

section GlobalFullBlockKL

/-- **Repaired Theorem 4.7** (`\label{theorem:conv:KL}`,
`iclr2026_conference.tex:947–960`, Appendix F.4
`\ref{app:theorem:conv:KL}` `L3669–3746`, `arXiv:2304.03641v4`)
for full-block `OBCD-Exact` ($k = n \ge 2$): under `VariationalAnalysis.IsSubdiffKLFun` on
`stiefelCompositeObj f hRow`, local Lipschitz continuity and regularity of `hReal`, and bounded
subproblem multipliers, every full-block `OBCD-Exact` sequence enters a uniform KL neighborhood,
satisfies the exact finite-length inequality with constant $2\sqrt{n} + \frac{4\gamma\phi}{\theta}
\psi(F(X^{t_0+1}) - F(\bar{X}))$, has summable steps, and converges to a Stiefel critical point
$\bar{X} \in \mathrm{St}(n, r)$ of $F = f + h$. -/
theorem obcd_kl_finite_length_fullBlock {n r : ℕ} (hn : 2 ≤ n)
    {f : Matrix (Fin n) (Fin r) ℝ → ℝ}
    {gradf : Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin r) ℝ}
    {H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ} {Lf : ℝ}
    (hf : SmoothBlockMajorization f gradf H Lf)
    {hReal : (Fin r → ℝ) → ℝ} (hLip_h : LocallyLipschitz hReal)
    (hreg : ∀ Y ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r),
      VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty (fun z ↦ (hReal z : EReal))) Y ⊆
        VariationalAnalysis.innerFrechetSubdiff (rowSepPenalty (fun z ↦ (hReal z : EReal))) Y)
    (hKL_fun : VariationalAnalysis.IsSubdiffKLFun
      (stiefelCompositeObj f (fun z ↦ (hReal z : EReal))))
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
    (hX_succ : ∀ t, X (t + 1) = blockUpdate (X t) (B t).toEmbedding (V t)) :
    let hRow : (Fin r → ℝ) → EReal := fun z ↦ (hReal z : EReal)
    ∃ (X_bar : Matrix (Fin n) (Fin r) ℝ) (t₀ : ℕ) (η : ℝ) (ψ : ℝ → ℝ)
        (U : Set (Matrix (Fin n) (Fin r) ℝ)),
      X_bar ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧
      Tendsto X atTop (𝓝 X_bar) ∧
      IsCriticalPoint (compositeObj f hRow) X_bar ∧
      VariationalAnalysis.SatisfiesSubdiffKLOn (stiefelCompositeObj f hRow) U
        ((compositeObj f hRow X_bar).toReal) η ψ ∧
      (∀ t ≥ t₀ + 1, X t ∈ U ∧
        (compositeObj f hRow (X t)).toReal < (compositeObj f hRow X_bar).toReal + η) ∧
      (∀ t, (compositeObj f hRow X_bar).toReal ≤ (compositeObj f hRow (X t)).toReal) ∧
      Summable (fun t ↦ ‖V t - 1‖) ∧
      Summable (fun t ↦ ‖X (t + 1) - X t‖) ∧
      (∀ t, ∑ i ∈ Finset.Ico (t₀ + 1) (t + 1), ‖X (i + 1) - X i‖ ≤
        2 * Real.sqrt n + (4 * gammaConst n n * phiConst lf lh Lf θ / θ) *
          ψ ((compositeObj f hRow (X (t₀ + 1))).toReal - (compositeObj f hRow X_bar).toReal)) ∧
      ∃ C : ℝ, ∀ t, ∑ i ∈ Finset.Ico 1 (t + 1), ‖X (i + 1) - X i‖ ≤ C := by
  intro hRow
  have hbot : ∀ z, hRow z ≠ ⊥ := fun z ↦ EReal.coe_ne_bot _
  have hX_mem : ∀ t, X t ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) := fun t ↦ by
    induction t with
    | zero => exact hX₀
    | succ t ih =>
      rw [hX_succ t]
      exact blockUpdate_mem_stiefelMatrixSet ih (B t).toEmbedding
        (mem_exactBlockMinSet_iff.mp (hV t)).1
  set K := Matrix.stiefelMatrixSet (Fin n) (Fin r)
  have hK_comp : IsCompact K := Matrix.isCompact_stiefelMatrixSet (Fin n) (Fin r)
  have hK_closed : IsClosed K := Matrix.isClosed_stiefelMatrixSet (Fin n) (Fin r)
  let Freal : Matrix (Fin n) (Fin r) ℝ → ℝ := fun Z ↦ (compositeObj f hRow Z).toReal
  have hFreal_cont : Continuous Freal :=
    continuous_compositeObj_toReal hf.contDiff.continuous hLip_h
  have hF_anti : Antitone (fun t ↦ Freal (X t)) := antitone_nat_of_succ_le fun t ↦ by
    obtain ⟨hVt_st, hVt_min⟩ := mem_exactBlockMinSet_iff.mp (hV t)
    have hdec := obcdExact_sufficient_decrease hf hbot (hX_mem t)
      (rowSepPenalty_coe_ne_top hReal (X t)) (B t).toEmbedding (hQ_psd t) hθ.le
      hVt_st (hVt_min Matrix.isOrthonormalCols_one)
    rw [← hX_succ t] at hdec
    have hnn : 0 ≤ (θ / 2 : ℝ) * ‖V t - 1‖ ^ 2 := by positivity
    change Freal (X (t + 1)) ≤ Freal (X t)
    dsimp only [Freal]; linarith [hdec.2.2.2]
  obtain ⟨Zmin, _, hZmin⟩ := hK_comp.exists_isMinOn ⟨X 0, hX₀⟩ hFreal_cont.continuousOn
  have hF_bdd : BddBelow (Set.range (fun t ↦ Freal (X t))) :=
    ⟨Freal Zmin, by rintro _ ⟨t, rfl⟩; exact hZmin (hX_mem t)⟩
  set F_bar : ℝ := ⨅ t, Freal (X t)
  have hF_tend : Tendsto (fun t ↦ Freal (X t)) atTop (𝓝 F_bar) :=
    tendsto_atTop_ciInf hF_anti hF_bdd
  have hF_low : ∀ t, F_bar ≤ Freal (X t) := fun t ↦ ciInf_le hF_bdd t
  let S : ℕ → Set (Matrix (Fin n) (Fin r) ℝ) := fun N ↦ closure (X '' Set.Ici N)
  have hS_anti : ∀ N, S (N + 1) ⊆ S N := fun N ↦
    closure_mono (Set.image_mono (Set.Ici_subset_Ici.mpr (Nat.le_succ N)))
  have hS_ne : ∀ N, (S N).Nonempty := fun N ↦
    ⟨X N, subset_closure ⟨N, Set.mem_Ici.mpr le_rfl, rfl⟩⟩
  have hS_sub : ∀ N, S N ⊆ K := fun N ↦
    closure_minimal (by rintro _ ⟨t, _, rfl⟩; exact hX_mem t) hK_closed
  have hS0_comp : IsCompact (S 0) := hK_comp.of_isClosed_subset isClosed_closure (hS_sub 0)
  let Ω : Set (Matrix (Fin n) (Fin r) ℝ) := ⋂ N : ℕ, S N
  have hΩ_ne : Ω.Nonempty :=
    hS0_comp.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hS_anti hS_ne
      fun _ ↦ isClosed_closure
  have hΩ_closed : IsClosed Ω := isClosed_iInter fun _ ↦ isClosed_closure
  have hΩ_sub : Ω ⊆ K := (Set.iInter_subset S 0).trans (hS_sub 0)
  have hΩ_comp : IsCompact Ω := hK_comp.of_isClosed_subset hΩ_closed hΩ_sub
  have hΩ_const : ∀ Y ∈ Ω, stiefelCompositeObj f hRow Y = (F_bar : EReal) := by
    intro Y hY
    have hFY : Freal Y = F_bar := by
      refine eq_of_forall_dist_le fun δ hδ ↦ ?_
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hF_tend (δ / 2) (by positivity)
      obtain ⟨r₀, hr₀, hr₀_ball⟩ := Metric.continuousAt_iff.mp hFreal_cont.continuousAt
        (δ / 2) (by positivity)
      have hYSN : Y ∈ S N := Set.mem_iInter.mp hY N
      obtain ⟨Z, ⟨t, htN, rfl⟩, hZY⟩ := Metric.mem_closure_iff.mp hYSN r₀ hr₀
      have h1 : dist (Freal Y) (Freal (X t)) < δ / 2 := by
        rw [dist_comm]; exact hr₀_ball (by rwa [dist_comm])
      have h2 : dist (Freal (X t)) F_bar < δ / 2 := hN t htN
      exact (dist_triangle _ _ _).trans_lt (by linarith) |>.le
    rw [stiefelCompositeObj_eq_coe_of_mem f hReal (hΩ_sub hY), ← compositeObj_toReal_eq f hReal Y]
    change ((Freal Y : ℝ) : EReal) = (F_bar : EReal)
    rw [hFY]
  have hΩ_kl : ∀ Y ∈ Ω, VariationalAnalysis.HasLocalSubdiffKLAt (stiefelCompositeObj f hRow) Y := by
    intro Y hY
    by_cases hne : (VariationalAnalysis.limitingSubdiff (stiefelCompositeObj f hRow) Y).Nonempty
    · exact hKL_fun Y hne
    · have hst_eq := stiefelCompositeObj_eq_coe_of_mem f hReal (hΩ_sub hY)
      exact VariationalAnalysis.hasLocalSubdiffKLAt_of_zero_notMem_limitingSubdiff
        (hst_eq ▸ EReal.coe_ne_bot _) (hst_eq ▸ EReal.coe_ne_top _) fun h0 ↦ hne ⟨0, h0⟩
  obtain ⟨ε, hε_pos, η, ψ, hKL⟩ := VariationalAnalysis.exists_uniform_subdiffKL_of_isCompact
    hΩ_comp hΩ_ne hΩ_const hΩ_kl
  set U : Set (Matrix (Fin n) (Fin r) ℝ) := {Z | Metric.infDist Z Ω < ε}
  have hinf_tend : Tendsto (fun t ↦ Metric.infDist (X t) Ω) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    let Wδ : Set (Matrix (Fin n) (Fin r) ℝ) := {Z | Metric.infDist Z Ω < δ}
    have hW_open : IsOpen Wδ := isOpen_lt (Metric.continuous_infDist_pt Ω) continuous_const
    have hΩ_W : Ω ⊆ Wδ := fun Y hY ↦ by
      change Metric.infDist Y Ω < δ; rwa [Metric.infDist_zero_of_mem hY]
    have hnot_all : ¬ ∀ N : ℕ, (S N \ Wδ).Nonempty := by
      intro hall
      have hne := (hS0_comp.of_isClosed_subset (isClosed_closure.sdiff hW_open)
        Set.sdiff_subset).nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        (fun N ↦ S N \ Wδ) (fun N Z hZ ↦ ⟨hS_anti N hZ.1, hZ.2⟩) hall
        (fun _ ↦ isClosed_closure.sdiff hW_open)
      obtain ⟨Z, hZ⟩ := hne
      have hZΩ : Z ∈ Ω := Set.mem_iInter.mpr fun N ↦ (Set.mem_iInter.mp hZ N).1
      exact (Set.mem_iInter.mp hZ 0).2 (hΩ_W hZΩ)
    push Not at hnot_all
    obtain ⟨N₀, hN₀⟩ := hnot_all
    refine ⟨N₀, fun t ht ↦ ?_⟩
    have hXt_S : X t ∈ S N₀ := subset_closure ⟨t, ht, rfl⟩
    have hXt_W : X t ∈ Wδ := by_contra fun hnot ↦ Set.notMem_empty (X t) (hN₀ ▸ ⟨hXt_S, hnot⟩)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
    exact hXt_W
  have hη_pos : 0 < η := hKL.1.eta_pos
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hinf_tend ε hε_pos
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hF_tend η hη_pos
  set t₀ : ℕ := max N₁ N₂
  have hU_enter : ∀ t ≥ t₀ + 1, X t ∈ U := fun t ht ↦ by
    have h1 := hN₁ t (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at h1
    exact h1
  have hlt_eta : ∀ t ≥ t₀ + 1, Freal (X t) < F_bar + η := fun t ht ↦ by
    have h1 := hN₂ t (by omega)
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  obtain ⟨_, hstep_le, _, _, _, hsum_X, hs_V, hs_X⟩ :=
    obcd_kl_finite_length_fullBlock_of_satisfiesSubdiffKLOn hn hf hLip_h hreg hθ hlf hlh
      hLip_grad hX₀ hQ_symm hQ_psd hQ_norm hV hX_succ hKL hU_enter hF_low hlt_eta
  have hCauchy : CauchySeq X := cauchySeq_of_summable_dist <| by
    simpa [dist_eq_norm, norm_sub_rev] using hs_X
  obtain ⟨X_bar, hX_bar_mem, hX_tend⟩ := cauchySeq_tendsto_of_isComplete hK_comp.isComplete
    (fun t ↦ hX_mem t) hCauchy
  have hF_eq_bar : Freal X_bar = F_bar :=
    tendsto_nhds_unique (hFreal_cont.continuousAt.tendsto.comp hX_tend) hF_tend
  have hV_tend_zero : Tendsto (fun t ↦ ‖V t - 1‖) atTop (𝓝 0) := hs_V.tendsto_atTop_zero
  have hH_ex : ∀ t : ℕ, ∃ Hnext ∈ VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow)
      (X (t + 1)),
      let Gtilde := vecMat ((Q t + θ • 1) *ᵥ (V t - 1).vec) +
        (blockIndMat (B t).toEmbedding)ᵀ * ((gradf (X t) + Hnext) * (X t)ᵀ) *
          blockIndMat (B t).toEmbedding
      Gtilde - V t * Gtildeᵀ * V t = 0 := fun t ↦ by
    have hres := exists_kkt_of_mem_exactBlockMinSet_of_locallyLipschitz (gradf (X t)) hLip_h (X t)
      (B t).toEmbedding (hQ_symm t) θ (hV t)
    rwa [← hX_succ t] at hres
  choose Hnext hHnext hkkt using hH_ex
  have hW_norm_le : ∀ t : ℕ,
      ‖(gradf (X (t + 1)) + Hnext t) * (X (t + 1))ᵀ -
        X (t + 1) * (gradf (X (t + 1)) + Hnext t)ᵀ‖ ≤
      phiConst lf lh Lf θ * ‖V t - 1‖ := fun t ↦ by
    obtain ⟨hVi_st, _⟩ := mem_exactBlockMinSet_iff.mp (hV t)
    have hnorm_W := norm_blockRiemSubdiffAtOne_le_phiConst (hRow := hRow)
      (lf := lf) (lh := lh) (Lf := Lf) (hX_mem t)
      (B t).toEmbedding hθ.le (hQ_norm t) hVi_st (by rw [← hX_succ t]; exact hHnext t)
      (by rw [← hX_succ t]; exact hlf _ (hX_mem (t + 1)))
      (hlh _ (hX_mem (t + 1)) (Hnext t) (hHnext t))
      (by rw [← hX_succ t]; exact hLip_grad (X t) (X (t + 1)) (hX_mem t) (hX_mem (t + 1)))
      (hkkt t)
    dsimp only at hnorm_W
    rw [← hX_succ t, blockIndMat_orderEmb_self_eq_one (B t), Matrix.transpose_one,
      Matrix.one_mul, Matrix.mul_one] at hnorm_W
    exact hnorm_W.2
  have hW_tend_zero : Tendsto (fun t ↦ (gradf (X (t + 1)) + Hnext t) * (X (t + 1))ᵀ -
      X (t + 1) * (gradf (X (t + 1)) + Hnext t)ᵀ) atTop (𝓝 0) := by
    have hnorm0 : Tendsto (fun t ↦ ‖(gradf (X (t + 1)) + Hnext t) * (X (t + 1))ᵀ -
        X (t + 1) * (gradf (X (t + 1)) + Hnext t)ᵀ‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) hW_norm_le
        (by simpa using hV_tend_zero.const_mul (phiConst lf lh Lf θ))
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    simpa only [Matrix.zero_apply] using squeeze_zero_norm (fun t ↦ by
      simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_frobenius_norm
        ((gradf (X (t + 1)) + Hnext t) * (X (t + 1))ᵀ -
          X (t + 1) * (gradf (X (t + 1)) + Hnext t)ᵀ) i j) hnorm0
  have hH_bdd : ∀ t : ℕ, Hnext t ∈ Metric.closedBall (0 : Matrix (Fin n) (Fin r) ℝ)
      (lh * Real.sqrt r) := fun t ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (frobenius_norm_le_spectralNorm_mul_sqrt (Hnext t)).trans
      (mul_le_mul_of_nonneg_right (hlh _ (hX_mem (t + 1)) _ (hHnext t)) (Real.sqrt_nonneg _))
  obtain ⟨H_bar, _, φ, hφ_mono, hH_sub⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall hH_bdd
  have hX_sub : Tendsto (fun m ↦ X (φ m + 1)) atTop (𝓝 X_bar) :=
    hX_tend.comp (tendsto_atTop_atTop.mpr fun N ↦
      ⟨N, fun m hm ↦ le_trans hm (Nat.le_trans (hφ_mono.id_le m) (Nat.le_succ _))⟩)
  have hH_mem_bar :
      H_bar ∈ VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow) X_bar := by
    let e := euclMatLIE n r
    rw [innerLimitingSubdiff_comp_euclMatLIE_iff, VariationalAnalysis.mem_innerLimitingSubdiff_iff]
    have hpen_cont : Continuous (fun Z : Matrix (Fin n) (Fin r) ℝ ↦
        (rowSepPenalty hRow Z).toReal) := by
      have heq : (fun Z ↦ (rowSepPenalty hRow Z).toReal) = fun Z ↦ ∑ i : Fin n, hReal (Z i) := by
        ext Z; rw [rowSepPenalty_def, ← coe_finset_sum_ereal_fb, EReal.toReal_coe]
      rw [heq]; exact continuous_finsetSum Finset.univ fun i _ ↦
        hLip_h.continuous.comp (continuous_apply i)
    have hbot_bar : (rowSepPenalty hRow ∘ e) (e.symm X_bar) ≠ ⊥ := by
      rw [Function.comp_apply, e.apply_symm_apply]; exact rowSepPenalty_ne_bot hbot X_bar
    have htop_bar : (rowSepPenalty hRow ∘ e) (e.symm X_bar) ≠ ⊤ := by
      rw [Function.comp_apply, e.apply_symm_apply]; exact rowSepPenalty_coe_ne_top hReal X_bar
    refine VariationalAnalysis.mem_limitingSubdiff_of_tendsto hbot_bar htop_bar
      (fun m ↦ ?_) (e.symm.continuous.continuousAt.tendsto.comp hX_sub) ?_
      (continuous_innerSL_real.continuousAt.tendsto.comp
        (e.symm.continuous.continuousAt.tendsto.comp hH_sub))
    · dsimp only [Function.comp_apply, e]
      rw [← VariationalAnalysis.mem_innerLimitingSubdiff_iff,
        ← innerLimitingSubdiff_comp_euclMatLIE_iff]
      exact hHnext (φ m)
    · have heq1 : (fun m ↦ ((rowSepPenalty hRow ∘ ⇑(euclMatLIE n r))
          ((⇑(euclMatLIE n r).symm ∘ fun k ↦ X (φ k + 1)) m)).toReal) =
          fun m ↦ (rowSepPenalty hRow (X (φ m + 1))).toReal := by
        ext m; dsimp only [Function.comp_apply]; rw [(euclMatLIE n r).apply_symm_apply]
      have heq2 : ((rowSepPenalty hRow ∘ ⇑(euclMatLIE n r))
          ((euclMatLIE n r).symm X_bar)).toReal = (rowSepPenalty hRow X_bar).toReal := by
        dsimp only [Function.comp_apply]; rw [(euclMatLIE n r).apply_symm_apply]
      dsimp only [e]; rw [heq1, heq2]
      exact hpen_cont.continuousAt.tendsto.comp hX_sub
  have hG_mem_bar : gradf X_bar + H_bar ∈
      VariationalAnalysis.innerLimitingSubdiff (compositeObj f hRow) X_bar :=
    (mem_innerLimitingSubdiff_compositeObj_iff hf hRow X_bar _).mpr
      (by simpa only [add_sub_cancel_left] using hH_mem_bar)
  have hW_sub_lim : Tendsto (fun m ↦ (gradf (X (φ m + 1)) + Hnext (φ m)) * (X (φ m + 1))ᵀ -
      X (φ m + 1) * (gradf (X (φ m + 1)) + Hnext (φ m))ᵀ) atTop
      (𝓝 ((gradf X_bar + H_bar) * X_barᵀ - X_bar * (gradf X_bar + H_bar)ᵀ)) := by
    have hgrad_sub : Tendsto (fun m ↦ gradf (X (φ m + 1))) atTop (𝓝 (gradf X_bar)) :=
      hf.continuous_gradf.continuousAt.tendsto.comp hX_sub
    have hsum_sub : Tendsto (fun m ↦ gradf (X (φ m + 1)) + Hnext (φ m)) atTop
        (𝓝 (gradf X_bar + H_bar)) := hgrad_sub.add hH_sub
    have hmul1 : Tendsto (fun m ↦ (gradf (X (φ m + 1)) + Hnext (φ m)) * (X (φ m + 1))ᵀ) atTop
        (𝓝 ((gradf X_bar + H_bar) * X_barᵀ)) :=
      (continuous_fst.matrix_mul continuous_snd.matrix_transpose).continuousAt.tendsto.comp
        (hsum_sub.prodMk_nhds hX_sub)
    have hmul2 : Tendsto (fun m ↦ X (φ m + 1) * (gradf (X (φ m + 1)) + Hnext (φ m))ᵀ) atTop
        (𝓝 (X_bar * (gradf X_bar + H_bar)ᵀ)) :=
      (continuous_fst.matrix_mul continuous_snd.matrix_transpose).continuousAt.tendsto.comp
        (hX_sub.prodMk_nhds hsum_sub)
    exact hmul1.sub hmul2
  have hskew0 : (gradf X_bar + H_bar) * X_barᵀ - X_bar * (gradf X_bar + H_bar)ᵀ = 0 :=
    tendsto_nhds_unique hW_sub_lim (hW_tend_zero.comp hφ_mono.tendsto_atTop)
  have hcrit : IsCriticalPoint (compositeObj f hRow) X_bar := by
    refine isCriticalPoint_iff.mpr ⟨hX_bar_mem, mem_riemSubdiff_iff.mpr
      ⟨gradf X_bar + H_bar, hG_mem_bar, ?_⟩⟩
    have hXtX : X_barᵀ * X_bar = 1 :=
      Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hX_bar_mem)
    calc gradf X_bar + H_bar - X_bar * (gradf X_bar + H_bar)ᵀ * X_bar
        = ((gradf X_bar + H_bar) * X_barᵀ - X_bar * (gradf X_bar + H_bar)ᵀ) * X_bar := by
            rw [Matrix.sub_mul, Matrix.mul_assoc (gradf X_bar + H_bar), hXtX, Matrix.mul_one]
      _ = 0 := by rw [hskew0, Matrix.zero_mul]
  have hglobal_bound : ∃ C : ℝ, ∀ t, ∑ i ∈ Finset.Ico 1 (t + 1), ‖X (i + 1) - X i‖ ≤ C := by
    refine ⟨∑ i ∈ Finset.range (t₀ + 1), ‖X (i + 1) - X i‖ +
      (2 * Real.sqrt n + (4 * gammaConst n n * phiConst lf lh Lf θ / θ) *
        ψ (Freal (X (t₀ + 1)) - F_bar)), fun t ↦ ?_⟩
    have hdisj : Disjoint (Finset.range (t₀ + 1)) (Finset.Ico (t₀ + 1) (t + 1)) :=
      Finset.disjoint_iff_ne.mpr fun a ha b hb ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at ha hb; omega
    have hsub_u : Finset.Ico 1 (t + 1) ⊆ Finset.range (t₀ + 1) ∪ Finset.Ico (t₀ + 1) (t + 1) := by
      intro i hi; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_range] at hi ⊢; omega
    calc ∑ i ∈ Finset.Ico 1 (t + 1), ‖X (i + 1) - X i‖
        ≤ ∑ i ∈ Finset.range (t₀ + 1) ∪ Finset.Ico (t₀ + 1) (t + 1), ‖X (i + 1) - X i‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun _ _ _ ↦ norm_nonneg _
      _ = ∑ i ∈ Finset.range (t₀ + 1), ‖X (i + 1) - X i‖ +
          ∑ i ∈ Finset.Ico (t₀ + 1) (t + 1), ‖X (i + 1) - X i‖ :=
          Finset.sum_union hdisj
      _ ≤ ∑ i ∈ Finset.range (t₀ + 1), ‖X (i + 1) - X i‖ +
          (2 * Real.sqrt n + (4 * gammaConst n n * phiConst lf lh Lf θ / θ) *
            ψ (Freal (X (t₀ + 1)) - F_bar)) := by
          dsimp only [Freal, hRow]
          exact add_le_add le_rfl (hsum_X t)
  rw [← hF_eq_bar] at hKL hlt_eta hF_low hsum_X
  exact ⟨X_bar, t₀, η, ψ, U, hX_bar_mem, hX_tend, hcrit, hKL,
    fun t ht ↦ ⟨hU_enter t ht, hlt_eta t ht⟩, hF_low, hs_V, hs_X, hsum_X, hglobal_bound⟩

/-- **Repaired Theorem 4.7 (Semialgebraic Specialization)** (`\label{theorem:conv:KL}`,
`iclr2026_conference.tex:947–960`, Appendix F.4
`\ref{app:theorem:conv:KL}` `L3669–3746`, `arXiv:2304.03641v4`): for any matrix-semialgebraic
objective `IsMatrixSemialgebraicEReal (stiefelCompositeObj f hRow)` (including quadratic/NLEVP
smooth parts with $\ell_1$ penalty), full-block `OBCD-Exact` ($k = n \ge 2$) satisfies the
finite-length property, summability, and convergence to a Stiefel critical point. -/
theorem obcd_kl_finite_length_fullBlock_semialgebraic {n r : ℕ} (hn : 2 ≤ n)
    {f : Matrix (Fin n) (Fin r) ℝ → ℝ}
    {gradf : Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin r) ℝ}
    {H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ} {Lf : ℝ}
    (hf : SmoothBlockMajorization f gradf H Lf)
    {hReal : (Fin r → ℝ) → ℝ} (hLip_h : LocallyLipschitz hReal)
    (hreg : ∀ Y ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r),
      VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty (fun z ↦ (hReal z : EReal))) Y ⊆
        VariationalAnalysis.innerFrechetSubdiff (rowSepPenalty (fun z ↦ (hReal z : EReal))) Y)
    (hsa : IsMatrixSemialgebraicEReal (stiefelCompositeObj f (fun z ↦ (hReal z : EReal))))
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
    (hX_succ : ∀ t, X (t + 1) = blockUpdate (X t) (B t).toEmbedding (V t)) :
    let hRow : (Fin r → ℝ) → EReal := fun z ↦ (hReal z : EReal)
    ∃ (X_bar : Matrix (Fin n) (Fin r) ℝ) (t₀ : ℕ) (η : ℝ) (ψ : ℝ → ℝ)
        (U : Set (Matrix (Fin n) (Fin r) ℝ)),
      X_bar ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧
      Tendsto X atTop (𝓝 X_bar) ∧
      IsCriticalPoint (compositeObj f hRow) X_bar ∧
      VariationalAnalysis.SatisfiesSubdiffKLOn (stiefelCompositeObj f hRow) U
        ((compositeObj f hRow X_bar).toReal) η ψ ∧
      (∀ t ≥ t₀ + 1, X t ∈ U ∧
        (compositeObj f hRow (X t)).toReal < (compositeObj f hRow X_bar).toReal + η) ∧
      (∀ t, (compositeObj f hRow X_bar).toReal ≤ (compositeObj f hRow (X t)).toReal) ∧
      Summable (fun t ↦ ‖V t - 1‖) ∧
      Summable (fun t ↦ ‖X (t + 1) - X t‖) ∧
      (∀ t, ∑ i ∈ Finset.Ico (t₀ + 1) (t + 1), ‖X (i + 1) - X i‖ ≤
        2 * Real.sqrt n + (4 * gammaConst n n * phiConst lf lh Lf θ / θ) *
          ψ ((compositeObj f hRow (X (t₀ + 1))).toReal - (compositeObj f hRow X_bar).toReal)) ∧
      ∃ C : ℝ, ∀ t, ∑ i ∈ Finset.Ico 1 (t + 1), ‖X (i + 1) - X i‖ ≤ C :=
  obcd_kl_finite_length_fullBlock hn hf hLip_h hreg
    (isSubdiffKLFun_of_isMatrixSemialgebraicEReal hsa) hθ hlf hlh hLip_grad hX₀ hQ_symm hQ_psd
    hQ_norm hV hX_succ

end GlobalFullBlockKL

end Papers.arxiv_2304_03641
