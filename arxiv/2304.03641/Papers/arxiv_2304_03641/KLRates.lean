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

public import Papers.arxiv_2304_03641.FullBlockKL

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Kurdyka–Łojasiewicz Convergence Rates (Theorem 4.8)

This module formalizes the Kurdyka–Łojasiewicz (`KL`) last-iterate convergence rates of
Theorem 4.8 (`\label{theorem:conv:KL:KL}`, `L964–980`, Remark `L983–985`, Appendix F.5
`L3750–3839`) of Ganzhao Yuan, *"A Block Coordinate Descent Method for Nonsmooth Composite
Optimization under Orthogonality Constraints"* (`arXiv:2304.03641v4`,
`iclr2026_conference.tex`). A concrete $\mathrm{St}(2, 1)$
non-vacuity witness is formalized in `Papers.«arxiv-2304.03641».FullBlockWitness`.

## Main declarations

* `kl_convergence_rate_finite`: Theorem 4.8(a) ($\sigma = 0$), proving finite-step stabilization of
  the objective value, step matrices `V t = 1`, and iterates `X t = X_bar`.
* `kl_convergence_rate_linear`: Theorem 4.8(b) ($\sigma \in (0, 1/2]$), proving linear/geometric
  convergence $\|X^t - \bar{X}\|_F \le \iota \tau^t$ for $\iota > 0$ and $\tau \in [0, 1)$.
* `kl_convergence_rate_sublinear`: Theorem 4.8(c) ($\sigma \in (1/2, 1)$), proving polynomial
  sublinear convergence $\|X^t - \bar{X}\|_F \le \iota t^{-(1 - \sigma)/(2\sigma - 1)}$ for
  $\iota > 0$.
* `obcd_fullBlock_semialgebraic_convergence_rates`: combined convergence-rate theorem (Theorem 4.8
  and Remark `L983–985`) for any matrix-semialgebraic full-block `OBCD-Exact` ($k = n \ge 2$)
  trajectory.

## Source correspondence

Corresponds to `iclr2026_conference.tex` (`arXiv:2304.03641v4`):
* Theorem 4.8 (`\label{theorem:conv:KL:KL}`, `L964–980`, Remark `L983–985`, Appendix F.5
  `L3750–3839`) -> `kl_convergence_rate_finite`, `kl_convergence_rate_linear`,
  `kl_convergence_rate_sublinear`, `obcd_fullBlock_semialgebraic_convergence_rates` (for
  full-block `OBCD-Exact`, $k = n \ge 2$).
-/

public section

open Filter
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Topology Kronecker NNReal Pointwise

namespace Papers.arxiv_2304_03641

attribute [local instance] Matrix.frobeniusInnerProductSpace

/-! ### 1. Tail-Sum and Power-Profile KL Helpers -/

section TailSumHelpers

private lemma orderEmb_self_eq_id_kr {n : ℕ} (B : Fin n ↪o Fin n) (i : Fin n) : B i = i := by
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

private lemma allKBlocks_self_eq_singleton_kr (n : ℕ) (B : Fin n ↪o Fin n) :
    allKBlocks n n = {B} := by
  have hB : ∀ B' : Fin n ↪o Fin n, B' = B := fun B' ↦ by
    ext i; rw [orderEmb_self_eq_id_kr B' i, orderEmb_self_eq_id_kr B i]
  ext B'; simp only [mem_allKBlocks, Finset.mem_singleton, true_iff]; exact hB B'

private lemma blockIndMat_orderEmb_self_eq_one_kr {n : ℕ} (B : Fin n ↪o Fin n) :
    blockIndMat B.toEmbedding = 1 := by
  ext i j
  rw [blockIndMat_apply, RelEmbedding.coe_toEmbedding, orderEmb_self_eq_id_kr B j, Matrix.one_apply]
  exact if_congr eq_comm rfl rfl

private lemma gammaConst_self_eq_one_kr (n : ℕ) : gammaConst n n = 1 := by
  rw [gammaConst_def, Nat.choose_self n, Nat.choose_self (n - 2)]
  norm_num

private lemma coe_finset_sum_ereal_kr {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ((∑ i ∈ s, g i : ℝ) : EReal) = ∑ i ∈ s, (g i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma compositeObj_toReal_eq_kr {n r : ℕ} (f : Matrix (Fin n) (Fin r) ℝ → ℝ)
    (hReal : (Fin r → ℝ) → ℝ) (X : Matrix (Fin n) (Fin r) ℝ) :
    (compositeObj f (fun z ↦ (hReal z : EReal)) X).toReal = f X + ∑ i : Fin n, hReal (X i) := by
  rw [compositeObj_def, rowSepPenalty_def, ← coe_finset_sum_ereal_kr, ← EReal.coe_add,
    EReal.toReal_coe]

private lemma rowSepPenalty_coe_ne_top_kr {n r : ℕ} (hReal : (Fin r → ℝ) → ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) :
    rowSepPenalty (fun z ↦ (hReal z : EReal)) X ≠ ⊤ := by
  rw [rowSepPenalty_def, ← coe_finset_sum_ereal_kr]; exact EReal.coe_ne_top _

private lemma stiefelCompositeObj_eq_coe_of_mem_kr {n r : ℕ}
    (f : Matrix (Fin n) (Fin r) ℝ → ℝ) (hReal : (Fin r → ℝ) → ℝ)
    {X : Matrix (Fin n) (Fin r) ℝ} (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) :
    stiefelCompositeObj f (fun z ↦ (hReal z : EReal)) X =
      ((f X + ∑ i : Fin n, hReal (X i) : ℝ) : EReal) := by
  rw [stiefelCompositeObj_of_mem _ _ hX, compositeObj_def, rowSepPenalty_def,
    ← coe_finset_sum_ereal_kr, ← EReal.coe_add]

private lemma nonempty_limitingSubdiff_of_inner_kr {n r : ℕ}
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

private lemma continuous_compositeObj_toReal_kr {n r : ℕ}
    {f : Matrix (Fin n) (Fin r) ℝ → ℝ} (hf_cont : Continuous f)
    {hReal : (Fin r → ℝ) → ℝ} (hLip_h : LocallyLipschitz hReal) :
    Continuous (fun X : Matrix (Fin n) (Fin r) ℝ ↦
      (compositeObj f (fun z ↦ (hReal z : EReal)) X).toReal) := by
  have heq : (fun X : Matrix (Fin n) (Fin r) ℝ ↦
      (compositeObj f (fun z ↦ (hReal z : EReal)) X).toReal) =
      fun X ↦ f X + ∑ i : Fin n, hReal (X i) :=
    funext fun X ↦ compositeObj_toReal_eq_kr f hReal X
  rw [heq]
  exact hf_cont.add (continuous_finsetSum Finset.univ fun i _ ↦
    hLip_h.continuous.comp (continuous_apply i))

private lemma antitone_obj_of_obcd {n r : ℕ}
    {f : Matrix (Fin n) (Fin r) ℝ → ℝ}
    {gradf : Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin r) ℝ}
    {H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ} {Lf : ℝ}
    (hf : SmoothBlockMajorization f gradf H Lf)
    (hReal : (Fin r → ℝ) → ℝ) {θ : ℝ} (hθ : 0 < θ)
    {X : ℕ → Matrix (Fin n) (Fin r) ℝ} {B : ℕ → Fin n ↪o Fin n}
    {Q : ℕ → Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ}
    {V : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hX_mem : ∀ t, X t ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (hQ_psd : ∀ t, (Q t - reducedHessian H (X t) (B t).toEmbedding).PosSemidef)
    (hV : ∀ t, V t ∈ exactBlockMinSet (gradf (X t)) (fun z ↦ (hReal z : EReal))
      (X t) (B t).toEmbedding (Q t) θ)
    (hX_succ : ∀ t, X (t + 1) = blockUpdate (X t) (B t).toEmbedding (V t)) :
    let hRow : (Fin r → ℝ) → EReal := fun z ↦ (hReal z : EReal)
    (∀ t, (θ / 2 : ℝ) * ‖V t - 1‖ ^ 2 ≤
      (compositeObj f hRow (X t)).toReal - (compositeObj f hRow (X (t + 1))).toReal) ∧
    Antitone (fun t ↦ (compositeObj f hRow (X t)).toReal) := by
  intro hRow
  have hbot : ∀ z, hRow z ≠ ⊥ := fun z ↦ EReal.coe_ne_bot _
  have hdesc : ∀ t, (θ / 2 : ℝ) * ‖V t - 1‖ ^ 2 ≤
      (compositeObj f hRow (X t)).toReal - (compositeObj f hRow (X (t + 1))).toReal := fun t ↦ by
    obtain ⟨hVt_st, hVt_min⟩ := mem_exactBlockMinSet_iff.mp (hV t)
    have hdec := obcdExact_sufficient_decrease hf hbot (hX_mem t)
      (rowSepPenalty_coe_ne_top_kr hReal (X t)) (B t).toEmbedding (hQ_psd t) hθ.le
      hVt_st (hVt_min Matrix.isOrthonormalCols_one)
    rw [← hX_succ t] at hdec
    linarith [hdec.2.2.2]
  refine ⟨hdesc, antitone_nat_of_succ_le fun t ↦ ?_⟩
  have hnn : 0 ≤ (θ / 2 : ℝ) * ‖V t - 1‖ ^ 2 := by positivity
  linarith [hdesc t]

private lemma le_obj_of_tendsto {n r : ℕ}
    {f : Matrix (Fin n) (Fin r) ℝ → ℝ}
    {gradf : Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin r) ℝ}
    {H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ} {Lf : ℝ}
    (hf : SmoothBlockMajorization f gradf H Lf)
    {hReal : (Fin r → ℝ) → ℝ} (hLip_h : LocallyLipschitz hReal) {θ : ℝ} (hθ : 0 < θ)
    {X : ℕ → Matrix (Fin n) (Fin r) ℝ} {B : ℕ → Fin n ↪o Fin n}
    {Q : ℕ → Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ}
    {V : ℕ → Matrix (Fin n) (Fin n) ℝ} {X_bar : Matrix (Fin n) (Fin r) ℝ}
    (hX_mem : ∀ t, X t ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (hQ_psd : ∀ t, (Q t - reducedHessian H (X t) (B t).toEmbedding).PosSemidef)
    (hV : ∀ t, V t ∈ exactBlockMinSet (gradf (X t)) (fun z ↦ (hReal z : EReal))
      (X t) (B t).toEmbedding (Q t) θ)
    (hX_succ : ∀ t, X (t + 1) = blockUpdate (X t) (B t).toEmbedding (V t))
    (hX_tend : Tendsto X atTop (𝓝 X_bar)) :
    ∀ t, (compositeObj f (fun z ↦ (hReal z : EReal)) X_bar).toReal ≤
      (compositeObj f (fun z ↦ (hReal z : EReal)) (X t)).toReal := by
  let Freal : Matrix (Fin n) (Fin r) ℝ → ℝ :=
    fun Y ↦ (compositeObj f (fun z ↦ (hReal z : EReal)) Y).toReal
  have hanti : Antitone (fun s ↦ Freal (X s)) :=
    (antitone_obj_of_obcd hf hReal hθ hX_mem hQ_psd hV hX_succ).2
  have hcont : Continuous Freal := continuous_compositeObj_toReal_kr hf.contDiff.continuous hLip_h
  have htend : Tendsto (fun s ↦ Freal (X s)) atTop (𝓝 (Freal X_bar)) :=
    hcont.continuousAt.tendsto.comp hX_tend
  intro t
  exact le_of_tendsto htend (eventually_atTop.mpr ⟨t, fun s hs ↦ hanti hs⟩)

private lemma deriv_power_profile_of_pos {c σ u : ℝ} (hu : 0 < u) :
    deriv (fun x : ℝ ↦ c * x ^ (1 - σ)) u = c * (1 - σ) * u ^ (-σ) := by
  have hd : HasDerivAt (fun x : ℝ ↦ c * x ^ (1 - σ)) (c * ((1 - σ) * u ^ ((1 - σ) - 1))) u :=
    (Real.hasDerivAt_rpow_const (Or.inl hu.ne')).const_mul c
  rw [show (1 - σ) - 1 = -σ by ring] at hd
  rw [hd.deriv, mul_assoc]

private lemma kl_grad_bound_fullBlock {n r : ℕ} (hn : 2 ≤ n)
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
    (hQ_norm : ∀ t, (Q t).spectralNorm ≤ Lf)
    (hV : ∀ t, V t ∈ exactBlockMinSet (gradf (X t)) (fun z ↦ (hReal z : EReal))
      (X t) (B t).toEmbedding (Q t) θ)
    (hX_succ : ∀ t, X (t + 1) = blockUpdate (X t) (B t).toEmbedding (V t))
    {U : Set (Matrix (Fin n) (Fin r) ℝ)} {F_bar η : ℝ} {ψ : ℝ → ℝ}
    (hKL : VariationalAnalysis.SatisfiesSubdiffKLOn
      (stiefelCompositeObj f (fun z ↦ (hReal z : EReal))) U F_bar η ψ)
    {i : ℕ} (hi_pos : 1 ≤ i) (hiU : X i ∈ U)
    (hr_pos : 0 < (compositeObj f (fun z ↦ (hReal z : EReal)) (X i)).toReal - F_bar)
    (hlt_i : (compositeObj f (fun z ↦ (hReal z : EReal)) (X i)).toReal < F_bar + η) :
    1 ≤ deriv ψ ((compositeObj f (fun z ↦ (hReal z : EReal)) (X i)).toReal - F_bar) *
      (gammaConst n n * phiConst lf lh Lf θ * ‖V (i - 1) - 1‖) := by
  let hRow : (Fin r → ℝ) → EReal := fun z ↦ (hReal z : EReal)
  have hbot : ∀ z, hRow z ≠ ⊥ := fun z ↦ EReal.coe_ne_bot _
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  simp only [Nat.succ_sub_succ_eq_sub, tsub_zero]
  obtain ⟨hVi_st, _⟩ := mem_exactBlockMinSet_iff.mp (hV m)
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
  have hgamma : gammaConst n n = 1 := gammaConst_self_eq_one_kr n
  rw [add_sub_cancel_left, allKBlocks_self_eq_singleton_kr n (B m), Finset.card_singleton,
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
    refine nonempty_limitingSubdiff_of_inner_kr _ _ ?_
    refine ⟨gradf (X (m + 1)) + Hnext,
      innerLimitingSubdiff_add_normal_subset_stiefelCompositeObj hf hbot (hX_mem (m + 1))
        (hreg _ (hX_mem (m + 1))) ?_⟩
    exact ⟨gradf (X (m + 1)) + Hnext, hG_mem, 0,
      (Matrix.stiefelNormalSubspace (X (m + 1))).zero_mem, add_zero _⟩
  have hst_eq := stiefelCompositeObj_eq_coe_of_mem_kr f hReal (hX_mem (m + 1))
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
  have hr_lt_eta : (compositeObj f hRow (X (m + 1))).toReal - F_bar < η :=
    sub_lt_iff_lt_add'.mpr hlt_i
  have hderiv_pos : 0 < deriv ψ ((compositeObj f hRow (X (m + 1))).toReal - F_bar) :=
    hKL.1.deriv_pos ⟨hr_pos, hr_lt_eta⟩
  have hkl_dist : 1 ≤ deriv ψ ((compositeObj f hRow (X (m + 1))).toReal - F_bar) * Metric.infDist 0
      (VariationalAnalysis.limitingSubdiff (stiefelCompositeObj f hRow) (X (m + 1))) :=
    (VariationalAnalysis.infDist_zero_limitingSubdiff_iff_forall_le hst_ne hderiv_pos.le).mp hkl_all
  exact hkl_dist.trans (mul_le_mul_of_nonneg_left hdist_stiefel hderiv_pos.le)

private lemma phiConst_nonneg_of_fullBlock {n r : ℕ}
    {gradf : Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin r) ℝ}
    {hReal : (Fin r → ℝ) → ℝ} (hLip_h : LocallyLipschitz hReal)
    {lf lh Lf θ : ℝ} (hθ : 0 < θ) (hLf : 0 < Lf)
    (hlf : ∀ Y ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r), (gradf Y).spectralNorm ≤ lf)
    (hlh : ∀ Y ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r),
      ∀ Hmat ∈ VariationalAnalysis.innerLimitingSubdiff
        (rowSepPenalty (fun z ↦ (hReal z : EReal))) Y, Hmat.spectralNorm ≤ lh)
    {X : ℕ → Matrix (Fin n) (Fin r) ℝ} {B : ℕ → Fin n ↪o Fin n}
    {Q : ℕ → Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ}
    {V : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hX_mem : ∀ t, X t ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (hQ_symm : ∀ t, (Q t).IsSymm)
    (hV : ∀ t, V t ∈ exactBlockMinSet (gradf (X t)) (fun z ↦ (hReal z : EReal))
      (X t) (B t).toEmbedding (Q t) θ)
    (hX_succ : ∀ t, X (t + 1) = blockUpdate (X t) (B t).toEmbedding (V t)) :
    0 ≤ phiConst lf lh Lf θ := by
  obtain ⟨H₀, hH₀, _⟩ := exists_kkt_of_mem_exactBlockMinSet_of_locallyLipschitz
    (gradf (X 0)) hLip_h (X 0) (B 0).toEmbedding (hQ_symm 0) θ (hV 0)
  have hlf0 : 0 ≤ lf := (Matrix.spectralNorm_nonneg _).trans (hlf (X 0) (hX_mem 0))
  have hlh0 : 0 ≤ lh := (Matrix.spectralNorm_nonneg _).trans
    (hlh (X 1) (hX_mem 1) H₀ (by rw [hX_succ 0]; exact hH₀))
  have hLf0 : 0 ≤ Lf := hLf.le
  rw [phiConst_def]; linarith

private lemma rseq_rpow_le_of_kl {n r : ℕ} (hn : 2 ≤ n)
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
    (hQ_norm : ∀ t, (Q t).spectralNorm ≤ Lf)
    (hV : ∀ t, V t ∈ exactBlockMinSet (gradf (X t)) (fun z ↦ (hReal z : EReal))
      (X t) (B t).toEmbedding (Q t) θ)
    (hX_succ : ∀ t, X (t + 1) = blockUpdate (X t) (B t).toEmbedding (V t))
    {U : Set (Matrix (Fin n) (Fin r) ℝ)} {F_bar η c σ : ℝ}
    (hKL : VariationalAnalysis.SatisfiesSubdiffKLOn
      (stiefelCompositeObj f (fun z ↦ (hReal z : EReal))) U F_bar η
      (fun u ↦ c * u ^ (1 - σ)))
    {t : ℕ} (ht_pos : 1 ≤ t) (htU : X t ∈ U)
    (hr_pos : 0 < (compositeObj f (fun z ↦ (hReal z : EReal)) (X t)).toReal - F_bar)
    (hlt_t : (compositeObj f (fun z ↦ (hReal z : EReal)) (X t)).toReal < F_bar + η) :
    ((compositeObj f (fun z ↦ (hReal z : EReal)) (X t)).toReal - F_bar) ^ σ ≤
      c * (1 - σ) * (gammaConst n n * phiConst lf lh Lf θ) * ‖V (t - 1) - 1‖ := by
  let rv : ℝ := (compositeObj f (fun z ↦ (hReal z : EReal)) (X t)).toReal - F_bar
  have hkl_t := kl_grad_bound_fullBlock hn hf hLip_h hreg hθ hlf hlh hLip_grad
    hX_mem hQ_symm hQ_norm hV hX_succ hKL ht_pos htU hr_pos hlt_t
  rw [deriv_power_profile_of_pos hr_pos] at hkl_t
  have hrtσ_pos : 0 < rv ^ σ := Real.rpow_pos_of_pos hr_pos σ
  have hmul := mul_le_mul_of_nonneg_left hkl_t hrtσ_pos.le
  have h1 : rv ^ σ * rv ^ (-σ) = 1 := by
    rw [← Real.rpow_add hr_pos, add_neg_cancel, Real.rpow_zero]
  have hcancel : rv ^ σ * (c * (1 - σ) * rv ^ (-σ) *
      (gammaConst n n * phiConst lf lh Lf θ * ‖V (t - 1) - 1‖)) =
      c * (1 - σ) * (gammaConst n n * phiConst lf lh Lf θ) * ‖V (t - 1) - 1‖ := by
    calc rv ^ σ * (c * (1 - σ) * rv ^ (-σ) *
          (gammaConst n n * phiConst lf lh Lf θ * ‖V (t - 1) - 1‖))
        = c * (1 - σ) * (gammaConst n n * phiConst lf lh Lf θ) * ‖V (t - 1) - 1‖ *
            (rv ^ σ * rv ^ (-σ)) := by ring
      _ = c * (1 - σ) * (gammaConst n n * phiConst lf lh Lf θ) * ‖V (t - 1) - 1‖ := by
          rw [h1, mul_one]
  exact (le_trans (le_of_eq (mul_one _).symm) hmul).trans_eq hcancel

private lemma tailSum_summable {n : ℕ} {V : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hs_V : Summable (fun t ↦ ‖V t - 1‖)) (t : ℕ) :
    Summable (fun j : ℕ ↦ ‖V (t + j) - 1‖) := by
  simpa only [add_comm t] using (summable_nat_add_iff t).mpr hs_V

private lemma tailSum_eq_norm_add_succ {n : ℕ} {V : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hs_V : Summable (fun t ↦ ‖V t - 1‖)) (t : ℕ) :
    (∑' j : ℕ, ‖V (t + j) - 1‖) = ‖V t - 1‖ + ∑' j : ℕ, ‖V ((t + 1) + j) - 1‖ := by
  rw [(tailSum_summable hs_V t).tsum_eq_zero_add, add_zero]
  congr 1
  exact tsum_congr fun j ↦ by rw [show t + (j + 1) = (t + 1) + j by omega]

private lemma tailSum_antitone {n : ℕ} {V : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hs_V : Summable (fun t ↦ ‖V t - 1‖)) :
    Antitone (fun t ↦ ∑' j : ℕ, ‖V (t + j) - 1‖) :=
  antitone_nat_of_succ_le fun t ↦ by
    have heq := tailSum_eq_norm_add_succ hs_V t
    linarith [norm_nonneg (V t - 1)]

private lemma norm_sub_tend_le_tailSum {n r : ℕ}
    {X : ℕ → Matrix (Fin n) (Fin r) ℝ} {V : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {X_bar : Matrix (Fin n) (Fin r) ℝ}
    (hs_V : Summable (fun t ↦ ‖V t - 1‖))
    (hstep_le : ∀ t, ‖X (t + 1) - X t‖ ≤ ‖V t - 1‖)
    (hX_tend : Tendsto X atTop (𝓝 X_bar)) (t : ℕ) :
    ‖X t - X_bar‖ ≤ ∑' j : ℕ, ‖V (t + j) - 1‖ := by
  have hfin : ∀ m : ℕ, ‖X t - X (t + m)‖ ≤ ∑' j : ℕ, ‖V (t + j) - 1‖ := fun m ↦ by
    have htri : ‖X t - X (t + m)‖ ≤ ∑ j ∈ Finset.range m, ‖X (t + j + 1) - X (t + j)‖ := by
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep : X t - X (t + (m + 1)) =
            (X t - X (t + m)) - (X (t + m + 1) - X (t + m)) := by
          rw [show t + (m + 1) = t + m + 1 by omega]; abel
        rw [Finset.sum_range_succ, hstep]
        exact (norm_sub_le _ _).trans (add_le_add ih le_rfl)
    have hle_sum : ∑ j ∈ Finset.range m, ‖X (t + j + 1) - X (t + j)‖ ≤
        ∑ j ∈ Finset.range m, ‖V (t + j) - 1‖ :=
      Finset.sum_le_sum fun j _ ↦ hstep_le (t + j)
    have hle_tsum : ∑ j ∈ Finset.range m, ‖V (t + j) - 1‖ ≤ ∑' j : ℕ, ‖V (t + j) - 1‖ :=
      (tailSum_summable hs_V t).sum_le_tsum (Finset.range m) fun _ _ ↦ norm_nonneg _
    exact htri.trans (hle_sum.trans hle_tsum)
  have htend : Tendsto (fun m ↦ ‖X t - X (t + m)‖) atTop (𝓝 ‖X t - X_bar‖) :=
    ((tendsto_const_nhds.sub (hX_tend.comp (tendsto_add_atTop_nat t))).norm).congr fun m ↦ by
      dsimp only [Function.comp_apply]; rw [add_comm m t]
  exact le_of_tendsto htend (Eventually.of_forall hfin)

private lemma sum_range_sub_succ_kr (g : ℕ → ℝ) (t m : ℕ) :
    ∑ j ∈ Finset.range m, (g (t + j) - g (t + j + 1)) = g t - g (t + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show t + (m + 1) = t + m + 1 by omega]
    ring

private lemma tailSum_le_kl {n : ℕ} {V : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hs_V : Summable (fun t ↦ ‖V t - 1‖))
    {t₀ : ℕ} {M : ℝ} (hM : 0 ≤ M) {g : ℕ → ℝ} (hg_nn : ∀ i ≥ t₀ + 1, 0 ≤ g i)
    (hstep : ∀ i ≥ t₀ + 1, 2 * ‖V i - 1‖ ≤ ‖V (i - 1) - 1‖ + M * (g i - g (i + 1)))
    {t : ℕ} (ht : t₀ + 1 ≤ t) :
    (∑' j : ℕ, ‖V (t + j) - 1‖) ≤ ‖V (t - 1) - 1‖ + M * g t := by
  have hfin : ∀ m : ℕ, ∑ j ∈ Finset.range m, ‖V (t + j) - 1‖ ≤ ‖V (t - 1) - 1‖ + M * g t := by
    intro m
    cases m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact add_nonneg (norm_nonneg _) (mul_nonneg hM (hg_nn t ht))
    | succ k =>
      let s : ℕ → ℝ := fun i ↦ ‖V i - 1‖
      have hsum2 : 2 * ∑ j ∈ Finset.range (k + 1), s (t + j) ≤
          ∑ j ∈ Finset.range (k + 1), s (t + j - 1) +
            M * ∑ j ∈ Finset.range (k + 1), (g (t + j) - g (t + j + 1)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ ↦ hstep (t + j) (by omega)
      have hshift : ∑ j ∈ Finset.range (k + 1), s (t + j - 1) =
          (∑ j ∈ Finset.range k, s (t + j)) + s (t - 1) := by
        rw [Finset.sum_range_succ', add_zero]
        exact congrArg (· + s (t - 1))
          (Finset.sum_congr rfl fun j _ ↦ by rw [show t + (j + 1) - 1 = t + j by omega])
      have hsplit : ∑ j ∈ Finset.range (k + 1), s (t + j) =
          (∑ j ∈ Finset.range k, s (t + j)) + s (t + k) :=
        Finset.sum_range_succ _ k
      have htele : ∑ j ∈ Finset.range (k + 1), (g (t + j) - g (t + j + 1)) =
          g t - g (t + (k + 1)) :=
        sum_range_sub_succ_kr g t (k + 1)
      have hgnn : 0 ≤ g (t + (k + 1)) := hg_nn (t + (k + 1)) (by omega)
      have hsnn : 0 ≤ s (t + k) := norm_nonneg _
      have hmnn : 0 ≤ M * g (t + (k + 1)) := mul_nonneg hM hgnn
      rw [hshift, htele] at hsum2
      change ∑ j ∈ Finset.range (k + 1), s (t + j) ≤ s (t - 1) + M * g t
      linarith [show M * (g t - g (t + (k + 1))) = M * g t - M * g (t + (k + 1)) by ring]
  exact le_of_tendsto (tailSum_summable hs_V t).hasSum.tendsto_sum_nat (Eventually.of_forall hfin)

private lemma eq_limit_of_tailSum_eq_zero {n r : ℕ}
    {X : ℕ → Matrix (Fin n) (Fin r) ℝ} {V : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {X_bar : Matrix (Fin n) (Fin r) ℝ}
    (hs_V : Summable (fun t ↦ ‖V t - 1‖))
    (hstep_le : ∀ t, ‖X (t + 1) - X t‖ ≤ ‖V t - 1‖)
    (hX_tend : Tendsto X atTop (𝓝 X_bar)) {T₁ : ℕ}
    (hzero : ∑' j : ℕ, ‖V (T₁ + j) - 1‖ = 0) :
    ∀ t ≥ T₁, ‖V t - 1‖ = 0 ∧ X t = X_bar := by
  have hall_zero : ∀ j : ℕ, ‖V (T₁ + j) - 1‖ = 0 := fun j ↦
    le_antisymm
      (((tailSum_summable hs_V T₁).le_tsum j fun _ _ ↦ norm_nonneg _).trans hzero.le)
      (norm_nonneg _)
  have hV0 : ∀ t ≥ T₁, ‖V t - 1‖ = 0 := fun t ht ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact hall_zero j
  have hX_const : ∀ t ≥ T₁, ∀ m : ℕ, X (t + m) = X t := fun t ht m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : ‖X (t + m + 1) - X (t + m)‖ = 0 :=
        le_antisymm ((hstep_le (t + m)).trans (by rw [hV0 (t + m) (by omega)])) (norm_nonneg _)
      have h2 : X (t + m + 1) = X (t + m) := sub_eq_zero.mp (norm_eq_zero.mp h1)
      rw [show t + (m + 1) = t + m + 1 by omega, h2, ih]
  intro t ht
  refine ⟨hV0 t ht, ?_⟩
  have htend : Tendsto (fun _ : ℕ ↦ X t) atTop (𝓝 X_bar) :=
    (hX_tend.comp (tendsto_add_atTop_nat t)).congr fun m ↦ by
      dsimp [Function.comp_apply]; rw [add_comm m t, hX_const t ht m]
  exact tendsto_nhds_unique tendsto_const_nhds htend

private lemma obj_sub_pos_of_tailSum_pos {n r : ℕ}
    {f : Matrix (Fin n) (Fin r) ℝ → ℝ}
    {gradf : Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin r) ℝ}
    {H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ} {Lf : ℝ}
    (hf : SmoothBlockMajorization f gradf H Lf)
    {hReal : (Fin r → ℝ) → ℝ} (hLip_h : LocallyLipschitz hReal) {θ : ℝ} (hθ : 0 < θ)
    {X : ℕ → Matrix (Fin n) (Fin r) ℝ} {B : ℕ → Fin n ↪o Fin n}
    {Q : ℕ → Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ}
    {V : ℕ → Matrix (Fin n) (Fin n) ℝ} {X_bar : Matrix (Fin n) (Fin r) ℝ}
    (hX_mem : ∀ t, X t ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (hQ_psd : ∀ t, (Q t - reducedHessian H (X t) (B t).toEmbedding).PosSemidef)
    (hV : ∀ t, V t ∈ exactBlockMinSet (gradf (X t)) (fun z ↦ (hReal z : EReal))
      (X t) (B t).toEmbedding (Q t) θ)
    (hX_succ : ∀ t, X (t + 1) = blockUpdate (X t) (B t).toEmbedding (V t))
    (hX_tend : Tendsto X atTop (𝓝 X_bar))
    (hΔ_pos : ∀ t, 0 < ∑' j : ℕ, ‖V (t + j) - 1‖) (t : ℕ) :
    0 < (compositeObj f (fun z ↦ (hReal z : EReal)) (X t)).toReal -
      (compositeObj f (fun z ↦ (hReal z : EReal)) X_bar).toReal := by
  let hRow : (Fin r → ℝ) → EReal := fun z ↦ (hReal z : EReal)
  have hlow := le_obj_of_tendsto hf hLip_h hθ hX_mem hQ_psd hV hX_succ hX_tend
  have ⟨hdesc, hanti⟩ := antitone_obj_of_obcd hf hReal hθ hX_mem hQ_psd hV hX_succ
  rcases eq_or_lt_of_le (sub_nonneg.mpr (hlow t)) with hr0 | hr_pos
  · exfalso
    have hV_zero : ∀ j : ℕ, ‖V (t + j) - 1‖ = 0 := fun j ↦ by
      have h1 : (compositeObj f hRow (X (t + j))).toReal ≤
          (compositeObj f hRow (X t)).toReal := hanti (Nat.le_add_right t j)
      have h2 : (compositeObj f hRow X_bar).toReal ≤
          (compositeObj f hRow (X (t + j + 1))).toReal := hlow (t + j + 1)
      have h3 : (θ / 2 : ℝ) * ‖V (t + j) - 1‖ ^ 2 ≤ 0 := by
        linarith [hdesc (t + j)]
      have h4 : ‖V (t + j) - 1‖ ^ 2 ≤ 0 :=
        (mul_le_mul_iff_right₀ (by positivity : 0 < θ / 2)).mp (by linarith)
      exact sq_eq_zero_iff.mp (le_antisymm h4 (sq_nonneg _))
    have hts : (∑' j : ℕ, ‖V (t + j) - 1‖) = 0 := by simp only [hV_zero, tsum_zero]
    linarith [hΔ_pos t]
  · exact hr_pos

private lemma stiefel_mem_of_obcd {n r k : ℕ}
    {gradf : Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin r) ℝ}
    {hRow : (Fin r → ℝ) → EReal} {θ : ℝ}
    {X : ℕ → Matrix (Fin n) (Fin r) ℝ} {B : ℕ → Fin k ↪o Fin n}
    {Q : ℕ → Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ}
    {V : ℕ → Matrix (Fin k) (Fin k) ℝ}
    (hX₀ : X 0 ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (hV : ∀ t, V t ∈ exactBlockMinSet (gradf (X t)) hRow (X t) (B t).toEmbedding (Q t) θ)
    (hX_succ : ∀ t, X (t + 1) = blockUpdate (X t) (B t).toEmbedding (V t)) (t : ℕ) :
    X t ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) := by
  induction t with
  | zero => exact hX₀
  | succ t ih =>
    rw [hX_succ t]
    exact blockUpdate_mem_stiefelMatrixSet ih (B t).toEmbedding
      (mem_exactBlockMinSet_iff.mp (hV t)).1

end TailSumHelpers

/-! ### 2. Convergence Rates for Full-Block `OBCD-Exact` (Theorem 4.8 Parts (a)–(c)) -/

section ConvergenceRates

/-- **Theorem 4.8(a)** (`\label{theorem:conv:KL:KL}`,
`iclr2026_conference.tex:964–970`, Remark `L983–985`, Appendix F.5
`L3750–3839`, `arXiv:2304.03641v4`, `σ = 0`): when the desingularizing function
is linear ($\psi(u) = c u$, $\sigma = 0$), every full-block `OBCD-Exact` ($k = n \ge 2$) sequence
converges in a finite number of steps: there exists $T_1$ such that for all $t \ge T_1$,
$F(X^t) = F(\bar{X})$, $V^t = I_n$, and $X^t = \bar{X}$. -/
theorem kl_convergence_rate_finite {n r : ℕ} (hn : 2 ≤ n)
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
    {V : ℕ → Matrix (Fin n) (Fin n) ℝ} {X_bar : Matrix (Fin n) (Fin r) ℝ}
    (hX₀ : X 0 ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (hQ_symm : ∀ t, (Q t).IsSymm)
    (hQ_psd : ∀ t, (Q t - reducedHessian H (X t) (B t).toEmbedding).PosSemidef)
    (hQ_norm : ∀ t, (Q t).spectralNorm ≤ Lf)
    (hV : ∀ t, V t ∈ exactBlockMinSet (gradf (X t)) (fun z ↦ (hReal z : EReal))
      (X t) (B t).toEmbedding (Q t) θ)
    (hX_succ : ∀ t, X (t + 1) = blockUpdate (X t) (B t).toEmbedding (V t))
    (hX_tend : Tendsto X atTop (𝓝 X_bar))
    {U : Set (Matrix (Fin n) (Fin r) ℝ)} {t₀ : ℕ} {η c : ℝ}
    (hKL : VariationalAnalysis.SatisfiesSubdiffKLOn
      (stiefelCompositeObj f (fun z ↦ (hReal z : EReal))) U
      ((compositeObj f (fun z ↦ (hReal z : EReal)) X_bar).toReal) η
      (fun u ↦ c * u ^ (1 - (0 : ℝ))))
    (hU : ∀ t ≥ t₀ + 1, X t ∈ U)
    (hlt_eta : ∀ t ≥ t₀ + 1,
      (compositeObj f (fun z ↦ (hReal z : EReal)) (X t)).toReal <
        (compositeObj f (fun z ↦ (hReal z : EReal)) X_bar).toReal + η) :
    let hRow : (Fin r → ℝ) → EReal := fun z ↦ (hReal z : EReal)
    ∃ T₁ : ℕ, ∀ t ≥ T₁,
      (compositeObj f hRow (X t)).toReal = (compositeObj f hRow X_bar).toReal ∧
      ‖V t - 1‖ = 0 ∧ X t = X_bar := by
  intro hRow
  have hX_mem := stiefel_mem_of_obcd hX₀ hV hX_succ
  have hlow := le_obj_of_tendsto hf hLip_h hθ hX_mem hQ_psd hV hX_succ hX_tend
  obtain ⟨_, hstep_le, _, _, _, _, hs_V, _⟩ :=
    obcd_kl_finite_length_fullBlock_of_satisfiesSubdiffKLOn hn hf hLip_h hreg hθ hlf hlh
      hLip_grad hX₀ hQ_symm hQ_psd hQ_norm hV hX_succ hKL hU hlow hlt_eta
  have ⟨hdesc, hanti⟩ := antitone_obj_of_obcd hf hReal hθ hX_mem hQ_psd hV hX_succ
  have hterm : ∃ T₁ : ℕ,
      (compositeObj f hRow (X T₁)).toReal ≤ (compositeObj f hRow X_bar).toReal := by
    by_contra hpos
    push Not at hpos
    let F_bar := (compositeObj f hRow X_bar).toReal
    have hgrad : ∀ t ≥ t₀ + 1,
        1 ≤ c * (gammaConst n n * phiConst lf lh Lf θ * ‖V (t - 1) - 1‖) := fun t ht ↦ by
      have hr_pos : 0 < (compositeObj f hRow (X t)).toReal - F_bar := sub_pos.mpr (hpos t)
      have hkl_i := kl_grad_bound_fullBlock hn hf hLip_h hreg hθ hlf hlh hLip_grad
        hX_mem hQ_symm hQ_norm hV hX_succ hKL (by omega : 1 ≤ t) (hU t ht) hr_pos (hlt_eta t ht)
      have hd : deriv (fun u : ℝ ↦ c * u ^ (1 - (0 : ℝ)))
          ((compositeObj f hRow (X t)).toReal - F_bar) = c := by
        rw [deriv_power_profile_of_pos hr_pos, sub_zero, neg_zero, Real.rpow_zero, mul_one, mul_one]
      rw [hd] at hkl_i
      linarith [hkl_i]
    have hV_tend0 : Tendsto (fun t ↦ c * (gammaConst n n * phiConst lf lh Lf θ * ‖V (t - 1) - 1‖))
        atTop (𝓝 0) := by
      have hshift : Tendsto (fun t : ℕ ↦ ‖V (t - 1) - 1‖) atTop (𝓝 0) :=
        hs_V.tendsto_atTop_zero.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun _ h ↦ by omega⟩)
      simpa using (hshift.const_mul (gammaConst n n * phiConst lf lh Lf θ)).const_mul c
    have hle0 : (1 : ℝ) ≤ 0 :=
      ge_of_tendsto hV_tend0 (eventually_atTop.mpr ⟨t₀ + 1, hgrad⟩)
    norm_num at hle0
  obtain ⟨T₁, hT₁⟩ := hterm
  have hobj_eq : ∀ t ≥ T₁,
      (compositeObj f hRow (X t)).toReal = (compositeObj f hRow X_bar).toReal := fun t ht ↦
    le_antisymm ((hanti ht).trans hT₁) (hlow t)
  have hV0 : ∀ t ≥ T₁, ‖V t - 1‖ = 0 := fun t ht ↦ by
    have hsq : (θ / 2 : ℝ) * ‖V t - 1‖ ^ 2 ≤ 0 := by
      have h1 := hdesc t
      rw [hobj_eq t ht, hobj_eq (t + 1) (by omega), sub_self] at h1
      exact h1
    have hsq0 : ‖V t - 1‖ ^ 2 ≤ 0 :=
      (mul_le_mul_iff_right₀ (by positivity : 0 < θ / 2)).mp (by linarith)
    exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
  have hX_const : ∀ t ≥ T₁, ∀ m : ℕ, X (t + m) = X t := fun t ht m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : ‖X (t + m + 1) - X (t + m)‖ = 0 :=
        le_antisymm ((hstep_le (t + m)).trans (by rw [hV0 (t + m) (by omega)])) (norm_nonneg _)
      have h2 : X (t + m + 1) = X (t + m) := sub_eq_zero.mp (norm_eq_zero.mp h1)
      rw [show t + (m + 1) = t + m + 1 by omega, h2, ih]
  refine ⟨T₁, fun t ht ↦ ⟨hobj_eq t ht, hV0 t ht, ?_⟩⟩
  have htend : Tendsto (fun _ : ℕ ↦ X t) atTop (𝓝 X_bar) :=
    (hX_tend.comp (tendsto_add_atTop_nat t)).congr fun m ↦ by
      dsimp [Function.comp_apply]; rw [add_comm m t, hX_const t ht m]
  exact tendsto_nhds_unique tendsto_const_nhds htend

/-- **Theorem 4.8(b)** (`\label{theorem:conv:KL:KL}`,
`iclr2026_conference.tex:973`, Remark `L983–985`, Appendix F.5
`L3750–3839`, `arXiv:2304.03641v4`, $\sigma \in (0, 1/2]$): when the
desingularizing function is $\psi(u) = c u^{1-\sigma}$ with $c > 0$ and $\sigma \in (0, 1/2]$,
every full-block `OBCD-Exact` ($k = n \ge 2$) sequence converges at least R-linearly: there exist
$\iota > 0$ and $\tau \in [0, 1)$ such that $\|X^t - \bar{X}\|_F \le \iota \tau^t$ for all
$t \in \mathbb{N}$. -/
theorem kl_convergence_rate_linear {n r : ℕ} (hn : 2 ≤ n)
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
    {V : ℕ → Matrix (Fin n) (Fin n) ℝ} {X_bar : Matrix (Fin n) (Fin r) ℝ}
    (hX₀ : X 0 ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (hQ_symm : ∀ t, (Q t).IsSymm)
    (hQ_psd : ∀ t, (Q t - reducedHessian H (X t) (B t).toEmbedding).PosSemidef)
    (hQ_norm : ∀ t, (Q t).spectralNorm ≤ Lf)
    (hV : ∀ t, V t ∈ exactBlockMinSet (gradf (X t)) (fun z ↦ (hReal z : EReal))
      (X t) (B t).toEmbedding (Q t) θ)
    (hX_succ : ∀ t, X (t + 1) = blockUpdate (X t) (B t).toEmbedding (V t))
    (hX_tend : Tendsto X atTop (𝓝 X_bar))
    {U : Set (Matrix (Fin n) (Fin r) ℝ)} {t₀ : ℕ} {η c σ : ℝ}
    (hc : 0 < c) (hσ : σ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hKL : VariationalAnalysis.SatisfiesSubdiffKLOn
      (stiefelCompositeObj f (fun z ↦ (hReal z : EReal))) U
      ((compositeObj f (fun z ↦ (hReal z : EReal)) X_bar).toReal) η
      (fun u ↦ c * u ^ (1 - σ)))
    (hU : ∀ t ≥ t₀ + 1, X t ∈ U)
    (hlt_eta : ∀ t ≥ t₀ + 1,
      (compositeObj f (fun z ↦ (hReal z : EReal)) (X t)).toReal <
        (compositeObj f (fun z ↦ (hReal z : EReal)) X_bar).toReal + η) :
    ∃ ι > (0 : ℝ), ∃ τ ∈ Set.Ico (0 : ℝ) 1, ∀ t : ℕ, ‖X t - X_bar‖ ≤ ι * τ ^ t := by
  let hRow : (Fin r → ℝ) → EReal := fun z ↦ (hReal z : EReal)
  have hX_mem := stiefel_mem_of_obcd hX₀ hV hX_succ
  have hlow := le_obj_of_tendsto hf hLip_h hθ hX_mem hQ_psd hV hX_succ hX_tend
  obtain ⟨_, hstep_le, hstep_kl, _, _, _, hs_V, _⟩ :=
    obcd_kl_finite_length_fullBlock_of_satisfiesSubdiffKLOn hn hf hLip_h hreg hθ hlf hlh
      hLip_grad hX₀ hQ_symm hQ_psd hQ_norm hV hX_succ hKL hU hlow hlt_eta
  let Δ : ℕ → ℝ := fun t ↦ ∑' j : ℕ, ‖V (t + j) - 1‖
  by_cases hzero : ∃ T₁ : ℕ, Δ T₁ = 0
  · obtain ⟨T₁, hT₁⟩ := hzero
    have hfin_X := eq_limit_of_tailSum_eq_zero hs_V hstep_le hX_tend hT₁
    let ι : ℝ := 1 + (2 : ℝ) ^ T₁ * ∑ j ∈ Finset.range T₁, ‖X j - X_bar‖
    have hι_pos : 0 < ι := by
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range T₁, ‖X j - X_bar‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      dsimp [ι]; positivity
    refine ⟨ι, hι_pos, (1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, fun t ↦ ?_⟩
    by_cases ht : T₁ ≤ t
    · rw [(hfin_X t ht).2, sub_self, norm_zero]
      exact mul_nonneg hι_pos.le (pow_nonneg (by norm_num) _)
    · have ht_lt : t < T₁ := Nat.lt_of_not_le ht
      have hle_sum : ‖X t - X_bar‖ ≤ ∑ j ∈ Finset.range T₁, ‖X j - X_bar‖ :=
        Finset.single_le_sum (f := fun j : ℕ ↦ ‖X j - X_bar‖) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_range.mpr ht_lt)
      have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ T₁ * (1 / 2 : ℝ) ^ t := by
        have h1 : (1 / 2 : ℝ) ^ T₁ ≤ (1 / 2 : ℝ) ^ t :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) ht_lt.le
        have h2 : (2 : ℝ) ^ T₁ * (1 / 2 : ℝ) ^ T₁ = 1 := by rw [← mul_pow]; norm_num
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ T₁ by positivity]
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range T₁, ‖X j - X_bar‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have h1 : ∑ j ∈ Finset.range T₁, ‖X j - X_bar‖ ≤
          (∑ j ∈ Finset.range T₁, ‖X j - X_bar‖) * ((2 : ℝ) ^ T₁ * (1 / 2 : ℝ) ^ t) :=
        le_mul_of_one_le_right hsum_nn hpow_ge
      have h2 : ((2 : ℝ) ^ T₁ * ∑ j ∈ Finset.range T₁, ‖X j - X_bar‖) * (1 / 2 : ℝ) ^ t ≤
          ι * (1 / 2 : ℝ) ^ t := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        dsimp [ι]; linarith
      linarith
  · push Not at hzero
    have hΔ_pos : ∀ t, 0 < Δ t := fun t ↦
      lt_of_le_of_ne (tsum_nonneg fun _ ↦ norm_nonneg _) (Ne.symm (hzero t))
    let F_bar := (compositeObj f hRow X_bar).toReal
    let rseq : ℕ → ℝ := fun t ↦ (compositeObj f hRow (X t)).toReal - F_bar
    have hr_pos : ∀ t, 0 < rseq t := fun t ↦
      obj_sub_pos_of_tailSum_pos hf hLip_h hθ hX_mem hQ_psd hV hX_succ hX_tend hΔ_pos t
    have hphi_nn : 0 ≤ phiConst lf lh Lf θ :=
      phiConst_nonneg_of_fullBlock hLip_h hθ hf.Lf_pos hlf hlh hX_mem hQ_symm hV hX_succ
    have hMψ_nn : 0 ≤ 2 * gammaConst n n * phiConst lf lh Lf θ / θ := by
      rw [gammaConst_self_eq_one_kr n]; positivity
    have hΔ_le_kl : ∀ t ≥ t₀ + 1,
        Δ t ≤ ‖V (t - 1) - 1‖ +
          (2 * gammaConst n n * phiConst lf lh Lf θ / θ) * (c * rseq t ^ (1 - σ)) :=
      fun t ht ↦ tailSum_le_kl hs_V hMψ_nn
        (fun i _ ↦ mul_nonneg hc.le (Real.rpow_nonneg (hr_pos i).le _)) hstep_kl ht
    let C_kl : ℝ := c * (1 - σ) * (gammaConst n n * phiConst lf lh Lf θ)
    have hCkl_nn : 0 ≤ C_kl := by
      have h1σ : 0 < 1 - σ := by linarith [hσ.2]
      rw [show C_kl = c * (1 - σ) * (gammaConst n n * phiConst lf lh Lf θ) from rfl,
        gammaConst_self_eq_one_kr n]
      positivity
    have hrσ_le : ∀ t ≥ t₀ + 1, rseq t ^ σ ≤ C_kl * ‖V (t - 1) - 1‖ := fun t ht ↦
      rseq_rpow_le_of_kl hn hf hLip_h hreg hθ hlf hlh hLip_grad hX_mem hQ_symm hQ_norm hV hX_succ
        hKL (by omega : 1 ≤ t) (hU t ht) (hr_pos t) (hlt_eta t ht)
    have hV_tend0 : Tendsto (fun t ↦ C_kl * ‖V (t - 1) - 1‖) atTop (𝓝 0) := by
      have hshift : Tendsto (fun t : ℕ ↦ ‖V (t - 1) - 1‖) atTop (𝓝 0) :=
        hs_V.tendsto_atTop_zero.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun _ h ↦ by omega⟩)
      simpa using hshift.const_mul C_kl
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hV_tend0 1 zero_lt_one
    let T₁ : ℕ := max (t₀ + 1) N₁
    have hCkl_le1 : ∀ t ≥ T₁, C_kl * ‖V (t - 1) - 1‖ ≤ 1 := fun t ht ↦ by
      have h1 := hN₁ t ((le_max_right _ _).trans ht)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hCkl_nn (norm_nonneg _))] at h1
      exact h1.le
    have h1σ_div_ge : 1 ≤ (1 - σ) / σ := by
      rw [le_div_iff₀ hσ.1, one_mul]; linarith [hσ.2]
    have hpow_le : ∀ t ≥ T₁, rseq t ^ (1 - σ) ≤ C_kl * ‖V (t - 1) - 1‖ := fun t ht ↦ by
      have ht0 : t₀ + 1 ≤ t := (le_max_left _ _).trans ht
      have hrσ := hrσ_le t ht0
      have hrσ_pos : 0 < rseq t ^ σ := Real.rpow_pos_of_pos (hr_pos t) σ
      have h1σ_div_pos : 0 < (1 - σ) / σ := div_pos (by linarith [hσ.2]) hσ.1
      have hr1σ_eq : rseq t ^ (1 - σ) = (rseq t ^ σ) ^ ((1 - σ) / σ) := by
        rw [← Real.rpow_mul (hr_pos t).le, mul_div_cancel₀ (1 - σ) hσ.1.ne']
      calc rseq t ^ (1 - σ) = (rseq t ^ σ) ^ ((1 - σ) / σ) := hr1σ_eq
        _ ≤ (C_kl * ‖V (t - 1) - 1‖) ^ ((1 - σ) / σ) :=
            Real.rpow_le_rpow hrσ_pos.le hrσ h1σ_div_pos.le
        _ ≤ (C_kl * ‖V (t - 1) - 1‖) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (hrσ_pos.trans_le hrσ) (hCkl_le1 t ht) h1σ_div_ge
        _ = C_kl * ‖V (t - 1) - 1‖ := Real.rpow_one _
    let M : ℝ := 1 + (2 * gammaConst n n * phiConst lf lh Lf θ / θ) * c * C_kl
    have hM_ge1 : 1 ≤ M := by
      dsimp [M]; nlinarith [mul_nonneg hMψ_nn (mul_nonneg hc.le hCkl_nn)]
    have hM_pos : 0 < M := by linarith
    have hΔ_rec : ∀ t ≥ T₁, Δ t ≤ M * (Δ (t - 1) - Δ t) := fun t ht ↦ by
      have ht0 : t₀ + 1 ≤ t := (le_max_left _ _).trans ht
      have hdiff : ‖V (t - 1) - 1‖ = Δ (t - 1) - Δ t := by
        have h1 := tailSum_eq_norm_add_succ hs_V (t - 1)
        rw [show (t - 1) + 1 = t by omega] at h1
        change Δ (t - 1) = ‖V (t - 1) - 1‖ + Δ t at h1
        linarith
      have h2 := hΔ_le_kl t ht0
      have h3 : (2 * gammaConst n n * phiConst lf lh Lf θ / θ) * (c * rseq t ^ (1 - σ)) ≤
          (2 * gammaConst n n * phiConst lf lh Lf θ / θ) * (c * (C_kl * ‖V (t - 1) - 1‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpow_le t ht) hc.le) hMψ_nn
      calc Δ t ≤ ‖V (t - 1) - 1‖ +
            (2 * gammaConst n n * phiConst lf lh Lf θ / θ) * (c * (C_kl * ‖V (t - 1) - 1‖)) :=
          by linarith
        _ = M * ‖V (t - 1) - 1‖ := by dsimp [M]; ring
        _ = M * (Δ (t - 1) - Δ t) := by rw [hdiff]
    let q : ℝ := M / (1 + M)
    have hq_pos : 0 < q := div_pos hM_pos (by linarith)
    have hq_lt1 : q < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hΔ_step : ∀ t ≥ T₁, Δ t ≤ q * Δ (t - 1) := fun t ht ↦ by
      have h1 := hΔ_rec t ht
      have h2 : (1 + M) * Δ t ≤ M * Δ (t - 1) := by linarith
      calc Δ t = (1 + M) * Δ t / (1 + M) := (mul_div_cancel_left₀ _ (by linarith)).symm
        _ ≤ (M * Δ (t - 1)) / (1 + M) := div_le_div_of_nonneg_right h2 (by linarith)
        _ = q * Δ (t - 1) := by dsimp [q]; ring
    have hΔ_pow : ∀ k : ℕ, Δ (T₁ + k) ≤ q ^ k * Δ T₁ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep := hΔ_step (T₁ + k + 1) (by omega)
        rw [show T₁ + k + 1 - 1 = T₁ + k by omega] at hstep
        calc Δ (T₁ + (k + 1)) = Δ (T₁ + k + 1) := by rw [show T₁ + (k + 1) = T₁ + k + 1 by omega]
          _ ≤ q * Δ (T₁ + k) := hstep
          _ ≤ q * (q ^ k * Δ T₁) := mul_le_mul_of_nonneg_left ih hq_pos.le
          _ = q ^ (k + 1) * Δ T₁ := by rw [pow_succ']; ring
    let ι : ℝ := 1 + Δ T₁ / q ^ T₁ + ∑ j ∈ Finset.range T₁, ‖X j - X_bar‖ / q ^ j
    have hι_pos : 0 < ι := by
      have h1 : 0 ≤ Δ T₁ / q ^ T₁ := div_nonneg (hΔ_pos T₁).le (pow_nonneg hq_pos.le _)
      have h2 : 0 ≤ ∑ j ∈ Finset.range T₁, ‖X j - X_bar‖ / q ^ j :=
        Finset.sum_nonneg fun _ _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hq_pos.le _)
      dsimp [ι]; linarith
    refine ⟨ι, hι_pos, q, ⟨hq_pos.le, hq_lt1⟩, fun t ↦ ?_⟩
    by_cases ht : T₁ ≤ t
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      have hsub := norm_sub_tend_le_tailSum hs_V hstep_le hX_tend (T₁ + k)
      have hpow_eq : q ^ k * Δ T₁ = (Δ T₁ / q ^ T₁) * q ^ (T₁ + k) := by
        rw [pow_add, ← mul_assoc, div_mul_cancel₀ _ (pow_pos hq_pos T₁).ne', mul_comm]
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range T₁, ‖X j - X_bar‖ / q ^ j :=
        Finset.sum_nonneg fun _ _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hq_pos.le _)
      have h1 : Δ T₁ / q ^ T₁ ≤ ι := by dsimp [ι]; linarith
      exact hsub.trans ((hΔ_pow k).trans (hpow_eq ▸
        mul_le_mul_of_nonneg_right h1 (pow_nonneg hq_pos.le _)))
    · have ht_lt : t < T₁ := Nat.lt_of_not_le ht
      have hterm_le : ‖X t - X_bar‖ / q ^ t ≤ ∑ j ∈ Finset.range T₁, ‖X j - X_bar‖ / q ^ j :=
        Finset.single_le_sum (f := fun j : ℕ ↦ ‖X j - X_bar‖ / q ^ j)
          (fun _ _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hq_pos.le _))
          (Finset.mem_range.mpr ht_lt)
      have hsum_le : ∑ j ∈ Finset.range T₁, ‖X j - X_bar‖ / q ^ j ≤ ι := by
        have h1 : 0 ≤ Δ T₁ / q ^ T₁ := div_nonneg (hΔ_pos T₁).le (pow_nonneg hq_pos.le _)
        dsimp [ι]; linarith
      have hq_t : 0 < q ^ t := pow_pos hq_pos t
      calc ‖X t - X_bar‖ = (‖X t - X_bar‖ / q ^ t) * q ^ t := (div_mul_cancel₀ _ hq_t.ne').symm
        _ ≤ ι * q ^ t := mul_le_mul_of_nonneg_right (hterm_le.trans hsum_le) hq_t.le

/-- **Theorem 4.8(c)** (`\label{theorem:conv:KL:KL}`,
`iclr2026_conference.tex:976`, Remark `L983–985`, Appendix F.5
`L3750–3839`, `arXiv:2304.03641v4`, $\sigma \in (1/2, 1)$): when the
desingularizing function is $\psi(u) = c u^{1-\sigma}$ with $c > 0$ and $\sigma \in (1/2, 1)$,
every full-block `OBCD-Exact` ($k = n \ge 2$) sequence satisfies the polynomial rate
$\|X^t - \bar{X}\|_F \le \iota t^{-(1 - \sigma)/(2\sigma - 1)}$ for some $\iota > 0$ and all
$t \ge 1$. -/
theorem kl_convergence_rate_sublinear {n r : ℕ} (hn : 2 ≤ n)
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
    {V : ℕ → Matrix (Fin n) (Fin n) ℝ} {X_bar : Matrix (Fin n) (Fin r) ℝ}
    (hX₀ : X 0 ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (hQ_symm : ∀ t, (Q t).IsSymm)
    (hQ_psd : ∀ t, (Q t - reducedHessian H (X t) (B t).toEmbedding).PosSemidef)
    (hQ_norm : ∀ t, (Q t).spectralNorm ≤ Lf)
    (hV : ∀ t, V t ∈ exactBlockMinSet (gradf (X t)) (fun z ↦ (hReal z : EReal))
      (X t) (B t).toEmbedding (Q t) θ)
    (hX_succ : ∀ t, X (t + 1) = blockUpdate (X t) (B t).toEmbedding (V t))
    (hX_tend : Tendsto X atTop (𝓝 X_bar))
    {U : Set (Matrix (Fin n) (Fin r) ℝ)} {t₀ : ℕ} {η c σ : ℝ}
    (hc : 0 < c) (hσ : σ ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hKL : VariationalAnalysis.SatisfiesSubdiffKLOn
      (stiefelCompositeObj f (fun z ↦ (hReal z : EReal))) U
      ((compositeObj f (fun z ↦ (hReal z : EReal)) X_bar).toReal) η
      (fun u ↦ c * u ^ (1 - σ)))
    (hU : ∀ t ≥ t₀ + 1, X t ∈ U)
    (hlt_eta : ∀ t ≥ t₀ + 1,
      (compositeObj f (fun z ↦ (hReal z : EReal)) (X t)).toReal <
        (compositeObj f (fun z ↦ (hReal z : EReal)) X_bar).toReal + η) :
    ∃ ι > (0 : ℝ), ∀ t ≥ 1, ‖X t - X_bar‖ ≤ ι * (t : ℝ) ^ (-(1 - σ) / (2 * σ - 1)) := by
  let hRow : (Fin r → ℝ) → EReal := fun z ↦ (hReal z : EReal)
  have hX_mem := stiefel_mem_of_obcd hX₀ hV hX_succ
  have hlow := le_obj_of_tendsto hf hLip_h hθ hX_mem hQ_psd hV hX_succ hX_tend
  obtain ⟨_, hstep_le, hstep_kl, _, _, _, hs_V, _⟩ :=
    obcd_kl_finite_length_fullBlock_of_satisfiesSubdiffKLOn hn hf hLip_h hreg hθ hlf hlh
      hLip_grad hX₀ hQ_symm hQ_psd hQ_norm hV hX_succ hKL hU hlow hlt_eta
  let Δ : ℕ → ℝ := fun t ↦ ∑' j : ℕ, ‖V (t + j) - 1‖
  let pexp : ℝ := -(1 - σ) / (2 * σ - 1)
  by_cases hzero : ∃ T₁ : ℕ, Δ T₁ = 0
  · obtain ⟨T₁, hT₁⟩ := hzero
    have hfin_X := eq_limit_of_tailSum_eq_zero hs_V hstep_le hX_tend hT₁
    let ι : ℝ := 1 + ∑ j ∈ Finset.Ico 1 T₁, ‖X j - X_bar‖ / (j : ℝ) ^ pexp
    have hι_pos : 0 < ι := by
      have h1 : 0 ≤ ∑ j ∈ Finset.Ico 1 T₁, ‖X j - X_bar‖ / (j : ℝ) ^ pexp := by
        refine Finset.sum_nonneg fun j hj ↦ ?_
        have hj1 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
        exact div_nonneg (norm_nonneg _) (Real.rpow_pos_of_pos hj1 _).le
      dsimp [ι]; linarith
    refine ⟨ι, hι_pos, fun t ht1 ↦ ?_⟩
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
    have hpow_pos : 0 < (t : ℝ) ^ pexp := Real.rpow_pos_of_pos ht_pos _
    by_cases ht : T₁ ≤ t
    · rw [(hfin_X t ht).2, sub_self, norm_zero]
      exact mul_nonneg hι_pos.le hpow_pos.le
    · have hmem : t ∈ Finset.Ico 1 T₁ := Finset.mem_Ico.mpr ⟨ht1, Nat.lt_of_not_le ht⟩
      have hterm : ‖X t - X_bar‖ / (t : ℝ) ^ pexp ≤
          ∑ j ∈ Finset.Ico 1 T₁, ‖X j - X_bar‖ / (j : ℝ) ^ pexp := by
        refine Finset.single_le_sum (f := fun j : ℕ ↦ ‖X j - X_bar‖ / (j : ℝ) ^ pexp)
          (fun j hj ↦ ?_) hmem
        have hj1 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
        exact div_nonneg (norm_nonneg _) (Real.rpow_pos_of_pos hj1 _).le
      have hsum_le : ∑ j ∈ Finset.Ico 1 T₁, ‖X j - X_bar‖ / (j : ℝ) ^ pexp ≤ ι := by
        dsimp [ι]; linarith
      calc ‖X t - X_bar‖ = (‖X t - X_bar‖ / (t : ℝ) ^ pexp) * (t : ℝ) ^ pexp :=
            (div_mul_cancel₀ _ hpow_pos.ne').symm
        _ ≤ ι * (t : ℝ) ^ pexp := mul_le_mul_of_nonneg_right (hterm.trans hsum_le) hpow_pos.le
  · push Not at hzero
    have hΔ_pos : ∀ t, 0 < Δ t := fun t ↦
      lt_of_le_of_ne (tsum_nonneg fun _ ↦ norm_nonneg _) (Ne.symm (hzero t))
    let F_bar := (compositeObj f hRow X_bar).toReal
    let rseq : ℕ → ℝ := fun t ↦ (compositeObj f hRow (X t)).toReal - F_bar
    have hr_pos : ∀ t, 0 < rseq t := fun t ↦
      obj_sub_pos_of_tailSum_pos hf hLip_h hθ hX_mem hQ_psd hV hX_succ hX_tend hΔ_pos t
    have hphi_nn : 0 ≤ phiConst lf lh Lf θ :=
      phiConst_nonneg_of_fullBlock hLip_h hθ hf.Lf_pos hlf hlh hX_mem hQ_symm hV hX_succ
    have hMψ_nn : 0 ≤ 2 * gammaConst n n * phiConst lf lh Lf θ / θ := by
      rw [gammaConst_self_eq_one_kr n]; positivity
    have hΔ_le_kl : ∀ t ≥ t₀ + 1,
        Δ t ≤ ‖V (t - 1) - 1‖ +
          (2 * gammaConst n n * phiConst lf lh Lf θ / θ) * (c * rseq t ^ (1 - σ)) :=
      fun t ht ↦ tailSum_le_kl hs_V hMψ_nn
        (fun i _ ↦ mul_nonneg hc.le (Real.rpow_nonneg (hr_pos i).le _)) hstep_kl ht
    let C_kl : ℝ := c * (1 - σ) * (gammaConst n n * phiConst lf lh Lf θ)
    have hCkl_nn : 0 ≤ C_kl := by
      have h1σ : 0 < 1 - σ := by linarith [hσ.2]
      rw [show C_kl = c * (1 - σ) * (gammaConst n n * phiConst lf lh Lf θ) from rfl,
        gammaConst_self_eq_one_kr n]
      positivity
    have h1σ : 0 < 1 - σ := by linarith [hσ.2]
    have h2σ : 0 < 2 * σ - 1 := by linarith [hσ.1]
    have hσ_pos : 0 < σ := by linarith [hσ.1]
    have hqexp_pos : 0 < (1 - σ) / σ := div_pos h1σ hσ_pos
    have hqexp_le1 : (1 - σ) / σ ≤ 1 := by rw [div_le_one hσ_pos]; linarith [hσ.1]
    have hrσ_le : ∀ t ≥ t₀ + 1, rseq t ^ σ ≤ C_kl * ‖V (t - 1) - 1‖ := fun t ht ↦
      rseq_rpow_le_of_kl hn hf hLip_h hreg hθ hlf hlh hLip_grad hX_mem hQ_symm hQ_norm hV hX_succ
        hKL (by omega : 1 ≤ t) (hU t ht) (hr_pos t) (hlt_eta t ht)
    have hV_tend0 : Tendsto (fun t ↦ ‖V (t - 1) - 1‖) atTop (𝓝 0) :=
      hs_V.tendsto_atTop_zero.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun _ h ↦ by omega⟩)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hV_tend0 1 zero_lt_one
    let T₁ : ℕ := max (t₀ + 1) N₁
    have hV_pos : ∀ t ≥ t₀ + 1, 0 < ‖V (t - 1) - 1‖ := fun t ht ↦ by
      have hrσ := hrσ_le t ht
      have h1 : 0 < rseq t ^ σ := Real.rpow_pos_of_pos (hr_pos t) σ
      have h2 : 0 < C_kl * ‖V (t - 1) - 1‖ := h1.trans_le hrσ
      rcases eq_or_lt_of_le (norm_nonneg (V (t - 1) - 1)) with h0 | hp
      · rw [← h0, mul_zero] at h2; exact absurd h2 (lt_irrefl 0)
      · exact hp
    have hV_le1 : ∀ t ≥ T₁, ‖V (t - 1) - 1‖ ≤ 1 := fun t ht ↦ by
      have h1 := hN₁ t ((le_max_right _ _).trans ht)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1.le
    let C₂ : ℝ := 1 + (2 * gammaConst n n * phiConst lf lh Lf θ / θ) * c * C_kl ^ ((1 - σ) / σ)
    have hC₂_ge1 : 1 ≤ C₂ := by
      dsimp [C₂]
      have h1 : 0 ≤ C_kl ^ ((1 - σ) / σ) := Real.rpow_nonneg hCkl_nn _
      nlinarith [mul_nonneg hMψ_nn (mul_nonneg hc.le h1)]
    have hΔ_pow_le : ∀ t ≥ T₁, Δ t ≤ C₂ * ‖V (t - 1) - 1‖ ^ ((1 - σ) / σ) := fun t ht ↦ by
      have ht0 : t₀ + 1 ≤ t := (le_max_left _ _).trans ht
      have hr1σ_eq : rseq t ^ (1 - σ) = (rseq t ^ σ) ^ ((1 - σ) / σ) := by
        rw [← Real.rpow_mul (hr_pos t).le, mul_div_cancel₀ (1 - σ) hσ_pos.ne']
      have hr1σ_le : rseq t ^ (1 - σ) ≤ C_kl ^ ((1 - σ) / σ) * ‖V (t - 1) - 1‖ ^ ((1 - σ) / σ) :=
        calc rseq t ^ (1 - σ) = (rseq t ^ σ) ^ ((1 - σ) / σ) := hr1σ_eq
          _ ≤ (C_kl * ‖V (t - 1) - 1‖) ^ ((1 - σ) / σ) :=
              Real.rpow_le_rpow (Real.rpow_nonneg (hr_pos t).le _) (hrσ_le t ht0) hqexp_pos.le
          _ = C_kl ^ ((1 - σ) / σ) * ‖V (t - 1) - 1‖ ^ ((1 - σ) / σ) :=
              Real.mul_rpow hCkl_nn (norm_nonneg _)
      have hV_le_pow : ‖V (t - 1) - 1‖ ≤ ‖V (t - 1) - 1‖ ^ ((1 - σ) / σ) := by
        calc ‖V (t - 1) - 1‖ = ‖V (t - 1) - 1‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ‖V (t - 1) - 1‖ ^ ((1 - σ) / σ) :=
              Real.rpow_le_rpow_of_exponent_ge (hV_pos t ht0) (hV_le1 t ht) hqexp_le1
      have h2 := hΔ_le_kl t ht0
      have h3 : (2 * gammaConst n n * phiConst lf lh Lf θ / θ) * (c * rseq t ^ (1 - σ)) ≤
          (2 * gammaConst n n * phiConst lf lh Lf θ / θ) *
            (c * (C_kl ^ ((1 - σ) / σ) * ‖V (t - 1) - 1‖ ^ ((1 - σ) / σ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr1σ_le hc.le) hMψ_nn
      calc Δ t ≤ ‖V (t - 1) - 1‖ ^ ((1 - σ) / σ) +
            (2 * gammaConst n n * phiConst lf lh Lf θ / θ) *
              (c * (C_kl ^ ((1 - σ) / σ) * ‖V (t - 1) - 1‖ ^ ((1 - σ) / σ))) := by linarith
        _ = C₂ * ‖V (t - 1) - 1‖ ^ ((1 - σ) / σ) := by dsimp [C₂]; ring
    let α : ℝ := (2 * σ - 1) / (1 - σ)
    have hα_pos : 0 < α := div_pos h2σ h1σ
    have h1α_eq : 1 + α = σ / (1 - σ) := by
      dsimp [α]; field_simp [h1σ.ne']; ring
    have h1α_pos : 0 < 1 + α := by linarith
    let C₄ : ℝ := C₂ ^ (1 + α)
    have hC₄_pos : 0 < C₄ := Real.rpow_pos_of_pos (by linarith) _
    have hΔ_diff : ∀ t ≥ T₁, Δ t ^ (1 + α) ≤ C₄ * (Δ (t - 1) - Δ t) := fun t ht ↦ by
      have ht0 : t₀ + 1 ≤ t := (le_max_left _ _).trans ht
      have hprod_exp : ((1 - σ) / σ) * (1 + α) = 1 := by
        rw [h1α_eq]; field_simp [hσ_pos.ne', h1σ.ne']
      have hdiff : ‖V (t - 1) - 1‖ = Δ (t - 1) - Δ t := by
        have h1 := tailSum_eq_norm_add_succ hs_V (t - 1)
        rw [show (t - 1) + 1 = t by omega] at h1
        change Δ (t - 1) = ‖V (t - 1) - 1‖ + Δ t at h1
        linarith
      calc Δ t ^ (1 + α) ≤ (C₂ * ‖V (t - 1) - 1‖ ^ ((1 - σ) / σ)) ^ (1 + α) :=
            Real.rpow_le_rpow (hΔ_pos t).le (hΔ_pow_le t ht) h1α_pos.le
        _ = C₂ ^ (1 + α) * (‖V (t - 1) - 1‖ ^ ((1 - σ) / σ)) ^ (1 + α) :=
            Real.mul_rpow (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
        _ = C₄ * ‖V (t - 1) - 1‖ := by
            rw [← Real.rpow_mul (norm_nonneg _), hprod_exp, Real.rpow_one]
        _ = C₄ * (Δ (t - 1) - Δ t) := by rw [hdiff]
    let μ : ℝ := min (α * (2 : ℝ) ^ (-(1 + α)) / C₄)
      ((1 - (2 : ℝ) ^ (-α)) * (Δ T₁) ^ (-α))
    have h2neg_lt1 : (2 : ℝ) ^ (-α) < 1 := by
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    have hμ_pos : 0 < μ := by
      have h1 : 0 < α * (2 : ℝ) ^ (-(1 + α)) / C₄ :=
        div_pos (mul_pos hα_pos (Real.rpow_pos_of_pos (by norm_num) _)) hC₄_pos
      have h2 : 0 < (1 - (2 : ℝ) ^ (-α)) * (Δ T₁) ^ (-α) :=
        mul_pos (sub_pos.mpr h2neg_lt1) (Real.rpow_pos_of_pos (hΔ_pos T₁) _)
      exact lt_min h1 h2
    have hμ_step : ∀ t ≥ T₁ + 1, μ ≤ Δ t ^ (-α) - Δ (t - 1) ^ (-α) := fun t ht ↦ by
      have ht' : T₁ ≤ t := by omega
      have hrec := hΔ_diff t ht'
      have hΔt_pos : 0 < Δ t := hΔ_pos t
      have hΔp_pos : 0 < Δ (t - 1) := hΔ_pos (t - 1)
      have hlt_Δ : Δ t < Δ (t - 1) := by
        have hpos_pow : 0 < Δ t ^ (1 + α) := Real.rpow_pos_of_pos hΔt_pos _
        have : 0 < C₄ * (Δ (t - 1) - Δ t) := hpos_pow.trans_le hrec
        have : 0 < Δ (t - 1) - Δ t := (mul_pos_iff_of_pos_left hC₄_pos).mp this
        linarith
      by_cases hdouble : Δ (t - 1) ≤ 2 * Δ t
      · let g : ℝ → ℝ := fun u ↦ u ^ (-α)
        have hcont : ContinuousOn g (Set.Icc (Δ t) (Δ (t - 1))) := fun u hu ↦
          (Real.hasDerivAt_rpow_const
            (Or.inl (hΔt_pos.trans_le hu.1).ne')).continuousAt.continuousWithinAt
        have hderiv : ∀ u ∈ Set.Ioo (Δ t) (Δ (t - 1)),
            HasDerivAt g ((-α) * u ^ (-α - 1)) u := fun u hu ↦
          Real.hasDerivAt_rpow_const (Or.inl (hΔt_pos.trans hu.1).ne')
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g _ hlt_Δ hcont hderiv
        have hξ_pos : 0 < ξ := hΔt_pos.trans hξ.1
        have hξ_le : ξ ≤ 2 * Δ t := hξ.2.le.trans hdouble
        have hdiff_eq : Δ t ^ (-α) - Δ (t - 1) ^ (-α) =
            α * ξ ^ (-(1 + α)) * (Δ (t - 1) - Δ t) := by
          have hsub_ne : Δ (t - 1) - Δ t ≠ 0 := by linarith
          have h1 : g (Δ (t - 1)) - g (Δ t) = ((-α) * ξ ^ (-α - 1)) * (Δ (t - 1) - Δ t) := by
            rw [hslope, div_mul_cancel₀ _ hsub_ne]
          dsimp [g] at h1
          rw [show -α - 1 = -(1 + α) by ring] at h1
          linarith
        have hpow_ξ : (2 : ℝ) ^ (-(1 + α)) * Δ t ^ (-(1 + α)) ≤ ξ ^ (-(1 + α)) := by
          calc (2 : ℝ) ^ (-(1 + α)) * Δ t ^ (-(1 + α))
              = (2 * Δ t) ^ (-(1 + α)) := (Real.mul_rpow (by norm_num) hΔt_pos.le).symm
            _ ≤ ξ ^ (-(1 + α)) :=
                Real.rpow_le_rpow_of_nonpos hξ_pos hξ_le (by linarith)
        have hgap : Δ t ^ (1 + α) / C₄ ≤ Δ (t - 1) - Δ t := (div_le_iff₀' hC₄_pos).mpr hrec
        have h1 : α * ((2 : ℝ) ^ (-(1 + α)) * Δ t ^ (-(1 + α))) * (Δ t ^ (1 + α) / C₄) ≤
            α * ξ ^ (-(1 + α)) * (Δ (t - 1) - Δ t) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow_ξ hα_pos.le) hgap
            (div_nonneg (Real.rpow_pos_of_pos hΔt_pos _).le hC₄_pos.le)
            (mul_nonneg hα_pos.le (Real.rpow_pos_of_pos hξ_pos _).le)
        have hcancel : α * ((2 : ℝ) ^ (-(1 + α)) * Δ t ^ (-(1 + α))) * (Δ t ^ (1 + α) / C₄) =
            α * (2 : ℝ) ^ (-(1 + α)) / C₄ := by
          have hinv : Δ t ^ (-(1 + α)) * Δ t ^ (1 + α) = 1 := by
            rw [← Real.rpow_add hΔt_pos, neg_add_cancel, Real.rpow_zero]
          calc α * ((2 : ℝ) ^ (-(1 + α)) * Δ t ^ (-(1 + α))) * (Δ t ^ (1 + α) / C₄)
              = (α * (2 : ℝ) ^ (-(1 + α)) / C₄) * (Δ t ^ (-(1 + α)) * Δ t ^ (1 + α)) := by ring
            _ = α * (2 : ℝ) ^ (-(1 + α)) / C₄ := by rw [hinv, mul_one]
        exact (min_le_left _ _).trans (by rw [hdiff_eq]; linarith)
      · have hgt : 2 * Δ t ≤ Δ (t - 1) := le_of_not_ge hdouble
        have hpow_le_2 : Δ (t - 1) ^ (-α) ≤ (2 * Δ t) ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hgt (by linarith)
        rw [Real.mul_rpow (by norm_num) hΔt_pos.le] at hpow_le_2
        have hmono_T₁ : (Δ T₁) ^ (-α) ≤ Δ t ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos hΔt_pos (tailSum_antitone hs_V ht') (by linarith)
        have h1 : (1 - (2 : ℝ) ^ (-α)) * (Δ T₁) ^ (-α) ≤ (1 - (2 : ℝ) ^ (-α)) * Δ t ^ (-α) :=
          mul_le_mul_of_nonneg_left hmono_T₁ (sub_nonneg.mpr h2neg_lt1.le)
        exact (min_le_right _ _).trans (by linarith)
    have hΔ_lb : ∀ t ≥ T₁ + 1, ((t - T₁ : ℕ) : ℝ) * μ ≤ Δ t ^ (-α) := fun t ht ↦ by
      have htele : ∑ i ∈ Finset.Ico (T₁ + 1) (t + 1),
          (Δ i ^ (-α) - Δ (i - 1) ^ (-α)) = Δ t ^ (-α) - Δ T₁ ^ (-α) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le ht
        subst hm
        have heq : Finset.Ico (T₁ + 1) (T₁ + 1 + m + 1) =
            Finset.image (fun j : ℕ ↦ T₁ + 1 + j) (Finset.range (m + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨x - (T₁ + 1), by omega, by omega⟩
          · rintro ⟨j, hj, rfl⟩; omega
        rw [heq, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
        clear heq ht
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          rw [show T₁ + 1 + (m + 1) - 1 = T₁ + 1 + m by omega]; ring
      have hsum_ge : ∑ _i ∈ Finset.Ico (T₁ + 1) (t + 1), μ ≤
          ∑ i ∈ Finset.Ico (T₁ + 1) (t + 1), (Δ i ^ (-α) - Δ (i - 1) ^ (-α)) :=
        Finset.sum_le_sum fun i hi ↦ hμ_step i (Finset.mem_Ico.mp hi).1
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, htele] at hsum_ge
      have hcard : t + 1 - (T₁ + 1) = t - T₁ := by omega
      rw [hcard] at hsum_ge
      linarith [Real.rpow_pos_of_pos (hΔ_pos T₁) (-α)]
    let K := 2 * T₁ + 2
    have htail_asymp : ∀ t ≥ K,
        ‖X t - X_bar‖ ≤ (μ / 2) ^ (-1 / α) * (t : ℝ) ^ pexp := by
      intro t ht
      have ht1 : T₁ + 1 ≤ t := by dsimp [K] at ht; omega
      have hsub_ge : (t : ℝ) / 2 ≤ ((t - T₁ : ℕ) : ℝ) := by
        have hnat : t ≤ 2 * (t - T₁) := by dsimp [K] at ht; omega
        have hreal : (t : ℝ) ≤ 2 * ((t - T₁ : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have ht_pos : (0 : ℝ) < (t : ℝ) := by dsimp [K] at ht; exact_mod_cast (by omega : 0 < t)
      have hlb : (μ / 2) * (t : ℝ) ≤ Δ t ^ (-α) := by
        have h1 : (t : ℝ) / 2 * μ ≤ ((t - T₁ : ℕ) : ℝ) * μ :=
          mul_le_mul_of_nonneg_right hsub_ge hμ_pos.le
        linarith [hΔ_lb t ht1, show (t : ℝ) / 2 * μ = (μ / 2) * (t : ℝ) by ring]
      have hneg_inv : -1 / α ≤ 0 := by
        rw [div_nonpos_iff]; right; exact ⟨by norm_num, hα_pos.le⟩
      have hpow_ub :=
        Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (μ / 2) * (t : ℝ)) hlb hneg_inv
      have hΔ_eq : (Δ t ^ (-α)) ^ (-1 / α) = Δ t := by
        rw [← Real.rpow_mul (hΔ_pos t).le, show (-α) * (-1 / α) = 1 by field_simp [hα_pos.ne'],
          Real.rpow_one]
      have hrhs_eq : ((μ / 2) * (t : ℝ)) ^ (-1 / α) = (μ / 2) ^ (-1 / α) * (t : ℝ) ^ pexp := by
        rw [Real.mul_rpow (by positivity) ht_pos.le,
          show (-1 : ℝ) / α = pexp by dsimp [α, pexp]; field_simp [h1σ.ne', h2σ.ne']]
      rw [hΔ_eq, hrhs_eq] at hpow_ub
      exact (norm_sub_tend_le_tailSum hs_V hstep_le hX_tend t).trans hpow_ub
    let ι : ℝ := 1 + (μ / 2) ^ (-1 / α) +
      ∑ j ∈ Finset.Ico 1 K, ‖X j - X_bar‖ / (j : ℝ) ^ pexp
    have hι_pos : 0 < ι := by
      have h1 : 0 ≤ (μ / 2) ^ (-1 / α) := Real.rpow_nonneg (by positivity) _
      have h2 : 0 ≤ ∑ j ∈ Finset.Ico 1 K, ‖X j - X_bar‖ / (j : ℝ) ^ pexp := by
        refine Finset.sum_nonneg fun j hj ↦ ?_
        have hj1 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
        exact div_nonneg (norm_nonneg _) (Real.rpow_pos_of_pos hj1 _).le
      dsimp [ι]; linarith
    refine ⟨ι, hι_pos, fun t ht1 ↦ ?_⟩
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
    have hpow_pos : 0 < (t : ℝ) ^ pexp := Real.rpow_pos_of_pos ht_pos _
    by_cases htK : K ≤ t
    · have h2 : 0 ≤ ∑ j ∈ Finset.Ico 1 K, ‖X j - X_bar‖ / (j : ℝ) ^ pexp := by
        refine Finset.sum_nonneg fun j hj ↦ ?_
        have hj1 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
        exact div_nonneg (norm_nonneg _) (Real.rpow_pos_of_pos hj1 _).le
      have hle_ι : (μ / 2) ^ (-1 / α) ≤ ι := by dsimp [ι]; linarith
      exact (htail_asymp t htK).trans (mul_le_mul_of_nonneg_right hle_ι hpow_pos.le)
    · have hmem : t ∈ Finset.Ico 1 K := Finset.mem_Ico.mpr ⟨ht1, Nat.lt_of_not_le htK⟩
      have hterm : ‖X t - X_bar‖ / (t : ℝ) ^ pexp ≤
          ∑ j ∈ Finset.Ico 1 K, ‖X j - X_bar‖ / (j : ℝ) ^ pexp := by
        refine Finset.single_le_sum (f := fun j : ℕ ↦ ‖X j - X_bar‖ / (j : ℝ) ^ pexp)
          (fun j hj ↦ ?_) hmem
        have hj1 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
        exact div_nonneg (norm_nonneg _) (Real.rpow_pos_of_pos hj1 _).le
      have hsum_le : ∑ j ∈ Finset.Ico 1 K, ‖X j - X_bar‖ / (j : ℝ) ^ pexp ≤ ι := by
        have h1 : 0 ≤ (μ / 2) ^ (-1 / α) := Real.rpow_nonneg (by positivity) _
        dsimp [ι]; linarith
      calc ‖X t - X_bar‖ = (‖X t - X_bar‖ / (t : ℝ) ^ pexp) * (t : ℝ) ^ pexp :=
            (div_mul_cancel₀ _ hpow_pos.ne').symm
        _ ≤ ι * (t : ℝ) ^ pexp := mul_le_mul_of_nonneg_right (hterm.trans hsum_le) hpow_pos.le

/-- **Combined Semialgebraic KL Convergence Rates** (Theorem 4.8 `\label{theorem:conv:KL:KL}`,
`iclr2026_conference.tex:964–980`, Remark `L983–985`, Appendix F.5
`L3750–3839`, `arXiv:2304.03641v4`): for any
matrix-semialgebraic objective `IsMatrixSemialgebraicEReal (stiefelCompositeObj f hRow)`, every
full-block `OBCD-Exact` ($k = n \ge 2$) trajectory converges to a Stiefel critical point $\bar{X}$
with Łojasiewicz exponent $\sigma \in [0, 1)$ governing finite-step ($\sigma = 0$), linear
($\sigma \in (0, 1/2]$), or polynomial sublinear ($\sigma \in (1/2, 1)$) convergence. -/
theorem obcd_fullBlock_semialgebraic_convergence_rates {n r : ℕ} (hn : 2 ≤ n)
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
    ∃ (X_bar : Matrix (Fin n) (Fin r) ℝ) (σ : ℝ),
      X_bar ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧
      Tendsto X atTop (𝓝 X_bar) ∧
      IsCriticalPoint (compositeObj f hRow) X_bar ∧
      σ ∈ Set.Ico (0 : ℝ) 1 ∧
      ((σ = 0 ∧ ∃ T₁ : ℕ, ∀ t ≥ T₁,
          (compositeObj f hRow (X t)).toReal = (compositeObj f hRow X_bar).toReal ∧
            ‖V t - 1‖ = 0 ∧ X t = X_bar) ∨
       (σ ∈ Set.Ioc (0 : ℝ) (1 / 2) ∧ ∃ ι > 0, ∃ τ ∈ Set.Ico (0 : ℝ) 1, ∀ t : ℕ,
          ‖X t - X_bar‖ ≤ ι * τ ^ t) ∨
       (σ ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧ ∃ ι > 0, ∀ t ≥ 1,
          ‖X t - X_bar‖ ≤ ι * (t : ℝ) ^ (-(1 - σ) / (2 * σ - 1)))) := by
  intro hRow
  obtain ⟨X_bar, _, _, _, _, hX_bar_mem, hX_tend, hcrit, _, _, _, _, _, _, _⟩ :=
    obcd_kl_finite_length_fullBlock_semialgebraic hn hf hLip_h hreg hsa hθ hlf hlh hLip_grad
      hX₀ hQ_symm hQ_psd hQ_norm hV hX_succ
  have hst_eq := stiefelCompositeObj_eq_coe_of_mem_kr f hReal hX_bar_mem
  have hdom : stiefelCompositeObj f hRow X_bar ≠ ⊤ := by rw [hst_eq]; exact EReal.coe_ne_top _
  obtain ⟨σ, hσ, c, hc, η, hη, Υ, hΥ, _, _, hdes, hkl⟩ :=
    exists_concave_power_kl_of_isMatrixSemialgebraicEReal hsa hdom
  have hst_toReal_bar : (stiefelCompositeObj f hRow X_bar).toReal =
      (compositeObj f hRow X_bar).toReal := by
    rw [stiefelCompositeObj_of_mem _ _ hX_bar_mem]
  have hKL_sat : VariationalAnalysis.SatisfiesSubdiffKLOn (stiefelCompositeObj f hRow) Υ
      ((compositeObj f hRow X_bar).toReal) η (fun u ↦ c * u ^ (1 - σ)) := by
    refine ⟨hdes, fun Y hY hbot htop hval ξ hξ ↦ ?_⟩
    rw [← hst_toReal_bar] at hval ⊢
    have h1 := (hkl Y hY hbot htop hval.1 hval.2).1 ξ hξ
    linarith [mul_comm ‖ξ‖ (deriv (fun t ↦ c * t ^ (1 - σ))
      ((stiefelCompositeObj f hRow Y).toReal - (stiefelCompositeObj f hRow X_bar).toReal))]
  have hF_cont : Continuous (fun Z ↦ (compositeObj f hRow Z).toReal) :=
    continuous_compositeObj_toReal_kr hf.contDiff.continuous hLip_h
  have hF_tend : Tendsto (fun t ↦ (compositeObj f hRow (X t)).toReal) atTop
      (𝓝 (compositeObj f hRow X_bar).toReal) :=
    hF_cont.continuousAt.tendsto.comp hX_tend
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hX_tend.eventually hΥ)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hF_tend η hη
  let t₀ : ℕ := max N₁ N₂
  have hU_enter : ∀ t ≥ t₀ + 1, X t ∈ Υ := fun t ht ↦ hN₁ t (by dsimp [t₀] at ht; omega)
  have hlt_eta : ∀ t ≥ t₀ + 1,
      (compositeObj f hRow (X t)).toReal < (compositeObj f hRow X_bar).toReal + η := fun t ht ↦ by
    have h1 := hN₂ t (by dsimp [t₀] at ht; omega)
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  refine ⟨X_bar, σ, hX_bar_mem, hX_tend, hcrit, hσ, ?_⟩
  rcases eq_or_lt_of_le hσ.1 with rfl | hσ_pos
  · left
    exact ⟨rfl, kl_convergence_rate_finite hn hf hLip_h hreg hθ hlf hlh hLip_grad
      hX₀ hQ_symm hQ_psd hQ_norm hV hX_succ hX_tend hKL_sat hU_enter hlt_eta⟩
  · by_cases hhalf : σ ≤ 1 / 2
    · right; left
      exact ⟨⟨hσ_pos, hhalf⟩, kl_convergence_rate_linear hn hf hLip_h hreg hθ hlf hlh hLip_grad
        hX₀ hQ_symm hQ_psd hQ_norm hV hX_succ hX_tend hc ⟨hσ_pos, hhalf⟩
        hKL_sat hU_enter hlt_eta⟩
    · right; right
      have hgt : 1 / 2 < σ := lt_of_not_ge hhalf
      exact ⟨⟨hgt, hσ.2⟩, kl_convergence_rate_sublinear hn hf hLip_h hreg hθ hlf hlh hLip_grad
        hX₀ hQ_symm hQ_psd hQ_norm hV hX_succ hX_tend hc ⟨hgt, hσ.2⟩
        hKL_sat hU_enter hlt_eta⟩

end ConvergenceRates

end Papers.arxiv_2304_03641
