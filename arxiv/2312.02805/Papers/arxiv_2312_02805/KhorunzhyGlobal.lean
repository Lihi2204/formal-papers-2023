module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Rajat Subhra Hazra, Nandan
   Malhotra, "Limiting Spectra of inhomogeneous random graphs", arXiv:2312.02805 (v1),
   https://arxiv.org/abs/2312.02805. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02805.WeightedResolventApprox

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.Conformal.Vitali

/-!
# Global Khorunzhy Fixed Point on the Open Upper Half-Plane

Constructs the global holomorphic Khorunzhy fixed point `khorunzhyFixedPoint f μ_w lam z` on
all of `{z : ℂ | 0 < z.im}` via high-`Im z` Banach convergence and Vitali's convergence theorem
(`TauCeti.vitali`), proving pointwise `degreeFn` domination, global `(x, u)`-Lipschitz continuity,
holomorphicity, the fixed-point equation on all `ℂ⁺`, and global uniqueness under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2312.02805».differentiableOn_meanWeightedResolventElem`: holomorphy of
  `z ↦ meanWeightedResolventElem ... N hz p` on `{z : ℂ | 0 < z.im}`.
* `Papers.«arxiv-2312.02805».norm_meanWeightedResolventElem_sub_u_le`: uniform-in-`N` `u`-Lipschitz
  bound `(C_f / z.im) * |u₁ - u₂|` for `meanWeightedResolventElem`.
* `Papers.«arxiv-2312.02805».tendsto_meanWeightedResolventElem_highIm`: Banach-norm convergence of
  `meanWeightedResolventElem` to the high-`Im z` contraction fixed point above
  `khorunzhyImThreshold lam C_f (2 * C_f)`.
* `Papers.«arxiv-2312.02805».khorunzhyFixedPoint`: global fixed point in `WeightedContSpace`.
* `Papers.«arxiv-2312.02805».norm_khorunzhyFixedPoint_apply_le_degreeFn`,
  `Papers.«arxiv-2312.02805».differentiableOn_khorunzhyFixedPoint`,
  `Papers.«arxiv-2312.02805».khorunzhyOp_khorunzhyFixedPoint`,
  `Papers.«arxiv-2312.02805».eq_khorunzhyFixedPoint_of_differentiableOn`.

## Source correspondence

`main.tex` (`arXiv:2312.02805v1`), Section 2.2 & Section 4.4:
* Analytic fixed-point family `φ^*_z` (Theorem 2.7 `\label{pap1-Resolventtheorem}`, Eq. (2.9))
  and extension from large `η = Im(z)` to all `ℂ⁺` (Proposition 4.7
  `\label{pap1-Banachconcentration}` and Claim 4.9 `\label{pap1-claimbound}`).
-/

public section

noncomputable section

open Complex Filter Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Real

namespace Papers.arxiv_2312_02805

private lemma prob_ier_global {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ} {ε : ℕ → ℝ}
    {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ} (hM : IsIERAdjacencyEnsemble P M ε f w) (N : ℕ) :
    IsProbabilityMeasure (P N) :=
  (isSymmetricBernoulliMatrix_def (P N) (M N) _ ▸ hM.symmBernoulli N).1

/-! ### Section 1: Holomorphy, uniform `u`-Lipschitz bound, and high-`Im z` convergence -/

/-- For any symmetric Bernoulli IER ensemble, `z ↦ meanWeightedResolventElem ... N hz p` is
holomorphic on the open upper half-plane `{z : ℂ | 0 < z.im}`. -/
theorem differentiableOn_meanWeightedResolventElem {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam : ℝ} {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f) {w : ℕ → ℕ → ℝ}
    (hw : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i) (hM : IsIERAdjacencyEnsemble P M ε f w)
    (N : ℕ) (p : ℝ≥0 × ℝ≥0) :
    DifferentiableOn ℂ (fun z : ℂ ↦
      if hz : 0 < z.im then
        meanWeightedResolventElem P M lam f hf w hw
          (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz p
      else 0) {z : ℂ | 0 < z.im} := by
  let probVec : Fin (N + 1) → Fin (N + 1) → ℝ :=
    fun i j ↦ ierEdgeProb (ε (N + 1)) f (w (N + 1)) i.val j.val
  let P_can : Measure (canonicalBernoulliSpace (N + 1)) := canonicalBernoulliMeasure probVec
  let sumFn : ℂ → ℂ := fun z ↦ ∑ σ : canonicalBernoulliSpace (N + 1),
    (P_can.real {σ} : ℂ) * weightedResolventFunctional f w
      (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) σ)) z (p.1 : ℝ) (p.2 : ℝ)
  have hsum_diff : DifferentiableOn ℂ sumFn {z : ℂ | 0 < z.im} := by
    refine DifferentiableOn.fun_sum fun σ _ ↦ ?_
    have hσ_symm : (canonicalBernoulliMatrix (N + 1) σ).IsSymm :=
      (isSymmetricBernoulliMatrix_canonical
        ((isSymmetricBernoulliMatrix_def (P (N + 1)) (M (N + 1)) probVec ▸
          hM.symmBernoulli (N + 1)).2.1)).isSymm σ
    have hinner : DifferentiableOn ℂ (fun z : ℂ ↦
        weightedResolventFunctional f w (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) σ))
          z (p.1 : ℝ) (p.2 : ℝ)) {z : ℂ | 0 < z.im} := by
      have hraw : DifferentiableOn ℂ (fun z : ℂ ↦ (((N + 1 : ℕ) : ℂ)⁻¹) * ∑ k : Fin (N + 1),
          (f (p.1 : ℝ) (w (N + 1) k) : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ) *
            matResolvent (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) σ)) z k k))
          {z : ℂ | 0 < z.im} :=
        (DifferentiableOn.fun_sum fun k _ ↦ DifferentiableOn.const_mul
          ((differentiableOn_matResolvent (isSymm_sparseScaledAdj lam hσ_symm) k k).const_mul
            _).cexp _).const_mul (((N + 1 : ℕ) : ℂ)⁻¹)
      refine hraw.congr fun z _ ↦ ?_
      rw [weightedResolventFunctional_apply]
    exact hinner.const_mul (P_can.real {σ} : ℂ)
  refine hsum_diff.congr fun z hz ↦ ?_
  have hz' : 0 < z.im := hz
  rw [dite_eq_left_of_eq_true (eq_true hz'), meanWeightedResolventElem_apply hf hw hM N hz' p]
  have heq := integral_eq_canonicalBernoulli (E := ℂ) (hM.symmBernoulli (N + 1))
    (fun B ↦ weightedResolventFunctional f w (sparseScaledAdj lam B.1) z (p.1 : ℝ) (p.2 : ℝ))
  rw [heq, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Complex.real_smul]

/-- Uniform-in-`N` `u`-Lipschitz bound for `meanWeightedResolventElem`:
`‖E[g_N](x, u₁, z) - E[g_N](x, u₂, z)‖ ≤ (C_f / z.im) * |u₁ - u₂|`. -/
theorem norm_meanWeightedResolventElem_sub_u_le {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam C_f : ℝ} {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f) (hCf : 0 ≤ C_f)
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f) {w : ℕ → ℕ → ℝ}
    (hw : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i) (hM : IsIERAdjacencyEnsemble P M ε f w)
    (N : ℕ) {z : ℂ} (hz : 0 < z.im) (x u₁ u₂ : ℝ≥0) :
    ‖meanWeightedResolventElem P M lam f hf w hw
        (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz (x, u₁) -
      meanWeightedResolventElem P M lam f hf w hw
        (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz (x, u₂)‖ ≤
      (C_f / z.im) * |(u₁ : ℝ) - (u₂ : ℝ)| := by
  have hP := prob_ier_global hM (N + 1)
  have hint (u : ℝ≥0) : Integrable (fun ω ↦ weightedResolventFunctional f w
      (sparseScaledAdj lam (M (N + 1) ω)) z (x : ℝ) (u : ℝ)) (P (N + 1)) :=
    integrable_of_symmBernoulli (hM.symmBernoulli (N + 1)) fun B ↦
      weightedResolventFunctional f w (sparseScaledAdj lam B.1) z (x : ℝ) (u : ℝ)
  rw [meanWeightedResolventElem_apply hf hw hM N hz (x, u₁),
    meanWeightedResolventElem_apply hf hw hM N hz (x, u₂), ← integral_sub (hint u₁) (hint u₂)]
  refine (norm_integral_le_of_norm_le (integrable_const ((C_f / z.im) * |(u₁ : ℝ) - (u₂ : ℝ)|))
    (Filter.Eventually.of_forall fun ω ↦ ?_)).trans_eq (by simp)
  set A := sparseScaledAdj lam (M (N + 1) ω)
  have hA : A.IsSymm := isSymm_sparseScaledAdj lam ((hM.symmBernoulli (N + 1)).isSymm ω)
  have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  rw [weightedResolventFunctional_apply, weightedResolventFunctional_apply, ← mul_sub, norm_mul,
    norm_inv, Complex.norm_natCast, ← Finset.sum_sub_distrib]
  have hterm (k : Fin (N + 1)) :
      ‖(f (x : ℝ) (w (N + 1) k) : ℂ) * Complex.exp (Complex.I * (u₁ : ℂ) * matResolvent A z k k) -
        (f (x : ℝ) (w (N + 1) k) : ℂ) * Complex.exp (Complex.I * (u₂ : ℂ) * matResolvent A z k k)‖ ≤
        (C_f / z.im) * |(u₁ : ℝ) - (u₂ : ℝ)| := by
    rw [← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hf.nonneg x.coe_nonneg (hw (N + 1) k))]
    have hdiff := (norm_exp_I_mul_sub_exp_I_mul_le u₁.coe_nonneg u₂.coe_nonneg
      (im_matResolvent_self_pos hA hz k).le).trans
      (mul_le_mul_of_nonneg_right (norm_matResolvent_apply_le hA hz k k) (abs_nonneg _))
    exact (mul_le_mul (hf_bdd x.coe_nonneg (hw (N + 1) k)) hdiff (norm_nonneg _) hCf).trans_eq
      (by ring)
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦
    hterm k).trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]))) (inv_nonneg.mpr hN_pos.le)).trans_eq (by field_simp [hN_pos.ne'])

/-- High-`Im z` Banach-norm convergence of `meanWeightedResolventElem` to the unique contraction
fixed point of `khorunzhyOp f μ_w lam z` in `Metric.closedBall 0 (2 * C_f)`. -/
theorem tendsto_meanWeightedResolventElem_highIm {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam C_f : ℝ} {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsLipschitzIERKernel f) (hε : IsSparseScaling ε lam) (hw : HasLimitingWeightLaw w μ_w)
    (hM : IsIERAdjacencyEnsemble P M ε f w) (hCf : 0 ≤ C_f)
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f) {z : ℂ}
    (hz : khorunzhyImThreshold lam C_f (2 * C_f) ≤ z.im) (φ : WeightedContSpace)
    (hφ_ball : φ ∈ Metric.closedBall (0 : WeightedContSpace) (2 * C_f))
    (hφ_fix : khorunzhyOp f μ_w lam z φ = φ) :
    have hz_pos : 0 < z.im := lt_of_lt_of_le (by
      have hlam : 0 < lam := (isSparseScaling_def ε lam ▸ hε).1
      rw [khorunzhyImThreshold_def]; positivity) hz
    Tendsto (fun N : ℕ ↦ meanWeightedResolventElem P M lam f hf.isIERKernel w
      ((hasLimitingWeightLaw_def w μ_w ▸ hw).1) (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz_pos)
      atTop (𝓝 φ) := by
  have hlam : 0 < lam := (isSparseScaling_def ε lam ▸ hε).1
  have hz_pos : 0 < z.im := lt_of_lt_of_le (by rw [khorunzhyImThreshold_def]; positivity) hz
  have hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0 := (hasLimitingWeightLaw_def w μ_w ▸ hw).2.1
  have hw_nn := (hasLimitingWeightLaw_def w μ_w ▸ hw).1
  have hlip := khorunzhyOp_lipschitzOnWith_half hlam hCf (by positivity) hμ
    hf.isIERKernel.continuousOn (fun _ _ hx hy ↦ ⟨hf.isIERKernel.nonneg hx hy, hf_bdd hx hy⟩) hz
  have hres := tendsto_norm_meanWeightedResolventElem_sub_khorunzhyOp hf hε hw hM hz_pos
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) (by simpa using hres.const_mul 2)
  set mG := meanWeightedResolventElem P M lam f hf.isIERKernel w hw_nn
    (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz_pos
  have hmG_ball : mG ∈ Metric.closedBall (0 : WeightedContSpace) (2 * C_f) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_meanWeightedResolventElem_le hf.isIERKernel hCf hf_bdd hw_nn hM N hz_pos).trans
      (by linarith)
  have hcontr : ‖khorunzhyOp f μ_w lam z mG - φ‖ ≤ (1 / 2 : ℝ) * ‖mG - φ‖ := by
    conv_lhs => rw [← hφ_fix]
    simpa [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
      hlip.dist_le_mul mG hmG_ball φ hφ_ball
  have htri := norm_sub_le_norm_sub_add_norm_sub mG (khorunzhyOp f μ_w lam z mG) φ
  linarith

/-! ### Section 2: Canonical Vitali extension and global fixed point `khorunzhyFixedPoint` -/

private def canonicalSparseEps (lam : ℝ) : ℕ → ℝ :=
  fun N ↦ if N = 0 then 0 else min (lam / (N : ℝ)) 1

private lemma isSparseScaling_canonicalSparseEps {lam : ℝ} (hlam : 0 < lam) :
    IsSparseScaling (canonicalSparseEps lam) lam := by
  rw [isSparseScaling_def]
  refine ⟨hlam, fun N ↦ ?_, ?_⟩
  · by_cases hN : N = 0
    · simp [canonicalSparseEps, hN]
    · simp only [canonicalSparseEps, hN, ↓reduceIte]
      exact le_min (div_nonneg hlam.le (Nat.cast_nonneg N)) zero_le_one
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil lam + 1)] with N hN
    have hN0 : N ≠ 0 := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hdiv_le : lam / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr
      ((Nat.le_ceil lam).trans (by exact_mod_cast (by omega : Nat.ceil lam ≤ N)))
    simp only [canonicalSparseEps, hN0, ↓reduceIte, min_eq_left hdiv_le]
    field_simp [hN_pos.ne']

private lemma canonicalEnsemble_isIER {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {μ_w : ProbabilityMeasure ℝ} (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) {lam : ℝ}
    (hlam : 0 < lam) :
    IsSparseScaling (canonicalSparseEps lam) lam ∧
      HasLimitingWeightLaw (quantileWeightArray μ_w) μ_w ∧
      IsIERAdjacencyEnsemble (fun N ↦ canonicalBernoulliMeasure fun i j : Fin N ↦
        ierEdgeProb (canonicalSparseEps lam N) f (quantileWeightArray μ_w N) i.val j.val)
        canonicalBernoulliMatrix (canonicalSparseEps lam) f (quantileWeightArray μ_w) :=
  ⟨isSparseScaling_canonicalSparseEps hlam, hasLimitingWeightLaw_quantileWeightArray hμ,
    isIERAdjacencyEnsemble_canonical hf fun N i ↦ quantileWeightArray_nonneg μ_w N i.val⟩

private def canonicalMeanWeighted {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    (μ_w : ProbabilityMeasure ℝ) (lam : ℝ) (N : ℕ) {z : ℂ} (hz : 0 < z.im) :
    WeightedContSpace :=
  have hw_nn : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ quantileWeightArray μ_w N i.val :=
    fun N i ↦ quantileWeightArray_nonneg μ_w N i.val
  have hM := isIERAdjacencyEnsemble_canonical (ε := canonicalSparseEps lam) hf hw_nn
  meanWeightedResolventElem (fun N ↦ canonicalBernoulliMeasure fun i j : Fin N ↦
    ierEdgeProb (canonicalSparseEps lam N) f (quantileWeightArray μ_w N) i.val j.val)
    canonicalBernoulliMatrix lam f hf (quantileWeightArray μ_w) hw_nn
    (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz

private lemma accPt_upperHalf_highIm (η₀ : ℝ) (hη₀ : 0 ≤ η₀) :
    let Ω : Set ℂ := {z : ℂ | 0 < z.im}
    let A : Set ℂ := {z : ℂ | η₀ < z.im}
    let z₀ : ℂ := ((η₀ + 1 : ℝ) : ℂ) * Complex.I
    A ⊆ Ω ∧ z₀ ∈ Ω ∧ AccPt z₀ (𝓟 A) := by
  intro Ω A z₀
  refine ⟨fun z hz ↦ lt_of_le_of_lt hη₀ hz, by simp [Ω, z₀]; linarith, ?_⟩
  rw [accPt_iff_frequently_nhdsNE]
  have hA_nhds : A ∈ 𝓝 z₀ := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds
    (by simp [z₀])
  have hA_ev : ∀ᶠ w in 𝓝[≠] z₀, w ∈ A := mem_nhdsWithin_of_mem_nhds hA_nhds
  exact hA_ev.frequently

private lemma exists_vitali_canonicalMean {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ} {lam : ℝ}
    (hf : IsLipschitzIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) (hlam : 0 < lam)
    (p : ℝ≥0 × ℝ≥0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {z : ℂ | 0 < z.im} ∧
      ∀ (z : ℂ) (hz : 0 < z.im),
        Tendsto (fun N : ℕ ↦ canonicalMeanWeighted hf.isIERKernel μ_w lam N hz p) atTop
          (𝓝 (g z)) := by
  obtain ⟨hε, hw, hM⟩ := canonicalEnsemble_isIER hf.isIERKernel hμ hlam
  obtain ⟨C_f, hCf, hf_bdd⟩ := hf.isIERKernel.exists_pos_bound
  let Ω : Set ℂ := {z : ℂ | 0 < z.im}
  let η₀ : ℝ := khorunzhyImThreshold lam C_f (2 * C_f)
  let A : Set ℂ := {z : ℂ | η₀ < z.im}
  let z₀ : ℂ := ((η₀ + 1 : ℝ) : ℂ) * Complex.I
  have hη₀ : 0 ≤ η₀ := by dsimp [η₀]; rw [khorunzhyImThreshold_def]; positivity
  obtain ⟨hAΩ, hz₀, hacc⟩ := accPt_upperHalf_highIm η₀ hη₀
  let F : ℕ → ℂ → ℂ := fun N z ↦
    if hz : 0 < z.im then canonicalMeanWeighted hf.isIERKernel μ_w lam N hz p else 0
  have hF : ∀ N : ℕ, DifferentiableOn ℂ (F N) Ω := fun N ↦
    differentiableOn_meanWeightedResolventElem hf.isIERKernel
      (fun N i ↦ quantileWeightArray_nonneg μ_w N i.val) hM N p
  have hb : TauCeti.IsLocallyBoundedOn F Ω :=
    TauCeti.isLocallyBoundedOn_of_forall_norm_le fun N z hz ↦ by
      have hz' : 0 < z.im := hz
      simpa [F, dite_eq_left_of_eq_true (eq_true hz'), canonicalMeanWeighted] using
        norm_meanWeightedResolventElem_apply_le hf.isIERKernel hCf.le hf_bdd
          (fun N i ↦ quantileWeightArray_nonneg μ_w N i.val) hM N hz' p
  have hpoint : ∀ z ∈ A, ∃ w₀ : ℂ, Tendsto (fun N : ℕ ↦ F N z) atTop (𝓝 w₀) := fun z hzA ↦ by
    have hz_ge : η₀ ≤ z.im := le_of_lt hzA
    have hz' : 0 < z.im := hAΩ hzA
    obtain ⟨φ, ⟨hφ_ball, hφ_fix⟩, _⟩ := existsUnique_khorunzhyOp_fixedPoint_closedBall hlam hCf.le
      le_rfl hμ hf.isIERKernel.continuousOn
      (fun _ _ hx hy ↦ ⟨hf.isIERKernel.nonneg hx hy, hf_bdd hx hy⟩) hz_ge
    have htend := tendsto_meanWeightedResolventElem_highIm hf hε hw hM hCf.le hf_bdd hz_ge φ
      hφ_ball hφ_fix
    refine ⟨φ p, ?_⟩
    have hcomp := ((evalWeightedCLM p).continuous.tendsto φ).comp htend
    simpa [F, dite_eq_left_of_eq_true (eq_true hz'), canonicalMeanWeighted,
      Function.comp_def] using hcomp
  obtain ⟨g, hg_diff, hg_conv⟩ := TauCeti.vitali (isOpen_lt continuous_const Complex.continuous_im)
    (convex_halfSpace_im_gt 0).isPreconnected hF hb hAΩ hz₀ hacc hpoint
  refine ⟨g, hg_diff, fun z hz ↦ ?_⟩
  simpa [F, dite_eq_left_of_eq_true (eq_true hz)] using hg_conv.tendsto_at hz

private lemma khorunzhyGlobal_exists_elem {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ} {lam : ℝ}
    (hf : IsLipschitzIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) (hlam : 0 < lam)
    {z : ℂ} (hz : 0 < z.im) :
    let val : ℝ≥0 × ℝ≥0 → ℂ :=
      fun p ↦ limUnder atTop fun N : ℕ ↦ canonicalMeanWeighted hf.isIERKernel μ_w lam N hz p
    Continuous val ∧ ∃ C : ℝ, ∀ p : ℝ≥0 × ℝ≥0, ‖val p‖ ≤ C * Real.sqrt (1 + (p.2 : ℝ)) := by
  intro val
  obtain ⟨C_f, hCf, hf_bdd⟩ := hf.isIERKernel.exists_pos_bound
  obtain ⟨C_L, hCL, hf_lip⟩ := hf.exists_lipschitz
  obtain ⟨_, hw, hM⟩ := canonicalEnsemble_isIER hf.isIERKernel hμ hlam
  have hw_nn := (hasLimitingWeightLaw_def _ μ_w ▸ hw).1
  have hconv (p : ℝ≥0 × ℝ≥0) :
      Tendsto (fun N : ℕ ↦ canonicalMeanWeighted hf.isIERKernel μ_w lam N hz p) atTop
        (𝓝 (val p)) := by
    obtain ⟨g, _, hg⟩ := exists_vitali_canonicalMean hf hμ hlam p
    have ht := hg z hz
    rwa [← ht.limUnder_eq] at ht
  have hpt_le (p : ℝ≥0 × ℝ≥0) : ‖val p‖ ≤ C_f := by
    refine le_of_tendsto (hconv p).norm (Eventually.of_forall fun N ↦ ?_)
    exact norm_meanWeightedResolventElem_apply_le hf.isIERKernel hCf.le hf_bdd hw_nn hM N hz p
  have hlip_val (p₁ p₂ : ℝ≥0 × ℝ≥0) :
      ‖val p₁ - val p₂‖ ≤
        C_L * |(p₁.1 : ℝ) - (p₂.1 : ℝ)| + (C_f / z.im) * |(p₁.2 : ℝ) - (p₂.2 : ℝ)| := by
    refine le_of_tendsto ((hconv p₁).sub (hconv p₂)).norm (Eventually.of_forall fun N ↦ ?_)
    have hx := norm_meanWeightedResolventElem_sub_x_le (lam := lam) hf.isIERKernel hf_lip hw_nn hM N
      hz p₁.1 p₂.1 p₁.2
    have hu := norm_meanWeightedResolventElem_sub_u_le (lam := lam) hf.isIERKernel hCf.le hf_bdd
      hw_nn hM N hz p₂.1 p₁.2 p₂.2
    exact (norm_sub_le_norm_sub_add_norm_sub _
      (canonicalMeanWeighted hf.isIERKernel μ_w lam N hz (p₂.1, p₁.2)) _).trans (add_le_add hx hu)
  have hcont : Continuous val := by
    rw [Metric.continuous_iff]; intro p ε₀ hε₀
    let L : ℝ := max C_L (C_f / z.im) + 1
    have hL : 0 < L := by positivity
    refine ⟨ε₀ / (2 * L), by positivity, fun q hq ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 : |(q.1 : ℝ) - (p.1 : ℝ)| ≤ dist q p :=
      (Real.dist_eq (q.1 : ℝ) (p.1 : ℝ)).symm.trans_le
        ((le_max_left (dist q.1 p.1) (dist q.2 p.2)))
    have h2 : |(q.2 : ℝ) - (p.2 : ℝ)| ≤ dist q p :=
      (Real.dist_eq (q.2 : ℝ) (p.2 : ℝ)).symm.trans_le
        ((le_max_right (dist q.1 p.1) (dist q.2 p.2)))
    have hlip_q := hlip_val q p
    have hle : C_L * |(q.1 : ℝ) - (p.1 : ℝ)| + (C_f / z.im) * |(q.2 : ℝ) - (p.2 : ℝ)| < ε₀ := by
      calc C_L * |(q.1 : ℝ) - (p.1 : ℝ)| + (C_f / z.im) * |(q.2 : ℝ) - (p.2 : ℝ)|
          ≤ L * dist q p + L * dist q p := by
            gcongr
            · exact (le_max_left _ _).trans (by linarith)
            · exact (le_max_right _ _).trans (by linarith)
        _ = (2 * L) * dist q p := by ring
        _ < (2 * L) * (ε₀ / (2 * L)) := mul_lt_mul_of_pos_left hq (by positivity)
        _ = ε₀ := by field_simp [hL.ne']
    exact hlip_q.trans_lt hle
  refine ⟨hcont, C_f, fun p ↦ (hpt_le p).trans (le_mul_of_one_le_right hCf.le
    (Real.one_le_sqrt.mpr (by linarith [p.2.coe_nonneg])))⟩

/-- Global analytic fixed-point solution `φ^*_z` of `khorunzhyOp f μ_w lam z` on the open upper
half-plane `{z : ℂ | 0 < z.im}` in `WeightedContSpace`. -/
def khorunzhyFixedPoint (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ) (lam : ℝ) (z : ℂ) :
    WeightedContSpace := by
  classical
  exact if h : IsLipschitzIERKernel f ∧ (μ_w : Measure ℝ) (Set.Iio 0) = 0 ∧ 0 < lam ∧ 0 < z.im then
    ⟨fun p ↦ limUnder atTop fun N : ℕ ↦ canonicalMeanWeighted h.1.isIERKernel μ_w lam N h.2.2.2 p,
      (khorunzhyGlobal_exists_elem h.1 h.2.1 h.2.2.1 h.2.2.2).1,
      (khorunzhyGlobal_exists_elem h.1 h.2.1 h.2.2.1 h.2.2.2).2⟩
  else 0

private lemma khorunzhyFixedPoint_apply_eq_limUnder {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {lam : ℝ} (hf : IsLipschitzIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hlam : 0 < lam) {z : ℂ} (hz : 0 < z.im) (p : ℝ≥0 × ℝ≥0) :
    khorunzhyFixedPoint f μ_w lam z p =
      limUnder atTop fun N : ℕ ↦ canonicalMeanWeighted hf.isIERKernel μ_w lam N hz p := by
  have h : IsLipschitzIERKernel f ∧ (μ_w : Measure ℝ) (Set.Iio 0) = 0 ∧ 0 < lam ∧ 0 < z.im :=
    ⟨hf, hμ, hlam, hz⟩
  rw [khorunzhyFixedPoint, dite_eq_left_of_eq_true (eq_true h)]; rfl

private lemma tendsto_canonicalMeanWeighted_khorunzhyFixedPoint {f : ℝ → ℝ → ℝ}
    {μ_w : ProbabilityMeasure ℝ} {lam : ℝ} (hf : IsLipschitzIERKernel f)
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) (hlam : 0 < lam) {z : ℂ} (hz : 0 < z.im)
    (p : ℝ≥0 × ℝ≥0) :
    Tendsto (fun N : ℕ ↦ canonicalMeanWeighted hf.isIERKernel μ_w lam N hz p) atTop
      (𝓝 (khorunzhyFixedPoint f μ_w lam z p)) := by
  rw [khorunzhyFixedPoint_apply_eq_limUnder hf hμ hlam hz p]
  obtain ⟨g, _, hg⟩ := exists_vitali_canonicalMean hf hμ hlam p
  have ht := hg z hz
  rwa [ht.limUnder_eq]

/-- Pointwise norm bound `‖khorunzhyFixedPoint f μ_w lam z p‖ ≤ C_f` for all `z ∈ ℂ⁺`. -/
theorem norm_khorunzhyFixedPoint_apply_le {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {lam C_f : ℝ} (hf : IsLipschitzIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hlam : 0 < lam) (hCf : 0 ≤ C_f) (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f)
    {z : ℂ} (hz : 0 < z.im) (p : ℝ≥0 × ℝ≥0) :
    ‖khorunzhyFixedPoint f μ_w lam z p‖ ≤ C_f := by
  obtain ⟨_, hw, hM⟩ := canonicalEnsemble_isIER hf.isIERKernel hμ hlam
  have hw_nn := (hasLimitingWeightLaw_def _ μ_w ▸ hw).1
  refine le_of_tendsto (tendsto_canonicalMeanWeighted_khorunzhyFixedPoint hf hμ hlam hz p).norm
    (Eventually.of_forall fun N ↦ ?_)
  exact norm_meanWeightedResolventElem_apply_le hf.isIERKernel hCf hf_bdd hw_nn hM N hz p

/-- Global Banach-norm bound `‖khorunzhyFixedPoint f μ_w lam z‖ ≤ C_f` for all `z ∈ ℂ⁺`. -/
theorem norm_khorunzhyFixedPoint_le {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {lam C_f : ℝ} (hf : IsLipschitzIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hlam : 0 < lam) (hCf : 0 ≤ C_f) (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f)
    {z : ℂ} (hz : 0 < z.im) :
    ‖khorunzhyFixedPoint f μ_w lam z‖ ≤ C_f := by
  rw [WeightedContSpace.norm_le_iff hCf]; intro p
  exact (norm_khorunzhyFixedPoint_apply_le hf hμ hlam hCf hf_bdd hz p).trans
    (le_mul_of_one_le_right hCf (Real.one_le_sqrt.mpr (by linarith [p.2.coe_nonneg])))

/-- Sharp pointwise degree domination `‖khorunzhyFixedPoint f μ_w lam z (x, u)‖ ≤ degreeFn f μ_w x`
valid across all `z ∈ ℂ⁺`, `x, u ≥ 0`. -/
theorem norm_khorunzhyFixedPoint_apply_le_degreeFn {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {lam : ℝ} (hf : IsLipschitzIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hlam : 0 < lam) {z : ℂ} (hz : 0 < z.im) (x u : ℝ≥0) :
    ‖khorunzhyFixedPoint f μ_w lam z (x, u)‖ ≤ degreeFn f μ_w (x : ℝ) := by
  obtain ⟨_, hw, hM⟩ := canonicalEnsemble_isIER hf.isIERKernel hμ hlam
  have hw_nn := (hasLimitingWeightLaw_def _ μ_w ▸ hw).1
  obtain ⟨C_f, hCf, hf_bdd⟩ := hf.isIERKernel.exists_pos_bound
  obtain ⟨C_L, hCL, hf_lip⟩ := hf.exists_lipschitz
  let w := quantileWeightArray μ_w
  have hlim_deg : Tendsto
      (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ))⁻¹ * ∑ k : Fin (N + 1), f (x : ℝ) (w (N + 1) k))
      atTop (𝓝 (degreeFn f μ_w (x : ℝ))) := by
    have hsym : degreeFn f μ_w (x : ℝ) = ∫ y, f (x : ℝ) y ∂(μ_w : Measure ℝ) := by
      rw [degreeFn_def]
      refine integral_congr_ae ((ae_iff.mpr (by convert hμ using 2; ext y; simp)).mono
        fun y hy ↦ hf.isIERKernel.symm hy x.coe_nonneg)
    rw [hsym, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (by simpa using
        (tendsto_blDiscrepancy_zero_of_hasLimitingWeightLaw hw).const_mul (max C_f C_L))
    rw [Real.norm_eq_abs]
    exact hw.abs_empirical_sub_integral_le_blDiscrepancy N hCf.le
      (fun y hy ↦ (abs_of_nonneg (hf.isIERKernel.nonneg x.coe_nonneg hy)).symm ▸
        hf_bdd x.coe_nonneg hy)
      (fun y₁ y₂ hy₁ hy₂ ↦ by rw [hf.isIERKernel.symm x.coe_nonneg hy₁,
        hf.isIERKernel.symm x.coe_nonneg hy₂]; exact hf_lip hy₁ hy₂ x.coe_nonneg)
  refine le_of_tendsto_of_tendsto
    (tendsto_canonicalMeanWeighted_khorunzhyFixedPoint hf hμ hlam hz (x, u)).norm
    hlim_deg (Eventually.of_forall fun N ↦ ?_)
  exact norm_meanWeightedResolventElem_apply_le_empiricalSum hf.isIERKernel hw_nn hM N hz x u

/-- Joint `(x, u)`-Lipschitz continuity of `khorunzhyFixedPoint f μ_w lam z` for every `z ∈ ℂ⁺`. -/
theorem norm_khorunzhyFixedPoint_sub_le {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {lam C_f C_L : ℝ} (hf : IsLipschitzIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hlam : 0 < lam) (hCf : 0 ≤ C_f) (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f)
    (hf_lip : ∀ ⦃x₁ x₂ y : ℝ⦄, 0 ≤ x₁ → 0 ≤ x₂ → 0 ≤ y → |f x₁ y - f x₂ y| ≤ C_L * |x₁ - x₂|)
    {z : ℂ} (hz : 0 < z.im) (x₁ x₂ u₁ u₂ : ℝ≥0) :
    ‖khorunzhyFixedPoint f μ_w lam z (x₁, u₁) - khorunzhyFixedPoint f μ_w lam z (x₂, u₂)‖ ≤
      C_L * |(x₁ : ℝ) - (x₂ : ℝ)| + (C_f / z.im) * |(u₁ : ℝ) - (u₂ : ℝ)| := by
  obtain ⟨_, hw, hM⟩ := canonicalEnsemble_isIER hf.isIERKernel hμ hlam
  have hw_nn := (hasLimitingWeightLaw_def _ μ_w ▸ hw).1
  refine le_of_tendsto
    ((tendsto_canonicalMeanWeighted_khorunzhyFixedPoint hf hμ hlam hz (x₁, u₁)).sub
      (tendsto_canonicalMeanWeighted_khorunzhyFixedPoint hf hμ hlam hz (x₂, u₂))).norm
    (Eventually.of_forall fun N ↦ ?_)
  have hx := norm_meanWeightedResolventElem_sub_x_le (lam := lam) hf.isIERKernel hf_lip hw_nn hM N
    hz x₁ x₂ u₁
  have hu := norm_meanWeightedResolventElem_sub_u_le (lam := lam) hf.isIERKernel hCf hf_bdd hw_nn
    hM N hz x₂ u₁ u₂
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (canonicalMeanWeighted hf.isIERKernel μ_w lam N hz (x₂, u₁)) _).trans (add_le_add hx hu)

/-- Holomorphicity of `z ↦ khorunzhyFixedPoint f μ_w lam z p` on `{z : ℂ | 0 < z.im}` for each
`p : ℝ≥0 × ℝ≥0`. -/
theorem differentiableOn_khorunzhyFixedPoint {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {lam : ℝ} (hf : IsLipschitzIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hlam : 0 < lam) (p : ℝ≥0 × ℝ≥0) :
    DifferentiableOn ℂ (fun z : ℂ ↦ khorunzhyFixedPoint f μ_w lam z p) {z : ℂ | 0 < z.im} := by
  obtain ⟨g, hg_diff, hg_conv⟩ := exists_vitali_canonicalMean hf hμ hlam p
  refine hg_diff.congr fun z hz ↦ ?_
  have hz' : 0 < z.im := hz
  rw [khorunzhyFixedPoint_apply_eq_limUnder hf hμ hlam hz' p]
  exact (hg_conv z hz').limUnder_eq

/-- The fixed-point equation `khorunzhyOp f μ_w lam z (khorunzhyFixedPoint f μ_w lam z) =
khorunzhyFixedPoint f μ_w lam z` holds on the entire open upper half-plane `{z : ℂ | 0 < z.im}`. -/
theorem khorunzhyOp_khorunzhyFixedPoint {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {lam : ℝ} (hf : IsLipschitzIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hlam : 0 < lam) {z : ℂ} (hz : 0 < z.im) :
    khorunzhyOp f μ_w lam z (khorunzhyFixedPoint f μ_w lam z) =
      khorunzhyFixedPoint f μ_w lam z := by
  obtain ⟨C_f, hCf, hf_bdd⟩ := hf.isIERKernel.exists_pos_bound
  obtain ⟨hε, hw, hM⟩ := canonicalEnsemble_isIER hf.isIERKernel hμ hlam
  have hw_nn := (hasLimitingWeightLaw_def _ μ_w ▸ hw).1
  have hres := tendsto_norm_meanWeightedResolventElem_sub_khorunzhyOp hf hε hw hM hz
  ext p; rcases p with ⟨x, u⟩
  have hmG_lim : Tendsto (fun N : ℕ ↦ canonicalMeanWeighted hf.isIERKernel μ_w lam N hz (x, u))
      atTop (𝓝 (khorunzhyFixedPoint f μ_w lam z (x, u))) :=
    tendsto_canonicalMeanWeighted_khorunzhyFixedPoint hf hμ hlam hz (x, u)
  have hop_lim : Tendsto (fun N : ℕ ↦
      khorunzhyOp f μ_w lam z (canonicalMeanWeighted hf.isIERKernel μ_w lam N hz) (x, u))
      atTop (𝓝 (khorunzhyFixedPoint f μ_w lam z (x, u))) := by
    have hdiff0 : Tendsto (fun N : ℕ ↦
        canonicalMeanWeighted hf.isIERKernel μ_w lam N hz (x, u) -
          khorunzhyOp f μ_w lam z (canonicalMeanWeighted hf.isIERKernel μ_w lam N hz) (x, u))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
        (by simpa using hres.const_mul (Real.sqrt (1 + (u : ℝ))))
      simpa only [canonicalMeanWeighted, ← WeightedContSpace.sub_apply] using
        ((WeightedContSpace.norm_apply_le _ x u).trans_eq (mul_comm _ _))
    simpa using hmG_lim.sub hdiff0
  have hop_dct : Tendsto (fun N : ℕ ↦
      khorunzhyOp f μ_w lam z (canonicalMeanWeighted hf.isIERKernel μ_w lam N hz) (x, u))
      atTop (𝓝 (khorunzhyOp f μ_w lam z (khorunzhyFixedPoint f μ_w lam z) (x, u))) := by
    have hconst_lim : Tendsto (fun _ : ℕ ↦ (degreeFn f μ_w (x : ℝ) : ℂ)) atTop
        (𝓝 (degreeFn f μ_w (x : ℝ) : ℂ)) := tendsto_const_nhds
    simp_rw [khorunzhyOp_apply hlam hz hμ hf.isIERKernel.continuousOn hCf.le
      (fun _ _ hx hy ↦ ⟨hf.isIERKernel.nonneg hx hy, hf_bdd hx hy⟩) _ x u]
    refine hconst_lim.sub ?_
    have hae : ∀ᵐ y ∂(μ_w : Measure ℝ), 0 ≤ y := ae_iff.mpr (by convert hμ using 2; ext y; simp)
    have hbj : Continuous (Real.besselJ 1) := by simpa using Real.continuous_besselJ_int 1
    have hmeas_bessel_v (φ : WeightedContSpace) (y : ℝ) :
        AEStronglyMeasurable (fun v : ℝ ↦
          ((Real.besselJ 1 (2 * Real.sqrt ((u : ℝ) * v)) / Real.sqrt v : ℝ) : ℂ) *
            Complex.exp (Complex.I * (v : ℂ) * z) *
            Complex.exp ((lam : ℂ) * φ (Real.toNNReal y, Real.toNNReal (v / lam))))
          (volume.restrict (Set.Ioi 0)) :=
      ((ContinuousOn.mul (ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn
        (ContinuousOn.div ((hbj.comp (continuous_const.mul (Real.continuous_sqrt.comp
          (continuous_const.mul continuous_id)))).continuousOn) Real.continuous_sqrt.continuousOn
          fun v hv ↦ (Real.sqrt_pos.mpr hv).ne')) (by fun_prop))
        (Complex.continuous_exp.comp (continuous_const.mul (φ.continuous_toFun.comp
          (continuous_const.prodMk (continuous_real_toNNReal.comp
            (continuous_id.div_const lam)))))).continuousOn)).aestronglyMeasurable
        measurableSet_Ioi
    have hint_outer (φ : WeightedContSpace) (hφ_pt : ∀ p, ‖φ p‖ ≤ C_f) :
        AEStronglyMeasurable (fun y : ℝ ↦
          ((f (x : ℝ) y * Real.exp (-lam * degreeFn f μ_w y) : ℝ) : ℂ) *
            besselTransform z (fun v ↦ Complex.exp ((lam : ℂ) *
              φ (Real.toNNReal y, Real.toNNReal (v / lam)))) (u : ℝ)) (μ_w : Measure ℝ) := by
      have hm_bessel : AEStronglyMeasurable (fun y : ℝ ↦ besselTransform z
          (fun v ↦ Complex.exp ((lam : ℂ) * φ (Real.toNNReal y, Real.toNNReal (v / lam)))) (u : ℝ))
          (μ_w : Measure ℝ) := by
        have hcont_b : Continuous fun y : ℝ ↦ besselTransform z
            (fun v ↦ Complex.exp ((lam : ℂ) * φ (Real.toNNReal y, Real.toNNReal (v / lam))))
            (u : ℝ) := by
          simp_rw [besselTransform_def]
          refine continuous_const.mul (MeasureTheory.continuous_of_dominated (F := fun y v ↦
            ((Real.besselJ 1 (2 * Real.sqrt ((u : ℝ) * v)) / Real.sqrt v : ℝ) : ℂ) *
              Complex.exp (Complex.I * (v : ℂ) * z) *
              Complex.exp ((lam : ℂ) * φ (Real.toNNReal y, Real.toNNReal (v / lam))))
            (bound := fun v ↦ (Real.sqrt v)⁻¹ * Real.exp (-z.im * v) * Real.exp (lam * C_f))
            (hmeas_bessel_v φ)
            (fun y ↦ by
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
              refine (norm_besselKernel_mul_le hz (u : ℝ) v hv _).trans
                (mul_le_mul_of_nonneg_left ?_ (by positivity))
              rw [Complex.norm_exp]
              exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
                exact mul_le_mul_of_nonneg_left (hφ_pt _) hlam.le)))
            ((integral_inv_sqrt_exp_neg_le hz).1.mul_const _) ?_)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
          exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
            (φ.continuous_toFun.comp (continuous_real_toNNReal.prodMk continuous_const))))
        exact hcont_b.aestronglyMeasurable
      have hcont_ker : Continuous (fun y : ℝ ↦
          ((f (x : ℝ) (max 0 y) * Real.exp (-lam * degreeFn f μ_w (max 0 y)) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          ((hf.isIERKernel.continuousOn.comp_continuous
            (continuous_const.prodMk (continuous_const.max continuous_id))
            fun y ↦ ⟨x.coe_nonneg, le_max_left 0 y⟩).mul
            (Real.continuous_exp.comp (continuous_const.mul
              ((continuousOn_degreeFn hμ hf.isIERKernel.continuousOn
                (fun _ _ hx hy ↦ ⟨hf.isIERKernel.nonneg hx hy, hf_bdd hx hy⟩)).comp_continuous
                (continuous_const.max continuous_id) fun y ↦ le_max_left 0 y))))
      exact (hcont_ker.aestronglyMeasurable.congr
        (hae.mono fun y hy ↦ by simp [max_eq_right hy])).mul hm_bessel
    have hpt_bessel : ∀ᵐ y ∂(μ_w : Measure ℝ), Tendsto (fun N : ℕ ↦
        ((f (x : ℝ) y * Real.exp (-lam * degreeFn f μ_w y) : ℝ) : ℂ) *
          besselTransform z (fun v ↦ Complex.exp ((lam : ℂ) *
            canonicalMeanWeighted hf.isIERKernel μ_w lam N hz
              (Real.toNNReal y, Real.toNNReal (v / lam)))) (u : ℝ)) atTop
        (𝓝 (((f (x : ℝ) y * Real.exp (-lam * degreeFn f μ_w y) : ℝ) : ℂ) *
          besselTransform z (fun v ↦ Complex.exp ((lam : ℂ) *
            khorunzhyFixedPoint f μ_w lam z
              (Real.toNNReal y, Real.toNNReal (v / lam)))) (u : ℝ))) := by
      filter_upwards [hae] with y _
      simp_rw [besselTransform_def]
      refine tendsto_const_nhds.mul (tendsto_const_nhds.mul ?_)
      refine tendsto_integral_of_dominated_convergence
        (fun v ↦ (Real.sqrt v)⁻¹ * Real.exp (-z.im * v) * Real.exp (lam * C_f))
        (fun N ↦ hmeas_bessel_v (canonicalMeanWeighted hf.isIERKernel μ_w lam N hz) y)
        ((integral_inv_sqrt_exp_neg_le hz).1.mul_const _)
        (fun N ↦ by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
          refine (norm_besselKernel_mul_le hz (u : ℝ) v hv _).trans (mul_le_mul_of_nonneg_left ?_
            (by positivity))
          rw [Complex.norm_exp]
          exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
            exact mul_le_mul_of_nonneg_left (norm_meanWeightedResolventElem_apply_le hf.isIERKernel
              hCf.le hf_bdd hw_nn hM N hz _) hlam.le)))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
            exact tendsto_const_nhds.mul (Complex.continuous_exp.tendsto _ |>.comp
              (tendsto_const_nhds.mul
                (tendsto_canonicalMeanWeighted_khorunzhyFixedPoint hf hμ hlam hz _))))
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ C_f * ((u : ℝ) * Real.exp (lam * C_f) / z.im))
      (fun N ↦ hint_outer _ fun p ↦ norm_meanWeightedResolventElem_apply_le hf.isIERKernel hCf.le
        hf_bdd hw_nn hM N hz p)
      (integrable_const _) (fun N ↦ by
        filter_upwards [hae] with y hy
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hf.isIERKernel.nonneg
          x.coe_nonneg hy) (Real.exp_pos _).le)]
        have hker : f (x : ℝ) y * Real.exp (-lam * degreeFn f μ_w y) ≤ C_f :=
          mul_le_of_le_one_right (hf.isIERKernel.nonneg x.coe_nonneg hy)
            (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le)
              (degreeFn_nonneg hμ (fun _ _ hx hy ↦ hf.isIERKernel.nonneg hx hy) hy))) |>.trans
            (hf_bdd x.coe_nonneg hy)
        exact mul_le_mul hker
          (norm_besselTransform_le hz (Filter.Eventually.of_forall fun v ↦ by
            rw [Complex.norm_exp]
            exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
              exact mul_le_mul_of_nonneg_left (norm_meanWeightedResolventElem_apply_le
                hf.isIERKernel hCf.le hf_bdd hw_nn hM N hz _) hlam.le))) u.coe_nonneg)
          (norm_nonneg _) hCf.le)
      hpt_bessel
  exact (tendsto_nhds_unique hop_lim hop_dct).symm

/-- Global uniqueness of `khorunzhyFixedPoint f μ_w lam` among holomorphic fixed-point families
bounded on a high-`Im z` half-plane. -/
theorem eq_khorunzhyFixedPoint_of_differentiableOn {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {lam : ℝ} (hf : IsLipschitzIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hlam : 0 < lam) {φ : ℂ → WeightedContSpace}
    (hfix : ∀ z : ℂ, 0 < z.im → khorunzhyOp f μ_w lam z (φ z) = φ z)
    (hhol : ∀ p : ℝ≥0 × ℝ≥0, DifferentiableOn ℂ (fun z ↦ φ z p) {z : ℂ | 0 < z.im})
    (hbdd : ∃ η > 0, ∃ R ≥ 0, ∀ z : ℂ, η ≤ z.im → ‖φ z‖ ≤ R) :
    ∀ z : ℂ, 0 < z.im → φ z = khorunzhyFixedPoint f μ_w lam z := by
  obtain ⟨C_f, hCf, hf_bdd⟩ := hf.isIERKernel.exists_pos_bound
  exact khorunzhyOp_fixedPoint_unique_of_differentiableOn hlam hCf.le hμ
    hf.isIERKernel.continuousOn (fun _ _ hx hy ↦ ⟨hf.isIERKernel.nonneg hx hy, hf_bdd hx hy⟩)
    hfix (fun z hz ↦ khorunzhyOp_khorunzhyFixedPoint hf hμ hlam hz)
    hhol (differentiableOn_khorunzhyFixedPoint hf hμ hlam) hbdd
    ⟨1, zero_lt_one, C_f, hCf.le, fun z hz ↦
      norm_khorunzhyFixedPoint_le hf hμ hlam hCf.le hf_bdd (lt_of_lt_of_le zero_lt_one hz)⟩

end Papers.arxiv_2312_02805

end
