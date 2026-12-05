module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukuan Hu, Mengyu Li, Xin Liu, Cheng Meng,
   "Sampling-based methods for multi-block optimization problems over transport polytopes",
   arXiv:2306.16763, https://arxiv.org/abs/2306.16763, DOI: https://doi.org/10.1090/mcom/3989.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16763.EralmConvergence
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Combinatorics.Hall.Permutation
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# S-ERALM Perturbation Decomposition, Poisson Sampling Concentration, and Dual Scaling

Deterministic per-block residual decomposition for S-ERALM, effective-cost perturbation bounds,
sub-Gaussian Hoeffding tail bounds for Poisson-sampled support cardinality, entrywise unbiasedness
and variance/range bounds for importance-sampled Gibbs kernels, and the repaired dual-scaling
perturbation bound with Sinkhorn–Brualdi–Menon dual attainment on high-degree sampled supports.

## Main declarations

* `seralm_step_residual_bound`, `IsSeralmStep.step_residual_bound`: per-block S-ERALM residual
  decomposition into `I₁ = ⟨Ĉ, X̃⟩ - ⟨C, X̄⟩` and `I₂ = ⟨C - Ĉ, X̃⟩`.
* `seralm_effectiveCost_error_le`, `bernoulli01Measure`, `sampledSupport`,
  `poissonSampleSet_card_tail_le_of_measure`, `poissonSampleSet_card_tail_le`: deterministic bound
  on `I₂` and Hoeffding tail bound on `|I|`.
* `poissonKernelCenteredEntry`, `integral_poissonKernelEntry_sub_eq_zero`,
  `poissonKernelCenteredEntry_mem_Icc`, `integral_poissonKernelEntry_sub_sq`,
  `normalized_gibbsKernel_variance_and_width_le`: centered Poisson kernel entry moments and range.
* `l2_opNorm_le_matNorm`, `dualScalingFactor`, `abs_dualObj_sub_le_of_dualScalingFactor`,
  `seralm_subproblem_error_I1_le`, `hasStrictSupportFeasible_of_high_degree`,
  `exists_dualMin_and_dualScalingFactor_le_of_high_degree`: repaired `I₁` bound and high-degree
  dual attainment/scaling bound.

## Source correspondence

From `MBOTP-Sampling.tex` (`arXiv:2306.16763`):
* Section 4, Assumption 3 and Theorem 2, & Appendix B.

## Formalization Notes

* In Appendix B, `q(ũ*, ṽ*; λ̂, Ψ) - q(ũ*, ṽ*; λ̂, Ψ̂)` is written
  with reversed sign and bounded via `κ(Ψ̂)` rather than `dualScalingFactor`, and the Gibbs kernel
  variance/range bounds (Appendix B, lines 1581–1589) require `C_{jk} ≥ 0`. Counterexamples are in
  `SeralmErrata`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2306_16763

/-! ### Deterministic one-block S-ERALM descent and residual decomposition -/

section StepDecomposition
variable {N : ℕ} {m n : Fin N → ℕ}

/-- **One-block S-ERALM descent and residual decomposition**: for `0 ≤ alpha`, feasible `X, Xnext`,
`Xtilde ∈ Matrix.sparseTransportPolytope I (a i) (b i)` with `Xnext i = (1 - alpha) • X i +
alpha • Xtilde`, linear minimizer `Xbar` of `matInner C` (`C = grad i P_cur`), and any `Chat`,
`alpha * blockResidual ≤ f(P_cur) - f(P_nxt) + 2 * (d_i * alpha)^2 * L + alpha * (I₁ + I₂)`. -/
theorem seralm_step_residual_bound {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    {L : ℝ} {f : BlockMatrix m n → ℝ}
    {grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ}
    (hL : HasBlockLipschitzGrad a b L f grad) {alpha : ℝ} (halpha : 0 ≤ alpha)
    {X Xnext : BlockMatrix m n} (hX : X ∈ multiTransportPolytope a b)
    (hXnext : Xnext ∈ multiTransportPolytope a b) {i : Fin N}
    {I : Finset (Fin (m i) × Fin (n i))} {Xtilde Xbar : Matrix (Fin (m i)) (Fin (n i)) ℝ}
    (hXtilde : Xtilde ∈ Matrix.sparseTransportPolytope I (a i) (b i))
    (hupd : Xnext i = (1 - alpha) • X i + alpha • Xtilde)
    (hXbar_mem : Xbar ∈ transportPolytope (a i) (b i))
    (hXbar_min : IsMinOn (matInner (grad i (updatePrefix X Xnext i.val)))
      (transportPolytope (a i) (b i)) Xbar)
    (Chat : Matrix (Fin (m i)) (Fin (n i)) ℝ) :
    let P_cur := updatePrefix X Xnext i.val
    let P_nxt := updatePrefix X Xnext (i.val + 1)
    let C := grad i P_cur
    alpha * blockResidual a b grad i P_cur ≤
      f P_cur - f P_nxt + 2 * (diamBound (a i) (b i) * alpha) ^ 2 * L +
        alpha * ((matInner Chat Xtilde - matInner C Xbar) + matInner (C - Chat) Xtilde) := by
  intro P_cur P_nxt C
  have hP_cur_mem : P_cur ∈ multiTransportPolytope a b :=
    updatePrefix_mem_multiTransportPolytope hX hXnext i.val
  have hP_nxt_mem : P_nxt ∈ multiTransportPolytope a b :=
    updatePrefix_mem_multiTransportPolytope hX hXnext (i.val + 1)
  have hP_cur_i : P_cur i = X i := updatePrefix_apply_ge X Xnext le_rfl
  have hP_nxt_i : P_nxt i = Xnext i := updatePrefix_apply_lt X Xnext (Nat.lt_succ_self i.val)
  have hdesc := block_descent_lemma hL hP_cur_mem hP_nxt_mem (i := i)
    (fun j hji ↦ updatePrefix_succ_eq_of_ne X Xnext hji)
  rw [hP_cur_i, hP_nxt_i] at hdesc
  have hstep_i : Xnext i - X i = alpha • (Xtilde - X i) := by
    rw [hupd, sub_smul, one_smul, smul_sub]; abel
  have hXtilde_full := sparseTransportPolytope_subset_transportPolytope I (a i) (b i) hXtilde
  have hnorm_sq : (matNorm (Xnext i - X i)) ^ 2 ≤ 4 * (diamBound (a i) (b i) * alpha) ^ 2 := by
    have hnorm : matNorm (Xnext i - X i) ≤ 2 * (diamBound (a i) (b i) * alpha) := by
      rw [hstep_i, matNorm_smul, abs_of_nonneg halpha]
      nlinarith [matNorm_sub_le_two_mul_diamBound hXtilde_full (hX i)]
    calc (matNorm (Xnext i - X i)) ^ 2
        ≤ (2 * (diamBound (a i) (b i) * alpha)) ^ 2 :=
          pow_le_pow_left₀ (matNorm_nonneg _) hnorm 2
      _ = 4 * (diamBound (a i) (b i) * alpha) ^ 2 := by ring
  have hR_cur : blockResidual a b grad i P_cur = matInner C (X i) - matInner C Xbar := by
    rw [blockResidual_eq_of_isMinOn hXbar_mem hXbar_min]
    change matInner C (P_cur i - Xbar) = matInner C (X i) - matInner C Xbar
    rw [hP_cur_i, matInner_sub_right]
  have hinner_eq : matInner C (Xnext i - X i) =
      alpha * ((matInner Chat Xtilde - matInner C Xbar) + matInner (C - Chat) Xtilde -
        blockResidual a b grad i P_cur) := by
    rw [hstep_i, matInner_smul_right, matInner_sub_right, matInner_sub_left, hR_cur]; ring
  nlinarith [hL.1]

/-- Specialization of `seralm_step_residual_bound` directly along an `IsSeralmStep`. -/
theorem IsSeralmStep.step_residual_bound {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    {L : ℝ} {f : BlockMatrix m n → ℝ}
    {grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ}
    (hL : HasBlockLipschitzGrad a b L f grad) {lam alpha : Fin N → ℝ}
    {pStar : ∀ i, Fin (m i) → Fin (n i) → ℝ} {I : ∀ i, Finset (Fin (m i) × Fin (n i))}
    {X Xtilde Xnext : BlockMatrix m n}
    (hstep : IsSeralmStep a b grad lam alpha pStar I X Xtilde Xnext)
    (hX : X ∈ multiTransportPolytope a b) (i : Fin N) {Xbar : Matrix (Fin (m i)) (Fin (n i)) ℝ}
    (hXbar_mem : Xbar ∈ transportPolytope (a i) (b i))
    (hXbar_min : IsMinOn (matInner (grad i (updatePrefix X Xnext i.val)))
      (transportPolytope (a i) (b i)) Xbar) :
    let P_cur := updatePrefix X Xnext i.val; let P_nxt := updatePrefix X Xnext (i.val + 1)
    let C := grad i P_cur; let Chat := effectiveCost C (lam i) (pStar i) (I i)
    alpha i * blockResidual a b grad i P_cur ≤
      f P_cur - f P_nxt + 2 * (diamBound (a i) (b i) * alpha i) ^ 2 * L +
        alpha i * ((matInner Chat (Xtilde i) - matInner C Xbar) +
          matInner (C - Chat) (Xtilde i)) :=
  seralm_step_residual_bound hL (hstep.2.1 i).1.le hX (hstep.mem_polytope hX)
    (hstep.2.2.1 i) (hstep.2.2.2.2 i) hXbar_mem hXbar_min
    (effectiveCost (grad i (updatePrefix X Xnext i.val)) (lam i) (pStar i) (I i))
end StepDecomposition

/-! ### Effective-cost perturbation `I₂` and Hoeffding sample-size concentration -/

section EffectiveCostAndHoeffding
variable {m n : ℕ}

/-- **Deterministic `I₂` effective-cost error bound**: under `0 < lam`, `0 ≤ gamma < 1`,
`0 < minMarginWeight a b`, `0 < n_s`, nonnegative `X_i`, and `n_s * samplingProb ≤ 1`,
`matInner (C - Chat) Xtilde ≤ diamBound a b * lam * √|I| * log (1 / ((1 - gamma) * w * n_s))`. -/
theorem seralm_effectiveCost_error_le {a : Fin m → ℝ} {b : Fin n → ℝ}
    {lam gamma : ℝ} (hlam : 0 < lam) (hg0 : 0 ≤ gamma) (hg1 : gamma < 1)
    (hw : 0 < minMarginWeight a b) {n_s : ℕ} (hns : 0 < n_s)
    {X_i C Xtilde : Matrix (Fin m) (Fin n) ℝ} (hX : ∀ j k, 0 ≤ X_i j k)
    (hcap : ∀ j k, (n_s : ℝ) * samplingProb gamma a b X_i j k ≤ 1)
    (I : Finset (Fin m × Fin n)) (hXtilde : Xtilde ∈ transportPolytope a b) :
    let pStar := inclusionProb n_s (samplingProb gamma a b X_i)
    let Chat := effectiveCost C lam pStar I
    matInner (C - Chat) Xtilde ≤
      diamBound a b * lam * Real.sqrt (I.card : ℝ) *
        Real.log (1 / ((1 - gamma) * minMarginWeight a b * (n_s : ℝ))) := by
  intro pStar Chat
  have hmn : 0 < m ∧ 0 < n := by by_contra hnot; simp [minMarginWeight_def, hnot] at hw
  let lb : ℝ := (1 - gamma) * minMarginWeight a b * (n_s : ℝ)
  have hns_pos : (0 : ℝ) < (n_s : ℝ) := Nat.cast_pos.2 hns
  have hlb_pos : 0 < lb := mul_pos (mul_pos (sub_pos.2 hg1) hw) hns_pos
  have hpStar_mem : ∀ j k, lb ≤ pStar j k ∧ pStar j k ≤ 1 := fun j k ↦ by
    have h1 := one_sub_gamma_mul_minMarginWeight_le_samplingProb (a := a) (b := b)
      hg0 hg1.le hmn.1 hmn.2 hX j k
    have hlow : lb ≤ (n_s : ℝ) * samplingProb gamma a b X_i j k := by
      have := mul_le_mul_of_nonneg_left h1 hns_pos.le; linarith
    have heq : pStar j k = (n_s : ℝ) * samplingProb gamma a b X_i j k := by
      dsimp only [pStar]; rw [inclusionProb_def, min_eq_right (hcap j k)]
    rw [heq]; exact ⟨hlow, hcap j k⟩
  have hlb_le_one : lb ≤ 1 :=
    (hpStar_mem ⟨0, hmn.1⟩ ⟨0, hmn.2⟩).1.trans (hpStar_mem ⟨0, hmn.1⟩ ⟨0, hmn.2⟩).2
  have hlog_inv_nn : 0 ≤ Real.log (1 / lb) := by
    rw [one_div, Real.log_inv, Left.nonneg_neg_iff]; exact Real.log_nonpos hlb_pos.le hlb_le_one
  have hcoef_nn : 0 ≤ lam * Real.sqrt (I.card : ℝ) * Real.log (1 / lb) :=
    mul_nonneg (mul_nonneg hlam.le (Real.sqrt_nonneg _)) hlog_inv_nn
  have hnorm_diff : matNorm (C - Chat) ≤ lam * Real.sqrt (I.card : ℝ) * Real.log (1 / lb) := by
    refine le_of_sq_le_sq ?_ hcoef_nn; rw [matNorm_sq]
    have hsupp : ∀ j k, (j, k) ∉ I → (Matrix.of (fun j' k' ↦ ((C - Chat) j' k') ^ 2)) j k = 0 :=
      fun j k hjk ↦ by simp [Chat, Matrix.sub_apply, effectiveCost_apply_of_notMem hjk]
    have hsum_I : ∑ j, ∑ k, ((C - Chat) j k) ^ 2 = ∑ q ∈ I, ((C - Chat) q.1 q.2) ^ 2 := by
      have h := (Matrix.sum_eq_sum_sum_of_support hsupp (fun _ ↦ (1 : ℝ))).symm
      simpa only [Matrix.of_apply, mul_one] using h
    rw [hsum_I]
    have hterm : ∀ q ∈ I, ((C - Chat) q.1 q.2) ^ 2 ≤ (lam * Real.log (1 / lb)) ^ 2 := fun q hq ↦ by
      obtain ⟨hl, hu⟩ := hpStar_mem q.1 q.2
      have hlog_le : -Real.log (pStar q.1 q.2) ≤ Real.log (1 / lb) := by
        rw [one_div, Real.log_inv, neg_le_neg_iff]; exact Real.log_le_log hlb_pos hl
      have hlog_nn : 0 ≤ -Real.log (pStar q.1 q.2) :=
        neg_nonneg.2 (Real.log_nonpos (lt_of_lt_of_le hlb_pos hl).le hu)
      have hcell : (C - Chat) q.1 q.2 = lam * (-Real.log (pStar q.1 q.2)) := by
        simp [Chat, Matrix.sub_apply, effectiveCost_apply_of_mem hq]
      rw [hcell]
      exact pow_le_pow_left₀ (mul_nonneg hlam.le hlog_nn)
        (mul_le_mul_of_nonneg_left hlog_le hlam.le) 2
    calc ∑ q ∈ I, ((C - Chat) q.1 q.2) ^ 2
        ≤ ∑ _q ∈ I, (lam * Real.log (1 / lb)) ^ 2 := Finset.sum_le_sum hterm
      _ = (I.card : ℝ) * (lam * Real.log (1 / lb)) ^ 2 := by simp
      _ = (lam * Real.sqrt (I.card : ℝ) * Real.log (1 / lb)) ^ 2 := by
          rw [mul_pow (lam * Real.sqrt (I.card : ℝ)), mul_pow lam (Real.sqrt (I.card : ℝ)),
            Real.sq_sqrt (Nat.cast_nonneg I.card)]; ring
  calc matInner (C - Chat) Xtilde
      ≤ matNorm (C - Chat) * matNorm Xtilde := matInner_le_matNorm_mul _ _
    _ ≤ (lam * Real.sqrt (I.card : ℝ) * Real.log (1 / lb)) * diamBound a b :=
        mul_le_mul hnorm_diff (matNorm_le_diamBound hXtilde) (matNorm_nonneg _) hcoef_nn
    _ = diamBound a b * lam * Real.sqrt (I.card : ℝ) * Real.log (1 / lb) := by ring

/-- Concrete `{0, 1}`-supported Bernoulli probability measure `(1 - p) δ₀ + p δ₁` on `ℝ`. -/
noncomputable def bernoulli01Measure (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac 1
theorem bernoulli01Measure_def (p : ℝ) : bernoulli01Measure p =
    ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac 1 := rfl

/-- When `p ∈ Set.Icc 0 1`, `bernoulli01Measure p` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_bernoulli01Measure {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (bernoulli01Measure p) where
  measure_univ := by simp [bernoulli01Measure_def, ← ENNReal.ofReal_add (sub_nonneg.2 hp.2) hp.1]

/-- Bochner integral of any function `f : ℝ → ℝ` against `bernoulli01Measure p` for `p ∈ [0, 1]`. -/
theorem integral_bernoulli01Measure {p : ℝ} (hp : p ∈ Set.Icc 0 1) (f : ℝ → ℝ) :
    ∫ b, f b ∂(bernoulli01Measure p) = (1 - p) * f 0 + p * f 1 := by
  have hi0 : Integrable f (ENNReal.ofReal (1 - p) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi1 : Integrable f (ENNReal.ofReal p • Measure.dirac 1) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [bernoulli01Measure_def, integral_add_measure hi0 hi1, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (sub_nonneg.2 hp.2), ENNReal.toReal_ofReal hp.1, smul_eq_mul, smul_eq_mul]

/-- Sampled index set `{q | 1 / 2 < x q}` extracted from a real-valued coordinate draw `x`. -/
noncomputable def sampledSupport (x : Fin m × Fin n → ℝ) : Finset (Fin m × Fin n) := by
  classical exact Finset.univ.filter fun q ↦ (1 / 2 : ℝ) < x q
theorem sampledSupport_def (x : Fin m × Fin n → ℝ) :
    sampledSupport x = (by classical exact Finset.univ.filter fun q ↦ (1 / 2 : ℝ) < x q) := rfl
@[simp, grind =] theorem mem_sampledSupport_iff {x : Fin m × Fin n → ℝ} {q : Fin m × Fin n} :
    q ∈ sampledSupport x ↔ (1 / 2 : ℝ) < x q := by classical simp [sampledSupport_def]

/-- Real cardinality of `sampledSupport x` expressed as a sum of `{0, 1}` threshold indicators. -/
theorem card_sampledSupport_eq_sum (x : Fin m × Fin n → ℝ) :
    ((sampledSupport x).card : ℝ) =
      ∑ q : Fin m × Fin n, (if (1 / 2 : ℝ) < x q then (1 : ℝ) else 0) := by
  classical
  rw [sampledSupport_def, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- **Sub-Gaussian Hoeffding tail bound on `|sampledSupport x|` for general product measures**:
if each `μ q` is a probability measure on `ℝ` with `∫ 1_{1/2 < ·} ∂(μ q) ≤ pStar q` and
`∑ q, pStar q ≤ n_s_real`, then for `0 < m`, `0 < n`, and `0 < iota`,
`(Measure.pi μ).real {x | n_s_real + iota * (m * n) ≤ |sampledSupport x|} ≤
  exp (-2 * iota^2 * (m * n))`. -/
theorem poissonSampleSet_card_tail_le_of_measure (hm : 0 < m) (hn : 0 < n)
    {iota n_s_real : ℝ} (hiota : 0 < iota) (pStar : Fin m × Fin n → ℝ)
    (hsum_p : ∑ q : Fin m × Fin n, pStar q ≤ n_s_real)
    (μ : Fin m × Fin n → Measure ℝ) [∀ q, IsProbabilityMeasure (μ q)]
    (hexp : ∀ q, (∫ b, (if (1 / 2 : ℝ) < b then (1 : ℝ) else 0) ∂(μ q)) ≤ pStar q) :
    (Measure.pi μ).real {x | n_s_real + iota * ((m : ℝ) * (n : ℝ)) ≤
        ((sampledSupport x).card : ℝ)} ≤
      Real.exp (-2 * iota ^ 2 * ((m : ℝ) * (n : ℝ))) := by
  classical
  let ind : ℝ → ℝ := fun b ↦ if (1 / 2 : ℝ) < b then 1 else 0
  have hind_meas : Measurable ind :=
    Measurable.ite measurableSet_Ioi measurable_const measurable_const
  let g : Fin m × Fin n → ℝ → ℝ := fun q b ↦ ind b - ∫ u, ind u ∂(μ q)
  let Y : Fin m × Fin n → (Fin m × Fin n → ℝ) → ℝ := fun q x ↦ g q (x q)
  have hindep : iIndepFun Y (Measure.pi μ) :=
    ProbabilityTheory.iIndepFun_pi fun q ↦ (hind_meas.sub_const _).aemeasurable
  have hc_eq : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by ext; simp; norm_num
  have hsubG : ∀ q ∈ (Finset.univ : Finset (Fin m × Fin n)),
      HasSubgaussianMGF (Y q) (1 / 4 : ℝ≥0) (Measure.pi μ) := fun q _ ↦ by
    have hIcc : ∀ᵐ b ∂(μ q), ind b ∈ Set.Icc (0 : ℝ) 1 := Filter.Eventually.of_forall fun b ↦ by
      dsimp only [ind]; split_ifs <;> constructor <;> norm_num
    have hbase : HasSubgaussianMGF (g q) (1 / 4 : ℝ≥0) (μ q) :=
      hc_eq ▸ ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hind_meas.aemeasurable hIcc
    change HasSubgaussianMGF ((g q) ∘ Function.eval q) (1 / 4 : ℝ≥0) (Measure.pi μ)
    refine HasSubgaussianMGF.of_map (measurable_pi_apply q).aemeasurable ?_
    rwa [(MeasureTheory.measurePreserving_eval μ q).map_eq]
  have hmn_pos : 0 < (m : ℝ) * (n : ℝ) := mul_pos (Nat.cast_pos.2 hm) (Nat.cast_pos.2 hn)
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep hsubG
    (mul_nonneg hiota.le hmn_pos.le : 0 ≤ iota * ((m : ℝ) * (n : ℝ)))
  have hset_sub : {x : Fin m × Fin n → ℝ |
      n_s_real + iota * ((m : ℝ) * (n : ℝ)) ≤ ((sampledSupport x).card : ℝ)} ⊆
      {x : Fin m × Fin n → ℝ | iota * ((m : ℝ) * (n : ℝ)) ≤ ∑ q, Y q x} := fun x hx ↦ by
    change n_s_real + iota * ((m : ℝ) * (n : ℝ)) ≤ ((sampledSupport x).card : ℝ) at hx
    change iota * ((m : ℝ) * (n : ℝ)) ≤ ∑ q : Fin m × Fin n, Y q x
    rw [card_sampledSupport_eq_sum] at hx
    change n_s_real + iota * ((m : ℝ) * (n : ℝ)) ≤ ∑ q : Fin m × Fin n, ind (x q) at hx
    have hmean_le := (Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) ↦ hexp q).trans hsum_p
    rw [show ∑ q : Fin m × Fin n, Y q x =
        (∑ q, ind (x q)) - ∑ q, ∫ u, ind u ∂(μ q) from Finset.sum_sub_distrib _ _]
    linarith
  refine (measureReal_mono hset_sub).trans (htail.trans_eq ?_)
  congr 1
  have hsum_c : (↑(∑ _q : Fin m × Fin n, (1 / 4 : ℝ≥0)) : ℝ) = ((m : ℝ) * (n : ℝ)) / 4 := by
    simp [div_eq_mul_inv, mul_assoc]
  rw [hsum_c]; field_simp [hmn_pos.ne']; ring

/-- **Hoeffding tail bound on `|sampledSupport x|` for concrete Poisson-Bernoulli draws**. -/
theorem poissonSampleSet_card_tail_le (hm : 0 < m) (hn : 0 < n)
    {iota n_s_real : ℝ} (hiota : 0 < iota) {pStar : Fin m × Fin n → ℝ}
    (hp : ∀ q, pStar q ∈ Set.Icc 0 1) (hsum_p : ∑ q : Fin m × Fin n, pStar q ≤ n_s_real) :
    (Measure.pi (fun q ↦ bernoulli01Measure (pStar q))).real
      {x | n_s_real + iota * ((m : ℝ) * (n : ℝ)) ≤ ((sampledSupport x).card : ℝ)} ≤
      Real.exp (-2 * iota ^ 2 * ((m : ℝ) * (n : ℝ))) := by
  let _inst : ∀ q, IsProbabilityMeasure (bernoulli01Measure (pStar q)) :=
    fun q ↦ isProbabilityMeasure_bernoulli01Measure (hp q)
  refine poissonSampleSet_card_tail_le_of_measure hm hn hiota pStar hsum_p
    (fun q ↦ bernoulli01Measure (pStar q)) fun q ↦ ?_
  rw [integral_bernoulli01Measure (hp q)]; norm_num
end EffectiveCostAndHoeffding

/-! ### Poisson kernel entry unbiasedness, variance, and interval-width bounds -/

section PoissonKernelMoments
variable {m n : ℕ}

/-- Centered importance-sampled kernel entry `(1_{1/2 < b} * Ψ_{jk} / p*_{jk}) - Ψ_{jk}`. -/
noncomputable def poissonKernelCenteredEntry (Ψ : Matrix (Fin m) (Fin n) ℝ)
    (pStar : Fin m → Fin n → ℝ) (q : Fin m × Fin n) (b : ℝ) : ℝ :=
  (if (1 / 2 : ℝ) < b then Ψ q.1 q.2 / pStar q.1 q.2 else 0) - Ψ q.1 q.2
theorem poissonKernelCenteredEntry_def (Ψ : Matrix (Fin m) (Fin n) ℝ)
    (pStar : Fin m → Fin n → ℝ) (q : Fin m × Fin n) (b : ℝ) :
    poissonKernelCenteredEntry Ψ pStar q b =
      (if (1 / 2 : ℝ) < b then Ψ q.1 q.2 / pStar q.1 q.2 else 0) - Ψ q.1 q.2 := rfl

/-- Entrywise identity `sampledKernel Ψ pStar (sampledSupport x) j k - Ψ j k =
poissonKernelCenteredEntry Ψ pStar (j, k) (x (j, k))`. -/
@[simp, grind =] theorem sampledKernel_sampledSupport_sub_apply (Ψ : Matrix (Fin m) (Fin n) ℝ)
    (pStar : Fin m → Fin n → ℝ) (x : Fin m × Fin n → ℝ) (j : Fin m) (k : Fin n) :
    sampledKernel Ψ pStar (sampledSupport x) j k - Ψ j k =
      poissonKernelCenteredEntry Ψ pStar (j, k) (x (j, k)) := by
  rw [poissonKernelCenteredEntry_def]
  by_cases h : (1 / 2 : ℝ) < x (j, k)
  · rw [sampledKernel_apply_of_mem (mem_sampledSupport_iff.2 h)]; simp only [h, ↓reduceIte]
  · rw [sampledKernel_apply_of_notMem (fun hm ↦ h (mem_sampledSupport_iff.1 hm))]
    simp only [h, ↓reduceIte]

/-- **Unbiasedness of importance-sampled kernel entries**: `𝔼[poissonKernelCenteredEntry] = 0`. -/
theorem integral_poissonKernelEntry_sub_eq_zero (Ψ : Matrix (Fin m) (Fin n) ℝ)
    {pStar : Fin m → Fin n → ℝ} {q : Fin m × Fin n} (hp : pStar q.1 q.2 ∈ Set.Ioc 0 1) :
    ∫ b, poissonKernelCenteredEntry Ψ pStar q b ∂(bernoulli01Measure (pStar q.1 q.2)) = 0 := by
  have h0 : ¬ ((1 / 2 : ℝ) < 0) := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  rw [integral_bernoulli01Measure ⟨hp.1.le, hp.2⟩]
  simp only [poissonKernelCenteredEntry_def, h0, h1, ↓reduceIte]; field_simp [hp.1.ne']; ring

/-- **Bounded entry range**: when `0 ≤ Ψ q.1 q.2` and `pStar q.1 q.2 ∈ Set.Ioc 0 1`, every value
lies in `Set.Icc (-Ψ q.1 q.2) (Ψ q.1 q.2 * (1 / pStar q.1 q.2 - 1))` of width `Ψ / pStar`. -/
theorem poissonKernelCenteredEntry_mem_Icc {Ψ : Matrix (Fin m) (Fin n) ℝ}
    {pStar : Fin m → Fin n → ℝ} {q : Fin m × Fin n}
    (hΨ : 0 ≤ Ψ q.1 q.2) (hp : pStar q.1 q.2 ∈ Set.Ioc 0 1) (b : ℝ) :
    poissonKernelCenteredEntry Ψ pStar q b ∈
      Set.Icc (-Ψ q.1 q.2) (Ψ q.1 q.2 * (1 / pStar q.1 q.2 - 1)) ∧
    Ψ q.1 q.2 * (1 / pStar q.1 q.2 - 1) - (-Ψ q.1 q.2) = Ψ q.1 q.2 / pStar q.1 q.2 := by
  have hge_self : Ψ q.1 q.2 ≤ Ψ q.1 q.2 / pStar q.1 q.2 := le_div_self hΨ hp.1 hp.2
  refine ⟨?_, by ring⟩
  rw [poissonKernelCenteredEntry_def, show Ψ q.1 q.2 * (1 / pStar q.1 q.2 - 1) =
    Ψ q.1 q.2 / pStar q.1 q.2 - Ψ q.1 q.2 by ring]
  by_cases hb : (1 / 2 : ℝ) < b
  · simp only [hb, ↓reduceIte, Set.mem_Icc]; exact ⟨by linarith [div_nonneg hΨ hp.1.le], le_rfl⟩
  · simp only [hb, ↓reduceIte, zero_sub, Set.mem_Icc]; exact ⟨le_rfl, by linarith⟩

/-- **Exact variance (second moment) of `poissonKernelCenteredEntry`**. -/
theorem integral_poissonKernelEntry_sub_sq (Ψ : Matrix (Fin m) (Fin n) ℝ)
    {pStar : Fin m → Fin n → ℝ} {q : Fin m × Fin n} (hp : pStar q.1 q.2 ∈ Set.Ioc 0 1) :
    ∫ b, (poissonKernelCenteredEntry Ψ pStar q b) ^ 2
        ∂(bernoulli01Measure (pStar q.1 q.2)) =
      (Ψ q.1 q.2) ^ 2 * (1 - pStar q.1 q.2) / pStar q.1 q.2 := by
  have h0 : ¬ ((1 / 2 : ℝ) < 0) := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  rw [integral_bernoulli01Measure ⟨hp.1.le, hp.2⟩]
  simp only [poissonKernelCenteredEntry_def, h0, h1, ↓reduceIte]; field_simp [hp.1.ne']; ring

/-- Upper bound `∫ (poissonKernelCenteredEntry)^2 ≤ (Ψ q.1 q.2)^2 / pStar q.1 q.2`. -/
theorem integral_poissonKernelEntry_sub_sq_le (Ψ : Matrix (Fin m) (Fin n) ℝ)
    {pStar : Fin m → Fin n → ℝ} {q : Fin m × Fin n} (hp : pStar q.1 q.2 ∈ Set.Ioc 0 1) :
    ∫ b, (poissonKernelCenteredEntry Ψ pStar q b) ^ 2
        ∂(bernoulli01Measure (pStar q.1 q.2)) ≤
      (Ψ q.1 q.2) ^ 2 / pStar q.1 q.2 := by
  rw [integral_poissonKernelEntry_sub_sq Ψ hp]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (Ψ q.1 q.2), hp.1]) hp.1.le

open scoped Matrix.Norms.L2Operator in
/-- **Normalized Gibbs-kernel variance and interval-width bounds** for `0 ≤ C q.1 q.2`. -/
theorem normalized_gibbsKernel_variance_and_width_le (hmn : 2 ≤ m + n)
    {lam c1 nu eps gamma w : ℝ} (hlam : 0 < lam) (hc1 : 0 < c1) (heps : 0 < eps)
    (hg1 : gamma < 1) (hw : 0 < w) {C : Matrix (Fin m) (Fin n) ℝ} {q : Fin m × Fin n}
    (hC_nn : 0 ≤ C q.1 q.2)
    (hnorm : ((m : ℝ) + (n : ℝ)) ^ nu / c1 ≤ ‖gibbsKernel C lam‖)
    {n_s : ℕ} {pStar : Fin m → Fin n → ℝ} (hp_mem : pStar q.1 q.2 ∈ Set.Ioc 0 1)
    (hp_lb : (1 - gamma) * w * (n_s : ℝ) ≤ pStar q.1 q.2)
    (hns : 8 * ((m : ℝ) + (n : ℝ)) ^ (1 - 2 * nu) * (Real.log ((m : ℝ) + (n : ℝ))) ^ 4 /
        ((1 - gamma) * w * (Real.log (1 + eps)) ^ 4) ≤ (n_s : ℝ)) :
    let Ψ := gibbsKernel C lam; let M : ℝ := (m : ℝ) + (n : ℝ)
    (∫ b, (poissonKernelCenteredEntry Ψ pStar q b / ‖Ψ‖) ^ 2
        ∂(bernoulli01Measure (pStar q.1 q.2)) ≤
      c1 ^ 2 * (Real.log (1 + eps)) ^ 4 / (8 * M * (Real.log M) ^ 4)) ∧
    ((Ψ q.1 q.2 / pStar q.1 q.2) / ‖Ψ‖ ≤
      c1 * (Real.log (1 + eps)) ^ 4 / (8 * M ^ (1 - nu) * (Real.log M) ^ 4)) := by
  intro Ψ M
  have hM_gt1 : 1 < M := by
    have h2 : (2 : ℝ) ≤ (m : ℝ) + (n : ℝ) := by exact_mod_cast hmn
    dsimp only [M]; linarith
  have hM_pos : 0 < M := by linarith
  have hlogM_pos : 0 < Real.log M := Real.log_pos hM_gt1
  have hlogEps_pos : 0 < Real.log (1 + eps) := Real.log_pos (by linarith)
  have hMnu_pos : 0 < M ^ nu := Real.rpow_pos_of_pos hM_pos nu
  have hΨ_norm_pos : 0 < ‖Ψ‖ := lt_of_lt_of_le (div_pos hMnu_pos hc1) hnorm
  have hΨ_le1 : gibbsKernel C lam q.1 q.2 ≤ 1 := by
    rw [gibbsKernel_apply]
    exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hC_nn) hlam.le)
  have hΨ_pos : 0 < gibbsKernel C lam q.1 q.2 := gibbsKernel_pos C lam q.1 q.2
  have hden_ns_pos : 0 < (1 - gamma) * w * (Real.log (1 + eps)) ^ 4 :=
    mul_pos (mul_pos (sub_pos.2 hg1) hw) (pow_pos hlogEps_pos 4)
  have hp_lower : 8 * M ^ (1 - 2 * nu) * (Real.log M) ^ 4 / (Real.log (1 + eps)) ^ 4 ≤
      pStar q.1 q.2 := by
    rw [div_le_iff₀ (pow_pos hlogEps_pos 4)]
    linarith [(div_le_iff₀ hden_ns_pos).1 hns,
      mul_le_mul_of_nonneg_right hp_lb (pow_pos hlogEps_pos 4).le]
  have hp_low_pos : 0 < 8 * M ^ (1 - 2 * nu) * (Real.log M) ^ 4 / (Real.log (1 + eps)) ^ 4 :=
    div_pos (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hM_pos _)) (pow_pos hlogM_pos 4))
      (pow_pos hlogEps_pos 4)
  constructor
  · have hpull : (fun b ↦ (poissonKernelCenteredEntry Ψ pStar q b / ‖Ψ‖) ^ 2) =
        fun b ↦ (1 / ‖Ψ‖ ^ 2) * (poissonKernelCenteredEntry Ψ pStar q b) ^ 2 := by ext b; ring
    rw [hpull, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (integral_poissonKernelEntry_sub_sq_le Ψ hp_mem)
      (by positivity : 0 ≤ 1 / ‖Ψ‖ ^ 2)).trans ?_
    have hdenom_le := mul_le_mul hp_lower (pow_le_pow_left₀ (div_pos hMnu_pos hc1).le hnorm 2)
      (sq_nonneg _) hp_mem.1.le
    have hlhs_eq : (1 / ‖Ψ‖ ^ 2) * ((gibbsKernel C lam q.1 q.2) ^ 2 / pStar q.1 q.2) ≤
        1 / (pStar q.1 q.2 * ‖Ψ‖ ^ 2) := by
      rw [show (1 / ‖Ψ‖ ^ 2) * ((gibbsKernel C lam q.1 q.2) ^ 2 / pStar q.1 q.2) =
          (gibbsKernel C lam q.1 q.2) ^ 2 / (pStar q.1 q.2 * ‖Ψ‖ ^ 2) by ring]
      exact div_le_div_of_nonneg_right (by nlinarith)
        (mul_pos hp_mem.1 (sq_pos_of_pos hΨ_norm_pos)).le
    refine hlhs_eq.trans ((one_div_le_one_div (mul_pos hp_mem.1 (sq_pos_of_pos hΨ_norm_pos))
      (mul_pos hp_low_pos (sq_pos_of_pos (div_pos hMnu_pos hc1)))).2 hdenom_le |>.trans_eq ?_)
    have hrpow_sq : (M ^ nu) ^ 2 = M ^ (2 * nu) := by
      rw [← Real.rpow_natCast (M ^ nu) 2, ← Real.rpow_mul hM_pos.le]; congr 1; ring
    have hrpow_prod : M ^ (1 - 2 * nu) * M ^ (2 * nu) = M := by
      rw [← Real.rpow_add hM_pos, show 1 - 2 * nu + 2 * nu = (1 : ℝ) by ring, Real.rpow_one]
    rw [div_pow, hrpow_sq]
    field_simp [hc1.ne', hlogEps_pos.ne', hlogM_pos.ne', hM_pos.ne',
      (Real.rpow_pos_of_pos hM_pos (1 - 2 * nu)).ne', (Real.rpow_pos_of_pos hM_pos (2 * nu)).ne']
    exact hrpow_prod.symm
  · dsimp only [Ψ]; rw [div_div]
    have hdenom_le := mul_le_mul hp_lower hnorm (div_pos hMnu_pos hc1).le hp_mem.1.le
    refine (div_le_div_of_nonneg_right hΨ_le1 (mul_pos hp_mem.1 hΨ_norm_pos).le).trans
      ((one_div_le_one_div (mul_pos hp_mem.1 hΨ_norm_pos)
        (mul_pos hp_low_pos (div_pos hMnu_pos hc1))).2 hdenom_le |>.trans_eq ?_)
    have hrpow_prod : M ^ (1 - 2 * nu) * M ^ nu = M ^ (1 - nu) := by
      rw [← Real.rpow_add hM_pos]; congr 1; ring
    field_simp [hc1.ne', hlogEps_pos.ne', hlogM_pos.ne', hMnu_pos.ne',
      (Real.rpow_pos_of_pos hM_pos (1 - 2 * nu)).ne', (Real.rpow_pos_of_pos hM_pos (1 - nu)).ne']
    exact hrpow_prod.symm
end PoissonKernelMoments

/-! ### Repaired dual perturbation bound `I₁` and high-degree dual attainment -/

section DualPerturbation
open scoped Matrix.Norms.L2Operator

/-- Spectral (`ℓ²` operator) norm of a real matrix is bounded by its Frobenius norm `matNorm`. -/
theorem l2_opNorm_le_matNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ‖A‖ ≤ matNorm A := by
  rw [Matrix.l2_opNorm_def]
  let T := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) (n := Fin n)).trans
    LinearMap.toContinuousLinearMap A
  refine ContinuousLinearMap.opNorm_le_bound T (matNorm_nonneg A) fun x ↦
    le_of_sq_le_sq ?_ (mul_nonneg (matNorm_nonneg A) (norm_nonneg x))
  have hnorm_Tx : ‖T x‖ ^ 2 = ∑ j : Fin m, (∑ k : Fin n, A j k * x.ofLp k) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [T, LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial, sq]
  have hnorm_x : ‖x‖ ^ 2 = ∑ k : Fin n, (x.ofLp k) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [sq]
  rw [hnorm_Tx, mul_pow, matNorm_sq, hnorm_x, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ ↦
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ A j k) (fun k ↦ x.ofLp k)

/-- Explicit exponential dual-scaling factor `‖exp(u / lam)‖₂ * ‖exp(v / lam)‖₂ * ‖Ψhat‖₂`
controlling the perturbation `|dualObj a b lam Ψ u v - dualObj a b lam Ψhat u v|`. -/
noncomputable def dualScalingFactor {m n : ℕ} (lam : ℝ)
    (Ψhat : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ j, (Real.exp (u j / lam)) ^ 2) *
    Real.sqrt (∑ k, (Real.exp (v k / lam)) ^ 2) * ‖Ψhat‖
theorem dualScalingFactor_def {m n : ℕ} (lam : ℝ)
    (Ψhat : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    dualScalingFactor lam Ψhat u v =
      Real.sqrt (∑ j, (Real.exp (u j / lam)) ^ 2) *
        Real.sqrt (∑ k, (Real.exp (v k / lam)) ^ 2) * ‖Ψhat‖ := rfl

/-- Nonnegativity of `dualScalingFactor`. -/
theorem dualScalingFactor_nonneg {m n : ℕ} (lam : ℝ)
    (Ψhat : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    0 ≤ dualScalingFactor lam Ψhat u v :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _)

/-- **Repaired dual objective perturbation bound**: when `0 < lam`, `‖Ψhat - Ψ‖ < ‖Ψ‖`, and
`dualScalingFactor lam Ψhat u v ≤ c2_hat`,
`|dualObj a b lam Ψ u v - dualObj a b lam Ψhat u v| ≤
  c2_hat * lam * (‖Ψhat - Ψ‖ / (‖Ψ‖ - ‖Ψhat - Ψ‖))`. -/
theorem abs_dualObj_sub_le_of_dualScalingFactor {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ)
    {lam c2_hat : ℝ} (hlam : 0 < lam) {Ψ Ψhat : Matrix (Fin m) (Fin n) ℝ}
    (herr : ‖Ψhat - Ψ‖ < ‖Ψ‖) {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hscale : dualScalingFactor lam Ψhat u v ≤ c2_hat) :
    |dualObj a b lam Ψ u v - dualObj a b lam Ψhat u v| ≤
      c2_hat * lam * (‖Ψhat - Ψ‖ / (‖Ψ‖ - ‖Ψhat - Ψ‖)) := by
  let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun j ↦ Real.exp (u j / lam))
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun k ↦ Real.exp (v k / lam))
  let z : EuclideanSpace ℝ (Fin m) := (EuclideanSpace.equiv (Fin m) ℝ).symm ((Ψ - Ψhat) *ᵥ y.ofLp)
  have hx_norm : ‖x‖ = Real.sqrt (∑ j, (Real.exp (u j / lam)) ^ 2) := by
    refine ((Real.sqrt_eq_iff_eq_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (norm_nonneg x)).2 ?_).symm
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [x, sq]
  have hy_norm : ‖y‖ = Real.sqrt (∑ k, (Real.exp (v k / lam)) ^ 2) := by
    refine ((Real.sqrt_eq_iff_eq_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (norm_nonneg y)).2 ?_).symm
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [y, sq]
  have hdiff_eq : dualObj a b lam Ψ u v - dualObj a b lam Ψhat u v = lam * ⟪x, z⟫_ℝ := by
    rw [dualObj_def, dualObj_def]
    have hcancel : ∀ s₁ s₂ la lb : ℝ, (lam * s₁ - la - lb) - (lam * s₂ - la - lb) =
        lam * (s₁ - s₂) := fun _ _ _ _ ↦ by ring
    rw [hcancel, ← Finset.sum_sub_distrib]; congr 1; rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    simp only [x, z, PiLp.coe_symm_continuousLinearEquiv, Matrix.mulVec, dotProduct,
      Matrix.sub_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [y]; ring
  have hz_le : ‖z‖ ≤ ‖Ψhat - Ψ‖ * ‖y‖ := by
    have h1 := Matrix.l2_opNorm_mulVec (Ψ - Ψhat) y; rwa [norm_sub_rev Ψ Ψhat] at h1
  have hbilin : |⟪x, z⟫_ℝ| ≤ ‖x‖ * ‖y‖ * ‖Ψhat - Ψ‖ :=
    calc |⟪x, z⟫_ℝ| ≤ ‖x‖ * ‖z‖ := abs_real_inner_le_norm x z
      _ ≤ ‖x‖ * (‖Ψhat - Ψ‖ * ‖y‖) := mul_le_mul_of_nonneg_left hz_le (norm_nonneg x)
      _ = ‖x‖ * ‖y‖ * ‖Ψhat - Ψ‖ := by ring
  have hgap_pos : 0 < ‖Ψ‖ - ‖Ψhat - Ψ‖ := sub_pos.2 herr
  have h1_le : 1 ≤ ‖Ψhat‖ / (‖Ψ‖ - ‖Ψhat - Ψ‖) := by
    refine (one_le_div hgap_pos).2 ?_; have htri := norm_add_le Ψhat (Ψ - Ψhat)
    rw [add_sub_cancel, norm_sub_rev Ψ Ψhat] at htri; linarith
  rw [hdiff_eq, abs_mul, abs_of_pos hlam]
  calc lam * |⟪x, z⟫_ℝ|
      ≤ lam * (‖x‖ * ‖y‖ * ‖Ψhat - Ψ‖) := mul_le_mul_of_nonneg_left hbilin hlam.le
    _ ≤ lam * ((‖x‖ * ‖y‖ * ‖Ψhat - Ψ‖) * (‖Ψhat‖ / (‖Ψ‖ - ‖Ψhat - Ψ‖))) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) h1_le) hlam.le
    _ = dualScalingFactor lam Ψhat u v * lam * (‖Ψhat - Ψ‖ / (‖Ψ‖ - ‖Ψhat - Ψ‖)) := by
        rw [dualScalingFactor_def, ← hx_norm, ← hy_norm]; ring
    _ ≤ c2_hat * lam * (‖Ψhat - Ψ‖ / (‖Ψ‖ - ‖Ψhat - Ψ‖)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hscale hlam.le)
          (div_nonneg (norm_nonneg _) hgap_pos.le)

/-- **Repaired S-ERALM subproblem perturbation `I₁` bound**: under unit-mass nonnegative marginals
`a, b`, `0 < lam`, `0 < pStar j k` on `I`, dual minimizer `(uStar, vStar)` of `dualObj a b lam Ψhat`
with `dualScalingFactor ≤ c2_hat`, and `‖Ψhat - Ψ‖ < ‖Ψ‖`,
`matInner Chat Xtilde - matInner C Xbar ≤
  c2_hat * lam * (‖Ψhat - Ψ‖ / (‖Ψ‖ - ‖Ψhat - Ψ‖)) - 2 * lam * negEntropy (outerProd a b)`. -/
theorem seralm_subproblem_error_I1_le {m n : ℕ} {a : Fin m → ℝ} {b : Fin n → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ k, 0 ≤ b k) (ha1 : ∑ j, a j = 1) (hb1 : ∑ k, b k = 1)
    {lam c2_hat : ℝ} (hlam : 0 < lam) (C : Matrix (Fin m) (Fin n) ℝ)
    {pStar : Fin m → Fin n → ℝ} {I : Finset (Fin m × Fin n)}
    (hpStar : ∀ j k, (j, k) ∈ I → 0 < pStar j k) {Xtilde Xbar : Matrix (Fin m) (Fin n) ℝ}
    (hXtilde_mem : Xtilde ∈ Matrix.sparseTransportPolytope I a b)
    (hXtilde_min : IsMinOn (fun T ↦ matInner (effectiveCost C lam pStar I) T + lam * negEntropy T)
      (Matrix.sparseTransportPolytope I a b) Xtilde)
    (hXbar_mem : Xbar ∈ transportPolytope a b)
    (hXbar_min : IsMinOn (matInner C) (transportPolytope a b) Xbar)
    {uStar : Fin m → ℝ} {vStar : Fin n → ℝ}
    (hdual_min : IsMinOn
      (Function.uncurry (dualObj a b lam (sampledKernel (gibbsKernel C lam) pStar I)))
      Set.univ (uStar, vStar))
    (herr : ‖sampledKernel (gibbsKernel C lam) pStar I - gibbsKernel C lam‖ < ‖gibbsKernel C lam‖)
    (hscale : dualScalingFactor lam (sampledKernel (gibbsKernel C lam) pStar I) uStar vStar ≤
      c2_hat) :
    let Ψ := gibbsKernel C lam; let Ψhat := sampledKernel Ψ pStar I
    let Chat := effectiveCost C lam pStar I
    matInner Chat Xtilde - matInner C Xbar ≤
      c2_hat * lam * (‖Ψhat - Ψ‖ / (‖Ψ‖ - ‖Ψhat - Ψ‖)) -
        2 * lam * negEntropy (outerProd a b) := by
  intro Ψ Ψhat Chat
  have hΨhat_eq := sampledKernel_eq_sparseGibbsKernel_effectiveCost C hlam.ne' pStar I hpStar
  have hΨ_eq : Ψ = Matrix.sparseGibbsKernel Finset.univ lam C :=
    gibbsKernel_eq_sparseGibbsKernel C _
  have hdual_min' : IsMinOn (Function.uncurry (dualObj a b lam
      (Matrix.sparseGibbsKernel I lam Chat))) Set.univ (uStar, vStar) := by rwa [← hΨhat_eq]
  obtain ⟨_, hgap_hat, _, huniq_hat⟩ :=
    primalScaling_mem_and_isMinOn_of_isMinOn hlam Chat hdual_min'
  have hprimal_hat : matInner Chat Xtilde + lam * negEntropy Xtilde =
      -dualObj a b lam Ψhat uStar vStar := by
    rw [huniq_hat Xtilde hXtilde_mem hXtilde_min, hgap_hat]; dsimp only [Ψhat, Ψ]; rw [hΨhat_eq]
  have hne_full : (Matrix.sparseTransportPolytope Finset.univ a b).Nonempty := by
    rw [sparseTransportPolytope_univ_eq]; exact nonempty_transportPolytope ha hb ha1 hb1
  let Xbreve := Matrix.sparseEntropicOpt Finset.univ lam a b C
  have hXbreve_sp : Xbreve ∈ Matrix.sparseTransportPolytope Finset.univ a b :=
    Matrix.sparseEntropicOpt_mem hlam hne_full C
  have hXbreve_mem : Xbreve ∈ transportPolytope a b :=
    mem_transportPolytope_iff_mem_sparse.2 hXbreve_sp
  have hXbreve_min :=
    (eq_sparseEntropicOpt_iff_isMinOn_negEntropy hlam hne_full C hXbreve_sp).1 rfl
  have hXbar_sp : Xbar ∈ Matrix.sparseTransportPolytope Finset.univ a b := by
    rwa [sparseTransportPolytope_univ_eq]
  have hXbar_min_sp :
      IsMinOn (matInner C) (Matrix.sparseTransportPolytope Finset.univ a b) Xbar := by
    rwa [sparseTransportPolytope_univ_eq]
  have hent_bar :=
    (entropy_error_bounds hlam ha hb ha1 hb1 C hXbar_sp hXbar_min_sp hXbreve_sp hXbreve_min).2
  rw [matInner_sub_right] at hent_bar
  have hweak_full : -dualObj a b lam Ψ uStar vStar ≤ matInner C Xbreve + lam * negEntropy Xbreve :=
    hΨ_eq ▸ neg_dualObj_le_primal hlam C uStar vStar hXbreve_sp
  have hent_breve := negEntropy_nonpos ha1 hXbreve_mem
  have hent_tilde := negEntropy_outerProd_le ha hb ha1 hb1
    (sparseTransportPolytope_subset_transportPolytope I a b hXtilde_mem)
  have hdual_le :=
    (le_abs_self _).trans (abs_dualObj_sub_le_of_dualScalingFactor a b hlam herr hscale)
  have hent_diff : lam * (negEntropy Xbreve - negEntropy Xtilde) ≤
      -lam * negEntropy (outerProd a b) := by nlinarith
  linarith

/-- **Strict-support feasibility on high-degree bipartite graphs** (`1 ≤ K`, `K < 2 * deg`). -/
theorem hasStrictSupportFeasible_of_high_degree {K deg : ℕ} (hK : 1 ≤ K) (hdeg : K < 2 * deg)
    {I : Finset (Fin K × Fin K)}
    (hrow : ∀ j : Fin K, deg ≤ (Finset.univ.filter fun k : Fin K ↦ (j, k) ∈ I).card)
    (hcol : ∀ k : Fin K, deg ≤ (Finset.univ.filter fun j : Fin K ↦ (j, k) ∈ I).card) :
    Matrix.HasStrictSupportFeasible I (fun _ ↦ (1 : ℝ) / K) (fun _ ↦ (1 : ℝ) / K) := by
  classical
  let t : Fin K → Finset (Fin K) := fun j ↦ Finset.univ.filter fun k ↦ (j, k) ∈ I
  have hpinned : ∀ p ∈ I, ∃ σ : Equiv.Perm (Fin K), σ p.1 = p.2 ∧ ∀ j, (j, σ j) ∈ I := by
    intro ⟨j₀, k₀⟩ hp
    have hhall : ∀ S : Finset (Fin K), j₀ ∉ S → S.card ≤ ((S.biUnion t).erase k₀).card := by
      intro S hj₀
      rcases S.eq_empty_or_nonempty with rfl | ⟨j₁, hj₁⟩
      · exact Nat.zero_le _
      · by_cases hSdeg : S.card < deg
        · have hc := (hrow j₁).trans (Finset.card_le_card (Finset.subset_biUnion_of_mem t hj₁))
          have herase := Finset.pred_card_le_card_erase (s := S.biUnion t) (a := k₀); omega
        · push Not at hSdeg
          have huniv : S.biUnion t = Finset.univ := by
            ext k; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
            let Ck := Finset.univ.filter fun j : Fin K ↦ (j, k) ∈ I
            have hCk : deg ≤ Ck.card := hcol k
            have hu_le : (S ∪ Ck).card ≤ K := by simpa using Finset.card_le_univ (S ∪ Ck)
            have hiu := Finset.card_union_add_card_inter S Ck
            obtain ⟨j, hj⟩ := Finset.card_pos.1 (by omega : 0 < (S ∩ Ck).card)
            exact ⟨j, (Finset.mem_inter.1 hj).1, Finset.mem_filter.2
              ⟨Finset.mem_univ k, (Finset.mem_filter.1 (Finset.mem_inter.1 hj).2).2⟩⟩
          have hS_le : S.card ≤ K - 1 := by
            simpa [Finset.card_erase_of_mem (Finset.mem_univ j₀)] using
              Finset.card_le_card (show S ⊆ Finset.univ.erase j₀ from fun j hj ↦
                Finset.mem_erase.2 ⟨ne_of_mem_of_not_mem hj hj₀, Finset.mem_univ j⟩)
          rw [huniv, Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ,
            Fintype.card_fin]; exact hS_le
    obtain ⟨σ, hσ0, hσ⟩ := (Equiv.Perm.exists_apply_eq_of_hall_iff t j₀ k₀).1
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ k₀, hp⟩, hhall⟩
    exact ⟨σ, hσ0, fun j ↦ (Finset.mem_filter.1 (hσ j)).2⟩
  obtain ⟨k₀, hk₀⟩ := Finset.card_pos.1
    (lt_of_lt_of_le Nat.zero_lt_one ((by omega : 1 ≤ deg).trans (hrow ⟨0, hK⟩)))
  have hI_ne : I.Nonempty := ⟨(⟨0, hK⟩, k₀), (Finset.mem_filter.1 hk₀).2⟩
  let σOf : ∀ p ∈ I, Equiv.Perm (Fin K) := fun p hp ↦ (hpinned p hp).choose
  let P_perm : Equiv.Perm (Fin K) → Matrix (Fin K) (Fin K) ℝ :=
    fun σ ↦ Matrix.of fun j k ↦ if σ j = k then (1 : ℝ) / K else 0
  have hP_mem : ∀ p (hp : p ∈ I), P_perm (σOf p hp) ∈
      Matrix.sparseTransportPolytope I (fun _ ↦ (1 : ℝ) / K) (fun _ ↦ (1 : ℝ) / K) := fun p hp ↦ by
    refine ⟨fun j k ↦ by dsimp only [P_perm, Matrix.of_apply]; split_ifs <;> positivity,
      (Matrix.hasMarginals_def _ _ _).2 ⟨fun j ↦ by simp [P_perm], fun k ↦ ?_⟩, fun j k hjk ↦ ?_⟩
    · rw [Finset.sum_congr rfl fun j _ ↦ show P_perm (σOf p hp) j k =
          if j = (σOf p hp).symm k then (1 : ℝ) / K else 0 by
        by_cases hj : j = (σOf p hp).symm k
        · subst hj; simp [P_perm]
        · simp [P_perm, hj, show σOf p hp j ≠ k from fun h ↦ hj ((σOf p hp).eq_symm_apply.2 h)]]
      simp
    · dsimp only [P_perm, Matrix.of_apply]; split_ifs with heq
      · exact absurd (heq ▸ (hpinned p hp).choose_spec.2 j) hjk
      · rfl
  let Q : Matrix (Fin K) (Fin K) ℝ := (1 / (I.card : ℝ)) • ∑ p ∈ I.attach, P_perm (σOf p.1 p.2)
  have hcard_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.2 hI_ne.card_pos
  have hsum_w : ∑ _p ∈ I.attach, (1 / (I.card : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_one_div_cancel hcard_pos.ne']
  have hQ_mem :
      Q ∈ Matrix.sparseTransportPolytope I (fun _ ↦ (1 : ℝ) / K) (fun _ ↦ (1 : ℝ) / K) := by
    simpa only [Q, Finset.smul_sum] using
      ((Matrix.convex_sparseTransportPolytope I (fun _ ↦ (1 : ℝ) / K)
        (fun _ ↦ (1 : ℝ) / K)).sum_mem (fun _ _ ↦ by positivity) hsum_w
        (fun p _ ↦ hP_mem p.1 p.2))
  refine Matrix.hasStrictSupportFeasible_iff.2 ⟨Q, hQ_mem, fun q hq ↦ ?_⟩
  have hsingle := Finset.single_le_sum (f := fun p ↦ P_perm (σOf p.1 p.2) q.1 q.2)
    (fun _ _ ↦ by dsimp only [P_perm, Matrix.of_apply]; split_ifs <;> positivity)
    (Finset.mem_attach I ⟨q, hq⟩)
  have hq_pos : 0 < P_perm (σOf q hq) q.1 q.2 := by
    simp [P_perm, σOf, (hpinned q hq).choose_spec.1,
      Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hK)]
  rw [show Q q.1 q.2 = (1 / (I.card : ℝ)) * ∑ p ∈ I.attach, P_perm (σOf p.1 p.2) q.1 q.2 by
    simp [Q, Matrix.sum_apply]]
  exact mul_pos (one_div_pos.2 hcard_pos) (lt_of_lt_of_le hq_pos hsingle)

/-- **Dual attainment and dimension-free `dualScalingFactor` bound on high-degree supports**:
on `Fin K × Fin K` (`1 ≤ K`) with uniform marginals `a = b = fun _ ↦ 1 / K`, if every row and
column has degree at least `deg` in `I` with `5 * K < 8 * deg`, `gibbsKernel C lam j k ∈ [ψ_min, 1]`
(`0 < ψ_min`), and `pStar j k ∈ [p_min, p_max]` (`0 < p_min`), then `dualObj a b lam Ψhat` attains a
global minimum `(uStar, vStar)`, and every global minimizer `(u, v)` satisfies
`dualScalingFactor lam Ψhat u v ≤ 4 * (p_max / p_min) ^ 2 / ψ_min ^ 2`. -/
theorem exists_dualMin_and_dualScalingFactor_le_of_high_degree {K deg : ℕ}
    (hK : 1 ≤ K) (hdeg : 5 * K < 8 * deg) {I : Finset (Fin K × Fin K)}
    (hrow : ∀ j : Fin K, deg ≤ (Finset.univ.filter fun k : Fin K ↦ (j, k) ∈ I).card)
    (hcol : ∀ k : Fin K, deg ≤ (Finset.univ.filter fun j : Fin K ↦ (j, k) ∈ I).card)
    {lam ψ_min p_min p_max : ℝ} (hlam : 0 < lam) (hψ_min : 0 < ψ_min) (hp_min : 0 < p_min)
    {C : Matrix (Fin K) (Fin K) ℝ} (hΨ : ∀ j k, gibbsKernel C lam j k ∈ Set.Icc ψ_min 1)
    {pStar : Fin K → Fin K → ℝ} (hpStar : ∀ j k, pStar j k ∈ Set.Icc p_min p_max) :
    let a : Fin K → ℝ := fun _ ↦ (1 : ℝ) / K; let b : Fin K → ℝ := fun _ ↦ (1 : ℝ) / K
    let Ψhat := sampledKernel (gibbsKernel C lam) pStar I
    (∃ uStar vStar, IsMinOn (Function.uncurry (dualObj a b lam Ψhat)) Set.univ (uStar, vStar)) ∧
    (∀ u v, IsMinOn (Function.uncurry (dualObj a b lam Ψhat)) Set.univ (u, v) →
      dualScalingFactor lam Ψhat u v ≤ 4 * (p_max / p_min) ^ 2 / ψ_min ^ 2) := by
  classical
  intro a b Ψhat
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hK)
  have ha1 : ∑ _j : Fin K, a _j = 1 := by simp [a, mul_inv_cancel₀ hK_pos.ne']
  have hstrict := hasStrictSupportFeasible_of_high_degree hK (by omega : K < 2 * deg) hrow hcol
  obtain ⟨k₀, hk₀⟩ := Finset.card_pos.1
    (lt_of_lt_of_le Nat.zero_lt_one ((by omega : 1 ≤ deg).trans (hrow ⟨0, hK⟩)))
  have hI_ne : I.Nonempty := ⟨(⟨0, hK⟩, k₀), (Finset.mem_filter.1 hk₀).2⟩
  let Chat := effectiveCost C lam pStar I
  have hΨhat_eq : Ψhat = Matrix.sparseGibbsKernel I lam Chat :=
    sampledKernel_eq_sparseGibbsKernel_effectiveCost C hlam.ne' pStar I
      fun j k _ ↦ lt_of_lt_of_le hp_min (hpStar j k).1
  have hexists_dual : ∃ uStar vStar,
      IsMinOn (Function.uncurry (dualObj a b lam Ψhat)) Set.univ (uStar, vStar) := by
    obtain ⟨u₀, v₀, hmin₀⟩ :=
      (Matrix.exists_isMinOn_sparseEntropicDual_iff hI_ne hlam ha1 Chat).2 hstrict
    have hP_mem := Matrix.sparseGibbsCoupling_mem_of_isMinOn hI_ne hlam.ne' Chat hmin₀
    have hgap₀ :=
      (Matrix.sparseEntropicObj_add_sparseEntropicDual_eq_zero_iff hlam ha1 Chat u₀ v₀ hP_mem).2 rfl
    let c : ℝ := lam * Real.log (∑ p ∈ I, Real.exp ((-Chat p.1 p.2 + u₀ p.1 + v₀ p.2) / lam))
    refine ⟨fun j ↦ u₀ j - c, v₀, isMinOn_iff.2 fun ⟨u', v'⟩ _ ↦ ?_⟩
    simp only [Function.uncurry_apply_pair]
    rw [hΨhat_eq, dualObj_shift_eq_sparseEntropicDual hI_ne b ha1 hlam Chat u₀ v₀]
    linarith [neg_dualObj_le_primal hlam Chat u' v' hP_mem,
      matInner_add_mul_negEntropy_eq_sparseEntropicObj ha1 hP_mem Chat lam]
  refine ⟨hexists_dual, fun u v hmin ↦ ?_⟩
  let r : Fin K → ℝ := fun j ↦ Real.exp (u j / lam)
  let s : Fin K → ℝ := fun k ↦ Real.exp (v k / lam)
  let T := primalScaling lam Ψhat u v
  obtain ⟨hT_row, hT_col⟩ :=
    (Matrix.hasMarginals_def T a b).1 (primalScaling_hasMarginals_of_isMinOn hlam.ne' _ hmin)
  have hΨhat_nn : ∀ j k, 0 ≤ sampledKernel (gibbsKernel C lam) pStar I j k := fun j k ↦ by
    by_cases hjk : (j, k) ∈ I
    · rw [sampledKernel_apply_of_mem hjk]
      exact div_nonneg (gibbsKernel_pos C lam j k).le (lt_of_lt_of_le hp_min (hpStar j k).1).le
    · rw [sampledKernel_apply_of_notMem hjk]
  have hT_nn : ∀ j k, 0 ≤ T j k := primalScaling_nonneg lam hΨhat_nn u v
  have hp_max_pos : 0 < p_max := lt_of_lt_of_le hp_min
    ((hpStar ⟨0, hK⟩ ⟨0, hK⟩).1.trans (hpStar ⟨0, hK⟩ ⟨0, hK⟩).2)
  have huniv_ne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  obtain ⟨j_max, _, hj_max⟩ := Finset.exists_max_image Finset.univ r huniv_ne
  obtain ⟨k_max, _, hk_max⟩ := Finset.exists_max_image Finset.univ s huniv_ne
  let A_set := Finset.univ.filter fun j : Fin K ↦ (j, k_max) ∈ I
  let C_set := Finset.univ.filter fun k : Fin K ↦ (j_max, k) ∈ I
  have hΨ_ge_on_I : ∀ j k, (j, k) ∈ I →
      ψ_min / p_max ≤ sampledKernel (gibbsKernel C lam) pStar I j k := fun j k hmem ↦ by
    rw [sampledKernel_apply_of_mem hmem]
    exact div_le_div₀ (gibbsKernel_pos C lam j k).le (hΨ j k).1
      (lt_of_lt_of_le hp_min (hpStar j k).1) (hpStar j k).2
  have hscale_div : ∀ x : ℝ, (ψ_min / p_max) * x ≤ 1 / (K : ℝ) → x ≤ p_max / ((K : ℝ) * ψ_min) :=
    fun x hx ↦ by
      have h1 := mul_le_mul_of_nonneg_left hx hp_max_pos.le
      rw [← mul_assoc, mul_div_cancel₀ _ hp_max_pos.ne', mul_one_div] at h1
      rw [le_div_iff₀ (mul_pos hK_pos hψ_min)]; have := (le_div_iff₀ hK_pos).1 h1; nlinarith
  have hcol_kmax : s k_max * (∑ j ∈ A_set, r j) ≤ p_max / ((K : ℝ) * ψ_min) := by
    refine hscale_div _ ?_
    have hcol_eq : ∑ j : Fin K, T j k_max = 1 / (K : ℝ) := hT_col k_max
    rw [← hcol_eq, Finset.mul_sum, Finset.mul_sum]
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ hT_nn j k_max)
    calc (ψ_min / p_max) * (s k_max * r j) = r j * (ψ_min / p_max) * s k_max := by ring
      _ ≤ r j * sampledKernel (gibbsKernel C lam) pStar I j k_max * s k_max :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (hΨ_ge_on_I j k_max (Finset.mem_filter.1 hj).2) (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = T j k_max := (primalScaling_apply lam Ψhat u v j k_max).symm
  have hrow_jmax : r j_max * (∑ k ∈ C_set, s k) ≤ p_max / ((K : ℝ) * ψ_min) := by
    refine hscale_div _ ?_
    have hrow_eq : ∑ k : Fin K, T j_max k = 1 / (K : ℝ) := hT_row j_max
    rw [← hrow_eq, Finset.mul_sum, Finset.mul_sum]
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ hT_nn j_max k)
    calc (ψ_min / p_max) * (r j_max * s k) = r j_max * (ψ_min / p_max) * s k := by ring
      _ ≤ r j_max * sampledKernel (gibbsKernel C lam) pStar I j_max k * s k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (hΨ_ge_on_I j_max k (Finset.mem_filter.1 hk).2) (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = T j_max k := (primalScaling_apply lam Ψhat u v j_max k).symm
  have hΨhat_le : ∀ j k, sampledKernel (gibbsKernel C lam) pStar I j k ≤ 1 / p_min := fun j k ↦ by
    by_cases hjk : (j, k) ∈ I
    · rw [sampledKernel_apply_of_mem hjk]
      exact div_le_div₀ zero_le_one (hΨ j k).2 hp_min (hpStar j k).1
    · rw [sampledKernel_apply_of_notMem hjk]; positivity
  have hmass_AC : (1 : ℝ) / 4 ≤ ∑ j ∈ A_set, ∑ k ∈ C_set, T j k := by
    have hcompl_le : ∑ j ∈ A_set, ∑ k ∈ C_setᶜ, T j k ≤ (C_setᶜ.card : ℝ) / (K : ℝ) :=
      calc ∑ j ∈ A_set, ∑ k ∈ C_setᶜ, T j k
          ≤ ∑ j : Fin K, ∑ k ∈ C_setᶜ, T j k := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _) fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hT_nn _ _
        _ = ∑ k ∈ C_setᶜ, ∑ j : Fin K, T j k := Finset.sum_comm
        _ = ∑ _k ∈ C_setᶜ, (1 / (K : ℝ)) := Finset.sum_congr rfl fun k _ ↦ hT_col k
        _ = (C_setᶜ.card : ℝ) / (K : ℝ) := by simp [div_eq_mul_inv]
    have hsum_A : (∑ j ∈ A_set, ∑ k ∈ C_set, T j k) + ∑ j ∈ A_set, ∑ k ∈ C_setᶜ, T j k =
        (A_set.card : ℝ) / (K : ℝ) := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.sum_add_sum_compl, hT_row j]]; simp [a, div_eq_mul_inv]
    have hcr : (C_set.card : ℝ) + (C_setᶜ.card : ℝ) = (K : ℝ) := by
      exact_mod_cast (by simp : C_set.card + C_setᶜ.card = K)
    have hA_ge : (deg : ℝ) ≤ (A_set.card : ℝ) := by exact_mod_cast hcol k_max
    have hC_ge : (deg : ℝ) ≤ (C_set.card : ℝ) := by exact_mod_cast hrow j_max
    have hdeg_real : 5 * (K : ℝ) < 8 * (deg : ℝ) := by exact_mod_cast hdeg
    have hquarter : (1 : ℝ) / 4 ≤ ((A_set.card : ℝ) - (C_setᶜ.card : ℝ)) / (K : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hK_pos]; linarith
    linarith [sub_div (A_set.card : ℝ) (C_setᶜ.card : ℝ) (K : ℝ)]
  have hprod_AC : p_min / 4 ≤ (∑ j ∈ A_set, r j) * (∑ k ∈ C_set, s k) := by
    have hupper : ∑ j ∈ A_set, ∑ k ∈ C_set, T j k ≤
        (1 / p_min) * ((∑ j ∈ A_set, r j) * (∑ k ∈ C_set, s k)) := by
      rw [Finset.sum_mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      calc T j k = r j * sampledKernel (gibbsKernel C lam) pStar I j k * s k :=
            primalScaling_apply lam Ψhat u v j k
        _ ≤ r j * (1 / p_min) * s k := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hΨhat_le j k) (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = (1 / p_min) * (r j * s k) := by ring
    have h1 := mul_le_mul_of_nonneg_left (hmass_AC.trans hupper) hp_min.le
    rw [← mul_assoc, mul_one_div_cancel hp_min.ne', one_mul] at h1; linarith
  have hprod_rs_max : r j_max * s k_max ≤ 4 * p_max ^ 2 / (p_min * (K : ℝ) ^ 2 * ψ_min ^ 2) := by
    have hcomb : (r j_max * s k_max) * (p_min / 4) ≤
        (p_max / ((K : ℝ) * ψ_min)) * (p_max / ((K : ℝ) * ψ_min)) :=
      calc (r j_max * s k_max) * (p_min / 4)
          ≤ (r j_max * s k_max) * ((∑ j ∈ A_set, r j) * (∑ k ∈ C_set, s k)) :=
            mul_le_mul_of_nonneg_left hprod_AC (by positivity)
        _ = (r j_max * (∑ k ∈ C_set, s k)) * (s k_max * (∑ j ∈ A_set, r j)) := by ring
        _ ≤ (p_max / ((K : ℝ) * ψ_min)) * (p_max / ((K : ℝ) * ψ_min)) :=
            mul_le_mul hrow_jmax hcol_kmax
              (mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le))
              (by positivity)
    rw [le_div_iff₀ (by positivity)]
    have h2 : (r j_max * s k_max) * (p_min / 4) * ((K : ℝ) ^ 2 * ψ_min ^ 2) ≤ p_max ^ 2 :=
      calc (r j_max * s k_max) * (p_min / 4) * ((K : ℝ) ^ 2 * ψ_min ^ 2)
          ≤ (p_max / ((K : ℝ) * ψ_min)) * (p_max / ((K : ℝ) * ψ_min)) *
              ((K : ℝ) ^ 2 * ψ_min ^ 2) := mul_le_mul_of_nonneg_right hcomb (by positivity)
        _ = p_max ^ 2 := by field_simp [hK_pos.ne', hψ_min.ne']
    linarith
  have hl2_le : ∀ (w : Fin K → ℝ) (i_m : Fin K), (∀ i, 0 ≤ w i) → (∀ i, w i ≤ w i_m) →
      Real.sqrt (∑ i : Fin K, (w i) ^ 2) ≤ Real.sqrt K * w i_m := fun w i_m hnn hle ↦ by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (hnn i_m))
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg K)]
    calc ∑ i : Fin K, (w i) ^ 2 ≤ ∑ _i : Fin K, (w i_m) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (hnn i) (hle i) 2
      _ = (K : ℝ) * (w i_m) ^ 2 := by simp
  have hr_l2 := hl2_le r j_max (fun _ ↦ (Real.exp_pos _).le) (fun j ↦ hj_max j (Finset.mem_univ j))
  have hs_l2 := hl2_le s k_max (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ hk_max k (Finset.mem_univ k))
  have hnorm_hat : ‖Ψhat‖ ≤ (K : ℝ) / p_min := by
    refine (l2_opNorm_le_matNorm Ψhat).trans (le_of_sq_le_sq ?_ (by positivity))
    rw [matNorm_sq]
    calc ∑ j : Fin K, ∑ k : Fin K, (sampledKernel (gibbsKernel C lam) pStar I j k) ^ 2
        ≤ ∑ _j : Fin K, ∑ _k : Fin K, (1 / p_min) ^ 2 := Finset.sum_le_sum fun j _ ↦
          Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (hΨhat_nn j k) (hΨhat_le j k) 2
      _ = ((K : ℝ) / p_min) ^ 2 := by simp; ring
  rw [dualScalingFactor_def]
  have hprod_l2 : Real.sqrt (∑ j, (r j) ^ 2) * Real.sqrt (∑ k, (s k) ^ 2) ≤
      (K : ℝ) * (r j_max * s k_max) :=
    calc Real.sqrt (∑ j, (r j) ^ 2) * Real.sqrt (∑ k, (s k) ^ 2)
        ≤ (Real.sqrt K * r j_max) * (Real.sqrt K * s k_max) :=
          mul_le_mul hr_l2 hs_l2 (Real.sqrt_nonneg _) (by positivity)
      _ = (Real.sqrt K ^ 2) * (r j_max * s k_max) := by ring
      _ = (K : ℝ) * (r j_max * s k_max) := by rw [Real.sq_sqrt (Nat.cast_nonneg K)]
  calc Real.sqrt (∑ j, (r j) ^ 2) * Real.sqrt (∑ k, (s k) ^ 2) * ‖Ψhat‖
      ≤ ((K : ℝ) * (r j_max * s k_max)) * ((K : ℝ) / p_min) :=
        mul_le_mul hprod_l2 hnorm_hat (norm_nonneg _) (by positivity)
    _ ≤ ((K : ℝ) * (4 * p_max ^ 2 / (p_min * (K : ℝ) ^ 2 * ψ_min ^ 2))) * ((K : ℝ) / p_min) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_rs_max hK_pos.le)
          (by positivity)
    _ = 4 * (p_max / p_min) ^ 2 / ψ_min ^ 2 := by field_simp [hK_pos.ne', hp_min.ne', hψ_min.ne']
end DualPerturbation

end Papers.arxiv_2306_16763
