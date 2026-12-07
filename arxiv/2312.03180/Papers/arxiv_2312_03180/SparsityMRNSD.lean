module
/- Source paper attribution (adapted work):
Title: Image reconstructions using sparse dictionary representations and implicit, non-negative
mappings
Authors: Elizabeth Newman, Jack Michael Solomon, Matthias Chung
Source: arXiv:2312.03180 (v1), https://arxiv.org/abs/2312.03180
Copyright: Copyright (c) 2023 Elizabeth Newman, Jack Michael Solomon, Matthias Chung
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Optimization.Conic.MRNSD
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2312_03180.DictionaryModel

/-!
# Sparsity-Promoting MRNSD (spMRNSD) and Non-Descent Geometry

This module formalizes Section 3.1 ("Sparsity-Promoting MRNSD") and Section 4.4's non-descent
observation of *Image reconstructions using sparse dictionary representations and implicit,
non-negative mappings* by Elizabeth Newman, Jack Michael Solomon, and Matthias Chung
(`arXiv:2312.03180v1`):

1. **Shifted exponential reparameterization and soft-thresholding identities**: the shifted map
   `shiftedExpMap ε z = NNLS.expMap z - ε` attaining `0` and `(-ε_k, 0]` coordinates for `ε > 0`,
   the three-branch piecewise formula for `Real.softThreshold`, and the MATLAB identity
   `Real.softThreshold γ y = Real.sign y * max (|y| - γ) 0`.
2. **spMRNSD candidate, feasibility set, boundary bound, and relaxation over MRNSD**: the
   soft-thresholded step `spMrnsdCandidate`, feasible step set `spMrnsdFeasibleSteps`,
   extended-real boundary bound `spMrnsdBoundaryBound`, exact non-negativity characterization,
   deadzone width monotonicity, and strict inclusion of the standard MRNSD step interval.
3. **Scalar line-search objective, pre-application identity, and unconditional step
   attainment**: continuity of `spMrnsdLineObj`, the columnwise pre-application identity
   `mulVec_spMrnsdCandidate`, and unconditional optimal step existence
   `exists_isSpMrnsdOptimalStep` for both finite and infinite boundary bounds.
4. **Algorithm 2 (`spMrnsdStep`, `spMrnsdIter`) trajectory properties**: non-negativity
   preservation, monotone least-squares objective decrease, zero-coordinate absorption, monotonic
   `nnzVec` support shrinkage, and exact reduction to standard MRNSD at `lam = 0`.
5. **Concrete `Fin 2` witnesses**: strictly larger step size with strictly sparser update,
   strictly smaller optimal step size, and a feasible post-thresholding non-descent direction in
   `x`-space (`⟪d, ∇f(x)⟫ > 0` despite `⟪s, ∇f(x)⟫ < 0`).

## Main declarations

- Reparameterization & soft thresholding: `Papers.arxiv_2312_03180.shiftedExpMap`,
  `Papers.arxiv_2312_03180.range_shiftedExpMap`,
  `Papers.arxiv_2312_03180.zero_mem_range_shiftedExpMap`,
  `Papers.arxiv_2312_03180.mem_range_shiftedExpMap_of_Ioc`,
  `Papers.arxiv_2312_03180.softThreshold_eq_piecewise`,
  `Papers.arxiv_2312_03180.softThreshold_eq_sign_mul_max`,
  `Papers.arxiv_2312_03180.softThreshold_nonneg_iff`.
- Step feasibility & relaxation: `Papers.arxiv_2312_03180.spMrnsdCandidate`,
  `Papers.arxiv_2312_03180.spMrnsdFeasibleSteps`,
  `Papers.arxiv_2312_03180.spMrnsdBoundaryBound`,
  `Papers.arxiv_2312_03180.spMrnsdCandidate_mem_nonnegOrthant_iff`,
  `Papers.arxiv_2312_03180.ofReal_le_spMrnsdBoundaryBound_iff`,
  `Papers.arxiv_2312_03180.mrnsdFeasibleSteps_subset_spMrnsdFeasibleSteps`,
  `Papers.arxiv_2312_03180.mrnsdBoundaryBound_le_spMrnsdBoundaryBound`,
  `Papers.arxiv_2312_03180.mrnsdStepSize_mem_spMrnsdFeasibleSteps`,
  `Papers.arxiv_2312_03180.deadzone_mono_of_le`.
- Line search & attainment: `Papers.arxiv_2312_03180.spMrnsdLineObj`,
  `Papers.arxiv_2312_03180.continuous_spMrnsdLineObj`,
  `Papers.arxiv_2312_03180.mulVec_spMrnsdCandidate`,
  `Papers.arxiv_2312_03180.IsSpMrnsdOptimalStep`,
  `Papers.arxiv_2312_03180.exists_isSpMrnsdOptimalStep`.
- Algorithm 2 trajectory: `Papers.arxiv_2312_03180.spMrnsdStepSize`,
  `Papers.arxiv_2312_03180.spMrnsdStep`, `Papers.arxiv_2312_03180.spMrnsdIter`,
  `Papers.arxiv_2312_03180.isSpMrnsdOptimalStep_spMrnsdStepSize`,
  `Papers.arxiv_2312_03180.spMrnsdStep_mem_nonnegOrthant`,
  `Papers.arxiv_2312_03180.spMrnsdIter_mem_nonnegOrthant`,
  `Papers.arxiv_2312_03180.primalObj_spMrnsdStep_le`,
  `Papers.arxiv_2312_03180.antitone_primalObj_spMrnsdIter`,
  `Papers.arxiv_2312_03180.spMrnsdStep_apply_eq_zero_of_eq_zero`,
  `Papers.arxiv_2312_03180.spMrnsdIter_apply_eq_zero_of_eq_zero`,
  `Papers.arxiv_2312_03180.antitone_nnzVec_spMrnsdIter`,
  `Papers.arxiv_2312_03180.spMrnsdStep_zero_lam`.
- Concrete `Fin 2` witnesses:
  `Papers.arxiv_2312_03180.spMrnsd_larger_step_and_sparser_fin_two`,
  `Papers.arxiv_2312_03180.spMrnsd_smaller_step_fin_two`,
  `Papers.arxiv_2312_03180.spMrnsd_nondescent_fin_two`.

## Source correspondence

- Section 3.1 (lines 213–226, footnote 1): `shiftedExpMap`,
  `range_shiftedExpMap`, `zero_mem_range_shiftedExpMap`, `mem_range_shiftedExpMap_of_Ioc`,
  `zero_notMem_range_expMap`, `softThreshold_eq_piecewise`, `softThreshold_eq_sign_mul_max`.
- Section 3.1 (lines 227–236): `spMrnsdCandidate`,
  `spMrnsdFeasibleSteps`, `spMrnsdBoundaryBound`, `spMrnsdCandidate_mem_nonnegOrthant_iff`,
  `ofReal_le_spMrnsdBoundaryBound_iff`, `mrnsdFeasibleSteps_subset_spMrnsdFeasibleSteps`,
  `mrnsdBoundaryBound_le_spMrnsdBoundaryBound`, `mrnsdStepSize_mem_spMrnsdFeasibleSteps`,
  `deadzone_mono_of_le`, `spMrnsdLineObj`, `mulVec_spMrnsdCandidate`, `IsSpMrnsdOptimalStep`,
  `exists_isSpMrnsdOptimalStep`, `spMrnsd_larger_step_and_sparser_fin_two`,
  `spMrnsd_smaller_step_fin_two`.
- Section 3.1 (Algorithm 2, lines 238–249): `spMrnsdStepSize`, `spMrnsdStep`,
  `spMrnsdIter`, `spMrnsdStep_mem_nonnegOrthant`, `primalObj_spMrnsdStep_le`,
  `antitone_primalObj_spMrnsdIter`, `spMrnsdStep_apply_eq_zero_of_eq_zero`,
  `antitone_nnzVec_spMrnsdIter`, `spMrnsdStep_zero_lam`.
- Section 4.4 (line 759): `spMrnsd_nondescent_fin_two` (contrasted with
  `inner_spMrnsdStep_sub_primalGrad_nonpos`).

## Formalization Notes

None.
-/

public section

open scoped ENNReal Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2312_03180

/-! ### 1. Shifted exponential reparameterization and soft-thresholding identities -/

section ShiftedExpAndSoftThreshold

variable {K : Type*}

/-- Shifted exponential coordinate reparameterization `z ↦ exp(z) - ε` on `EuclideanSpace ℝ K`,
allowing coordinates to attain `0` and small negative values in `(-ε_k, 0]`. -/
noncomputable def shiftedExpMap (ε z : EuclideanSpace ℝ K) : EuclideanSpace ℝ K :=
  NNLS.expMap z - ε

lemma shiftedExpMap_def (ε z : EuclideanSpace ℝ K) :
    shiftedExpMap ε z = NNLS.expMap z - ε := by rfl

@[simp, grind =]
lemma shiftedExpMap_apply (ε z : EuclideanSpace ℝ K) (k : K) :
    (shiftedExpMap ε z).ofLp k = Real.exp (z.ofLp k) - ε.ofLp k := by
  rw [shiftedExpMap_def, WithLp.ofLp_sub, Pi.sub_apply, NNLS.expMap_apply]

/-- Every coordinate of `shiftedExpMap ε z` lies strictly above `-ε_k`. -/
theorem shiftedExpMap_gt_neg (ε z : EuclideanSpace ℝ K) (k : K) :
    -(ε.ofLp k) < (shiftedExpMap ε z).ofLp k := by
  rw [shiftedExpMap_apply]
  linarith [Real.exp_pos (z.ofLp k)]

/-- Exact image characterization of `shiftedExpMap ε`: a vector `x` lies in the range of
`shiftedExpMap ε` if and only if `-ε_k < x_k` for all `k`. -/
theorem range_shiftedExpMap (ε : EuclideanSpace ℝ K) :
    Set.range (shiftedExpMap ε) = {x : EuclideanSpace ℝ K | ∀ k : K, -(ε.ofLp k) < x.ofLp k} := by
  ext x
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨z, rfl⟩ k
    exact shiftedExpMap_gt_neg ε z k
  · refine ⟨WithLp.toLp 2 (fun k ↦ Real.log (x.ofLp k + ε.ofLp k)), ?_⟩
    ext k
    rw [shiftedExpMap_apply, WithLp.ofLp_toLp, Real.exp_log (by linarith [hx k])]
    ring

/-- When every shift coordinate `ε_k` is strictly positive, the origin `0` lies in the range of
`shiftedExpMap ε`. -/
theorem zero_mem_range_shiftedExpMap {ε : EuclideanSpace ℝ K} (hε : ∀ k : K, 0 < ε.ofLp k) :
    (0 : EuclideanSpace ℝ K) ∈ Set.range (shiftedExpMap ε) := by
  rw [range_shiftedExpMap]
  intro k
  simp [hε k]

/-- Every vector with coordinates in `(-ε_k, 0]` lies in the range of `shiftedExpMap ε`. -/
theorem mem_range_shiftedExpMap_of_Ioc {ε x : EuclideanSpace ℝ K}
    (hx : ∀ k : K, x.ofLp k ∈ Set.Ioc (-(ε.ofLp k)) 0) :
    x ∈ Set.range (shiftedExpMap ε) := by
  rw [range_shiftedExpMap]
  intro k
  exact (hx k).1

/-- When `∀ k, 0 < ε_k`, the negative-coordinate vector `-(1 / 2 : ℝ) • ε` lies in the range
of `shiftedExpMap ε`. -/
theorem neg_half_smul_mem_range_shiftedExpMap {ε : EuclideanSpace ℝ K}
    (hε : ∀ k : K, 0 < ε.ofLp k) :
    (-(1 / 2 : ℝ) • ε) ∈ Set.range (shiftedExpMap ε) ∧
      ∀ k : K, (-(1 / 2 : ℝ) • ε).ofLp k < 0 := by
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [range_shiftedExpMap]
    intro k
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    linarith [hε k]
  · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    linarith [hε k]

/-- By contrast with `shiftedExpMap`, the unshifted exponential map `NNLS.expMap` never attains the
origin on any nonempty index type `K`. -/
theorem zero_notMem_range_expMap [Nonempty K] :
    (0 : EuclideanSpace ℝ K) ∉ Set.range (NNLS.expMap (n := K)) := by
  rintro ⟨z, hz⟩
  obtain ⟨k⟩ := ‹Nonempty K›
  have hpos := NNLS.expMap_apply_pos z k
  have h0 : (NNLS.expMap z).ofLp k = 0 := congrArg (fun v : EuclideanSpace ℝ K ↦ v.ofLp k) hz
  linarith

/-- Three-branch piecewise characterization of `Real.softThreshold` for `0 ≤ γ`. -/
theorem softThreshold_eq_piecewise {γ y : ℝ} (hγ : 0 ≤ γ) :
    Real.softThreshold γ y =
      if y < -γ then y + γ else if |y| ≤ γ then 0 else y - γ := by
  split_ifs with h1 h2
  · exact Real.softThreshold_of_le_neg hγ h1.le
  · exact Real.softThreshold_of_abs_le h2
  · have hge : γ ≤ y := by
      have hnot : ¬ y ≤ γ := fun hy ↦ h2 (abs_le.mpr ⟨not_lt.mp h1, hy⟩)
      exact (not_le.mp hnot).le
    exact Real.softThreshold_of_ge hγ hge

/-- Coordinatewise three-branch piecewise formula for `EuclideanSpace.softThreshold` (`0 ≤ γ`). -/
theorem euclideanSoftThreshold_apply_eq_piecewise {γ : ℝ} (hγ : 0 ≤ γ)
    (y : EuclideanSpace ℝ K) (k : K) :
    (EuclideanSpace.softThreshold γ y).ofLp k =
      if y.ofLp k < -γ then y.ofLp k + γ
      else if |y.ofLp k| ≤ γ then 0 else y.ofLp k - γ := by
  rw [show (EuclideanSpace.softThreshold γ y).ofLp k = (EuclideanSpace.softThreshold γ y) k from
    rfl, EuclideanSpace.softThreshold_apply]
  exact softThreshold_eq_piecewise hγ

/-- Sign-magnitude formula `Real.softThreshold γ y = Real.sign y * max (|y| - γ) 0` for
`0 ≤ γ`. -/
theorem softThreshold_eq_sign_mul_max {γ y : ℝ} (hγ : 0 ≤ γ) :
    Real.softThreshold γ y = Real.sign y * max (|y| - γ) 0 := by
  rw [softThreshold_eq_piecewise hγ]
  split_ifs with h1 h2
  · have hy_neg : y < 0 := by linarith
    rw [Real.sign_of_neg hy_neg, abs_of_neg hy_neg, max_eq_left (by linarith)]
    ring
  · rw [max_eq_right (by linarith), mul_zero]
  · have hy_gt : γ < y := by
      by_contra hle
      exact h2 (abs_le.mpr ⟨not_lt.mp h1, not_lt.mp hle⟩)
    have hy_pos : 0 < y := by linarith
    rw [Real.sign_of_pos hy_pos, abs_of_pos hy_pos, max_eq_left (by linarith)]
    ring

/-- For `0 ≤ γ`, `Real.softThreshold γ y` is nonnegative if and only if `-γ ≤ y`. -/
theorem softThreshold_nonneg_iff {γ y : ℝ} (hγ : 0 ≤ γ) :
    0 ≤ Real.softThreshold γ y ↔ -γ ≤ y := by
  refine ⟨fun hnn ↦ ?_, fun hle ↦ ?_⟩
  · by_contra hlt
    push Not at hlt
    have hneg := (Real.softThreshold_neg_iff hγ).mpr hlt
    linarith
  · have h0 : Real.softThreshold γ (-γ) = 0 :=
      Real.softThreshold_of_abs_le (by rw [abs_neg, abs_of_nonneg hγ])
    calc
      0 = Real.softThreshold γ (-γ) := h0.symm
      _ ≤ Real.softThreshold γ y := Real.monotone_softThreshold γ hle

end ShiftedExpAndSoftThreshold

/-! ### 2. spMRNSD candidate, feasible step set, boundary bound, and MRNSD relaxation -/

section FeasibleStepsAndBound

variable {m K : Type*}

/-- Candidate spMRNSD update `S_{α λ}(x + α s)` at threshold weight `lam` and step size `α`. -/
noncomputable def spMrnsdCandidate (lam : ℝ) (x s : EuclideanSpace ℝ K)
    (α : ℝ) : EuclideanSpace ℝ K :=
  EuclideanSpace.softThreshold (α * lam) (x + α • s)

lemma spMrnsdCandidate_def (lam : ℝ) (x s : EuclideanSpace ℝ K) (α : ℝ) :
    spMrnsdCandidate lam x s α = EuclideanSpace.softThreshold (α * lam) (x + α • s) := by rfl

@[simp, grind =]
lemma spMrnsdCandidate_apply (lam : ℝ) (x s : EuclideanSpace ℝ K) (α : ℝ) (k : K) :
    (spMrnsdCandidate lam x s α).ofLp k =
      Real.softThreshold (α * lam) (x.ofLp k + α * s.ofLp k) := by
  rw [spMrnsdCandidate_def]
  exact EuclideanSpace.softThreshold_apply (α * lam) (x + α • s) k

@[simp, grind =]
lemma spMrnsdCandidate_zero_step (lam : ℝ) (x s : EuclideanSpace ℝ K) :
    spMrnsdCandidate lam x s 0 = x := by
  simp [spMrnsdCandidate_def]

@[simp, grind =]
lemma spMrnsdCandidate_zero_lam (x s : EuclideanSpace ℝ K) (α : ℝ) :
    spMrnsdCandidate 0 x s α = x + α • s := by
  simp [spMrnsdCandidate_def]

/-- Continuity of the spMRNSD candidate curve `α ↦ S_{α λ}(x + α s)`. -/
@[continuity, fun_prop]
theorem continuous_spMrnsdCandidate (lam : ℝ) (x s : EuclideanSpace ℝ K) :
    Continuous (spMrnsdCandidate lam x s) := by
  have hpi : Continuous (fun α : ℝ ↦ fun k : K ↦
      Real.softThreshold (α * lam) (x.ofLp k + α * s.ofLp k)) := by
    refine continuous_pi fun k ↦ ?_
    simp_rw [Real.softThreshold_def]
    fun_prop
  have hvec : (spMrnsdCandidate lam x s) = fun α : ℝ ↦
      WithLp.toLp 2 (fun k : K ↦ Real.softThreshold (α * lam) (x.ofLp k + α * s.ofLp k)) := by
    ext α k
    exact spMrnsdCandidate_apply lam x s α k
  rw [hvec]
  exact (PiLp.continuous_toLp 2 (fun _ : K ↦ ℝ)).comp hpi

/-- Feasible step-size set `{α : ℝ | 0 ≤ α ∧ ∀ k, s_k < -λ → α ≤ -x_k / (s_k + λ)}` ensuring
non-negativity of `spMrnsdCandidate lam x s α`. -/
def spMrnsdFeasibleSteps (lam : ℝ) (x s : EuclideanSpace ℝ K) : Set ℝ :=
  {α : ℝ | 0 ≤ α ∧ ∀ k : K, s.ofLp k < -lam → α ≤ -x.ofLp k / (s.ofLp k + lam)}

lemma spMrnsdFeasibleSteps_def (lam : ℝ) (x s : EuclideanSpace ℝ K) :
    spMrnsdFeasibleSteps lam x s =
      {α : ℝ | 0 ≤ α ∧ ∀ k : K, s.ofLp k < -lam → α ≤ -x.ofLp k / (s.ofLp k + lam)} := by rfl

@[simp, grind =]
lemma mem_spMrnsdFeasibleSteps_iff {lam : ℝ} {x s : EuclideanSpace ℝ K} {α : ℝ} :
    α ∈ spMrnsdFeasibleSteps lam x s ↔
      0 ≤ α ∧ ∀ k : K, s.ofLp k < -lam → α ≤ -x.ofLp k / (s.ofLp k + lam) := by rfl

lemma zero_mem_spMrnsdFeasibleSteps (lam : ℝ) {x : EuclideanSpace ℝ K}
    (hx : x ∈ ProperCone.nonnegOrthant K) (s : EuclideanSpace ℝ K) :
    (0 : ℝ) ∈ spMrnsdFeasibleSteps lam x s :=
  ⟨le_rfl, fun k hsk ↦ div_nonneg_of_nonpos (neg_nonpos.mpr (hx k)) (by linarith)⟩

@[simp, grind =]
lemma spMrnsdFeasibleSteps_zero_lam (x s : EuclideanSpace ℝ K) :
    spMrnsdFeasibleSteps 0 x s = NNLS.mrnsdFeasibleSteps x s := by
  ext α
  simp [NNLS.mem_mrnsdFeasibleSteps_iff, mem_spMrnsdFeasibleSteps_iff]

/-- Extended-real upper boundary step bound
`⨅ k : {k : K // s_k < -λ}, ENNReal.ofReal (-x_k / (s_k + λ))` in `ℝ≥0∞` (taking value `⊤` when
`-λ ≤ s_k` for all `k : K`). -/
noncomputable def spMrnsdBoundaryBound (lam : ℝ) (x s : EuclideanSpace ℝ K) : ℝ≥0∞ :=
  ⨅ k : {k : K // s.ofLp k < -lam}, ENNReal.ofReal (-x.ofLp k.1 / (s.ofLp k.1 + lam))

lemma spMrnsdBoundaryBound_def (lam : ℝ) (x s : EuclideanSpace ℝ K) :
    spMrnsdBoundaryBound lam x s =
      ⨅ k : {k : K // s.ofLp k < -lam}, ENNReal.ofReal (-x.ofLp k.1 / (s.ofLp k.1 + lam)) := by rfl

@[simp, grind =]
lemma spMrnsdBoundaryBound_zero_lam (x s : EuclideanSpace ℝ K) :
    spMrnsdBoundaryBound 0 x s = NNLS.mrnsdBoundaryBound x s := by
  rw [spMrnsdBoundaryBound_def, NNLS.mrnsdBoundaryBound_def]
  refine le_antisymm (le_iInf fun ⟨k, hk⟩ ↦ ?_) (le_iInf fun ⟨k, hk⟩ ↦ ?_)
  · exact (iInf_le (fun j : {j : K // s.ofLp j < -0} ↦
      ENNReal.ofReal (-x.ofLp j.1 / (s.ofLp j.1 + 0))) ⟨k, by simpa using hk⟩).trans_eq
      (by simp)
  · exact (iInf_le (fun j : {j : K // s.ofLp j < 0} ↦
      ENNReal.ofReal (-x.ofLp j.1 / s.ofLp j.1)) ⟨k, by simpa using hk⟩).trans_eq
      (by simp)

/-- When every coordinate of `s` satisfies `-λ ≤ s_k`, `spMrnsdBoundaryBound lam x s = ⊤`. -/
theorem spMrnsdBoundaryBound_eq_top_of_forall_ge {lam : ℝ} {x s : EuclideanSpace ℝ K}
    (hs : ∀ k : K, -lam ≤ s.ofLp k) :
    spMrnsdBoundaryBound lam x s = ⊤ := by
  rw [spMrnsdBoundaryBound_def]
  have hemp : IsEmpty {k : K // s.ofLp k < -lam} := ⟨fun k ↦ (not_lt.mpr (hs k.1)) k.2⟩
  exact iInf_of_empty _

/-- `spMrnsdBoundaryBound lam x s < ⊤` if and only if some coordinate satisfies `s_k < -λ`. -/
theorem spMrnsdBoundaryBound_lt_top_iff_exists {lam : ℝ} {x s : EuclideanSpace ℝ K} :
    spMrnsdBoundaryBound lam x s < ⊤ ↔ ∃ k : K, s.ofLp k < -lam := by
  refine ⟨fun hlt ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · by_contra hno
    push Not at hno
    rw [spMrnsdBoundaryBound_eq_top_of_forall_ge hno] at hlt
    exact lt_irrefl ⊤ hlt
  · rw [spMrnsdBoundaryBound_def]
    have hle := iInf_le
      (fun j : {j : K // s.ofLp j < -lam} ↦ ENNReal.ofReal (-x.ofLp j.1 / (s.ofLp j.1 + lam)))
      ⟨k, hk⟩
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

/-- Explicit finite minimum formula for `spMrnsdBoundaryBound` when `N = {k | s_k < -λ}` is
nonempty. -/
theorem spMrnsdBoundaryBound_eq_ofReal_inf'_of_nonempty {lam : ℝ} {x s : EuclideanSpace ℝ K}
    {N : Finset K} (hN : ∀ k : K, k ∈ N ↔ s.ofLp k < -lam) (hN_ne : N.Nonempty) :
    spMrnsdBoundaryBound lam x s =
      ENNReal.ofReal (N.inf' hN_ne fun k ↦ -x.ofLp k / (s.ofLp k + lam)) := by
  let β : ℝ := N.inf' hN_ne fun k ↦ -x.ofLp k / (s.ofLp k + lam)
  refine le_antisymm ?_ ?_
  · obtain ⟨k₁, hk₁N, hk₁_eq⟩ :=
      Finset.exists_mem_eq_inf' hN_ne (fun k ↦ -x.ofLp k / (s.ofLp k + lam))
    have hle := iInf_le
      (fun k : {k : K // s.ofLp k < -lam} ↦ ENNReal.ofReal (-x.ofLp k.1 / (s.ofLp k.1 + lam)))
      ⟨k₁, (hN k₁).mp hk₁N⟩
    simpa [spMrnsdBoundaryBound_def, β, hk₁_eq] using hle
  · rw [spMrnsdBoundaryBound_def, le_iInf_iff]
    rintro ⟨k, hsk⟩
    exact ENNReal.ofReal_le_ofReal (Finset.inf'_le _ ((hN k).mpr hsk))

/-- **Exact non-negativity characterization for spMRNSD**: for `x ∈ ProperCone.nonnegOrthant K`,
`0 ≤ lam`, and `0 ≤ α`, `spMrnsdCandidate lam x s α ∈ ProperCone.nonnegOrthant K` if and only if
`α ∈ spMrnsdFeasibleSteps lam x s`. -/
theorem spMrnsdCandidate_mem_nonnegOrthant_iff {lam : ℝ} {x s : EuclideanSpace ℝ K}
    (hx : x ∈ ProperCone.nonnegOrthant K) (hlam : 0 ≤ lam) {α : ℝ} (hα : 0 ≤ α) :
    spMrnsdCandidate lam x s α ∈ ProperCone.nonnegOrthant K ↔
      α ∈ spMrnsdFeasibleSteps lam x s := by
  simp only [ProperCone.mem_nonnegOrthant_iff, spMrnsdCandidate_apply,
    softThreshold_nonneg_iff (mul_nonneg hα hlam), mem_spMrnsdFeasibleSteps_iff]
  refine ⟨fun h ↦ ⟨hα, fun k hsk ↦ ?_⟩, fun ⟨_, hbd⟩ k ↦ ?_⟩
  · have hpos : 0 < -(s.ofLp k + lam) := by linarith
    have hmul : α * -(s.ofLp k + lam) ≤ x.ofLp k := by linarith [h k]
    have hdiv : α ≤ x.ofLp k / -(s.ofLp k + lam) := (le_div_iff₀ hpos).mpr hmul
    exact hdiv.trans_eq (by rw [div_neg, neg_div])
  · rcases lt_or_ge (s.ofLp k) (-lam) with hsk | hsk
    · have hpos : 0 < -(s.ofLp k + lam) := by linarith
      have hdiv : α ≤ x.ofLp k / -(s.ofLp k + lam) :=
        (hbd k hsk).trans_eq (by rw [div_neg, neg_div])
      have hmul : α * -(s.ofLp k + lam) ≤ x.ofLp k := (le_div_iff₀ hpos).mp hdiv
      linarith
    · have hnonneg : 0 ≤ α * (s.ofLp k + lam) := mul_nonneg hα (by linarith)
      linarith [hx k]

/-- For `x ∈ ProperCone.nonnegOrthant K` and `0 ≤ α`,
`ENNReal.ofReal α ≤ spMrnsdBoundaryBound lam x s` if and only if
`α ∈ spMrnsdFeasibleSteps lam x s`. -/
theorem ofReal_le_spMrnsdBoundaryBound_iff {lam : ℝ} {x s : EuclideanSpace ℝ K}
    (hx : x ∈ ProperCone.nonnegOrthant K) {α : ℝ} (hα : 0 ≤ α) :
    ENNReal.ofReal α ≤ spMrnsdBoundaryBound lam x s ↔ α ∈ spMrnsdFeasibleSteps lam x s := by
  rw [spMrnsdBoundaryBound_def, le_iInf_iff, mem_spMrnsdFeasibleSteps_iff]
  refine ⟨fun h ↦ ⟨hα, fun k hsk ↦ ?_⟩, fun ⟨_, h⟩ ⟨k, hsk⟩ ↦
    ENNReal.ofReal_le_ofReal (h k hsk)⟩
  have hratio : 0 ≤ -x.ofLp k / (s.ofLp k + lam) :=
    div_nonneg_of_nonpos (neg_nonpos.mpr (hx k)) (by linarith)
  exact (ENNReal.ofReal_le_ofReal_iff hratio).mp (h ⟨k, hsk⟩)

/-- When `spMrnsdBoundaryBound lam x s = ⊤` and `x ≥ 0`, `spMrnsdFeasibleSteps lam x s = Set.Ici 0`.
-/
theorem spMrnsdFeasibleSteps_eq_Ici_of_eq_top {lam : ℝ} {x s : EuclideanSpace ℝ K}
    (hx : x ∈ ProperCone.nonnegOrthant K) (htop : spMrnsdBoundaryBound lam x s = ⊤) :
    spMrnsdFeasibleSteps lam x s = Set.Ici 0 := by
  ext α
  refine ⟨fun hα ↦ hα.1, fun hα ↦ ?_⟩
  rw [← ofReal_le_spMrnsdBoundaryBound_iff hx hα, htop]
  exact le_top

/-- When `spMrnsdBoundaryBound lam x s < ⊤` and `x ≥ 0`, `spMrnsdFeasibleSteps lam x s` equals the
compact interval `[0, (spMrnsdBoundaryBound lam x s).toReal]`. -/
theorem spMrnsdFeasibleSteps_eq_Icc_of_lt_top {lam : ℝ} {x s : EuclideanSpace ℝ K}
    (hx : x ∈ ProperCone.nonnegOrthant K) (hlt : spMrnsdBoundaryBound lam x s < ⊤) :
    spMrnsdFeasibleSteps lam x s = Set.Icc 0 (spMrnsdBoundaryBound lam x s).toReal := by
  ext α
  by_cases hα : 0 ≤ α
  · rw [← ofReal_le_spMrnsdBoundaryBound_iff hx hα, ENNReal.ofReal_le_iff_le_toReal hlt.ne]
    exact ⟨fun h ↦ ⟨hα, h⟩, fun h ↦ h.2⟩
  · simp [Set.mem_Icc, hα]

/-- **Relaxation over MRNSD step intervals**: for `x ≥ 0` and `0 ≤ lam`, every MRNSD-feasible step
is also spMRNSD-feasible. -/
theorem mrnsdFeasibleSteps_subset_spMrnsdFeasibleSteps {lam : ℝ} {x s : EuclideanSpace ℝ K}
    (hx : x ∈ ProperCone.nonnegOrthant K) (hlam : 0 ≤ lam) :
    NNLS.mrnsdFeasibleSteps x s ⊆ spMrnsdFeasibleSteps lam x s := by
  intro α hα
  have hα_nn : 0 ≤ α := (NNLS.mem_mrnsdFeasibleSteps_iff.mp hα).1
  have hadd : x + α • s ∈ ProperCone.nonnegOrthant K :=
    (NNLS.add_smul_mem_nonnegOrthant_iff hx hα_nn).mpr hα
  rw [← spMrnsdCandidate_mem_nonnegOrthant_iff hx hlam hα_nn, ProperCone.mem_nonnegOrthant_iff]
  intro k
  rw [spMrnsdCandidate_apply, softThreshold_nonneg_iff (mul_nonneg hα_nn hlam)]
  have hk : 0 ≤ x.ofLp k + α * s.ofLp k := by
    simpa [WithLp.ofLp_add, WithLp.ofLp_smul] using hadd k
  linarith [mul_nonneg hα_nn hlam]

/-- **Upper bound comparison**: for `x ≥ 0` and `0 ≤ lam`,
`NNLS.mrnsdBoundaryBound x s ≤ spMrnsdBoundaryBound lam x s`. -/
theorem mrnsdBoundaryBound_le_spMrnsdBoundaryBound {lam : ℝ} {x s : EuclideanSpace ℝ K}
    (hx : x ∈ ProperCone.nonnegOrthant K) (hlam : 0 ≤ lam) :
    NNLS.mrnsdBoundaryBound x s ≤ spMrnsdBoundaryBound lam x s := by
  rw [spMrnsdBoundaryBound_def, le_iInf_iff]
  rintro ⟨k, hsk⟩
  have hneg : s.ofLp k < 0 := by linarith
  have hbd : NNLS.mrnsdBoundaryBound x s ≤ ENNReal.ofReal (-x.ofLp k / s.ofLp k) := by
    rw [NNLS.mrnsdBoundaryBound_def]
    exact iInf_le (fun j : {j : K // s.ofLp j < 0} ↦
      ENNReal.ofReal (-x.ofLp j.1 / s.ofLp j.1)) ⟨k, hneg⟩
  refine hbd.trans (ENNReal.ofReal_le_ofReal ?_)
  have hpos1 : 0 < -(s.ofLp k + lam) := by linarith
  have hpos2 : 0 < -s.ofLp k := by linarith
  have hle : -(s.ofLp k + lam) ≤ -s.ofLp k := by linarith
  rw [show -x.ofLp k / s.ofLp k = x.ofLp k / -s.ofLp k by rw [div_neg, neg_div],
    show -x.ofLp k / (s.ofLp k + lam) = x.ofLp k / -(s.ofLp k + lam) by rw [div_neg, neg_div]]
  exact div_le_div_of_nonneg_left (hx k) hpos1 hle

/-- **Deadzone width monotonicity**: for `0 ≤ lam` and `0 ≤ α₁ ≤ α₂`, the threshold satisfies
`α₁ * lam ≤ α₂ * lam` and the soft-thresholding zero-region widens monotonically. -/
theorem deadzone_mono_of_le {lam α₁ α₂ : ℝ} (hlam : 0 ≤ lam) (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂) :
    α₁ * lam ≤ α₂ * lam ∧
      {y : ℝ | Real.softThreshold (α₁ * lam) y = 0} ⊆
        {y : ℝ | Real.softThreshold (α₂ * lam) y = 0} := by
  have hmul : α₁ * lam ≤ α₂ * lam := mul_le_mul_of_nonneg_right hα hlam
  refine ⟨hmul, fun y hy ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hy ⊢
  rw [Real.softThreshold_eq_zero_iff (mul_nonneg hα₁ hlam)] at hy
  rw [Real.softThreshold_eq_zero_iff (mul_nonneg (hα₁.trans hα) hlam)]
  exact hy.trans hmul

variable [Fintype m] [Fintype K]

/-- For `x ≥ 0` and `0 ≤ lam`, the standard MRNSD step size `NNLS.mrnsdStepSize A b x` is always
feasible for `spMRNSD`. -/
theorem mrnsdStepSize_mem_spMrnsdFeasibleSteps {A : Matrix m K ℝ} {b : EuclideanSpace ℝ m}
    {lam : ℝ} {x : EuclideanSpace ℝ K} (hx : x ∈ ProperCone.nonnegOrthant K) (hlam : 0 ≤ lam) :
    NNLS.mrnsdStepSize A b x ∈ spMrnsdFeasibleSteps lam x (NNLS.mrnsdDir A b x) :=
  mrnsdFeasibleSteps_subset_spMrnsdFeasibleSteps hx hlam
    (NNLS.mrnsdStepSize_mem_mrnsdFeasibleSteps hx)

/-- Applying the spMRNSD soft-thresholding update at the unregularized MRNSD step size preserves
non-negativity whenever `x ≥ 0` and `0 ≤ lam`. -/
theorem spMrnsdCandidate_mrnsdStepSize_mem_nonnegOrthant {A : Matrix m K ℝ}
    {b : EuclideanSpace ℝ m} {lam : ℝ} {x : EuclideanSpace ℝ K}
    (hx : x ∈ ProperCone.nonnegOrthant K) (hlam : 0 ≤ lam) :
    spMrnsdCandidate lam x (NNLS.mrnsdDir A b x) (NNLS.mrnsdStepSize A b x) ∈
      ProperCone.nonnegOrthant K :=
  (spMrnsdCandidate_mem_nonnegOrthant_iff hx hlam (NNLS.mrnsdStepSize_nonneg A b x)).mpr
    (mrnsdStepSize_mem_spMrnsdFeasibleSteps hx hlam)

end FeasibleStepsAndBound

/-! ### 3. Scalar line-search objective, pre-application of `A`, and attainment -/

section LineSearchAndAttainment

variable {m K : Type*}

/-- Columnwise pre-application identity for `spMrnsdCandidate`: evaluating `A *ᵥ S_{α λ}(x + α s)`
combines the precomputed columns `fun i ↦ A i k` with scalar soft-thresholded weights. -/
theorem mulVec_spMrnsdCandidate [Fintype K] (A : Matrix m K ℝ) (lam : ℝ)
    (x s : EuclideanSpace ℝ K) (α : ℝ) :
    A *ᵥ (spMrnsdCandidate lam x s α).ofLp =
      ∑ k : K, Real.softThreshold (α * lam) (x k + α * s k) • (fun i ↦ A i k) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    spMrnsdCandidate_apply]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

variable [Fintype m] [Fintype K]

/-- Scalar line-search objective `α ↦ ½ ‖A S_{α λ}(x + α s) - b‖₂²` minimized at each
spMRNSD iteration. -/
noncomputable def spMrnsdLineObj (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (x s : EuclideanSpace ℝ K) (α : ℝ) : ℝ :=
  NNLS.primalObj A b (spMrnsdCandidate lam x s α)

lemma spMrnsdLineObj_def (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (x s : EuclideanSpace ℝ K) (α : ℝ) :
    spMrnsdLineObj A b lam x s α = NNLS.primalObj A b (spMrnsdCandidate lam x s α) := by rfl

lemma spMrnsdLineObj_nonneg (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (x s : EuclideanSpace ℝ K) (α : ℝ) :
    0 ≤ spMrnsdLineObj A b lam x s α :=
  NNLS.primalObj_nonneg A b _

@[simp, grind =]
lemma spMrnsdLineObj_zero (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (x s : EuclideanSpace ℝ K) :
    spMrnsdLineObj A b lam x s 0 = NNLS.primalObj A b x := by
  simp [spMrnsdLineObj_def]

@[simp, grind =]
lemma spMrnsdLineObj_zero_lam (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m)
    (x s : EuclideanSpace ℝ K) (α : ℝ) :
    spMrnsdLineObj A b 0 x s α = NNLS.primalObj A b (x + α • s) := by
  simp [spMrnsdLineObj_def]

/-- Global continuity of the scalar spMRNSD line-search objective on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_spMrnsdLineObj (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (x s : EuclideanSpace ℝ K) :
    Continuous (spMrnsdLineObj A b lam x s) := by
  have hprimal : Continuous (NNLS.primalObj A b) :=
    continuous_iff_continuousAt.mpr fun y ↦ (NNLS.hasFDerivAt_primalObj A b y).continuousAt
  exact hprimal.comp (continuous_spMrnsdCandidate lam x s)

/-- Optimality predicate for the spMRNSD 1D line search: `αStar` minimizes `spMrnsdLineObj` over
the feasible interval `spMrnsdFeasibleSteps lam x s`. -/
def IsSpMrnsdOptimalStep (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (x s : EuclideanSpace ℝ K) (αStar : ℝ) : Prop :=
  IsMinOn (spMrnsdLineObj A b lam x s) (spMrnsdFeasibleSteps lam x s) αStar

lemma isSpMrnsdOptimalStep_def (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (x s : EuclideanSpace ℝ K) (αStar : ℝ) :
    IsSpMrnsdOptimalStep A b lam x s αStar =
      IsMinOn (spMrnsdLineObj A b lam x s) (spMrnsdFeasibleSteps lam x s) αStar := by rfl

@[simp, grind =]
lemma isSpMrnsdOptimalStep_iff {A : Matrix m K ℝ} {b : EuclideanSpace ℝ m} {lam : ℝ}
    {x s : EuclideanSpace ℝ K} {αStar : ℝ} :
    IsSpMrnsdOptimalStep A b lam x s αStar ↔
      IsMinOn (spMrnsdLineObj A b lam x s) (spMrnsdFeasibleSteps lam x s) αStar := by rfl

private lemma spMrnsdCandidate_eq_affine_of_large {lam : ℝ} (hlam : 0 ≤ lam)
    {x s : EuclideanSpace ℝ K} (hx : x ∈ ProperCone.nonnegOrthant K)
    (hs : ∀ k : K, -lam ≤ s.ofLp k) :
    let α₀ : ℝ := ∑ k : K, if s.ofLp k < lam then x.ofLp k / (lam - s.ofLp k) else 0
    let c₀ : EuclideanSpace ℝ K := WithLp.toLp 2 (fun k ↦ if s.ofLp k < lam then 0 else x.ofLp k)
    let v : EuclideanSpace ℝ K :=
      WithLp.toLp 2 (fun k ↦ if lam < s.ofLp k then s.ofLp k - lam else 0)
    0 ≤ α₀ ∧ ∀ α : ℝ, α₀ ≤ α → spMrnsdCandidate lam x s α = c₀ + α • v := by
  intro α₀ c₀ v
  have hα₀_nn : 0 ≤ α₀ := Finset.sum_nonneg fun k _ ↦ by
    split_ifs with hk
    · exact div_nonneg (hx k) (by linarith)
    · exact le_rfl
  refine ⟨hα₀_nn, fun α hα ↦ ?_⟩
  have hα_nn : 0 ≤ α := hα₀_nn.trans hα
  ext k
  rw [spMrnsdCandidate_apply, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul]
  dsimp only [c₀, v]
  rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp]
  rcases lt_trichotomy (s.ofLp k) lam with hlt | heq | hgt
  · have hk_le : x.ofLp k / (lam - s.ofLp k) ≤ α₀ := by
      have hterm := Finset.single_le_sum (f := fun j : K ↦
        if s.ofLp j < lam then x.ofLp j / (lam - s.ofLp j) else 0)
        (fun j _ ↦ by
          split_ifs with hj
          · exact div_nonneg (hx j) (by linarith)
          · exact le_rfl)
        (Finset.mem_univ k)
      simpa [hlt] using hterm
    have hmul : x.ofLp k ≤ α * (lam - s.ofLp k) :=
      (div_le_iff₀ (by linarith)).mp (hk_le.trans hα)
    have hlow : -(α * lam) ≤ x.ofLp k + α * s.ofLp k := by
      have h1 : α * (-lam) ≤ α * s.ofLp k := mul_le_mul_of_nonneg_left (hs k) hα_nn
      linarith [hx k]
    have hhigh : x.ofLp k + α * s.ofLp k ≤ α * lam := by linarith
    split_ifs <;> try linarith
    rw [mul_zero, add_zero]
    exact Real.softThreshold_of_abs_le (abs_le.mpr ⟨hlow, hhigh⟩)
  · have hge : α * lam ≤ x.ofLp k + α * s.ofLp k := by rw [heq]; linarith [hx k]
    split_ifs <;> try linarith
    rw [mul_zero, add_zero, Real.softThreshold_of_ge (mul_nonneg hα_nn hlam) hge, heq]
    ring
  · have hge : α * lam ≤ x.ofLp k + α * s.ofLp k := by
      have h1 : α * lam ≤ α * s.ofLp k := mul_le_mul_of_nonneg_left hgt.le hα_nn
      linarith [hx k]
    split_ifs <;> try linarith
    rw [Real.softThreshold_of_ge (mul_nonneg hα_nn hlam) hge]
    ring

/-- **Unconditional optimal step attainment for spMRNSD**: for every `A`, `b`, `0 ≤ lam`,
`x ∈ ProperCone.nonnegOrthant K`, and `s`, the scalar line-search objective `spMrnsdLineObj`
attains its minimum on `spMrnsdFeasibleSteps lam x s` (both when `spMrnsdBoundaryBound < ⊤` and
when `spMrnsdBoundaryBound = ⊤`). -/
theorem exists_isSpMrnsdOptimalStep (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m)
    {lam : ℝ} (hlam : 0 ≤ lam) {x : EuclideanSpace ℝ K} (hx : x ∈ ProperCone.nonnegOrthant K)
    (s : EuclideanSpace ℝ K) :
    ∃ αStar ∈ spMrnsdFeasibleSteps lam x s, IsSpMrnsdOptimalStep A b lam x s αStar := by
  let f := spMrnsdLineObj A b lam x s
  have hf_cont : Continuous f := continuous_spMrnsdLineObj A b lam x s
  rcases lt_or_eq_of_le (le_top : spMrnsdBoundaryBound lam x s ≤ ⊤) with hlt | htop
  · let u : ℝ := (spMrnsdBoundaryBound lam x s).toReal
    have hu_nn : 0 ≤ u := ENNReal.toReal_nonneg
    have hset : spMrnsdFeasibleSteps lam x s = Set.Icc 0 u :=
      spMrnsdFeasibleSteps_eq_Icc_of_lt_top hx hlt
    obtain ⟨αStar, hmem, hmin⟩ :=
      isCompact_Icc.exists_isMinOn ⟨0, Set.left_mem_Icc.mpr hu_nn⟩ hf_cont.continuousOn
    rw [← hset] at hmem hmin
    exact ⟨αStar, hmem, hmin⟩
  · have hset : spMrnsdFeasibleSteps lam x s = Set.Ici 0 :=
      spMrnsdFeasibleSteps_eq_Ici_of_eq_top hx htop
    have hs_ge : ∀ k : K, -lam ≤ s.ofLp k := by
      by_contra hnot
      push Not at hnot
      have hlt := (spMrnsdBoundaryBound_lt_top_iff_exists (lam := lam) (x := x) (s := s)).mpr hnot
      rw [htop] at hlt
      exact lt_irrefl ⊤ hlt
    let α₀ : ℝ := ∑ k : K, if s.ofLp k < lam then x.ofLp k / (lam - s.ofLp k) else 0
    let c₀ : EuclideanSpace ℝ K := WithLp.toLp 2 (fun k ↦ if s.ofLp k < lam then 0 else x.ofLp k)
    let v : EuclideanSpace ℝ K :=
      WithLp.toLp 2 (fun k ↦ if lam < s.ofLp k then s.ofLp k - lam else 0)
    obtain ⟨hα₀_nn, haff⟩ := spMrnsdCandidate_eq_affine_of_large hlam hx hs_ge
    let p₀ : ℝ := NNLS.primalObj A b c₀
    let p₁ : ℝ := ⟪NNLS.primalGrad A b c₀, v⟫
    let p₂ : ℝ := (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ^ 2
    have hp₀_nn : 0 ≤ p₀ := NNLS.primalObj_nonneg A b c₀
    have hp₂_nn : 0 ≤ p₂ := by positivity
    have hquad : ∀ α : ℝ, α₀ ≤ α → f α = p₀ + p₁ * α + p₂ * α ^ 2 := fun α hα ↦ by
      have hexp := NNLS.primalObj_sub_primalObj A b c₀ (c₀ + α • v)
      have hAv : WithLp.toLp 2 (A *ᵥ (α • v).ofLp) = α • WithLp.toLp 2 (A *ᵥ v.ofLp) := by
        ext i; simp [Matrix.mulVec_smul]
      rw [add_sub_cancel_left, real_inner_smul_right, hAv, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs] at hexp
      have hfx : f α = NNLS.primalObj A b (c₀ + α • v) := by
        rw [show f α = spMrnsdLineObj A b lam x s α from rfl, spMrnsdLineObj_def, haff α hα]
      rw [← hfx] at hexp
      dsimp only [p₀, p₁, p₂] at hexp ⊢
      linarith
    rcases eq_or_lt_of_le hp₂_nn with hp₂_zero | hp₂_pos
    · have hp₁_nn : 0 ≤ p₁ := by
        by_contra hp₁_neg
        push Not at hp₁_neg
        let αtest : ℝ := max α₀ ((-p₀ - 1) / p₁)
        have hαtest_ge : α₀ ≤ αtest := le_max_left _ _
        have hαtest_bd : (-p₀ - 1) / p₁ ≤ αtest := le_max_right _ _
        have hmul : p₁ * αtest ≤ p₁ * ((-p₀ - 1) / p₁) :=
          mul_le_mul_of_nonpos_left hαtest_bd hp₁_neg.le
        have hdiv : p₁ * ((-p₀ - 1) / p₁) = -p₀ - 1 := mul_div_cancel₀ _ hp₁_neg.ne
        have hf_neg : f αtest ≤ -1 := by
          rw [hquad αtest hαtest_ge, ← hp₂_zero, zero_mul, add_zero]
          linarith
        linarith [spMrnsdLineObj_nonneg A b lam x s αtest]
      obtain ⟨αStar, hmem, hmin⟩ :=
        isCompact_Icc.exists_isMinOn ⟨0, Set.left_mem_Icc.mpr hα₀_nn⟩ hf_cont.continuousOn
      refine ⟨αStar, hset.symm ▸ Set.mem_Ici.mpr hmem.1, ?_⟩
      rw [isSpMrnsdOptimalStep_iff, hset]
      intro α hα
      rcases le_or_gt α α₀ with hle | hgt
      · exact hmin ⟨hα, hle⟩
      · have hα₀_mem : α₀ ∈ Set.Icc 0 α₀ := Set.right_mem_Icc.mpr hα₀_nn
        have hle_tail : f α₀ ≤ f α := by
          rw [hquad α₀ le_rfl, hquad α hgt.le, ← hp₂_zero, zero_mul, zero_mul, add_zero, add_zero]
          linarith [mul_le_mul_of_nonneg_left hgt.le hp₁_nn]
        exact (hmin hα₀_mem).trans hle_tail
    · let M : ℝ := f α₀
      have hM_nn : 0 ≤ M := spMrnsdLineObj_nonneg A b lam x s α₀
      let R : ℝ := max α₀ (max 1 ((|p₁| + M + 1) / p₂))
      have hα₀_le_R : α₀ ≤ R := le_max_left _ _
      have hR_nn : 0 ≤ R := hα₀_nn.trans hα₀_le_R
      obtain ⟨αStar, hmem, hmin⟩ :=
        isCompact_Icc.exists_isMinOn ⟨0, Set.left_mem_Icc.mpr hR_nn⟩ hf_cont.continuousOn
      refine ⟨αStar, hset.symm ▸ Set.mem_Ici.mpr hmem.1, ?_⟩
      rw [isSpMrnsdOptimalStep_iff, hset]
      intro α hα
      rcases le_or_gt α R with hle | hgt
      · exact hmin ⟨hα, hle⟩
      · have h1_le_α : 1 ≤ α := (le_max_left _ _ |>.trans (le_max_right _ _)).trans hgt.le
        have hbd_le_α : (|p₁| + M + 1) / p₂ ≤ α :=
          (le_max_right _ _ |>.trans (le_max_right _ _)).trans hgt.le
        have hα₀_le_α : α₀ ≤ α := hα₀_le_R.trans hgt.le
        have hmul1 : |p₁| + M + 1 ≤ p₂ * α := by
          have := (div_le_iff₀ hp₂_pos).mp hbd_le_α
          linarith
        have hlin_low : -(|p₁| * α) ≤ p₁ * α := by
          have h1 : -|p₁| ≤ p₁ := neg_abs_le p₁
          have h2 : (-|p₁|) * α ≤ p₁ * α := mul_le_mul_of_nonneg_right h1 hα
          linarith
        have hquad_big : M + 1 ≤ f α := by
          rw [hquad α hα₀_le_α]
          have hmul2 : (M + 1) * α ≤ (p₂ * α - |p₁|) * α :=
            mul_le_mul_of_nonneg_right (by linarith) hα
          have hmul3 : M + 1 ≤ (M + 1) * α := le_mul_of_one_le_right (by linarith) h1_le_α
          have hrew : (p₂ * α - |p₁|) * α = p₂ * α ^ 2 - |p₁| * α := by ring
          linarith
        have hα₀_mem : α₀ ∈ Set.Icc 0 R := ⟨hα₀_nn, hα₀_le_R⟩
        exact (hmin hα₀_mem).trans (by linarith)

end LineSearchAndAttainment

/-! ### 4. Algorithm 2 (`spMrnsdStep`, `spMrnsdIter`) and trajectory properties -/

section SpMrnsdAlgorithm

variable {m K : Type*} [Fintype m] [Fintype K]

/-- Optimal spMRNSD step size selecting a minimizer of `spMrnsdLineObj` over
`spMrnsdFeasibleSteps` when `x ≥ 0`, `0 ≤ lam`, and `NNLS.mrnsdDir A b x ≠ 0` (returning `0` when
`NNLS.mrnsdDir A b x = 0` or outside the feasible domain). -/
noncomputable def spMrnsdStepSize (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (x : EuclideanSpace ℝ K) : ℝ := by
  classical
  exact if h : x ∈ ProperCone.nonnegOrthant K ∧ 0 ≤ lam ∧ NNLS.mrnsdDir A b x ≠ 0 then
    (exists_isSpMrnsdOptimalStep A b h.2.1 h.1 (NNLS.mrnsdDir A b x)).choose
  else 0

lemma spMrnsdStepSize_def (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (x : EuclideanSpace ℝ K) :
    spMrnsdStepSize A b lam x = by
      classical
      exact if h : x ∈ ProperCone.nonnegOrthant K ∧ 0 ≤ lam ∧ NNLS.mrnsdDir A b x ≠ 0 then
        (exists_isSpMrnsdOptimalStep A b h.2.1 h.1 (NNLS.mrnsdDir A b x)).choose
      else 0 := by rfl

@[simp, grind =]
lemma spMrnsdStepSize_of_mrnsdDir_eq_zero {A : Matrix m K ℝ} {b : EuclideanSpace ℝ m}
    (lam : ℝ) {x : EuclideanSpace ℝ K} (hs : NNLS.mrnsdDir A b x = 0) :
    spMrnsdStepSize A b lam x = 0 := by
  classical
  simp [spMrnsdStepSize_def, hs]

/-- `spMrnsdStepSize A b lam x` is always nonnegative. -/
theorem spMrnsdStepSize_nonneg (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (x : EuclideanSpace ℝ K) : 0 ≤ spMrnsdStepSize A b lam x := by
  classical
  rw [spMrnsdStepSize_def]
  split_ifs with h
  · exact (exists_isSpMrnsdOptimalStep A b h.2.1 h.1 (NNLS.mrnsdDir A b x)).choose_spec.1.1
  · exact le_rfl

/-- For `x ∈ ProperCone.nonnegOrthant K` and `0 ≤ lam`, `spMrnsdStepSize A b lam x` belongs to
`spMrnsdFeasibleSteps lam x (NNLS.mrnsdDir A b x)`. -/
theorem spMrnsdStepSize_mem_spMrnsdFeasibleSteps {A : Matrix m K ℝ} {b : EuclideanSpace ℝ m}
    {lam : ℝ} {x : EuclideanSpace ℝ K} (hx : x ∈ ProperCone.nonnegOrthant K) (hlam : 0 ≤ lam) :
    spMrnsdStepSize A b lam x ∈ spMrnsdFeasibleSteps lam x (NNLS.mrnsdDir A b x) := by
  classical
  by_cases hs : NNLS.mrnsdDir A b x = 0
  · rw [spMrnsdStepSize_of_mrnsdDir_eq_zero lam hs]
    exact zero_mem_spMrnsdFeasibleSteps lam hx _
  · rw [spMrnsdStepSize_def, dite_eq_left_of_eq_true (eq_true ⟨hx, hlam, hs⟩)]
    exact (exists_isSpMrnsdOptimalStep A b hlam hx (NNLS.mrnsdDir A b x)).choose_spec.1

/-- For `x ∈ ProperCone.nonnegOrthant K` and `0 ≤ lam`, `spMrnsdStepSize A b lam x` is an optimal
step size (`IsSpMrnsdOptimalStep`) for `spMrnsdLineObj`. -/
theorem isSpMrnsdOptimalStep_spMrnsdStepSize {A : Matrix m K ℝ} {b : EuclideanSpace ℝ m}
    {lam : ℝ} {x : EuclideanSpace ℝ K} (hx : x ∈ ProperCone.nonnegOrthant K) (hlam : 0 ≤ lam) :
    IsSpMrnsdOptimalStep A b lam x (NNLS.mrnsdDir A b x) (spMrnsdStepSize A b lam x) := by
  classical
  by_cases hs : NNLS.mrnsdDir A b x = 0
  · rw [spMrnsdStepSize_of_mrnsdDir_eq_zero lam hs, isSpMrnsdOptimalStep_iff]
    intro α hα
    change spMrnsdLineObj A b lam x (NNLS.mrnsdDir A b x) 0 ≤
      spMrnsdLineObj A b lam x (NNLS.mrnsdDir A b x) α
    rw [spMrnsdLineObj_zero, spMrnsdLineObj_def]
    let y := spMrnsdCandidate lam x (NNLS.mrnsdDir A b x) α
    have hgrad_orth : ⟪NNLS.primalGrad A b x, y - x⟫ = 0 := by
      rw [PiLp.inner_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, WithLp.ofLp_sub, Pi.sub_apply]
      by_cases hxk : x.ofLp k = 0
      · have hyk : y.ofLp k = 0 := by
          simp only [y, spMrnsdCandidate_apply, hs, WithLp.ofLp_zero, Pi.zero_apply, mul_zero,
            add_zero, hxk]
          exact Real.softThreshold_zero_right_of_nonneg (mul_nonneg hα.1 hlam)
        rw [hyk, hxk, sub_zero, zero_mul]
      · have hdirk : -x.ofLp k * (NNLS.primalGrad A b x).ofLp k = 0 := by
          simpa [NNLS.mrnsdDir_apply] using
            congrArg (fun v : EuclideanSpace ℝ K ↦ v.ofLp k) hs
        have hgk : (NNLS.primalGrad A b x).ofLp k = 0 :=
          (mul_eq_zero.mp hdirk).resolve_left (neg_ne_zero.mpr hxk)
        rw [hgk, mul_zero]
    have hdiff := NNLS.primalObj_sub_primalObj A b x y
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ (y - x).ofLp)‖ ^ 2 := by positivity
    linarith
  · rw [spMrnsdStepSize_def, dite_eq_left_of_eq_true (eq_true ⟨hx, hlam, hs⟩)]
    exact (exists_isSpMrnsdOptimalStep A b hlam hx (NNLS.mrnsdDir A b x)).choose_spec.2

/-- Exact reduction of `spMrnsdStepSize` at `lam = 0` to `NNLS.mrnsdStepSize`. -/
theorem spMrnsdStepSize_zero_lam {A : Matrix m K ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ K} (hx : x ∈ ProperCone.nonnegOrthant K) :
    spMrnsdStepSize A b 0 x = NNLS.mrnsdStepSize A b x := by
  by_cases hs : NNLS.mrnsdDir A b x = 0
  · rw [spMrnsdStepSize_of_mrnsdDir_eq_zero 0 hs, NNLS.mrnsdStepSize_of_mrnsdDir_eq_zero hs]
  · have hopt := isSpMrnsdOptimalStep_spMrnsdStepSize (A := A) (b := b) hx le_rfl
    have hmem_mrnsd :
        spMrnsdStepSize A b 0 x ∈ NNLS.mrnsdFeasibleSteps x (NNLS.mrnsdDir A b x) := by
      simpa [spMrnsdFeasibleSteps_zero_lam] using spMrnsdStepSize_mem_spMrnsdFeasibleSteps
        (A := A) (b := b) hx le_rfl
    have hmem_sp : NNLS.mrnsdStepSize A b x ∈ spMrnsdFeasibleSteps 0 x (NNLS.mrnsdDir A b x) := by
      rw [spMrnsdFeasibleSteps_zero_lam]
      exact NNLS.mrnsdStepSize_mem_mrnsdFeasibleSteps hx
    by_contra hne
    have hlt := NNLS.primalObj_mrnsdStep_lt hx hs hmem_mrnsd hne
    have hle := hopt hmem_sp
    simp only [Set.mem_ofPred_eq, spMrnsdLineObj_zero_lam] at hle
    rw [NNLS.mrnsdStep_def] at hlt
    linarith

/-- Single-step spMRNSD update `x ↦ S_{α* λ}(x + α* s)` along `s = NNLS.mrnsdDir A b x`. -/
noncomputable def spMrnsdStep (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (x : EuclideanSpace ℝ K) : EuclideanSpace ℝ K :=
  spMrnsdCandidate lam x (NNLS.mrnsdDir A b x) (spMrnsdStepSize A b lam x)

lemma spMrnsdStep_def (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (x : EuclideanSpace ℝ K) :
    spMrnsdStep A b lam x =
      spMrnsdCandidate lam x (NNLS.mrnsdDir A b x) (spMrnsdStepSize A b lam x) := by rfl

@[simp, grind =]
lemma spMrnsdStep_apply (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (x : EuclideanSpace ℝ K) (k : K) :
    (spMrnsdStep A b lam x).ofLp k =
      Real.softThreshold (spMrnsdStepSize A b lam x * lam)
        (x.ofLp k + spMrnsdStepSize A b lam x * (NNLS.mrnsdDir A b x).ofLp k) := by
  rw [spMrnsdStep_def, spMrnsdCandidate_apply]

lemma spMrnsdStep_of_mrnsdDir_eq_zero {A : Matrix m K ℝ} {b : EuclideanSpace ℝ m}
    (lam : ℝ) {x : EuclideanSpace ℝ K} (hs : NNLS.mrnsdDir A b x = 0) :
    spMrnsdStep A b lam x = x := by
  simp [spMrnsdStep_def, hs]

/-- Single-step non-negativity preservation for `spMrnsdStep`. -/
theorem spMrnsdStep_mem_nonnegOrthant {A : Matrix m K ℝ} {b : EuclideanSpace ℝ m}
    {lam : ℝ} {x : EuclideanSpace ℝ K} (hx : x ∈ ProperCone.nonnegOrthant K) (hlam : 0 ≤ lam) :
    spMrnsdStep A b lam x ∈ ProperCone.nonnegOrthant K :=
  (spMrnsdCandidate_mem_nonnegOrthant_iff hx hlam (spMrnsdStepSize_nonneg A b lam x)).mpr
    (spMrnsdStepSize_mem_spMrnsdFeasibleSteps hx hlam)

/-- Exact reduction of `spMrnsdStep` at `lam = 0` to `NNLS.mrnsdStep`. -/
theorem spMrnsdStep_zero_lam {A : Matrix m K ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ K} (hx : x ∈ ProperCone.nonnegOrthant K) :
    spMrnsdStep A b 0 x = NNLS.mrnsdStep A b x := by
  rw [spMrnsdStep_def, spMrnsdCandidate_zero_lam, spMrnsdStepSize_zero_lam hx, NNLS.mrnsdStep_def]

/-- Monotone least-squares residual decrease of a single spMRNSD update on
`ProperCone.nonnegOrthant K`. -/
theorem primalObj_spMrnsdStep_le {A : Matrix m K ℝ} {b : EuclideanSpace ℝ m}
    {lam : ℝ} {x : EuclideanSpace ℝ K} (hx : x ∈ ProperCone.nonnegOrthant K) (hlam : 0 ≤ lam) :
    NNLS.primalObj A b (spMrnsdStep A b lam x) ≤ NNLS.primalObj A b x := by
  have hle := isSpMrnsdOptimalStep_spMrnsdStepSize (A := A) (b := b) hx hlam
    (zero_mem_spMrnsdFeasibleSteps lam hx (NNLS.mrnsdDir A b x))
  simpa [spMrnsdStep_def, spMrnsdLineObj_def] using hle

/-- At an exact global minimizer `spMrnsdStep A b lam x` of the scalar line search, non-increase of
the least-squares objective forces `⟪spMrnsdStep A b lam x - x, NNLS.primalGrad A b x⟫ ≤ 0`. -/
theorem inner_spMrnsdStep_sub_primalGrad_nonpos {A : Matrix m K ℝ} {b : EuclideanSpace ℝ m}
    {lam : ℝ} {x : EuclideanSpace ℝ K} (hx : x ∈ ProperCone.nonnegOrthant K) (hlam : 0 ≤ lam) :
    ⟪spMrnsdStep A b lam x - x, NNLS.primalGrad A b x⟫ ≤ 0 := by
  have hobj := primalObj_spMrnsdStep_le (A := A) (b := b) hx hlam
  have hexp := NNLS.primalObj_sub_primalObj A b x (spMrnsdStep A b lam x)
  have hsq : 0 ≤ (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ (spMrnsdStep A b lam x - x).ofLp)‖ ^ 2 := by
    positivity
  rw [real_inner_comm] at hexp
  linarith

/-- Zero-coordinate absorption for any nonnegative step along `NNLS.mrnsdDir A b x`: if `x_k = 0`,
`0 ≤ lam`, and `0 ≤ α`, then `(spMrnsdCandidate lam x (NNLS.mrnsdDir A b x) α)_k = 0`. -/
theorem spMrnsdCandidate_mrnsdDir_apply_eq_zero (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m)
    {lam α : ℝ} (hlam : 0 ≤ lam) (hα : 0 ≤ α) {x : EuclideanSpace ℝ K} {k : K}
    (hxk : x.ofLp k = 0) :
    (spMrnsdCandidate lam x (NNLS.mrnsdDir A b x) α).ofLp k = 0 := by
  rw [spMrnsdCandidate_apply, NNLS.mrnsdDir_apply, hxk, neg_zero, zero_mul, mul_zero, add_zero]
  exact Real.softThreshold_zero_right_of_nonneg (mul_nonneg hα hlam)

/-- Zero-coordinate absorption for a single spMRNSD step: if `0 ≤ lam` and `x_k = 0`, then
`(spMrnsdStep A b lam x)_k = 0`. -/
theorem spMrnsdStep_apply_eq_zero_of_eq_zero (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m)
    {lam : ℝ} (hlam : 0 ≤ lam) {x : EuclideanSpace ℝ K} {k : K} (hxk : x.ofLp k = 0) :
    (spMrnsdStep A b lam x).ofLp k = 0 :=
  spMrnsdCandidate_mrnsdDir_apply_eq_zero A b hlam (spMrnsdStepSize_nonneg A b lam x) hxk

/-- Iterated spMRNSD trajectory `t ↦ (spMrnsdStep A b lam)^[t] x₀` starting from `x₀`. -/
noncomputable def spMrnsdIter (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (x₀ : EuclideanSpace ℝ K) : ℕ → EuclideanSpace ℝ K
  | 0 => x₀
  | t + 1 => spMrnsdStep A b lam (spMrnsdIter A b lam x₀ t)

lemma spMrnsdIter_def (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (x₀ : EuclideanSpace ℝ K) (t : ℕ) :
    spMrnsdIter A b lam x₀ t = (spMrnsdStep A b lam)^[t] x₀ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [spMrnsdIter, ih, Function.iterate_succ_apply']

@[simp, grind =]
lemma spMrnsdIter_zero (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (x₀ : EuclideanSpace ℝ K) : spMrnsdIter A b lam x₀ 0 = x₀ := by rfl

@[simp, grind =]
lemma spMrnsdIter_succ (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (x₀ : EuclideanSpace ℝ K) (t : ℕ) :
    spMrnsdIter A b lam x₀ (t + 1) = spMrnsdStep A b lam (spMrnsdIter A b lam x₀ t) := by rfl

/-- Non-negativity preservation along the entire spMRNSD trajectory `spMrnsdIter`. -/
theorem spMrnsdIter_mem_nonnegOrthant {A : Matrix m K ℝ} {b : EuclideanSpace ℝ m}
    {lam : ℝ} {x₀ : EuclideanSpace ℝ K} (hx₀ : x₀ ∈ ProperCone.nonnegOrthant K) (hlam : 0 ≤ lam)
    (t : ℕ) :
    spMrnsdIter A b lam x₀ t ∈ ProperCone.nonnegOrthant K := by
  induction t with
  | zero => exact hx₀
  | succ t ih => exact spMrnsdStep_mem_nonnegOrthant ih hlam

/-- Exact reduction of `spMrnsdIter` at `lam = 0` to `NNLS.mrnsdIter`. -/
theorem spMrnsdIter_zero_lam {A : Matrix m K ℝ} {b : EuclideanSpace ℝ m}
    {x₀ : EuclideanSpace ℝ K} (hx₀ : x₀ ∈ ProperCone.nonnegOrthant K) (t : ℕ) :
    spMrnsdIter A b 0 x₀ t = NNLS.mrnsdIter A b x₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [spMrnsdIter_succ, NNLS.mrnsdIter_succ, ih]
    exact spMrnsdStep_zero_lam (NNLS.mrnsdIter_mem_nonnegOrthant hx₀ t)

/-- Zero-coordinate absorption along the entire spMRNSD trajectory: if `0 ≤ lam` and `x₀_k = 0`,
then `(spMrnsdIter A b lam x₀ t)_k = 0` for all `t : ℕ`. -/
theorem spMrnsdIter_apply_eq_zero_of_eq_zero (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m)
    {lam : ℝ} (hlam : 0 ≤ lam) {x₀ : EuclideanSpace ℝ K} {k : K} (hx₀k : x₀.ofLp k = 0)
    (t : ℕ) :
    (spMrnsdIter A b lam x₀ t).ofLp k = 0 := by
  induction t with
  | zero => exact hx₀k
  | succ t ih => exact spMrnsdStep_apply_eq_zero_of_eq_zero A b hlam ih

/-- Monotone decrease of the least-squares objective along every feasible spMRNSD trajectory. -/
theorem antitone_primalObj_spMrnsdIter {A : Matrix m K ℝ} {b : EuclideanSpace ℝ m}
    {lam : ℝ} {x₀ : EuclideanSpace ℝ K} (hx₀ : x₀ ∈ ProperCone.nonnegOrthant K) (hlam : 0 ≤ lam) :
    Antitone (fun t ↦ NNLS.primalObj A b (spMrnsdIter A b lam x₀ t)) :=
  antitone_nat_of_succ_le fun t ↦
    primalObj_spMrnsdStep_le (spMrnsdIter_mem_nonnegOrthant hx₀ hlam t) hlam

/-- Monotonic support shrinkage (`nnzVec` antitone) along every spMRNSD trajectory with `0 ≤ lam`.
-/
theorem antitone_nnzVec_spMrnsdIter (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m)
    {lam : ℝ} (hlam : 0 ≤ lam) (x₀ : EuclideanSpace ℝ K) :
    Antitone (fun t ↦ nnzVec (fun k ↦ (spMrnsdIter A b lam x₀ t) k)) :=
  antitone_nat_of_succ_le fun _ ↦ nnzVec_mono_support fun _ hne hzero ↦
    hne (spMrnsdStep_apply_eq_zero_of_eq_zero A b hlam hzero)

end SpMrnsdAlgorithm

/-! ### 5. Concrete `Fin 2` witnesses -/

section FinTwoWitnesses

private lemma primalGrad_one_fin_two (b x : EuclideanSpace ℝ (Fin 2)) :
    NNLS.primalGrad (1 : Matrix (Fin 2) (Fin 2) ℝ) b x = x - b := by
  ext j
  fin_cases j <;> simp [NNLS.primalGrad_apply, PiLp.inner_apply, Matrix.one_apply]

/-- **Larger step size and strictly sparser update witness on `Fin 2`**: for `A = 1`,
`b = !₂[-1, -2]`, `x = !₂[1, 2]`, and `lam = 3 / 2`, we have `NNLS.mrnsdStepSize = 1 / 4`,
`NNLS.mrnsdBoundaryBound x s < spMrnsdBoundaryBound lam x s` (`1 / 4 < 4 / 13`), every feasible
optimal spMRNSD step `αStar` satisfies `1 / 4 < αStar` (with `spMrnsdStepSize A b lam x` included),
and the resulting spMRNSD iterate has strictly fewer nonzero entries than using the MRNSD step
size. -/
theorem spMrnsd_larger_step_and_sparser_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 2) := !₂[-1, -2]
    let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 2]
    let lam : ℝ := 3 / 2
    let s := NNLS.mrnsdDir A b x
    0 < lam ∧ (∀ k : Fin 2, 0 < x k) ∧
      NNLS.mrnsdBoundaryBound x s < spMrnsdBoundaryBound lam x s ∧
      (∀ αStar ∈ spMrnsdFeasibleSteps lam x s, IsSpMrnsdOptimalStep A b lam x s αStar →
        NNLS.mrnsdStepSize A b x < αStar ∧
          nnzVec (fun k ↦ (spMrnsdCandidate lam x s αStar) k) <
            nnzVec (fun k ↦ (spMrnsdCandidate lam x s (NNLS.mrnsdStepSize A b x)) k)) ∧
      NNLS.mrnsdStepSize A b x < spMrnsdStepSize A b lam x ∧
      nnzVec (fun k ↦ (spMrnsdStep A b lam x) k) <
        nnzVec (fun k ↦ (spMrnsdCandidate lam x s (NNLS.mrnsdStepSize A b x)) k) := by
  intro A b x lam s
  have hlam_pos : 0 < lam := by norm_num [lam]
  have hx_pos : ∀ k : Fin 2, 0 < x k := fun k ↦ by fin_cases k <;> norm_num [x]
  have hx_nn : x ∈ ProperCone.nonnegOrthant (Fin 2) := fun k ↦ (hx_pos k).le
  have hs_eq : s = !₂[-2, -8] := by
    ext k
    rw [show s = NNLS.mrnsdDir A b x from rfl, NNLS.mrnsdDir_apply, primalGrad_one_fin_two]
    fin_cases k <;> simp [b, x] <;> norm_num
  have hmrnsd_bd : NNLS.mrnsdBoundaryBound x s = ENNReal.ofReal (1 / 4 : ℝ) := by
    rw [hs_eq, NNLS.mrnsdBoundaryBound_def]
    refine le_antisymm ?_ (le_iInf fun ⟨k, _⟩ ↦ ?_)
    · have hle := iInf_le
        (fun k : {k : Fin 2 // (!₂[-2, -8] : EuclideanSpace ℝ (Fin 2)).ofLp k < 0} ↦
          ENNReal.ofReal (-x.ofLp k.1 / (!₂[-2, -8] : EuclideanSpace ℝ (Fin 2)).ofLp k.1))
        ⟨1, by norm_num⟩
      refine hle.trans_eq ?_
      congr 1
      dsimp only [x]
      norm_num
    · fin_cases k <;> exact ENNReal.ofReal_le_ofReal (by dsimp only [x]; norm_num)
  have hsp_bd : spMrnsdBoundaryBound lam x s = ENNReal.ofReal (4 / 13 : ℝ) := by
    rw [hs_eq, spMrnsdBoundaryBound_def]
    refine le_antisymm ?_ (le_iInf fun ⟨k, _⟩ ↦ ?_)
    · have hle := iInf_le
        (fun k : {k : Fin 2 // (!₂[-2, -8] : EuclideanSpace ℝ (Fin 2)).ofLp k < -lam} ↦
          ENNReal.ofReal (-x.ofLp k.1 / ((!₂[-2, -8] : EuclideanSpace ℝ (Fin 2)).ofLp k.1 + lam)))
        ⟨1, by norm_num [lam]⟩
      refine hle.trans_eq ?_
      congr 1
      dsimp only [x, lam]
      norm_num
    · fin_cases k <;> exact ENNReal.ofReal_le_ofReal (by dsimp only [x, lam]; norm_num)
  have hbd_lt : NNLS.mrnsdBoundaryBound x s < spMrnsdBoundaryBound lam x s := by
    rw [hmrnsd_bd, hsp_bd]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  have hs_ne : s ≠ 0 := by
    rw [hs_eq]
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    simp at h1
  have hunc : NNLS.mrnsdUncStep A b x = 9 / 17 := by
    rw [NNLS.mrnsdUncStep_def, show NNLS.mrnsdDir A b x = s from rfl, hs_eq,
      primalGrad_one_fin_two, EuclideanSpace.norm_sq_eq]
    simp [PiLp.inner_apply, Fin.sum_univ_two, A, b, x]
    norm_num
  have hmrnsd_step : NNLS.mrnsdStepSize A b x = 1 / 4 := by
    rw [NNLS.mrnsdStepSize_of_mrnsdDir_ne_zero hs_ne,
      show NNLS.mrnsdDir A b x = s from rfl, hunc, hmrnsd_bd,
      min_eq_right (ENNReal.ofReal_le_ofReal (by norm_num)), ENNReal.toReal_ofReal (by norm_num)]
  have hcand_mrnsd : spMrnsdCandidate lam x s (NNLS.mrnsdStepSize A b x) = !₂[1 / 8, 0] := by
    ext k
    rw [spMrnsdCandidate_apply, hmrnsd_step, hs_eq]
    fin_cases k
    · have hst : Real.softThreshold (1 / 4 * lam) (x.ofLp 0 + 1 / 4 * (-2)) = 1 / 8 := by
        rw [Real.softThreshold_of_ge (by norm_num [lam]) (by norm_num [x, lam])]
        norm_num [x, lam]
      simpa [x, lam] using hst
    · have hst : Real.softThreshold (1 / 4 * lam) (x.ofLp 1 + 1 / 4 * (-8)) = 0 := by
        rw [Real.softThreshold_of_abs_le (by norm_num [x, lam])]
      simpa [x, lam] using hst
  have hmrnsd_ne : (fun k ↦ (spMrnsdCandidate lam x s (NNLS.mrnsdStepSize A b x)) k) ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    simp [hcand_mrnsd] at h00
  have hnnz_mrnsd_pos :
      0 < nnzVec (fun k ↦ (spMrnsdCandidate lam x s (NNLS.mrnsdStepSize A b x)) k) :=
    nnzVec_pos_iff.mpr hmrnsd_ne
  have hfeas_u : (4 / 13 : ℝ) ∈ spMrnsdFeasibleSteps lam x s := by
    rw [← ofReal_le_spMrnsdBoundaryBound_iff hx_nn (by norm_num), hsp_bd]
  have hcand_u : spMrnsdCandidate lam x s (4 / 13) = 0 := by
    ext k
    rw [spMrnsdCandidate_apply, hs_eq]
    fin_cases k
    · simp only [WithLp.ofLp_zero, Pi.zero_apply]
      exact Real.softThreshold_of_abs_le (by norm_num [x, lam])
    · simp only [WithLp.ofLp_zero, Pi.zero_apply]
      exact Real.softThreshold_of_abs_le (by norm_num [x, lam])
  have hobj_u : spMrnsdLineObj A b lam x s (4 / 13) = 5 / 2 := by
    rw [spMrnsdLineObj_def, hcand_u, NNLS.primalObj_def, EuclideanSpace.real_norm_sq_eq]
    simp [A, b, Fin.sum_univ_two]
    norm_num
  have hopt_prop :
      ∀ αStar ∈ spMrnsdFeasibleSteps lam x s, IsSpMrnsdOptimalStep A b lam x s αStar →
        NNLS.mrnsdStepSize A b x < αStar ∧
          nnzVec (fun k ↦ (spMrnsdCandidate lam x s αStar) k) <
            nnzVec (fun k ↦ (spMrnsdCandidate lam x s (NNLS.mrnsdStepSize A b x)) k) := by
    intro αStar hfeas hopt
    have hle_u : spMrnsdLineObj A b lam x s αStar ≤ 5 / 2 := hobj_u ▸ hopt hfeas_u
    have hy_nn : spMrnsdCandidate lam x s αStar ∈ ProperCone.nonnegOrthant (Fin 2) :=
      (spMrnsdCandidate_mem_nonnegOrthant_iff hx_nn hlam_pos.le hfeas.1).mpr hfeas
    have hobj_exp : spMrnsdLineObj A b lam x s αStar =
        (1 / 2 : ℝ) * (((spMrnsdCandidate lam x s αStar).ofLp 0 + 1) ^ 2 +
          ((spMrnsdCandidate lam x s αStar).ofLp 1 + 2) ^ 2) := by
      rw [spMrnsdLineObj_def, NNLS.primalObj_def, EuclideanSpace.real_norm_sq_eq]
      simp [A, b, Fin.sum_univ_two]
    have hy0_zero : (spMrnsdCandidate lam x s αStar).ofLp 0 = 0 := by nlinarith [hy_nn 0, hy_nn 1]
    have hy1_zero : (spMrnsdCandidate lam x s αStar).ofLp 1 = 0 := by nlinarith [hy_nn 0, hy_nn 1]
    have hy_zero : spMrnsdCandidate lam x s αStar = 0 := by
      ext k; fin_cases k <;> [exact hy0_zero; exact hy1_zero]
    have hdz0 : |x.ofLp 0 + αStar * s.ofLp 0| ≤ αStar * lam := by
      rw [← Real.softThreshold_eq_zero_iff (mul_nonneg hfeas.1 hlam_pos.le),
        ← spMrnsdCandidate_apply]
      exact hy0_zero
    have hα_ge : (2 / 7 : ℝ) ≤ αStar := by
      have h1 := (abs_le.mp hdz0).2
      have hx0 : x.ofLp 0 = 1 := rfl
      have hs0 : s.ofLp 0 = -2 := by rw [hs_eq]; rfl
      rw [hx0, hs0] at h1
      dsimp only [lam] at h1
      linarith
    have hlt_step : NNLS.mrnsdStepSize A b x < αStar := by rw [hmrnsd_step]; linarith
    have hnnz_zero : nnzVec (fun k ↦ (spMrnsdCandidate lam x s αStar) k) = 0 := by
      rw [hy_zero]
      exact nnzVec_zero
    exact ⟨hlt_step, hnnz_zero.symm ▸ hnnz_mrnsd_pos⟩
  have hsp_prop := hopt_prop (spMrnsdStepSize A b lam x)
    (spMrnsdStepSize_mem_spMrnsdFeasibleSteps hx_nn hlam_pos.le)
    (isSpMrnsdOptimalStep_spMrnsdStepSize hx_nn hlam_pos.le)
  exact ⟨hlam_pos, hx_pos, hbd_lt, hopt_prop, hsp_prop.1, hsp_prop.2⟩

/-- **Smaller optimal step size witness on `Fin 2`**: for `A = 1`, `b = !₂[1, 1]`, `x = !₂[2, 2]`,
and `lam = 1`, the unique feasible optimal spMRNSD step size is `αStar = 1 / 3`, which is strictly
smaller than the standard MRNSD step size `NNLS.mrnsdStepSize A b x = 1 / 2`. -/
theorem spMrnsd_smaller_step_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let x : EuclideanSpace ℝ (Fin 2) := !₂[2, 2]
    let lam : ℝ := 1
    let s := NNLS.mrnsdDir A b x
    0 < lam ∧ (∀ k : Fin 2, 0 < x k) ∧
      (∃! αStar : ℝ,
        αStar ∈ spMrnsdFeasibleSteps lam x s ∧ IsSpMrnsdOptimalStep A b lam x s αStar) ∧
      (∀ αStar ∈ spMrnsdFeasibleSteps lam x s, IsSpMrnsdOptimalStep A b lam x s αStar →
        αStar = 1 / 3 ∧ αStar < NNLS.mrnsdStepSize A b x) ∧
      spMrnsdStepSize A b lam x = 1 / 3 ∧
      spMrnsdStepSize A b lam x < NNLS.mrnsdStepSize A b x := by
  intro A b x lam s
  have hlam_pos : 0 < lam := by norm_num [lam]
  have hx_pos : ∀ k : Fin 2, 0 < x k := fun k ↦ by fin_cases k <;> norm_num [x]
  have hx_nn : x ∈ ProperCone.nonnegOrthant (Fin 2) := fun k ↦ (hx_pos k).le
  have hs_eq : s = !₂[-2, -2] := by
    ext k
    rw [show s = NNLS.mrnsdDir A b x from rfl, NNLS.mrnsdDir_apply, primalGrad_one_fin_two]
    fin_cases k <;> simp [b, x] <;> norm_num
  have hs_ne : s ≠ 0 := by
    rw [hs_eq]
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    simp at h1
  have hmrnsd_bd : NNLS.mrnsdBoundaryBound x s = ENNReal.ofReal 1 := by
    rw [hs_eq, NNLS.mrnsdBoundaryBound_def]
    refine le_antisymm ?_ (le_iInf fun ⟨k, _⟩ ↦ ?_)
    · have hle := iInf_le
        (fun k : {k : Fin 2 // (!₂[-2, -2] : EuclideanSpace ℝ (Fin 2)).ofLp k < 0} ↦
          ENNReal.ofReal (-x.ofLp k.1 / (!₂[-2, -2] : EuclideanSpace ℝ (Fin 2)).ofLp k.1))
        ⟨0, by norm_num⟩
      refine hle.trans_eq ?_
      congr 1
      dsimp only [x]
      norm_num
    · fin_cases k <;> exact ENNReal.ofReal_le_ofReal (by dsimp only [x]; norm_num)
  have hunc : NNLS.mrnsdUncStep A b x = 1 / 2 := by
    rw [NNLS.mrnsdUncStep_def, show NNLS.mrnsdDir A b x = s from rfl, hs_eq,
      primalGrad_one_fin_two, EuclideanSpace.norm_sq_eq]
    simp [PiLp.inner_apply, Fin.sum_univ_two, A, b, x]
    norm_num
  have hmrnsd_step : NNLS.mrnsdStepSize A b x = 1 / 2 := by
    rw [NNLS.mrnsdStepSize_of_mrnsdDir_ne_zero hs_ne,
      show NNLS.mrnsdDir A b x = s from rfl, hunc, hmrnsd_bd,
      min_eq_left (ENNReal.ofReal_le_ofReal (by norm_num)), ENNReal.toReal_ofReal (by norm_num)]
  have hfeas_oneThird : (1 / 3 : ℝ) ∈ spMrnsdFeasibleSteps lam x s := by
    rw [mem_spMrnsdFeasibleSteps_iff]
    refine ⟨by norm_num, fun k hsk ↦ ?_⟩
    rw [hs_eq] at hsk ⊢
    fin_cases k <;> simp [x, lam] <;> norm_num
  have hcand_oneThird : spMrnsdCandidate lam x s (1 / 3) = b := by
    ext k
    rw [spMrnsdCandidate_apply, hs_eq]
    fin_cases k <;>
      · have hst : Real.softThreshold (1 / 3 * lam) (2 + 1 / 3 * (-2)) = 1 := by
          rw [Real.softThreshold_of_ge (by norm_num [lam]) (by norm_num [lam])]
          norm_num [lam]
        simpa [x, b, lam] using hst
  have hobj_oneThird : spMrnsdLineObj A b lam x s (1 / 3) = 0 := by
    rw [spMrnsdLineObj_def, hcand_oneThird, NNLS.primalObj_def]
    simp [A, b]
  have hopt_oneThird : IsSpMrnsdOptimalStep A b lam x s (1 / 3) := by
    intro α _
    rw [hobj_oneThird]
    exact spMrnsdLineObj_nonneg A b lam x s α
  have huniq : ∀ α : ℝ, α ∈ spMrnsdFeasibleSteps lam x s →
      IsSpMrnsdOptimalStep A b lam x s α → α = 1 / 3 := by
    intro α hfeas hopt
    have hle0 : spMrnsdLineObj A b lam x s α ≤ 0 := hobj_oneThird ▸ hopt hfeas_oneThird
    have h0 : spMrnsdLineObj A b lam x s α = 0 :=
      le_antisymm hle0 (spMrnsdLineObj_nonneg A b lam x s α)
    rw [spMrnsdLineObj_def, NNLS.primalObj_def, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero,
      sub_eq_zero] at h0
    have hvec : WithLp.toLp 2 (A *ᵥ (spMrnsdCandidate lam x s α).ofLp) = b :=
      h0.resolve_left (by norm_num)
    have hc0 : (spMrnsdCandidate lam x s α).ofLp 0 = 1 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hvec
      simpa [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    rw [spMrnsdCandidate_apply, hs_eq] at hc0
    have hst : Real.softThreshold (α * lam) (2 + α * (-2)) = 1 := by simpa [x] using hc0
    have hlt : α * lam < 2 + α * (-2) :=
      (Real.softThreshold_pos_iff (mul_nonneg hfeas.1 hlam_pos.le)).mp (by linarith)
    rw [Real.softThreshold_of_ge (mul_nonneg hfeas.1 hlam_pos.le) hlt.le] at hst
    dsimp only [lam] at hst
    linarith
  have hsp_eq : spMrnsdStepSize A b lam x = 1 / 3 :=
    huniq _ (spMrnsdStepSize_mem_spMrnsdFeasibleSteps hx_nn hlam_pos.le)
      (isSpMrnsdOptimalStep_spMrnsdStepSize hx_nn hlam_pos.le)
  have hopt_all : ∀ αStar ∈ spMrnsdFeasibleSteps lam x s,
      IsSpMrnsdOptimalStep A b lam x s αStar →
        αStar = 1 / 3 ∧ αStar < NNLS.mrnsdStepSize A b x := by
    intro αStar hfeas hopt
    have heq := huniq αStar hfeas hopt
    refine ⟨heq, ?_⟩
    rw [heq, hmrnsd_step]
    norm_num
  refine ⟨hlam_pos, hx_pos, ⟨1 / 3, ⟨hfeas_oneThird, hopt_oneThird⟩, ?_⟩, hopt_all, hsp_eq, ?_⟩
  · rintro α ⟨hfeas, hopt⟩
    exact huniq α hfeas hopt
  · rw [hsp_eq, hmrnsd_step]
    norm_num

/-- **Section 4.4 non-descent witness in `x`-space on `Fin 2`**: for `A = 1`, `b = !₂[2, 3]`,
`x = !₂[1, 1]`, `lam = 3`, and feasible step size `α = 1 / 2`, the MRNSD search direction
`s = NNLS.mrnsdDir A b x = !₂[1, 2]` is a strict descent direction (`⟪s, ∇f(x)⟫ = -5 < 0`), yet
soft thresholding turns the `x`-space displacement `d = spMrnsdCandidate lam x s α - x =
!₂[-1, -1/2]` into a strict non-descent direction (`⟪d, ∇f(x)⟫ = 2 > 0`) with nonzero iterate
`!₂[0, 1/2]`. -/
theorem spMrnsd_nondescent_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 2) := !₂[2, 3]
    let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let lam : ℝ := 3
    let α : ℝ := 1 / 2
    let s := NNLS.mrnsdDir A b x
    let d := spMrnsdCandidate lam x s α - x
    0 < lam ∧ (∀ k : Fin 2, 0 < x k) ∧ 0 < α ∧
      α ∈ spMrnsdFeasibleSteps lam x s ∧
      spMrnsdCandidate lam x s α ∈ ProperCone.nonnegOrthant (Fin 2) ∧
      spMrnsdCandidate lam x s α ≠ 0 ∧
      ⟪s, NNLS.primalGrad A b x⟫ < 0 ∧
      0 < ⟪d, NNLS.primalGrad A b x⟫ := by
  intro A b x lam α s d
  have hlam_pos : 0 < lam := by norm_num [lam]
  have hx_pos : ∀ k : Fin 2, 0 < x k := fun k ↦ by fin_cases k <;> norm_num [x]
  have hx_nn : x ∈ ProperCone.nonnegOrthant (Fin 2) := fun k ↦ (hx_pos k).le
  have hα_pos : 0 < α := by norm_num [α]
  have hg_eq : NNLS.primalGrad A b x = !₂[-1, -2] := by
    ext k
    rw [primalGrad_one_fin_two]
    fin_cases k <;> simp [b, x] <;> norm_num
  have hs_eq : s = !₂[1, 2] := by
    ext k
    rw [show s = NNLS.mrnsdDir A b x from rfl, NNLS.mrnsdDir_apply, hg_eq]
    fin_cases k <;> simp [x]
  have hbd_top : spMrnsdBoundaryBound lam x s = ⊤ := by
    rw [hs_eq]
    exact spMrnsdBoundaryBound_eq_top_of_forall_ge fun k ↦ by fin_cases k <;> norm_num [lam]
  have hfeas : α ∈ spMrnsdFeasibleSteps lam x s := by
    rw [spMrnsdFeasibleSteps_eq_Ici_of_eq_top hx_nn hbd_top]
    exact hα_pos.le
  have hcand_nn : spMrnsdCandidate lam x s α ∈ ProperCone.nonnegOrthant (Fin 2) :=
    (spMrnsdCandidate_mem_nonnegOrthant_iff hx_nn hlam_pos.le hα_pos.le).mpr hfeas
  have hcand_eq : spMrnsdCandidate lam x s α = !₂[0, (1 / 2 : ℝ)] := by
    ext k
    rw [spMrnsdCandidate_apply, hs_eq]
    fin_cases k
    · have hst : Real.softThreshold (α * lam) (1 + α * 1) = 0 := by
        rw [Real.softThreshold_of_abs_le (by norm_num [α, lam])]
      simpa [x, α, lam] using hst
    · have hst : Real.softThreshold (α * lam) (1 + α * 2) = 1 / 2 := by
        rw [Real.softThreshold_of_ge (by norm_num [α, lam]) (by norm_num [α, lam])]
        norm_num [α, lam]
      simpa [x, α, lam] using hst
  have hcand_ne : spMrnsdCandidate lam x s α ≠ 0 := by
    rw [hcand_eq]
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h0
    simp at h1
  have hs_grad : ⟪s, NNLS.primalGrad A b x⟫ < 0 := by
    rw [hs_eq, hg_eq, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num
  have hd_grad : 0 < ⟪d, NNLS.primalGrad A b x⟫ := by
    rw [show d = spMrnsdCandidate lam x s α - x from rfl, hcand_eq, hg_eq, PiLp.inner_apply,
      Fin.sum_univ_two]
    simp [x]
    norm_num
  exact ⟨hlam_pos, hx_pos, hα_pos, hfeas, hcand_nn, hcand_ne, hs_grad, hd_grad⟩

end FinTwoWitnesses

end Papers.arxiv_2312_03180
