module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Marion, Raphaël Berthier,
   "Leveraging the two timescale regime to demonstrate convergence of neural networks",
   arXiv:2304.09576 (v2), https://arxiv.org/abs/2304.09576. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_09576.Defs
public import Papers.arxiv_2304_09576.GradientBounds
public import Papers.arxiv_2304_09576.HeavisideProjection
public import Papers.arxiv_2304_09576.TargetAndActivation
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2304_09576.HessianSpectrum

/-!
# Step-Limit Gradient Formulas and Perturbation Control (`arXiv:2304.09576`)

Exact $u$-gradient formulas at $a_0^*(u)$ (Lemma 4) and perturbation control of
$\nabla_u L_\eta(a, u)$ around $a_0^*(u)$ (Lemma 6) for Pierre Marion and Raphaël Berthier,
*"Leveraging the two-timescale regime to demonstrate convergence of neural networks"*
(`arXiv:2304.09576v2`):

1. **Flank positioning and localized network decomposition**
   (`targetBreakpoints_lt_rightFlankPos_of_leftFlankPos_lt`,
   `leftFlankPos_lt_targetBreakpoints_of_lt_rightFlankPos`): existence of opposing flanking
   neurons when at least two neurons occupy every target piece, together with local support and
   Heaviside-plateau identities for $\sigma'_\eta(x - u_j)$ and $f_\eta(x; a, u)$ on
   $[u_j - \eta/2, u_j + \eta/2]$.
2. **Lemma 4**:
   `gradient_u_aStar_zero_eq_zero_of_not_flank` (zero gradient on non-flanking neurons),
   `gradient_u_aStar_zero_leftFlank` (exact gradient on a left flank separated by at least
   $\eta/2$ from $v_i$), and `gradient_u_aStar_zero_rightFlank` (exact gradient on a right flank
   separated by at least $\eta/2$ from $v_i$).
3. **Lemma 6**:
   `abs_gradient_u_sub_aStar_zero_le` (and Euclidean-norm / `slowGradMap` corollaries),
   combining `abs_aStar_zero_le_two_mul` and `abs_evalNet_aStar_zero_le` from
   `HeavisideProjection.lean`.

## Source correspondence

- `main.tex` (`arXiv:2304.09576v2`): Lemma 4
  (`\label{lemma:description-gradient}`, `main.tex:751-799`) and Lemma 6
  (`\label{lemma:upper-bound-gradient}`, `main.tex:823-866`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_09576

open Filter Function MeasureTheory Metric Set
open scoped BigOperators Topology

/-! ## 1. Auxiliary Helpers, Local Network Decomposition, and FTC Integrals -/

private lemma pos_n_of_mem_pcc {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) : 0 < n :=
  Nat.pos_of_ne_zero fun h ↦ by
    subst h
    have h01 : (0 : ℝ) = 1 := (targetBreakpoints_zero hf).symm.trans (targetBreakpoints_last hf)
    norm_num at h01

private lemma nonneg_M_of_mem_pcc {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) : 0 ≤ M :=
  (abs_nonneg _).trans (abs_targetPieceVal_le hf ⟨0, pos_n_of_mem_pcc hf⟩)

private lemma intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ Ioo a b, f x = g x) :
    ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with x hx hi
  exact hfg x ⟨hi.1, lt_of_le_of_ne hi.2 hx⟩

private lemma intervalIntegrable_subinterval {f : ℝ → ℝ} {a b c d : ℝ}
    (hf : IntervalIntegrable f volume a b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    IntervalIntegrable f volume c d :=
  hf.mono_set (by
    rw [uIcc_of_le hcd, uIcc_of_le (hac.trans (hcd.trans hdb))]
    exact Icc_subset_Icc hac hdb)

private lemma injective_of_mem_validPosSet_zero {m : ℕ} {u : PosVec m} (hu : u ∈ validPosSet 0) :
    Function.Injective (fun j : Fin m ↦ u j) := fun j₁ j₂ heq ↦ by
  by_contra hne
  have hgap := lt_neuronGap_iff.mp (mem_validPosSet_iff.mp hu).2 j₁.castSucc.succ
    j₂.castSucc.succ fun h ↦ hne (Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val h))
  simp only [extPos_castSucc_succ, mul_zero, heq, sub_self, abs_zero] at hgap
  linarith

private lemma sortedPosPerm_symm_lt {m : ℕ} (u : PosVec m) {j₁ j₂ : Fin m}
    (h : u j₁ < u j₂) : ((sortedPosPerm u).symm j₁).1 < ((sortedPosPerm u).symm j₂).1 := by
  by_contra hle
  push Not at hle
  have := monotone_apply_sortedPosPerm u (Fin.le_def.mpr hle)
  dsimp only at this
  simp only [Equiv.apply_symm_apply] at this
  linarith

private lemma exists_other_neuron_in_piece {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m} (hu : u ∈ validPosSet 0)
    (hcnt : ∀ r : Fin n, 2 ≤ pieceNeuronCount hf u r) (r : Fin n) (c : ℝ) :
    ∃ j₀ : Fin m, targetBreakpoints hf r.castSucc ≤ u j₀ ∧
      u j₀ ≤ targetBreakpoints hf r.succ ∧ u j₀ ≠ c := by
  by_contra hnone
  push Not at hnone
  have hle : pieceNeuronCount hf u r ≤ 1 := by
    rw [pieceNeuronCount_apply, Finset.card_le_one]
    intro j₁ hj₁ j₂ hj₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    exact injective_of_mem_validPosSet_zero hu
      ((hnone j₁ hj₁.1 hj₁.2).trans (hnone j₂ hj₂.1 hj₂.2).symm)
  linarith [hcnt r]

private lemma abs_sub_gt_two_mul_of_mem_validPosSet {m : ℕ} {η : ℝ} {u : PosVec m}
    (hu : u ∈ validPosSet η) {j l : Fin m} (hjl : j ≠ l) :
    2 * η < |u j - u l| := by
  have hgap := lt_neuronGap_iff.mp (mem_validPosSet_iff.mp hu).2 j.castSucc.succ
    l.castSucc.succ fun h ↦ hjl (Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val h))
  simpa [extPos_castSucc_succ] using hgap

private lemma mem_Ioo_sortedGrid_sub_half_eta {m : ℕ} {η : ℝ} (hη : 0 < η) {u : PosVec m}
    (hu : u ∈ validPosSet η) (j : Fin m) :
    u j - η / 2 ∈ Ioo (sortedGrid u ((sortedPosPerm u).symm j).castSucc.castSucc)
      (sortedGrid u ((sortedPosPerm u).symm j).castSucc.succ) := by
  let r := (sortedPosPerm u).symm j
  have hr_eq : sortedPosPerm u r = j := (sortedPosPerm u).apply_symm_apply j
  have hlt_right : u j - η / 2 < sortedGrid u r.castSucc.succ := by
    rw [sortedGrid_castSucc_succ, hr_eq]
    linarith
  refine ⟨?_, hlt_right⟩
  rcases eq_or_ne r.1 0 with h0 | h0
  · have hcast : r.castSucc.castSucc = 0 := Fin.ext h0
    rw [hcast, sortedGrid_zero]
    linarith [(coord_mem_Ioo_of_mem_validPosSet hη.le hu j).1]
  · let r' : Fin m := ⟨r.1 - 1, by omega⟩
    let l₀ := sortedPosPerm u r'
    have hcast : r.castSucc.castSucc = r'.castSucc.succ := Fin.ext (by simp [r']; omega)
    rw [hcast, sortedGrid_castSucc_succ]
    have hne : j ≠ l₀ := fun h ↦ by
      have := congrArg (sortedPosPerm u).symm h
      simp only [Equiv.symm_apply_apply, l₀] at this
      have := congrArg Fin.val this
      simp [r'] at this
      omega
    have hle : u l₀ ≤ u j := by
      rw [← hr_eq]
      exact monotone_apply_sortedPosPerm u (Fin.le_def.mpr (by simp [r']))
    have hgap := abs_sub_gt_two_mul_of_mem_validPosSet hu hne
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hgap
    change u l₀ < u j - η / 2
    linarith

private lemma evalNet_eq_evalNet_zero_add_of_mem_Ioo {m : ℕ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η) (a : WeightVec m)
    {u : PosVec m} (hu : u ∈ validPosSet η) (j : Fin m) {x : ℝ}
    (hx : x ∈ Ioo (u j - η / 2) (u j + η / 2)) :
    evalNet σ η a u x =
      evalNet σ 0 a u (u j - η / 2) + a j.succ * sigmaEta σ η (x - u j) := by
  let x₀ := u j - η / 2
  have hsub : evalNet σ η a u x - evalNet σ 0 a u x₀ =
      ∑ l : Fin m, a l.succ * (sigmaEta σ η (x - u l) - sigmaEta σ 0 (x₀ - u l)) := by
    simp only [evalNet_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  have hsum_single : ∑ l : Fin m,
      a l.succ * (sigmaEta σ η (x - u l) - sigmaEta σ 0 (x₀ - u l)) =
      a j.succ * sigmaEta σ η (x - u j) := by
    rw [Finset.sum_eq_single j]
    · have h0 : sigmaEta σ 0 (x₀ - u j) = 0 := by
        rw [sigmaEta_zero, sigma0_of_lt_zero (by dsimp only [x₀]; linarith)]
      rw [h0, sub_zero]
    · intro l _ hlj
      have hgap := abs_sub_gt_two_mul_of_mem_validPosSet hu hlj.symm
      have h_or : u l < u j ∨ u j < u l :=
        lt_or_gt_of_ne fun heq ↦ hlj (injective_of_mem_validPosSet_zero
          (validPosSet_subset_zero hη.le hu) heq)
      rcases h_or with hul | hul
      · rw [abs_of_nonneg (sub_nonneg.mpr hul.le)] at hgap
        rw [sigmaEta_eq_one_of_ge hσ hη (by linarith [hx.1]),
          sigmaEta_zero, sigma0_of_gt_zero (by dsimp only [x₀]; linarith), sub_self, mul_zero]
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hul.le)] at hgap
        rw [sigmaEta_eq_zero_of_le hσ hη (by linarith [hx.2]),
          sigmaEta_zero, sigma0_of_lt_zero (by dsimp only [x₀]; linarith), sub_self, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  linarith [hsub, hsum_single]

private lemma intervalIntegrable_deriv_sigmaEta_mul_evalNet_sub {n m : ℕ} {Δv Δf M : ℝ}
    {fStar : ℝ → ℝ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (a : WeightVec m) (u : PosVec m) (c : ℝ) :
    IntervalIntegrable
      (fun x ↦ deriv (sigmaEta σ η) (x - c) * (evalNet σ η a u x - fStar x)) volume 0 1 := by
  let g : ℝ → ℝ := fun x ↦ deriv (sigmaEta σ η) (x - c)
  have hg_cont : Continuous g := (continuous_deriv_sigmaEta hσ hη).comp (continuous_sub_right c)
  obtain ⟨Cg, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hg_cont.continuousOn
  have heval_cont : Continuous (fun x ↦ evalNet σ η a u x) := by
    simp_rw [evalNet_apply]
    exact continuous_const.add (continuous_finsetSum _ fun k _ ↦
      continuous_const.mul ((continuous_sigmaEta hσ hη).comp (continuous_sub_right (u k))))
  obtain ⟨Ce, hCe⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) heval_cont.continuousOn
  have hf_meas : AEStronglyMeasurable fStar (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_of_mem_piecewiseConstantClass hf)).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun x ↦ g x * (evalNet σ η a u x - fStar x))
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
    hg_cont.aestronglyMeasurable.mul (heval_cont.aestronglyMeasurable.sub hf_meas)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas (Cg * (Ce + M)) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [ae_abs_le_of_mem_piecewiseConstantClass hf] with x hx_f hx_ioc
  have hx_icc : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hx_ioc
  have hxg : |g x| ≤ Cg := by simpa [Real.norm_eq_abs] using hCg x hx_icc
  have hxe : |evalNet σ η a u x| ≤ Ce := by simpa [Real.norm_eq_abs] using hCe x hx_icc
  have hx_diff : |evalNet σ η a u x - fStar x| ≤ Ce + M :=
    (abs_sub _ _).trans (add_le_add hxe (hx_f hx_icc))
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul hxg hx_diff (abs_nonneg _)
    ((abs_nonneg (g x)).trans hxg)

private lemma integral_deriv_sigmaEta_mul_Icc_eq_subinterval {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η c : ℝ} (hη : 0 < η) (hc0 : 0 ≤ c - η / 2)
    (hc1 : c + η / 2 ≤ 1) {φ : ℝ → ℝ}
    (hint : IntervalIntegrable (fun x ↦ deriv (sigmaEta σ η) (x - c) * φ x) volume 0 1) :
    ∫ x in (0 : ℝ)..1, deriv (sigmaEta σ η) (x - c) * φ x =
      ∫ x in (c - η / 2)..(c + η / 2), deriv (sigmaEta σ η) (x - c) * φ x := by
  have hle : c - η / 2 ≤ c + η / 2 := by linarith
  have hi1 : IntervalIntegrable (fun x ↦ deriv (sigmaEta σ η) (x - c) * φ x)
      volume 0 (c - η / 2) :=
    intervalIntegrable_subinterval hint le_rfl hc0 (hle.trans hc1)
  have hi2 : IntervalIntegrable (fun x ↦ deriv (sigmaEta σ η) (x - c) * φ x)
      volume (c - η / 2) (c + η / 2) :=
    intervalIntegrable_subinterval hint hc0 hle hc1
  have hi3 : IntervalIntegrable (fun x ↦ deriv (sigmaEta σ η) (x - c) * φ x)
      volume (c + η / 2) 1 :=
    intervalIntegrable_subinterval hint (hc0.trans hle) hc1 le_rfl
  have hz1 : ∫ x in (0 : ℝ)..(c - η / 2), deriv (sigmaEta σ η) (x - c) * φ x = 0 := by
    rw [intervalIntegral_congr_Ioo hc0 (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ by
      rw [deriv_sigmaEta_eq_zero_of_le hσ hη (by linarith [hx.2]), zero_mul],
      intervalIntegral.integral_zero]
  have hz3 : ∫ x in (c + η / 2)..1, deriv (sigmaEta σ η) (x - c) * φ x = 0 := by
    rw [intervalIntegral_congr_Ioo hc1 (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ by
      rw [deriv_sigmaEta_eq_zero_of_ge hσ hη (by linarith [hx.1]), zero_mul],
      intervalIntegral.integral_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hz1, hz3, zero_add, add_zero]

private lemma integral_deriv_sigmaEta_mul_sigmaEta {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    {η : ℝ} (hη : 0 < η) (c : ℝ) :
    ∫ x in (c - η / 2)..(c + η / 2),
      deriv (sigmaEta σ η) (x - c) * sigmaEta σ η (x - c) = 1 / 2 := by
  let F : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * sigmaEta σ η (x - c) ^ 2
  have hderiv : ∀ x ∈ uIcc (c - η / 2) (c + η / 2),
      HasDerivAt F (deriv (sigmaEta σ η) (x - c) * sigmaEta σ η (x - c)) x := fun x _ ↦ by
    have hs : HasDerivAt (fun y ↦ sigmaEta σ η (y - c)) (deriv (sigmaEta σ η) (x - c)) x := by
      have h1 := (hasDerivAt_sigmaEta hσ hη (x - c)).comp x ((hasDerivAt_id x).sub_const c)
      rw [← deriv_sigmaEta_of_pos hσ hη (x - c), mul_one] at h1
      exact h1
    convert (hs.pow 2).const_mul (1 / 2 : ℝ) using 1
    ring
  have hint : IntervalIntegrable (fun x ↦ deriv (sigmaEta σ η) (x - c) * sigmaEta σ η (x - c))
      volume (c - η / 2) (c + η / 2) :=
    (((continuous_deriv_sigmaEta hσ hη).comp (continuous_sub_right c)).mul
      ((continuous_sigmaEta hσ hη).comp (continuous_sub_right c))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F]
  rw [show (c + η / 2) - c = η / 2 by ring, show (c - η / 2) - c = -η / 2 by ring,
    sigmaEta_eq_one_of_ge hσ hη le_rfl, sigmaEta_eq_zero_of_le hσ hη le_rfl]
  norm_num

private lemma integral_deriv_sigmaEta_mul_one_sub_sigmaEta {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η) (c : ℝ) :
    ∫ x in (c - η / 2)..(c + η / 2),
      deriv (sigmaEta σ η) (x - c) * (1 - sigmaEta σ η (x - c)) = 1 / 2 := by
  let G : ℝ → ℝ := fun x ↦ -(1 / 2 : ℝ) * (1 - sigmaEta σ η (x - c)) ^ 2
  have hderiv : ∀ x ∈ uIcc (c - η / 2) (c + η / 2),
      HasDerivAt G (deriv (sigmaEta σ η) (x - c) * (1 - sigmaEta σ η (x - c))) x := fun x _ ↦ by
    have hs : HasDerivAt (fun y ↦ sigmaEta σ η (y - c)) (deriv (sigmaEta σ η) (x - c)) x := by
      have h1 := (hasDerivAt_sigmaEta hσ hη (x - c)).comp x ((hasDerivAt_id x).sub_const c)
      rw [← deriv_sigmaEta_of_pos hσ hη (x - c), mul_one] at h1
      exact h1
    convert ((hs.const_sub (1 : ℝ)).pow 2).const_mul (-(1 / 2 : ℝ)) using 1
    ring
  have hint : IntervalIntegrable
      (fun x ↦ deriv (sigmaEta σ η) (x - c) * (1 - sigmaEta σ η (x - c)))
      volume (c - η / 2) (c + η / 2) :=
    (((continuous_deriv_sigmaEta hσ hη).comp (continuous_sub_right c)).mul
      (continuous_const.sub ((continuous_sigmaEta hσ hη).comp
        (continuous_sub_right c)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [G]
  rw [show (c + η / 2) - c = η / 2 by ring, show (c - η / 2) - c = -η / 2 by ring,
    sigmaEta_eq_one_of_ge hσ hη le_rfl, sigmaEta_eq_zero_of_le hσ hη le_rfl]
  norm_num

/-! ## 2. Exact $u$-Gradient at $a_0^*(u)$ (Lemma 4) -/

/-- When each target piece contains at least two neurons and a left flanking neuron of an interior
breakpoint $v_i$ lies strictly to the left of $v_i$, a right flanking neuron exists strictly to
the right of $v_i$. -/
theorem targetBreakpoints_lt_rightFlankPos_of_leftFlankPos_lt {n m : ℕ} {Δv Δf M : ℝ}
    {fStar : ℝ → ℝ} (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m}
    (hu : u ∈ validPosSet 0) (hcnt : ∀ r : Fin n, 2 ≤ pieceNeuronCount hf u r)
    {i : Fin (n + 1)} (hin : i.1 < n)
    (hL : leftFlankPos u (targetBreakpoints hf i) < targetBreakpoints hf i) :
    ∃ k : Fin m, u k = rightFlankPos u (targetBreakpoints hf i) ∧
      targetBreakpoints hf i < u k := by
  obtain ⟨k₀, hk₀1, _⟩ :=
    exists_other_neuron_in_piece hf hu hcnt ⟨i.1, hin⟩ (targetBreakpoints hf i - 1)
  obtain ⟨k, hk_eq, hk_ge, _⟩ :=
    exists_eq_rightFlankPos (x := targetBreakpoints hf i) ⟨k₀, hk₀1⟩
  refine ⟨k, hk_eq, lt_of_le_of_ne hk_ge fun heq ↦ ?_⟩
  have hle : u k ≤ leftFlankPos u (targetBreakpoints hf i) := by
    obtain ⟨j', hj'_eq, _, hj'_max⟩ :=
      exists_eq_leftFlankPos (x := targetBreakpoints hf i) ⟨k, heq.symm.le⟩
    rw [← hj'_eq]
    exact hj'_max k heq.symm.le
  linarith

/-- Symmetric existence of a strict left flanking neuron whenever each target piece contains at
least two neurons and the right flanking neuron lies strictly to the right of $v_i$. -/
theorem leftFlankPos_lt_targetBreakpoints_of_lt_rightFlankPos {n m : ℕ} {Δv Δf M : ℝ}
    {fStar : ℝ → ℝ} (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m}
    (hu : u ∈ validPosSet 0) (hcnt : ∀ r : Fin n, 2 ≤ pieceNeuronCount hf u r)
    {i : Fin (n + 1)} (hi0 : 0 < i.1)
    (hR : targetBreakpoints hf i < rightFlankPos u (targetBreakpoints hf i)) :
    ∃ j : Fin m, u j = leftFlankPos u (targetBreakpoints hf i) ∧
      u j < targetBreakpoints hf i := by
  let iL : Fin n := ⟨i.1 - 1, by omega⟩
  have hiL_succ : iL.succ = i := Fin.ext (by simp [iL]; omega)
  obtain ⟨j₀, _, hj₀2, _⟩ :=
    exists_other_neuron_in_piece hf hu hcnt iL (targetBreakpoints hf i + 1)
  obtain ⟨j, hj_eq, hj_le, _⟩ :=
    exists_eq_leftFlankPos (x := targetBreakpoints hf i) ⟨j₀, hiL_succ ▸ hj₀2⟩
  refine ⟨j, hj_eq, lt_of_le_of_ne hj_le fun heq ↦ ?_⟩
  have hle : rightFlankPos u (targetBreakpoints hf i) ≤ u j := by
    obtain ⟨k', hk'_eq, _, hk'_min⟩ :=
      exists_eq_rightFlankPos (x := targetBreakpoints hf i) ⟨j, heq.symm.le⟩
    rw [← hk'_eq]
    exact hk'_min j heq.symm.le
  linarith

/-- Lemma 4, part 1: for any neuron $u_j$ not flanking an
interior discontinuity of $f^*$, $\frac{\partial L_\eta}{\partial u_j}(a_0^*(u), u) = 0$. -/
theorem gradient_u_aStar_zero_eq_zero_of_not_flank {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m} (hu : u ∈ validPosSet η)
    {j : Fin m}
    (hnot : ∀ i : Fin (n + 1), 0 < i.1 → i.1 < n →
      u j ≠ leftFlankPos u (targetBreakpoints hf i) ∧
        u j ≠ rightFlankPos u (targetBreakpoints hf i)) :
    gradient (fun u' ↦ loss σ η fStar (aStar σ 0 fStar u) u') u j = 0 := by
  rw [gradient_loss_u hσ hη hf (aStar σ 0 fStar u) u, PiLp.toLp_apply,
    aStar_zero_eq_zero_of_not_flank hσ hf (validPosSet_subset_zero hη.le hu) hnot,
    neg_zero, zero_mul]

/-- Lemma 4, part 2: exact $u$-gradient at $a_0^*(u)$ for
a left flanking neuron $u_j = u_i^{\mathrm{L}}$ satisfying $v_i - u_j \ge \eta / 2$. -/
theorem gradient_u_aStar_zero_leftFlank {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m} (hu : u ∈ validPosSet η)
    (hcnt : ∀ r : Fin n, 2 ≤ pieceNeuronCount hf u r) {i : Fin (n + 1)} (hi0 : 0 < i.1)
    (hin : i.1 < n) {j : Fin m} (hj_eq : u j = leftFlankPos u (targetBreakpoints hf i))
    (hgapL : η / 2 ≤ targetBreakpoints hf i - u j) :
    gradient (fun u' ↦ loss σ η fStar (aStar σ 0 fStar u) u') u j =
      -(1 / 2 : ℝ) *
        ((rightFlankPos u (targetBreakpoints hf i) - targetBreakpoints hf i) /
          (rightFlankPos u (targetBreakpoints hf i) - u j)) ^ 2 *
        (targetPieceVal hf ⟨i.1, hin⟩ - targetPieceVal hf ⟨i.1 - 1, by omega⟩) ^ 2 := by
  have hu0 := validPosSet_subset_zero hη.le hu
  have hj_lt : u j < targetBreakpoints hf i := by linarith
  have hj_ioo := coord_mem_Ioo_of_mem_validPosSet hη.le hu j
  let iL : Fin n := ⟨i.1 - 1, by omega⟩
  have hiL_succ : iL.succ = i := Fin.ext (by simp [iL]; omega)
  obtain ⟨j₀, hj₀1, hj₀2, hj₀_ne⟩ := exists_other_neuron_in_piece hf hu0 hcnt iL (u j)
  obtain ⟨_, hj'_eq, _, hj'_max⟩ :=
    exists_eq_leftFlankPos (x := targetBreakpoints hf i) ⟨j, hj_lt.le⟩
  rw [hj'_eq, ← hj_eq] at hj'_max
  have hj₀_lt : u j₀ < u j :=
    lt_of_le_of_ne (hj'_max j₀ (hiL_succ ▸ hj₀2)) hj₀_ne
  have hj₀_ne' : j ≠ j₀ := fun h ↦ hj₀_ne (h ▸ rfl)
  have hgap_j₀ := abs_sub_gt_two_mul_of_mem_validPosSet hu hj₀_ne'
  rw [abs_of_nonneg (sub_nonneg.mpr hj₀_lt.le)] at hgap_j₀
  have hvL_lt : targetBreakpoints hf iL.castSucc < u j - η / 2 := by linarith
  have hsub_piece : Ioo (u j - η / 2) (u j + η / 2) ⊆
      Ioo (targetBreakpoints hf iL.castSucc) (targetBreakpoints hf iL.succ) := fun x hx ↦
    ⟨hvL_lt.trans hx.1, hx.2.trans_le (by rw [hiL_succ]; linarith)⟩
  let r := (sortedPosPerm u).symm j
  have hr_eq : sortedPosPerm u r = j := (sortedPosPerm u).apply_symm_apply j
  have hprev : targetBreakpoints hf iL.castSucc ≤ sortedGrid u r.castSucc.castSucc := by
    have hr₀ := sortedPosPerm_symm_lt u hj₀_lt
    have hmono := monotone_sortedGrid (mem_validPosSet_iff.mp hu0).1
    have hle_grid : u j₀ ≤ sortedGrid u r.castSucc.castSucc := by
      simpa using hmono (Fin.le_def.mpr (by simp; omega) :
        ((sortedPosPerm u).symm j₀).castSucc.succ ≤ r.castSucc.castSucc)
    exact hj₀1.trans hle_grid
  have hnext : sortedGrid u r.castSucc.succ ≤ targetBreakpoints hf iL.succ := by
    rw [sortedGrid_castSucc_succ, hr_eq, hiL_succ]
    exact hj_lt.le
  have havg : sortedIntervalAvg fStar u r.castSucc = targetPieceVal hf iL :=
    sortedIntervalAvg_of_subset_piece hf hu0 hprev hnext
  have hnet_zero : evalNet σ 0 (aStar σ 0 fStar u) u (u j - η / 2) = targetPieceVal hf iL := by
    rw [evalNet_aStar_zero_eq_avg hσ (intervalIntegrable_of_mem_piecewiseConstantClass hf) hu0
      r.castSucc (mem_Ioo_sortedGrid_sub_half_eta hη hu j), havg]
  have hint_full := intervalIntegrable_deriv_sigmaEta_mul_evalNet_sub hσ hη hf
    (aStar σ 0 fStar u) u (u j)
  have hint_eq : ∫ x in (0 : ℝ)..1, deriv (sigmaEta σ η) (x - u j) *
      (evalNet σ η (aStar σ 0 fStar u) u x - fStar x) =
      aStar σ 0 fStar u j.succ * (1 / 2 : ℝ) := by
    rw [integral_deriv_sigmaEta_mul_Icc_eq_subinterval hσ hη
      (by linarith [hj_ioo.1]) (by linarith [hj_ioo.2]) hint_full]
    rw [intervalIntegral_congr_Ioo (by linarith)
      (g := fun x ↦ aStar σ 0 fStar u j.succ *
        (deriv (sigmaEta σ η) (x - u j) * sigmaEta σ η (x - u j)))
      fun x hx ↦ by
        rw [evalNet_eq_evalNet_zero_add_of_mem_Ioo hσ hη _ hu j hx, hnet_zero,
          apply_eq_targetPieceVal hf iL (hsub_piece hx)]
        ring]
    rw [intervalIntegral.integral_const_mul, integral_deriv_sigmaEta_mul_sigmaEta hσ hη (u j)]
  rw [gradient_loss_u hσ hη hf (aStar σ 0 fStar u) u, PiLp.toLp_apply, hint_eq,
    aStar_zero_leftFlank hσ hf hu0 hcnt hi0 hin hj_eq hj_lt]
  ring

/-- Lemma 4, part 3: exact $u$-gradient at $a_0^*(u)$ for
a right flanking neuron $u_k = u_i^{\mathrm{R}}$ satisfying $u_k - v_i \ge \eta / 2$. -/
theorem gradient_u_aStar_zero_rightFlank {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m} (hu : u ∈ validPosSet η)
    (hcnt : ∀ r : Fin n, 2 ≤ pieceNeuronCount hf u r) {i : Fin (n + 1)} (hi0 : 0 < i.1)
    (hin : i.1 < n) {k : Fin m} (hk_eq : u k = rightFlankPos u (targetBreakpoints hf i))
    (hgapR : η / 2 ≤ u k - targetBreakpoints hf i) :
    gradient (fun u' ↦ loss σ η fStar (aStar σ 0 fStar u) u') u k =
      (1 / 2 : ℝ) *
        ((targetBreakpoints hf i - leftFlankPos u (targetBreakpoints hf i)) /
          (u k - leftFlankPos u (targetBreakpoints hf i))) ^ 2 *
        (targetPieceVal hf ⟨i.1, hin⟩ - targetPieceVal hf ⟨i.1 - 1, by omega⟩) ^ 2 := by
  have hu0 := validPosSet_subset_zero hη.le hu
  have hk_gt : targetBreakpoints hf i < u k := by linarith
  have hk_ioo := coord_mem_Ioo_of_mem_validPosSet hη.le hu k
  let iR : Fin n := ⟨i.1, hin⟩
  have hiR_cast : iR.castSucc = i := Fin.ext rfl
  obtain ⟨k₀, hk₀1, hk₀2, hk₀_ne⟩ := exists_other_neuron_in_piece hf hu0 hcnt iR (u k)
  obtain ⟨_, hk'_eq, _, hk'_min⟩ :=
    exists_eq_rightFlankPos (x := targetBreakpoints hf i) ⟨k, hk_gt.le⟩
  rw [hk'_eq, ← hk_eq] at hk'_min
  have hk₀_gt : u k < u k₀ :=
    lt_of_le_of_ne (hk'_min k₀ (hiR_cast ▸ hk₀1)) hk₀_ne.symm
  have hk₀_ne' : k ≠ k₀ := fun h ↦ hk₀_ne (h ▸ rfl)
  have hgap_k₀ := abs_sub_gt_two_mul_of_mem_validPosSet hu hk₀_ne'
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hk₀_gt.le)] at hgap_k₀
  have hvR_gt : u k + η / 2 < targetBreakpoints hf iR.succ := by linarith
  have hsub_piece : Ioo (u k - η / 2) (u k + η / 2) ⊆
      Ioo (targetBreakpoints hf iR.castSucc) (targetBreakpoints hf iR.succ) := fun x hx ↦
    ⟨(by rw [hiR_cast]; linarith : targetBreakpoints hf iR.castSucc ≤ u k - η / 2).trans_lt hx.1,
      hx.2.trans hvR_gt⟩
  let rk := (sortedPosPerm u).symm k
  have hrk_eq : sortedPosPerm u rk = k := (sortedPosPerm u).apply_symm_apply k
  have hprev : targetBreakpoints hf iR.castSucc ≤ sortedGrid u rk.succ.castSucc := by
    rw [sortedGrid_succ_castSucc, hrk_eq, hiR_cast]
    exact hk_gt.le
  have hnext : sortedGrid u rk.succ.succ ≤ targetBreakpoints hf iR.succ := by
    have hrk₀ := sortedPosPerm_symm_lt u hk₀_gt
    have hmono := monotone_sortedGrid (mem_validPosSet_iff.mp hu0).1
    have hle_grid : sortedGrid u rk.succ.succ ≤ u k₀ := by
      simpa using hmono (Fin.le_def.mpr (by simp; omega) :
        rk.succ.succ ≤ ((sortedPosPerm u).symm k₀).castSucc.succ)
    exact hle_grid.trans hk₀2
  have havg_succ : sortedIntervalAvg fStar u rk.succ = targetPieceVal hf iR :=
    sortedIntervalAvg_of_subset_piece hf hu0 hprev hnext
  have ha_diff : aStar σ 0 fStar u k.succ =
      targetPieceVal hf iR - sortedIntervalAvg fStar u rk.castSucc := by
    have h1 := aStar_zero_sorted_succ hσ
      (intervalIntegrable_of_mem_piecewiseConstantClass hf) hu0 rk
    rw [hrk_eq, havg_succ] at h1
    exact h1
  have hnet_zero : evalNet σ 0 (aStar σ 0 fStar u) u (u k - η / 2) =
      targetPieceVal hf iR - aStar σ 0 fStar u k.succ := by
    rw [evalNet_aStar_zero_eq_avg hσ (intervalIntegrable_of_mem_piecewiseConstantClass hf) hu0
      rk.castSucc (mem_Ioo_sortedGrid_sub_half_eta hη hu k)]
    linarith
  have hint_full := intervalIntegrable_deriv_sigmaEta_mul_evalNet_sub hσ hη hf
    (aStar σ 0 fStar u) u (u k)
  have hint_eq : ∫ x in (0 : ℝ)..1, deriv (sigmaEta σ η) (x - u k) *
      (evalNet σ η (aStar σ 0 fStar u) u x - fStar x) =
      -aStar σ 0 fStar u k.succ * (1 / 2 : ℝ) := by
    rw [integral_deriv_sigmaEta_mul_Icc_eq_subinterval hσ hη
      (by linarith [hk_ioo.1]) (by linarith [hk_ioo.2]) hint_full]
    rw [intervalIntegral_congr_Ioo (by linarith)
      (g := fun x ↦ -aStar σ 0 fStar u k.succ *
        (deriv (sigmaEta σ η) (x - u k) * (1 - sigmaEta σ η (x - u k))))
      fun x hx ↦ by
        rw [evalNet_eq_evalNet_zero_add_of_mem_Ioo hσ hη _ hu k hx, hnet_zero,
          apply_eq_targetPieceVal hf iR (hsub_piece hx)]
        ring]
    rw [intervalIntegral.integral_const_mul,
      integral_deriv_sigmaEta_mul_one_sub_sigmaEta hσ hη (u k)]
  rw [gradient_loss_u hσ hη hf (aStar σ 0 fStar u) u, PiLp.toLp_apply, hint_eq,
    aStar_zero_rightFlank hσ hf hu0 hcnt hi0 hin hk_eq hk_gt]
  ring

/-! ## 3. Perturbation Control of $\nabla_u L_\eta(a, u)$ (Lemma 6) -/

private lemma sum_abs_le_sqrt_mul_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ∑ k : Fin d, |v k| ≤ Real.sqrt d * ‖v‖ := by
  have hnorm : ‖v‖ ^ 2 = ∑ k : Fin d, |v k| ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [Real.norm_eq_abs]
  have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d))) (f := fun k ↦ |v k|)
  simp only [Finset.card_univ, Fintype.card_fin, ← hnorm] at h1
  have hsqrt := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (norm_nonneg v)] at hsqrt

private lemma norm_le_sqrt_mul_of_coord_le {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) {C : ℝ}
    (hC : 0 ≤ C) (hv : ∀ j : Fin d, |v j| ≤ C) : ‖v‖ ≤ Real.sqrt d * C := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ j : Fin d, ‖v j‖ ^ 2 ≤ (d : ℝ) * C ^ 2 := by
    calc ∑ j : Fin d, ‖v j‖ ^ 2
        ≤ ∑ _j : Fin d, C ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hv j) 2
      _ = (d : ℝ) * C ^ 2 := by simp
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hC])

private lemma abs_integral_deriv_sigmaEta_mul_le {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    {η B : ℝ} (hη : 0 < η) (hB : 0 ≤ B) {φ : ℝ → ℝ}
    (hφ_meas : AEStronglyMeasurable φ (volume.restrict (uIoc (0 : ℝ) 1)))
    (hφ_bd : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), |φ x| ≤ B) (c : ℝ) :
    |∫ x in (0 : ℝ)..1, deriv (sigmaEta σ η) (x - c) * φ x| ≤ B := by
  have hg_cont : Continuous (fun x ↦ deriv (sigmaEta σ η) (x - c)) :=
    (continuous_deriv_sigmaEta hσ hη).comp (continuous_sub_right c)
  obtain ⟨L₁, hL₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hg_cont.continuousOn
  have hL₁_nn : 0 ≤ L₁ := (norm_nonneg _).trans (hL₁ 0 ⟨le_rfl, zero_le_one⟩)
  have hφ_ioc : ∀ᵐ x ∂volume.restrict (uIoc (0 : ℝ) 1), |φ x| ≤ B :=
    ae_mono (Measure.restrict_mono
      (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self) le_rfl) hφ_bd
  have hm1 : IntervalIntegrable (fun x ↦ deriv (sigmaEta σ η) (x - c) * φ x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      (hg_cont.aestronglyMeasurable.mul (by rwa [uIoc_of_le zero_le_one] at hφ_meas))
      (L₁ * B) ?_
    rw [← uIoc_of_le zero_le_one]
    filter_upwards [hφ_ioc, (ae_restrict_iff' measurableSet_uIoc).mpr
      (Filter.Eventually.of_forall fun x hx ↦ by
        rw [uIoc_of_le zero_le_one] at hx
        simpa [Real.norm_eq_abs] using hL₁ x (Ioc_subset_Icc_self hx))] with x hx_φ hx_g
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hx_g hx_φ (abs_nonneg _) hL₁_nn
  have hm2 : IntervalIntegrable (fun x ↦ deriv (sigmaEta σ η) (x - c) * B) volume 0 1 :=
    (hg_cont.intervalIntegrable 0 1).mul_const B
  calc |∫ x in (0 : ℝ)..1, deriv (sigmaEta σ η) (x - c) * φ x|
      ≤ ∫ x in (0 : ℝ)..1, |deriv (sigmaEta σ η) (x - c) * φ x| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ x in (0 : ℝ)..1, deriv (sigmaEta σ η) (x - c) * B := by
        refine intervalIntegral.integral_mono_ae_restrict zero_le_one hm1.abs hm2 ?_
        filter_upwards [hφ_bd] with x hx
        rw [abs_mul, abs_of_nonneg (deriv_sigmaEta_nonneg hσ hη _)]
        exact mul_le_mul_of_nonneg_left hx (deriv_sigmaEta_nonneg hσ hη _)
    _ = B * ∫ x in (0 : ℝ)..1, deriv (sigmaEta σ η) (x - c) := by
        rw [intervalIntegral.integral_mul_const, mul_comm]
    _ ≤ B * 1 := mul_le_mul_of_nonneg_left (integral_deriv_sigmaEta_Icc_le_one hσ hη c) hB
    _ = B := mul_one B

private lemma abs_evalNet_sub_evalNet_le {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    (η : ℝ) (a a' : WeightVec m) (u : PosVec m) (x : ℝ) :
    |evalNet σ η a u x - evalNet σ η a' u x| ≤ Real.sqrt (m + 1) * ‖a - a'‖ := by
  have hsub : evalNet σ η a u x - evalNet σ η a' u x =
      (a 0 - a' 0) + ∑ k : Fin m, (a k.succ - a' k.succ) * sigmaEta σ η (x - u k) := by
    simp only [evalNet_apply]
    rw [show a 0 + (∑ k : Fin m, a k.succ * sigmaEta σ η (x - u k)) -
        (a' 0 + ∑ k : Fin m, a' k.succ * sigmaEta σ η (x - u k)) =
      (a 0 - a' 0) + ∑ k : Fin m, (a k.succ * sigmaEta σ η (x - u k) -
        a' k.succ * sigmaEta σ η (x - u k)) by rw [Finset.sum_sub_distrib]; ring]
    exact congrArg ((a 0 - a' 0) + ·) (Finset.sum_congr rfl fun k _ ↦ by ring)
  have hle : |(a 0 - a' 0) + ∑ k : Fin m, (a k.succ - a' k.succ) * sigmaEta σ η (x - u k)| ≤
      ∑ k : Fin (m + 1), |(a - a') k| := by
    rw [Fin.sum_univ_succ]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ ↦ ?_)))
    rw [abs_mul, PiLp.sub_apply]
    have hs : |sigmaEta σ η (x - u k)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [sigmaEta_nonneg hσ η (x - u k)], sigmaEta_le_one hσ η (x - u k)⟩
    exact mul_le_of_le_one_right (abs_nonneg _) hs
  rw [hsub]
  exact hle.trans (by simpa [Nat.cast_add, Nat.cast_one] using sum_abs_le_sqrt_mul_norm (a - a'))

private lemma continuous_evalNet_local {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    {η : ℝ} (hη : 0 < η) (a : WeightVec m) (u : PosVec m) :
    Continuous (fun x ↦ evalNet σ η a u x) := by
  simp_rw [evalNet_apply]
  exact continuous_const.add (continuous_finsetSum _ fun k _ ↦
    continuous_const.mul ((continuous_sigmaEta hσ hη).comp (continuous_sub_right (u k))))

/-- Lemma 6, part 2: coordinatewise perturbation bound on
$\nabla_u L_\eta(a, u)$ around $a_0^*(u)$:
$\lvert \partial_{u_j} L_\eta(a, u) - \partial_{u_j} L_\eta(a_0^*(u), u) \rvert \le
2 M (\sqrt{m + 1} + 1) \|a - a_0^*(u)\| + \sqrt{m + 1} \|a - a_0^*(u)\|^2$. -/
theorem abs_gradient_u_sub_aStar_zero_le {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m} (hu : u ∈ validPosSet η)
    (a : WeightVec m) (j : Fin m) :
    |gradient (fun u' ↦ loss σ η fStar a u') u j -
        gradient (fun u' ↦ loss σ η fStar (aStar σ 0 fStar u) u') u j| ≤
      2 * M * (Real.sqrt (m + 1) + 1) * ‖a - aStar σ 0 fStar u‖ +
        Real.sqrt (m + 1) * ‖a - aStar σ 0 fStar u‖ ^ 2 := by
  have hM : 0 ≤ M := nonneg_M_of_mem_pcc hf
  let a₀ := aStar σ 0 fStar u
  rw [gradient_loss_u hσ hη hf a u, gradient_loss_u hσ hη hf a₀ u, PiLp.toLp_apply,
    PiLp.toLp_apply]
  let I_a : ℝ := ∫ x in (0 : ℝ)..1,
    deriv (sigmaEta σ η) (x - u j) * (evalNet σ η a u x - fStar x)
  let I₀ : ℝ := ∫ x in (0 : ℝ)..1,
    deriv (sigmaEta σ η) (x - u j) * (evalNet σ η a₀ u x - fStar x)
  have hf_meas : AEStronglyMeasurable fStar (volume.restrict (uIoc (0 : ℝ) 1)) := by
    rw [uIoc_of_le zero_le_one]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_of_mem_piecewiseConstantClass hf)).aestronglyMeasurable
  have hI₀_le : |I₀| ≤ 2 * M := by
    refine abs_integral_deriv_sigmaEta_mul_le hσ hη (by positivity)
      ((continuous_evalNet_local hσ hη a₀ u).aestronglyMeasurable.sub hf_meas) ?_ (u j)
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_abs_le_of_mem_piecewiseConstantClass hf] with x hfx hx_icc
    exact (abs_sub _ _).trans
      (by linarith [abs_evalNet_aStar_zero_le hσ hη.le hf hu x, hfx hx_icc])
  have hint_a := intervalIntegrable_deriv_sigmaEta_mul_evalNet_sub hσ hη hf a u (u j)
  have hint_₀ := intervalIntegrable_deriv_sigmaEta_mul_evalNet_sub hσ hη hf a₀ u (u j)
  have hI_diff_eq : I_a - I₀ =
      ∫ x in (0 : ℝ)..1, deriv (sigmaEta σ η) (x - u j) *
        (evalNet σ η a u x - evalNet σ η a₀ u x) := by
    dsimp only [I_a, I₀]
    rw [← intervalIntegral.integral_sub hint_a hint_₀]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hI_diff_le : |I_a - I₀| ≤ Real.sqrt (m + 1) * ‖a - a₀‖ := by
    rw [hI_diff_eq]
    exact abs_integral_deriv_sigmaEta_mul_le hσ hη (by positivity)
      (((continuous_evalNet_local hσ hη a u).sub
        (continuous_evalNet_local hσ hη a₀ u)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ abs_evalNet_sub_evalNet_le hσ η a a₀ u x) (u j)
  have ha_diff_j : |a j.succ - a₀ j.succ| ≤ ‖a - a₀‖ := by
    simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (a - a₀) j.succ
  have ha₀_j : |a₀ j.succ| ≤ 2 * M :=
    abs_aStar_zero_le_two_mul hσ hf (validPosSet_subset_zero hη.le hu) j.succ
  have ha_j : |a j.succ| ≤ 2 * M + ‖a - a₀‖ := by
    have htri : |a j.succ| ≤ |a₀ j.succ| + |a j.succ - a₀ j.succ| := by
      have := abs_add_le (a₀ j.succ) (a j.succ - a₀ j.succ)
      simpa [add_sub_cancel] using this
    linarith
  have hsplit : -a j.succ * I_a - (-a₀ j.succ * I₀) =
      -(a j.succ - a₀ j.succ) * I₀ - a j.succ * (I_a - I₀) := by ring
  change |-a j.succ * I_a - -a₀ j.succ * I₀| ≤ _
  rw [hsplit]
  calc |-(a j.succ - a₀ j.succ) * I₀ - a j.succ * (I_a - I₀)|
      ≤ |a j.succ - a₀ j.succ| * |I₀| + |a j.succ| * |I_a - I₀| :=
        (abs_sub _ _).trans (add_le_add (by rw [abs_mul, abs_neg]) (by rw [abs_mul]))
    _ ≤ ‖a - a₀‖ * (2 * M) + (2 * M + ‖a - a₀‖) * (Real.sqrt (m + 1) * ‖a - a₀‖) :=
        add_le_add (mul_le_mul ha_diff_j hI₀_le (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul ha_j hI_diff_le (abs_nonneg _) (by positivity))
    _ = 2 * M * (Real.sqrt (m + 1) + 1) * ‖a - a₀‖ + Real.sqrt (m + 1) * ‖a - a₀‖ ^ 2 := by
        ring

/-- Euclidean-norm corollary of Lemma 6. -/
theorem norm_gradient_u_sub_aStar_zero_le {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m} (hu : u ∈ validPosSet η)
    (a : WeightVec m) :
    ‖gradient (fun u' ↦ loss σ η fStar a u') u -
        gradient (fun u' ↦ loss σ η fStar (aStar σ 0 fStar u) u') u‖ ≤
      Real.sqrt m * (2 * M * (Real.sqrt (m + 1) + 1) * ‖a - aStar σ 0 fStar u‖ +
        Real.sqrt (m + 1) * ‖a - aStar σ 0 fStar u‖ ^ 2) := by
  have hM : 0 ≤ M := nonneg_M_of_mem_pcc hf
  refine norm_le_sqrt_mul_of_coord_le _ (by positivity) fun j ↦ ?_
  simpa only [PiLp.sub_apply] using abs_gradient_u_sub_aStar_zero_le hσ hη hf hu a j

/-- Specialization of Lemma 6 comparing the two-timescale
slow map $G_\eta(u) = \nabla_u L_\eta(a_\eta^*(u), u)$ with $\nabla_u L_\eta(a_0^*(u), u)$. -/
theorem abs_slowGradMap_sub_aStar_zero_le {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u : PosVec m} (hu : u ∈ validPosSet η)
    (j : Fin m) :
    |slowGradMap σ η fStar u j -
        gradient (fun u' ↦ loss σ η fStar (aStar σ 0 fStar u) u') u j| ≤
      2 * M * (Real.sqrt (m + 1) + 1) * ‖aStar σ η fStar u - aStar σ 0 fStar u‖ +
        Real.sqrt (m + 1) * ‖aStar σ η fStar u - aStar σ 0 fStar u‖ ^ 2 := by
  rw [slowGradMap_apply]
  exact abs_gradient_u_sub_aStar_zero_le hσ hη hf hu (aStar σ η fStar u) j

end Papers.arxiv_2304_09576
