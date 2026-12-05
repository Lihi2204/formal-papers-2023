module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryota Nozawa, Pierre-Louis Poirion, Akiko
   Takeda, "Randomized subspace gradient method for constrained optimization", arXiv:2307.03335,
   https://arxiv.org/abs/2307.03335, DOI: https://doi.org/10.1287/moor.2024.0664. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03335.NonlinearConvergence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Counterexample to Unconstrained Initial Step Size `h` in RSG-LC and RSG-NC

Formal high-probability counterexample on a canonical Euclidean quadratic program with `2 ≤ d < n`
and `m = 1` satisfying Assumptions 1–4 of Nozawa, Poirion, and Takeda (`arXiv:2307.03335`),
showing that unconstrained initial step sizes `h ∈ (4 n, 8 n]` cause literal backtracking
Algorithms 1 (`lcStepBacktrack`) and 2 (`ncStepBacktrack`) to strictly increase `f` at every
iteration `k ≤ K` and fail to terminate within `K = ⌈(f x₀ - f*) / δ⌉` steps with probability at
least `3 / 4` (so the termination probability is at most `1 / 4 < 1 / 2`).

## Main declarations

* `Papers.arxiv_2307_03335.counterexample_unconstrained_stepsize_h`: high-probability
  refutation of unconstrained `h > 0` in Theorems 5 and 10 (`main.tex` lines 704–716, 1479–1491).

## Formalization Notes

Documents and disproves Section 2 of `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2307_03335

section Helpers

private lemma hasFDerivAt_half_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 / 2) (innerSL ℝ x) x := by
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (2 : ℝ)⁻¹ * ‖y‖ ^ 2)
      ((2 : ℝ)⁻¹ • (2 • innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_smul (2 : ℝ)⁻¹
  have hd' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 / 2)
      ((2 : ℝ)⁻¹ • (2 • innerSL ℝ x)) x := by
    simpa only [div_eq_inv_mul] using hd
  refine hd'.congr_fderiv ?_
  ext v; simp [nsmul_eq_mul]

private lemma gradient_half_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y ↦ ‖y‖ ^ 2 / 2) x = x := by
  rw [gradient, (hasFDerivAt_half_norm_sq x).fderiv]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm_apply_apply x

private lemma hasLipschitzGrad_half_norm_sq {n : ℕ} :
    TauCeti.HasLipschitzGrad 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 / 2)
      (gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 / 2)) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [gradient_half_norm_sq]; exact hasFDerivAt_half_norm_sq x
  · rw [gradient_half_norm_sq, gradient_half_norm_sq, one_mul]

private lemma isCompact_levelSet_half_norm_sq {n m : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ i : Fin m, Continuous (g i))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsCompact (levelSet (fun y ↦ ‖y‖ ^ 2 / 2) g x) := by
  have hclosed : IsClosed (feasibleSet g) := by
    have heq : feasibleSet g = ⋂ i : Fin m, {y | g i y ≤ 0} := by
      ext y; simp [mem_feasibleSet_iff]
    exact heq ▸ isClosed_iInter fun i ↦ isClosed_le (hg i) continuous_const
  have hsub : levelSet (fun y ↦ ‖y‖ ^ 2 / 2) g x =
      feasibleSet g ∩ Metric.closedBall 0 ‖x‖ := by
    ext y
    simp only [mem_levelSet_iff, mem_inter_iff, mem_feasibleSet_iff, Metric.mem_closedBall,
      dist_zero_right]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith), fun h ↦ by have := pow_le_pow_left₀ (norm_nonneg _) h 2; linarith⟩
  exact hsub ▸ (isCompact_closedBall 0 ‖x‖).inter_left hclosed

private lemma half_norm_sq_add {n : ℕ} (x w : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    ‖x + α • w‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 = α * ⟪x, w⟫_ℝ + α ^ 2 / 2 * ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma isAffineConstraint_coord_sub' {n : ℕ} (k : Fin n) (b : ℝ) :
    IsAffineConstraint (fun y : EuclideanSpace ℝ (Fin n) ↦ y k - b) := by
  rw [isAffineConstraint_def]
  exact ⟨EuclideanSpace.single k 1, -b, fun y ↦ by
    simp [EuclideanSpace.inner_single_left, sub_eq_add_neg]⟩

private lemma gradient_coord_sub' {n : ℕ} (k : Fin n) (b : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    gradient (fun z : EuclideanSpace ℝ (Fin n) ↦ z k - b) y = EuclideanSpace.single k 1 := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin n) ↦ z k - b) =
      fun z ↦ innerSL ℝ (EuclideanSpace.single k (1 : ℝ)) z - b := by
    ext z; simp [EuclideanSpace.inner_single_left]
  have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z k - b)
      (innerSL ℝ (EuclideanSpace.single k (1 : ℝ))) y :=
    hfun ▸ (innerSL ℝ _).hasFDerivAt.sub_const b
  rw [gradient, hd.fderiv]
  exact (InnerProductSpace.toDual ℝ _).symm_apply_apply _

private lemma measureReal_compl_le_of_disjoint' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S G : Set Ω} (hG : MeasurableSet G) (hGS : ∀ ω ∈ G, ω ∉ S) :
    μ.real S ≤ 1 - μ.real G := by
  have hsub : S ⊆ Gᶜ := fun ω hω hωG ↦ hGS ω hωG hω
  calc μ.real S ≤ μ.real Gᶜ := measureReal_mono hsub (measure_ne_top _ _)
    _ = 1 - μ.real G := by rw [measureReal_compl hG, probReal_univ]

private lemma failProb_500_le_for_ce (d : ℕ) (hd : 2 ≤ d) :
    lcSingleStepFailProb d (500 * d) 1 (1 / 2) ≤ (166 * 6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3 ∧
      ncSingleStepFailProb d (500 * d) 1 (1 / 2) ≤
        lcSingleStepFailProb d (500 * d) 1 (1 / 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp192 : Real.exp (-(d : ℝ) / 192) ≤ (6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3 := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ (d : ℝ) / 192) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, div_one, zero_add] at hsum
    have hcub : ((d : ℝ) / 192) ^ 3 / 6 ≤ Real.exp ((d : ℝ) / 192) := by
      have : 0 ≤ 1 + (d : ℝ) / 192 + ((d : ℝ) / 192) ^ 2 / 2 := by positivity
      norm_num at hsum; linarith
    rw [show -(d : ℝ) / 192 = -((d : ℝ) / 192) by ring, Real.exp_neg, le_div_iff₀ (by positivity)]
    calc (Real.exp ((d : ℝ) / 192))⁻¹ * (d : ℝ) ^ 3
        ≤ (((d : ℝ) / 192) ^ 3 / 6)⁻¹ * (d : ℝ) ^ 3 := by gcongr
      _ = 6 * (192 : ℝ) ^ 3 := by field_simp [hd_pos.ne']
  have h9 : (9 : ℝ) ^ d * Real.exp (-(ProbabilityTheory.johnsonConst / 4) * (1 / 2 : ℝ) ^ 2 *
      ((500 * d : ℕ) : ℝ)) ≤ (6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3 := by
    have hexp5 : (81 : ℝ) < Real.exp 5 := by
      have h5 : (5 / 2 : ℝ) ^ 5 < Real.exp 1 ^ 5 :=
        pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at h5; norm_num at h5 ⊢; linarith
    have hexp_half : (9 : ℝ) ≤ Real.exp (5 / 2) :=
      le_of_lt ((sq_lt_sq₀ (by norm_num) (Real.exp_pos _).le).mp (by
        rw [← Real.exp_nat_mul]; norm_num; exact hexp5))
    have hbase : (9 : ℝ) * Real.exp (-(5 / 2 : ℝ)) ≤ 1 := by
      rw [Real.exp_neg]; exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by simpa using hexp_half)
    have hprod1 : (9 : ℝ) ^ d * Real.exp (-(5 / 2 : ℝ) * (d : ℝ)) ≤ 1 := by
      have hp := pow_le_one₀ (by positivity) hbase (n := d)
      rw [mul_pow, ← Real.exp_nat_mul] at hp; simpa [mul_comm] using hp
    rw [show -(ProbabilityTheory.johnsonConst / 4) * (1 / 2 : ℝ) ^ 2 * ((500 * d : ℕ) : ℝ) =
        -(5 / 2 : ℝ) * (d : ℝ) + -(20 * (d : ℝ) / 192) by
      rw [ProbabilityTheory.johnsonConst_def, Nat.cast_mul]; push_cast; ring,
      Real.exp_add, ← mul_assoc]
    calc (9 : ℝ) ^ d * Real.exp (-(5 / 2 : ℝ) * (d : ℝ)) * Real.exp (-(20 * (d : ℝ) / 192))
        ≤ 1 * Real.exp (-(d : ℝ) / 192) :=
          mul_le_mul hprod1 (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le zero_le_one
      _ ≤ (6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3 := by simpa only [one_mul] using hexp192
  have h2 : Real.exp (-(ProbabilityTheory.johnsonConst / 4) * (1 / 2 : ℝ) ^ 2 * (d : ℝ)) ≤
      (6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3 := by
    rwa [show -(ProbabilityTheory.johnsonConst / 4) * (1 / 2 : ℝ) ^ 2 * (d : ℝ) =
        -(d : ℝ) / 192 by rw [ProbabilityTheory.johnsonConst_def]; ring]
  have h3 : Real.exp (-ProbabilityTheory.johnsonConst * (1 / 2 : ℝ) ^ 2 * (d : ℝ)) ≤
      (6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3 :=
    (Real.exp_le_exp.mpr (by rw [ProbabilityTheory.johnsonConst_def]; linarith)).trans hexp192
  refine ⟨?_, ?_⟩
  · rw [lcSingleStepFailProb_def, min_eq_left hd]
    have h1' : 2 * (9 : ℝ) ^ d *
        Real.exp (-(ProbabilityTheory.johnsonConst / 4) * (1 / 2 : ℝ) ^ 2 *
          ((500 * d : ℕ) : ℝ)) ≤
        2 * ((6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h9 (by norm_num)
    have h2' := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 162)
    have h3' := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 2)
    have h9sq : 2 * (9 : ℝ) ^ 2 = 162 := by norm_num
    rw [h9sq]; simp only [Nat.cast_one, mul_one]
    linarith [show 2 * ((6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3) +
        162 * ((6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3) + 2 * ((6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3) =
        (166 * 6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3 by ring]
  · rw [ncSingleStepFailProb_def, lcSingleStepFailProb_def]
    linarith [show 0 ≤ 2 * ((1 : ℕ) : ℝ) *
      Real.exp (-ProbabilityTheory.johnsonConst * (1 / 2 : ℝ) ^ 2 * (d : ℝ)) by positivity]

private def stepsizeCEGood (d n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Set (Matrix (Fin d) (Fin n) ℝ) :=
  (badRowSet d n (1 / 2) ∪ {P | ¬ ((1 / 2 : ℝ) * (d : ℝ) * ‖x‖ ^ 2 ≤
    ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2 ∧
    ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2 ≤ (3 / 2 : ℝ) * (d : ℝ) * ‖x‖ ^ 2)})ᶜ

private lemma measurableSet_stepsizeCEGood (d n : ℕ) :
    MeasurableSet
      {p : EuclideanSpace ℝ (Fin n) × Matrix (Fin d) (Fin n) ℝ | p.2 ∈ stepsizeCEGood d n p.1} := by
  have hPx : Continuous (fun p : EuclideanSpace ℝ (Fin n) × Matrix (Fin d) (Fin n) ℝ ↦
      ‖WithLp.toLp 2 (p.2 *ᵥ p.1.ofLp)‖ ^ 2) := by
    have hsq : ∀ p : EuclideanSpace ℝ (Fin n) × Matrix (Fin d) (Fin n) ℝ,
        ‖WithLp.toLp 2 (p.2 *ᵥ p.1.ofLp)‖ ^ 2 =
          ∑ i : Fin d, (∑ j : Fin n, p.2 i j * p.1 j) ^ 2 := fun p ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]; rfl
    simp_rw [hsq]
    fun_prop
  have hnx : Continuous (fun p : EuclideanSpace ℝ (Fin n) × Matrix (Fin d) (Fin n) ℝ ↦
      ‖p.1‖ ^ 2) := (continuous_norm.comp continuous_fst).pow 2
  have hvec : MeasurableSet {p : EuclideanSpace ℝ (Fin n) × Matrix (Fin d) (Fin n) ℝ |
      (1 / 2 : ℝ) * (d : ℝ) * ‖p.1‖ ^ 2 ≤ ‖WithLp.toLp 2 (p.2 *ᵥ p.1.ofLp)‖ ^ 2 ∧
      ‖WithLp.toLp 2 (p.2 *ᵥ p.1.ofLp)‖ ^ 2 ≤ (3 / 2 : ℝ) * (d : ℝ) * ‖p.1‖ ^ 2} :=
    (isClosed_le (continuous_const.mul hnx) hPx).measurableSet.inter
      (isClosed_le hPx (continuous_const.mul hnx)).measurableSet
  exact ((measurableSet_badRowSet_prod d n (1 / 2)).union hvec.compl).compl

private lemma measurable_lcStepBacktrack_ce {d n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ}
    (hfsmooth : TauCeti.HasLipschitzGrad 1 f (gradient f))
    (hg_lip0 : ∀ i : Fin 1, TauCeti.HasLipschitzGrad 0 (g i) (gradient (g i)))
    (h β δ₁ : ℝ) :
    Measurable (Function.uncurry (lcStepBacktrack (d := d) f g h β 1 δ₁ (1 / 2))) := by
  have hsnd : Continuous (Prod.snd :
      EuclideanSpace ℝ (Fin n) × Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ) :=
    continuous_snd
  have hM : Measurable (fun p : EuclideanSpace ℝ (Fin n) × Matrix (Fin d) (Fin n) ℝ ↦
      sketchMatrix p.2) := by
    have hEq : (fun p : EuclideanSpace ℝ (Fin n) × Matrix (Fin d) (Fin n) ℝ ↦ sketchMatrix p.2) =
        fun p ↦ (1 / (n : ℝ)) • p.2ᵀ := funext fun p ↦ sketchMatrix_def p.2
    rw [hEq]
    exact ((Continuous.matrix_transpose hsnd).const_smul (1 / (n : ℝ))).measurable
  have hnorm := ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm.measurable).comp
    (measurable_dirLC1 (d := d) hfsmooth hg_lip0 1)
  have hmul : ∀ u : EuclideanSpace ℝ (Fin n) × Matrix (Fin d) (Fin n) ℝ → Fin d → ℝ,
      Measurable u → Measurable (fun p ↦ WithLp.toLp 2 (sketchMatrix p.2 *ᵥ u p)) := fun u hu ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr fun i ↦
      Finset.measurable_sum Finset.univ fun j _ ↦
        ((Matrix.measurable_apply.comp hM).mul ((measurable_pi_apply j).comp hu)))
  classical
  have hdir : Measurable (fun p : EuclideanSpace ℝ (Fin n) × Matrix (Fin d) (Fin n) ℝ ↦
      if δ₁ < ‖WithLp.toLp 2 (dirLC1 f g 1 p.1 p.2)‖ then
        WithLp.toLp 2 (sketchMatrix p.2 *ᵥ dirLC1 f g 1 p.1 p.2)
      else WithLp.toLp 2 (sketchMatrix p.2 *ᵥ dirLC2 f g 1 p.1 p.2)) :=
    Measurable.ite (hnorm (measurableSet_Ioi (a := δ₁)))
      (hmul _ (measurable_dirLC1 (d := d) hfsmooth hg_lip0 1))
      (hmul _ (measurable_dirLC2 (d := d) hfsmooth hg_lip0 1))
  have hstop : MeasurableSet {p : EuclideanSpace ℝ (Fin n) × Matrix (Fin d) (Fin n) ℝ |
      lcStopCond f g 1 δ₁ (1 / 2) p.1 p.2} := by
    have hEq : {p : EuclideanSpace ℝ (Fin n) × Matrix (Fin d) (Fin n) ℝ |
        lcStopCond f g 1 δ₁ (1 / 2) p.1 p.2} =
        {p | ‖WithLp.toLp 2 (dirLC1 f g 1 p.1 p.2)‖ ≤ δ₁} ∩
          {p | ∀ i : {j : Fin 1 // j ∈ activeSet g 1 p.1},
            -(1 / 2 : ℝ) ≤ lagrangeMultiplier f g 1 p.1 p.2 i} := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, lcStopCond_iff]
    rw [hEq]
    exact (hnorm (measurableSet_Iic (a := δ₁))).inter
      (measurableSet_forall_lagrangeMultiplier_ge hfsmooth hg_lip0 1 (1 / 2))
  have hfn : Function.uncurry (lcStepBacktrack (d := d) f g h β 1 δ₁ (1 / 2)) =
      fun p ↦ if lcStopCond f g 1 δ₁ (1 / 2) p.1 p.2 then p.1 else
        let dir := if δ₁ < ‖WithLp.toLp 2 (dirLC1 f g 1 p.1 p.2)‖ then
          WithLp.toLp 2 (sketchMatrix p.2 *ᵥ dirLC1 f g 1 p.1 p.2)
        else WithLp.toLp 2 (sketchMatrix p.2 *ᵥ dirLC2 f g 1 p.1 p.2)
        p.1 + backtrackStep g h β p.1 dir • dir :=
    funext fun ⟨x, P⟩ ↦ lcStepBacktrack_def f g h β 1 δ₁ (1 / 2) x P
  rw [hfn]
  exact Measurable.ite hstop continuous_fst.measurable
    (continuous_fst.measurable.add ((measurable_backtrackStep
      (fun i ↦ (hg_lip0 i).continuous) h β continuous_fst.measurable hdir).smul hdir))

private lemma stepsizeCE_step_det {d n : ℕ} (hd : 2 ≤ d) (hn_eq : n = 500 * d)
    {M R h β : ℝ} (hM_ge : 1 ≤ M) (hR_M : 2 * M ≤ R - 2)
    (hh_lo : 4 * (n : ℝ) < h) (hh_hi : h ≤ 8 * (n : ℝ)) (hβ0 : 0 < β) (hβ1 : β < 1)
    {x : EuclideanSpace ℝ (Fin n)} {P : Matrix (Fin d) (Fin n) ℝ}
    (hx1 : 1 ≤ ‖x‖) (hxub : ‖x‖ ≤ M) (hP : P ∈ stepsizeCEGood d n x) :
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
    let g : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ := fun _ y ↦ y ⟨0, by omega⟩ - R
    let δ₁ := Real.sqrt ((d : ℝ) * (1 - 1 / 2) / (n : ℝ) ^ 2) * (1 / 2)
    let stepLC := lcStepBacktrack f g h β 1 δ₁ (1 / 2)
    let stepNC := ncStepBacktrack f g h β 1 δ₁ (1 / 2)
    ¬ lcStopCond f g 1 δ₁ (1 / 2) x P ∧ ¬ ncStopCond f g 1 δ₁ (1 / 2) x P ∧
    x ∈ feasibleSet g ∧ stepNC x P = stepLC x P ∧ f x < f (stepLC x P) ∧
    1 ≤ ‖stepLC x P‖ ∧ ‖stepLC x P‖ ≤ 2 * ‖x‖ := by
  intro f g δ₁ stepLC stepNC
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_cast : (n : ℝ) = 500 * (d : ℝ) := by simp [hn_eq]
  have hfeas_of_norm : ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ ≤ R - 2 →
      y ∈ feasibleSet g ∧ activeSet g 1 y = ∅ := fun y hy ↦ by
    have hy0 : y ⟨0, by omega⟩ ≤ R - 2 := by
      have h1 := PiLp.norm_apply_le y ⟨0, by omega⟩
      rw [Real.norm_eq_abs] at h1; linarith [(abs_le.mp (h1.trans hy)).2]
    have hgy : g 0 y ≤ -2 := by simp only [g]; linarith
    refine ⟨(mem_feasibleSet_iff g).mpr fun i ↦ by rw [Fin.eq_zero i]; linarith,
      Finset.eq_empty_of_forall_notMem fun i hi ↦ ?_⟩
    rw [Fin.eq_zero i, mem_activeSet_iff, gradient_coord_sub'] at hi
    have hgn : ‖(EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
      simp
    rw [hgn] at hi; linarith [le_max_right (0 : ℝ) (-g 0 y)]
  obtain ⟨hx_feas, hact_emp⟩ := hfeas_of_norm x (by linarith)
  have hnot_row : P ∉ badRowSet d n (1 / 2) := fun h ↦ hP (Or.inl h)
  have hvec_good : (1 / 2 : ℝ) * (d : ℝ) * ‖x‖ ^ 2 ≤ ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2 ∧
      ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2 ≤ (3 / 2 : ℝ) * (d : ℝ) * ‖x‖ ^ 2 := by
    by_contra h; exact hP (Or.inr h)
  have hdir_eq : dirLC1 f g 1 x P = -(sketchMatrix P)ᵀ *ᵥ x.ofLp ∧
      dirNC1 f g 1 x P = -(sketchMatrix P)ᵀ *ᵥ x.ofLp := by
    have : IsEmpty {i : Fin 1 // i ∈ activeSet g 1 x} :=
      ⟨fun c ↦ by have hc := c.2; simp [hact_emp] at hc⟩
    have h0 : ∀ v : {i : Fin 1 // i ∈ activeSet g 1 x} → ℝ, activeGradMatrix g 1 x *ᵥ v = 0 :=
      fun _ ↦ by ext i; simp [Matrix.mulVec, dotProduct]
    rw [dirLC1_def, dirNC1_def, h0, h0, add_zero, gradient_half_norm_sq, Matrix.neg_mulVec]
    exact ⟨rfl, rfl⟩
  set u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 ((sketchMatrix P)ᵀ *ᵥ x.ofLp)
  have hu_sq : ‖u‖ ^ 2 = (1 / (n : ℝ) ^ 2) * ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2 := by
    have hu_eq : u = (1 / (n : ℝ)) • WithLp.toLp 2 (P *ᵥ x.ofLp) := by
      ext i; simp only [u, sketchMatrix_transpose_mulVec]; rfl
    rw [hu_eq, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, one_div, inv_pow, one_div]
  have hu_bounds : ((d : ℝ) / (2 * (n : ℝ) ^ 2)) * ‖x‖ ^ 2 ≤ ‖u‖ ^ 2 ∧
      ‖u‖ ^ 2 ≤ (3 * (d : ℝ) / (2 * (n : ℝ) ^ 2)) * ‖x‖ ^ 2 := by
    rw [hu_sq]
    have hlo := mul_le_mul_of_nonneg_left hvec_good.1 (by positivity : 0 ≤ 1 / (n : ℝ) ^ 2)
    have hhi := mul_le_mul_of_nonneg_left hvec_good.2 (by positivity : 0 ≤ 1 / (n : ℝ) ^ 2)
    refine ⟨?_, ?_⟩
    · calc ((d : ℝ) / (2 * (n : ℝ) ^ 2)) * ‖x‖ ^ 2
          = (1 / (n : ℝ) ^ 2) * ((1 / 2 : ℝ) * (d : ℝ) * ‖x‖ ^ 2) := by ring
        _ ≤ (1 / (n : ℝ) ^ 2) * ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2 := hlo
    · calc (1 / (n : ℝ) ^ 2) * ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2
          ≤ (1 / (n : ℝ) ^ 2) * ((3 / 2 : ℝ) * (d : ℝ) * ‖x‖ ^ 2) := hhi
        _ = (3 * (d : ℝ) / (2 * (n : ℝ) ^ 2)) * ‖x‖ ^ 2 := by ring
  have hdir_norm : δ₁ < ‖WithLp.toLp 2 (dirLC1 f g 1 x P)‖ := by
    have hnorm_u : ‖WithLp.toLp 2 (dirLC1 f g 1 x P)‖ = ‖u‖ := by
      rw [hdir_eq.1, Matrix.neg_mulVec, WithLp.toLp_neg, norm_neg]
    rw [hnorm_u]
    have hδ1_sq : δ₁ ^ 2 = (d : ℝ) / (8 * (n : ℝ) ^ 2) := by
      dsimp only [δ₁]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hlt_sq : δ₁ ^ 2 < ‖u‖ ^ 2 := by
      have hx2 : (1 : ℝ) ≤ ‖x‖ ^ 2 := by nlinarith
      have hpos : 0 < (d : ℝ) / (8 * (n : ℝ) ^ 2) := by positivity
      have h4 : (d : ℝ) / (2 * (n : ℝ) ^ 2) = 4 * ((d : ℝ) / (8 * (n : ℝ) ^ 2)) := by ring
      have hge : (d : ℝ) / (2 * (n : ℝ) ^ 2) ≤ ((d : ℝ) / (2 * (n : ℝ) ^ 2)) * ‖x‖ ^ 2 :=
        le_mul_of_one_le_right (by positivity) hx2
      linarith [hu_bounds.1]
    exact (sq_lt_sq₀ (by dsimp only [δ₁]; positivity) (norm_nonneg u)).mp hlt_sq
  have hnostopLC : ¬ lcStopCond f g 1 δ₁ (1 / 2) x P := fun h ↦
    not_lt_of_ge ((lcStopCond_iff ..).mp h).1 hdir_norm
  have hnostopNC : ¬ ncStopCond f g 1 δ₁ (1 / 2) x P := fun h ↦
    not_lt_of_ge ((ncStopCond_iff ..).mp h).1 (by rwa [hdir_eq.2, ← hdir_eq.1])
  set w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC1 f g 1 x P)
  have hw_row := (badRowSet_def d n (1 / 2) ▸ hnot_row)
  rw [Set.mem_ofPred_eq, not_not] at hw_row
  have hw_sq : ‖w‖ ^ 2 = (1 / (n : ℝ) ^ 2) * ‖WithLp.toLp 2 (Pᵀ *ᵥ u.ofLp)‖ ^ 2 := by
    have hw_eq : w = (-(1 / (n : ℝ))) • WithLp.toLp 2 (Pᵀ *ᵥ u.ofLp) := by
      ext i
      simp only [w, hdir_eq.1, Matrix.neg_mulVec, Matrix.mulVec_neg, sketchMatrix_mulVec]
      change -(1 / (n : ℝ) * (Pᵀ *ᵥ u.ofLp) i) = -(1 / (n : ℝ)) * (Pᵀ *ᵥ u.ofLp) i; ring
    rw [hw_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity), mul_pow]
    ring_nf
  have hw_bounds : (1 / (2 * (n : ℝ))) * ‖u‖ ^ 2 ≤ ‖w‖ ^ 2 ∧
      ‖w‖ ^ 2 ≤ (3 / (2 * (n : ℝ))) * ‖u‖ ^ 2 := by
    obtain ⟨hl, hu⟩ := hw_row u
    rw [hw_sq]
    have hlo := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 1 / (n : ℝ))
    have hhi := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1 / (n : ℝ))
    refine ⟨?_, ?_⟩
    · calc (1 / (2 * (n : ℝ))) * ‖u‖ ^ 2
          = (1 / (n : ℝ)) * ((1 - (1 / 2 : ℝ)) * ‖u‖ ^ 2) := by ring
        _ ≤ (1 / (n : ℝ)) * ((1 / (n : ℝ)) * ‖WithLp.toLp 2 (Pᵀ *ᵥ u.ofLp)‖ ^ 2) := hlo
        _ = (1 / (n : ℝ) ^ 2) * ‖WithLp.toLp 2 (Pᵀ *ᵥ u.ofLp)‖ ^ 2 := by ring
    · calc (1 / (n : ℝ) ^ 2) * ‖WithLp.toLp 2 (Pᵀ *ᵥ u.ofLp)‖ ^ 2
          = (1 / (n : ℝ)) * ((1 / (n : ℝ)) * ‖WithLp.toLp 2 (Pᵀ *ᵥ u.ofLp)‖ ^ 2) := by ring
        _ ≤ (1 / (n : ℝ)) * ((1 + (1 / 2 : ℝ)) * ‖u‖ ^ 2) := hhi
        _ = (3 / (2 * (n : ℝ))) * ‖u‖ ^ 2 := by ring
  have hhw_le : h * ‖w‖ ≤ ‖x‖ := by
    have hh0 : 0 < h := by linarith
    have hsq : (h * ‖w‖) ^ 2 ≤ ‖x‖ ^ 2 := by
      have hw_x : ‖w‖ ^ 2 ≤ (9 * (d : ℝ) / (4 * (n : ℝ) ^ 3)) * ‖x‖ ^ 2 :=
        hw_bounds.2.trans ((mul_le_mul_of_nonneg_left hu_bounds.2 (by positivity)).trans_eq
          (by ring))
      have hh2 : h ^ 2 ≤ 64 * (n : ℝ) ^ 2 := by nlinarith
      calc (h * ‖w‖) ^ 2 = h ^ 2 * ‖w‖ ^ 2 := mul_pow h ‖w‖ 2
        _ ≤ (64 * (n : ℝ) ^ 2) * ((9 * (d : ℝ) / (4 * (n : ℝ) ^ 3)) * ‖x‖ ^ 2) :=
            mul_le_mul hh2 hw_x (sq_nonneg _) (by positivity)
        _ = (144 / 500 : ℝ) * ‖x‖ ^ 2 := by rw [hn_cast]; field_simp [hd_pos.ne']; ring
        _ ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
    exact (sq_le_sq₀ (by positivity) (norm_nonneg x)).mp hsq
  have hbt : backtrackStep g h β x w = h := by
    have hfeas_int : ∀ α : ℝ, 0 ≤ α → α ≤ h → x + α • w ∈ feasibleSet g := fun α hα0 hαh ↦
      (hfeas_of_norm (x + α • w) (by
        have htri : ‖x + α • w‖ ≤ ‖x‖ + α * ‖w‖ := by
          simpa only [norm_smul, Real.norm_of_nonneg hα0] using norm_add_le x (α • w)
        have hαw : α * ‖w‖ ≤ h * ‖w‖ := mul_le_mul_of_nonneg_right hαh (norm_nonneg w)
        linarith)).1
    have hcnt := (backtrackStep_feasible_and_bounds (by linarith) hβ0 hβ1 (by linarith)
      hfeas_int).2.2.2.1 le_rfl
    rw [backtrackStep_def, hcnt, pow_zero, mul_one]
  have hstepLC_eq : stepLC x P = x + h • w := by
    dsimp only [stepLC]; rw [lcStepBacktrack_def]; simp only [hnostopLC, hdir_norm, ↓reduceIte]
    exact congrArg (fun t ↦ x + t • w) hbt
  have hstepNC_eq : stepNC x P = x + h • w := by
    dsimp only [stepNC]; rw [ncStepBacktrack_def]
    simp only [hnostopNC, hdir_eq.2, ← hdir_eq.1, hdir_norm, ↓reduceIte]
    exact congrArg (fun t ↦ x + t • w) hbt
  have hinner : ⟪x, w⟫_ℝ = -‖u‖ ^ 2 := by
    have : ⟪x, w⟫_ℝ = -(x.ofLp ⬝ᵥ (sketchMatrix P *ᵥ u.ofLp)) := by
      rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
      simp only [w, hdir_eq.1, Matrix.neg_mulVec, Matrix.mulVec_neg, dotProduct]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        change (-(sketchMatrix P *ᵥ u.ofLp) i) * x i = _; ring
    rw [this, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, u, Real.norm_eq_abs, sq_abs, ← sq]
  have hf_inc : f x < f (x + h • w) := by
    have hdiff : f (x + h • w) - f x = h * (-‖u‖ ^ 2) + h ^ 2 / 2 * ‖w‖ ^ 2 := by
      rw [← hinner]; exact half_norm_sq_add x w h
    have hu_pos : 0 < ‖u‖ ^ 2 := lt_of_lt_of_le (by positivity)
      (le_trans (le_mul_of_one_le_right (by positivity) (by nlinarith : (1 : ℝ) ≤ ‖x‖ ^ 2))
        hu_bounds.1)
    have hquad : 0 < h * (h / (4 * (n : ℝ)) - 1) * ‖u‖ ^ 2 :=
      mul_pos (mul_pos (by linarith) (by rw [sub_pos, lt_div_iff₀ (by positivity)]; linarith))
        hu_pos
    have hterm : h ^ 2 / (4 * (n : ℝ)) * ‖u‖ ^ 2 ≤ h ^ 2 / 2 * ‖w‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hw_bounds.1 (by positivity : 0 ≤ h ^ 2 / 2)
      linarith [show h ^ 2 / 2 * (1 / (2 * (n : ℝ)) * ‖u‖ ^ 2) =
        h ^ 2 / (4 * (n : ℝ)) * ‖u‖ ^ 2 by ring]
    linarith [show h * (h / (4 * (n : ℝ)) - 1) * ‖u‖ ^ 2 =
      h * (-‖u‖ ^ 2) + h ^ 2 / (4 * (n : ℝ)) * ‖u‖ ^ 2 by ring]
  have hnorm_ge : 1 ≤ ‖x + h • w‖ := by
    have hlt : ‖x‖ ^ 2 < ‖x + h • w‖ ^ 2 := by simp only [f] at hf_inc; linarith
    have h1 : (1 : ℝ) ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ zero_le_one hx1 2
    exact le_of_lt ((sq_lt_sq₀ zero_le_one (norm_nonneg _)).mp (h1.trans_lt hlt))
  have hnorm_le : ‖x + h • w‖ ≤ 2 * ‖x‖ := by
    have htri : ‖x + h • w‖ ≤ ‖x‖ + h * ‖w‖ := by
      simpa only [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ h)]
        using norm_add_le x (h • w)
    linarith
  exact ⟨hnostopLC, hnostopNC, hx_feas, hstepNC_eq.trans hstepLC_eq.symm, hstepLC_eq ▸ hf_inc,
    hstepLC_eq ▸ hnorm_ge, hstepLC_eq ▸ hnorm_le⟩

end Helpers

section UnconstrainedStepsizeCounterexample

/-- **Counterexample to unconstrained initial step sizes `h` in Theorems 5 and 10**: on a
canonical affine-and-convex quadratic program with `2 ≤ d < n` and `m = 1` satisfying Assumptions
1–4 (where both `1 - (K + 1) * lcSingleStepFailProb d n 1 (1 / 2) ≥ 1 / 2` and
`1 - (K + 1) * ncSingleStepFailProb d n 1 (1 / 2) ≥ 1 / 2`), for every `h ∈ (4 n, 8 n]` and
`β ∈ (0, 1)`, literal backtracking Algorithms 1 (`lcStepBacktrack`) and 2 (`ncStepBacktrack`)
accept `α_k = h` without shrinking, strictly increase `f` at every step `k ≤ K`, and fail to
terminate within `K = ⌈(f x₀ - f*) / δ⌉` iterations with probability at least `3 / 4` (so the
termination probability is at most `1 / 4 < 1 / 2`). -/
theorem counterexample_unconstrained_stepsize_h :
    ∃ (d n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (g : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)),
      2 ≤ d ∧ d < n ∧
      TauCeti.HasLipschitzGrad 1 f (gradient f) ∧
      (∀ i : Fin 1, IsAffineConstraint (g i)) ∧
      (∀ i : Fin 1, TauCeti.HasLipschitzGrad 1 (g i) (gradient (g i))) ∧
      (∀ i : Fin 1, ConvexOn ℝ Set.univ (g i)) ∧
      HasInteriorPoint g ∧
      IsCompact (levelSet f g x₀) ∧
      x₀ ∈ feasibleSet g ∧
      (∀ x ∈ feasibleSet g, (0 : ℝ) ≤ f x) ∧
      (∀ x ∈ levelSet f g x₀, HasActiveLICQ g 1 d x) ∧
      HasNonzeroBoundaryExtrema f g x₀ 1 ∧
      let δ := lcDelta 1 1 (1 / 2) (1 / 2) (1 / 2) 1 1 d n
      let K := Nat.ceil ((f x₀ - 0) / δ)
      let δ₁ := Real.sqrt ((d : ℝ) * (1 - 1 / 2) / (n : ℝ) ^ 2) * (1 / 2)
      0 < δ ∧
      (1 / 2 : ℝ) ≤ 1 - ((K + 1 : ℕ) : ℝ) * lcSingleStepFailProb d n 1 (1 / 2) ∧
      (1 / 2 : ℝ) ≤ 1 - ((K + 1 : ℕ) : ℝ) * ncSingleStepFailProb d n 1 (1 / 2) ∧
      ∀ h β : ℝ, 4 * (n : ℝ) < h → h ≤ 8 * (n : ℝ) → 0 < β → β < 1 →
        let stepLC := lcStepBacktrack f g h β 1 δ₁ (1 / 2)
        let stepNC := ncStepBacktrack f g h β 1 δ₁ (1 / 2)
        (3 / 4 : ℝ) ≤ (Measure.pi fun _ : Fin (K + 1) ↦ stdGaussianMatrix d n).real
          {Ps | ∀ k : Fin (K + 1),
            ¬ lcStopCond f g 1 δ₁ (1 / 2) (runIter stepLC x₀ Ps k.1) (Ps k) ∧
            ¬ ncStopCond f g 1 δ₁ (1 / 2) (runIter stepNC x₀ Ps k.1) (Ps k) ∧
            runIter stepLC x₀ Ps k.1 ∈ feasibleSet g ∧
            runIter stepNC x₀ Ps k.1 ∈ feasibleSet g ∧
            f (runIter stepLC x₀ Ps k.1) < f (stepLC (runIter stepLC x₀ Ps k.1) (Ps k)) ∧
            f (runIter stepNC x₀ Ps k.1) < f (stepNC (runIter stepNC x₀ Ps k.1) (Ps k))} ∧
        (Measure.pi fun _ : Fin (K + 1) ↦ stdGaussianMatrix d n).real
          {Ps | ∃ k : Fin (K + 1),
            lcStopCond f g 1 δ₁ (1 / 2) (runIter stepLC x₀ Ps k.1) (Ps k)} ≤ 1 / 4 ∧
        (Measure.pi fun _ : Fin (K + 1) ↦ stdGaussianMatrix d n).real
          {Ps | ∃ k : Fin (K + 1),
            ncStopCond f g 1 δ₁ (1 / 2) (runIter stepNC x₀ Ps k.1) (Ps k)} ≤ 1 / 4 := by
  obtain ⟨d, hd, hnum⟩ : ∃ d : ℕ, 2 ≤ d ∧
      ((6000 + 1 : ℕ) : ℝ) * ((166 * 6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3) ≤ 1 / 4 :=
    ⟨10 ^ 5, by norm_num, by norm_num⟩
  let n : ℕ := 500 * d
  have hn : d < n := by omega
  obtain ⟨M, hM_ge, hM_pow⟩ : ∃ M : ℝ, (1 : ℝ) ≤ M ∧ ∀ j : ℕ, j ≤ 6000 → (2 : ℝ) ^ j ≤ M :=
    ⟨(2 : ℝ) ^ 6000, one_le_pow₀ (by norm_num), fun j hj ↦ pow_le_pow_right₀ (by norm_num) hj⟩
  let R : ℝ := 2 * M + 12
  have hR_ge : (12 : ℝ) ≤ R := by dsimp only [R]; linarith
  have hR_M : 2 * M ≤ R - 2 := by dsimp only [R]; linarith
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
  let g : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ := fun _ y ↦ y ⟨0, by omega⟩ - R
  let x₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hfsmooth : TauCeti.HasLipschitzGrad 1 f (gradient f) := hasLipschitzGrad_half_norm_sq
  have haff : ∀ i : Fin 1, IsAffineConstraint (g i) := fun _ ↦
    isAffineConstraint_coord_sub' ⟨0, by omega⟩ R
  have hg_lip0 : ∀ i : Fin 1, TauCeti.HasLipschitzGrad 0 (g i) (gradient (g i)) := fun i ↦
    (haff i).hasLipschitzGrad_zero
  have hg_lip1 : ∀ i : Fin 1, TauCeti.HasLipschitzGrad 1 (g i) (gradient (g i)) := fun i ↦ by
    have h0 := (TauCeti.hasLipschitzGrad_iff ..).mp (hg_lip0 i)
    exact (TauCeti.hasLipschitzGrad_iff ..).mpr ⟨zero_le_one, h0.2.1, fun x y ↦
      (h0.2.2 x y).trans (by simp [norm_nonneg])⟩
  have hconv : ∀ i : Fin 1, ConvexOn ℝ Set.univ (g i) := fun _ ↦
    ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
      simp only [g, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h1 : a * R + b * R = R := by rw [← add_mul, hab, one_mul]
      linarith [mul_sub a (x ⟨0, by omega⟩) R, mul_sub b (y ⟨0, by omega⟩) R]⟩
  have hint : HasInteriorPoint g :=
    (hasInteriorPoint_def g).mpr ⟨0, fun _ ↦ by simp [g]; linarith⟩
  have hcomp : IsCompact (levelSet f g x₀) :=
    isCompact_levelSet_half_norm_sq (fun i ↦ (hg_lip0 i).continuous) x₀
  have hfx₀ : f x₀ = 1 / 2 := by simp [f, x₀]
  have hfeas_of_norm : ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ ≤ R - 2 →
      y ∈ feasibleSet g ∧ activeSet g 1 y = ∅ := fun y hy ↦ by
    have hy0 : y ⟨0, by omega⟩ ≤ R - 2 := by
      have h1 := PiLp.norm_apply_le y ⟨0, by omega⟩
      rw [Real.norm_eq_abs] at h1; linarith [(abs_le.mp (h1.trans hy)).2]
    have hgy : g 0 y ≤ -2 := by simp only [g]; linarith
    refine ⟨(mem_feasibleSet_iff g).mpr fun i ↦ by rw [Fin.eq_zero i]; linarith,
      Finset.eq_empty_of_forall_notMem fun i hi ↦ ?_⟩
    rw [Fin.eq_zero i, mem_activeSet_iff, gradient_coord_sub'] at hi
    have hgn : ‖(EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
      simp
    rw [hgn] at hi; linarith [le_max_right (0 : ℝ) (-g 0 y)]
  have hx₀_feas : x₀ ∈ feasibleSet g := (hfeas_of_norm x₀ (by simp [x₀]; linarith)).1
  have hlicq : ∀ x ∈ levelSet f g x₀, HasActiveLICQ g 1 d x := fun x hx ↦ by
    have hnx : ‖x‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg x) zero_le_one).mp (by
      have := ((mem_levelSet_iff ..).mp hx).2; simp only [f, hfx₀] at this; linarith)
    have hemp := (hfeas_of_norm x (by linarith)).2
    have : IsEmpty {i : Fin 1 // i ∈ activeSet g 1 x} :=
      ⟨fun c ↦ by have hc := c.2; simp [hemp] at hc⟩
    exact (hasActiveLICQ_iff ..).mpr ⟨linearIndependent_empty_type, by rw [hemp]; simp; omega⟩
  have hbdy : HasNonzeroBoundaryExtrema f g x₀ 1 :=
    lemma_upper_bound_out_boundary hg_lip1 hconv hint zero_lt_one
  refine ⟨d, n, f, g, x₀, hd, hn, hfsmooth, haff, hg_lip1, hconv, hint, hcomp, hx₀_feas,
    fun x _ ↦ by positivity, hlicq, hbdy, ?_⟩
  intro δ K δ₁
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_cast : (n : ℝ) = 500 * (d : ℝ) := by simp [n]
  have hδ_eq : δ = 1 / 12000 := by
    have hlarge := lcDelta_large_n_eq (d := d) (n := n) (by omega) (by omega)
      (L := 1) (ε₀ := 1) (ε := 1 / 2) (ε₁ := 1 / 2) (ε₂ := 1 / 2) (Uf := 1) (lamStar := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hn_cast]; linarith)
    rw [show δ = lcDelta 1 1 (1 / 2) (1 / 2) (1 / 2) 1 1 d n from rfl, hlarge, hn_cast]
    have hrat : (d : ℝ) / (500 * (d : ℝ)) = 1 / 500 := by field_simp [hd_pos.ne']
    rw [hrat]; norm_num
  have hK_eq : K = 6000 := by
    change Nat.ceil ((f x₀ - 0) / δ) = 6000; rw [hfx₀, hδ_eq]; norm_num
  obtain ⟨hfail_lc, hfail_nc⟩ := failProb_500_le_for_ce d hd
  have hKfail_lc : ((K + 1 : ℕ) : ℝ) * lcSingleStepFailProb d n 1 (1 / 2) ≤ 1 / 4 := by
    rw [hK_eq]
    exact (mul_le_mul_of_nonneg_left hfail_lc (by positivity)).trans hnum
  have hKfail_nc : ((K + 1 : ℕ) : ℝ) * ncSingleStepFailProb d n 1 (1 / 2) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left hfail_nc (by positivity)).trans hKfail_lc
  refine ⟨by rw [hδ_eq]; norm_num, by linarith, by linarith, fun h β hh_lo hh_hi hβ0 hβ1 ↦ ?_⟩
  intro stepLC stepNC
  have hGood_meas := measurableSet_stepsizeCEGood d n
  have hstepLC_meas : Measurable (Function.uncurry stepLC) :=
    measurable_lcStepBacktrack_ce hfsmooth hg_lip0 h β δ₁
  have hgood_prob : (3 / 4 : ℝ) ≤ (Measure.pi fun _ : Fin (K + 1) ↦ stdGaussianMatrix d n).real
      (allGoodSteps stepLC x₀ (stepsizeCEGood d n) (K + 1)) := by
    have hge := measureReal_allGoodSteps_ge (stdGaussianMatrix d n) (Valid := Set.univ)
      (Good := stepsizeCEGood d n) (step := stepLC) (x₀ := x₀)
      (p := lcSingleStepFailProb d n 1 (1 / 2))
      hstepLC_meas hGood_meas (Set.mem_univ _) (fun _ _ _ _ ↦ Set.mem_univ _) (fun x _ ↦ by
        rw [stepsizeCEGood, compl_compl]
        have hset : {P : Matrix (Fin d) (Fin n) ℝ |
            ¬ ((1 / 2 : ℝ) * (d : ℝ) * ‖x‖ ^ 2 ≤ ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2 ∧
              ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2 ≤ (3 / 2 : ℝ) * (d : ℝ) * ‖x‖ ^ 2)} =
            {P | ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2 < (1 / 2 : ℝ) * (d : ℝ) * ‖x‖ ^ 2 ∨
              (3 / 2 : ℝ) * (d : ℝ) * ‖x‖ ^ 2 < ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2} := by
          ext P; simp only [Set.mem_ofPred_eq, not_and_or, not_le]
        rw [hset]
        have hu := measureReal_union_le (μ := stdGaussianMatrix d n) (badRowSet d n (1 / 2))
          {P | ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2 < (1 / 2 : ℝ) * (d : ℝ) * ‖x‖ ^ 2 ∨
            (3 / 2 : ℝ) * (d : ℝ) * ‖x‖ ^ 2 < ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2}
        have hrow := measureReal_badRowSet_le (d := d) (n := n) (by omega)
          (ε := 1 / 2) (by norm_num) (by norm_num)
        have hvec := ProbabilityTheory.measureReal_norm_sq_mulVec_stdGaussianMatrix_bad_le
          d (ε := 1 / 2) (by norm_num) (by norm_num) x
        rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
          show (1 + (1 / 2 : ℝ)) = 3 / 2 by norm_num] at hvec
        rw [lcSingleStepFailProb_def]
        have hpos : 0 ≤ 2 * (9 : ℝ) ^ min (1 + 1) d *
            Real.exp (-(ProbabilityTheory.johnsonConst / 4) * (1 / 2 : ℝ) ^ 2 * (d : ℝ)) := by
          positivity
        simp only [Nat.cast_one, mul_one]; linarith) (K + 1)
    linarith
  have hind : ∀ Ps ∈ allGoodSteps stepLC x₀ (stepsizeCEGood d n) (K + 1), ∀ j : ℕ, j ≤ K →
      1 ≤ ‖runIter stepLC x₀ Ps j‖ ∧ ‖runIter stepLC x₀ Ps j‖ ≤ (2 : ℝ) ^ j ∧
      runIter stepNC x₀ Ps j = runIter stepLC x₀ Ps j := fun Ps hPs j ↦ by
    induction j with
    | zero => intro _; simp [runIter_zero, x₀]
    | succ j ih =>
      intro hj
      obtain ⟨h1, hub, heq⟩ := ih (by omega)
      obtain ⟨_, _, _, hst, _, h1', h2'⟩ := stepsizeCE_step_det hd rfl hM_ge hR_M hh_lo hh_hi
        hβ0 hβ1 h1 (hub.trans (hM_pow j (by omega)))
        ((mem_allGoodSteps_iff ..).mp hPs ⟨j, by omega⟩)
      change stepNC (runIter stepLC x₀ Ps j) (Ps ⟨j, by omega⟩) =
        stepLC (runIter stepLC x₀ Ps j) (Ps ⟨j, by omega⟩) at hst
      rw [runIter_succ, runIter_succ]
      simp only [show j < K + 1 by omega, ↓reduceDIte, heq, hst]
      exact ⟨h1', h2'.trans (by rw [pow_succ']; linarith), trivial⟩
  have hsub_all : allGoodSteps stepLC x₀ (stepsizeCEGood d n) (K + 1) ⊆
      {Ps | ∀ k : Fin (K + 1),
        ¬ lcStopCond f g 1 δ₁ (1 / 2) (runIter stepLC x₀ Ps k.1) (Ps k) ∧
        ¬ ncStopCond f g 1 δ₁ (1 / 2) (runIter stepNC x₀ Ps k.1) (Ps k) ∧
        runIter stepLC x₀ Ps k.1 ∈ feasibleSet g ∧
        runIter stepNC x₀ Ps k.1 ∈ feasibleSet g ∧
        f (runIter stepLC x₀ Ps k.1) < f (stepLC (runIter stepLC x₀ Ps k.1) (Ps k)) ∧
        f (runIter stepNC x₀ Ps k.1) < f (stepNC (runIter stepNC x₀ Ps k.1) (Ps k))} := by
    intro Ps hPs k
    obtain ⟨h1, hub, heq⟩ := hind Ps hPs k.1 (by omega)
    obtain ⟨hns1, hns2, hfk, hst, hfi, _, _⟩ := stepsizeCE_step_det hd rfl hM_ge hR_M hh_lo hh_hi
      hβ0 hβ1 h1 (hub.trans (hM_pow k.1 (by omega))) ((mem_allGoodSteps_iff ..).mp hPs k)
    change stepNC (runIter stepLC x₀ Ps k.1) (Ps k) =
      stepLC (runIter stepLC x₀ Ps k.1) (Ps k) at hst
    rw [heq, hst]
    exact ⟨hns1, hns2, hfk, hfk, hfi, hfi⟩
  have hmeas_all : MeasurableSet (allGoodSteps stepLC x₀ (stepsizeCEGood d n) (K + 1)) := by
    have hrun_m : ∀ j : ℕ, j ≤ K →
        Measurable (fun Ps : Fin (K + 1) → Matrix (Fin d) (Fin n) ℝ ↦
          runIter stepLC x₀ Ps j) := fun j ↦ by
      induction j with
      | zero => intro _; simpa only [runIter_zero] using measurable_const
      | succ j ih =>
        intro hj
        have hstep_eq : (fun Ps : Fin (K + 1) → Matrix (Fin d) (Fin n) ℝ ↦
            runIter stepLC x₀ Ps (j + 1)) =
            fun Ps ↦ stepLC (runIter stepLC x₀ Ps j) (Ps ⟨j, by omega⟩) :=
          funext fun Ps ↦ by rw [runIter_succ]; simp [show j < K + 1 by omega]
        rw [hstep_eq]
        exact hstepLC_meas.comp ((ih (by omega)).prodMk (measurable_pi_apply ⟨j, by omega⟩))
    have heq : allGoodSteps stepLC x₀ (stepsizeCEGood d n) (K + 1) = ⋂ k : Fin (K + 1),
        (fun Ps ↦ (runIter stepLC x₀ Ps k.1, Ps k)) ⁻¹'
          {p : EuclideanSpace ℝ (Fin n) × Matrix (Fin d) (Fin n) ℝ |
            p.2 ∈ stepsizeCEGood d n p.1} := by
      ext Ps; simp [allGoodSteps_def]
    exact heq ▸ MeasurableSet.iInter fun k ↦
      hGood_meas.preimage ((hrun_m k.1 (by omega)).prodMk (measurable_pi_apply k))
  refine ⟨hgood_prob.trans (measureReal_mono hsub_all (measure_ne_top _ _)), ?_, ?_⟩
  · have hcompl := measureReal_compl_le_of_disjoint'
      (μ := Measure.pi fun _ : Fin (K + 1) ↦ stdGaussianMatrix d n) hmeas_all
      (S := {Ps | ∃ k : Fin (K + 1),
        lcStopCond f g 1 δ₁ (1 / 2) (runIter stepLC x₀ Ps k.1) (Ps k)})
      fun Ps hPs ⟨k, hk⟩ ↦ (hsub_all hPs k).1 hk
    linarith
  · have hcompl := measureReal_compl_le_of_disjoint'
      (μ := Measure.pi fun _ : Fin (K + 1) ↦ stdGaussianMatrix d n) hmeas_all
      (S := {Ps | ∃ k : Fin (K + 1),
        ncStopCond f g 1 δ₁ (1 / 2) (runIter stepNC x₀ Ps k.1) (Ps k)})
      fun Ps hPs ⟨k, hk⟩ ↦ (hsub_all hPs k).2.1 hk
    linarith

end UnconstrainedStepsizeCounterexample

end Papers.arxiv_2307_03335
