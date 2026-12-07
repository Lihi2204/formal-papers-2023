module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueyan Niu, Deniz Gündüz, Bo Bai, Wei Han,
   "Conditional Rate-Distortion-Perception Trade-Off", arXiv:2305.09318 (v2),
   https://arxiv.org/abs/2305.09318. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09318.Achievability

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Counterexample to Unconstrained $\mathcal{R}_\gamma^{(s)+}$ Achievability for $\Pi < 1$

Explicit counterexample showing that the hypothesis `1 ≤ Π` in
`IsBoundedDistortion.isAchievableStrong_of_mem_strongPlusRegionGamma_of_one_le` cannot be removed
under the paper's definitions: when $X = \mathrm{Fin}\,3$, $Z = \mathrm{Unit}$, $P_{XZ}$ is uniform
on $\mathrm{Fin}\,3 \times \mathrm{Unit}$, $D(x, y) = 0$ if $y \in \{x, x + 1\}$ and $1$
otherwise, $\Delta = 0$, $\Pi = 1/4$, $\gamma = 1/20$, $R = 13/20$, and $R_0 = 0$, we have
$f(0) = 0 \le \Pi$ and $(R, R_0, 0, \Pi) \in \mathcal{R}_\gamma^{(s)+}(P_{XZ}, D)$, yet
$(R, R_0, 0, \Pi)$ is not strongly achievable (`¬ IsAchievableStrong P_XZ D R R₀ 0 Π`).

## Main declarations

- `Papers.arxiv_2305_09318.exists_mem_strongPlusRegionGamma_not_isAchievableStrong`,
  `Papers.arxiv_2305_09318.exists_mem_strongRegionGamma_not_isAchievableStrong`.

## Source correspondence

In `main.tex` (`arXiv:2305.09318v2`):
- Section II, Definition 5 (lines 263–266) and Theorem 2.1 (lines 290–292);
  Section IV, lines 494–502.

## Formalization Notes

- For $f(\Delta) \le \Pi < 1$ at $R_0 = 0$, $\mathcal{R}_\gamma^{(s)+}(P_{XZ}, D)$ admits tuples
  that are not strongly achievable (`exists_mem_strongPlusRegionGamma_not_isAchievableStrong`).
  Theorem 2.1's strong-perception achievability proof in Section IV (lines 494–502) requires
  $1 \le \Pi$ for the relaxed branch $\mathcal{R}_\gamma^{(s)+}$
  (`isAchievableStrong_of_mem_strongPlusRegionGamma_of_one_le`) or positive common randomness via
  $\mathcal{R}_\gamma^{(s),\mathrm{full}}$ (`isAchievableStrong_of_mem_strongFullRegionGamma`).
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2305_09318

section StrongPlusCounterexample

private lemma cyclic_fin3_mem_or_add_one (x y : Fin 3) :
    y = x ∨ y = x + 1 ∨ y = x + 2 := by
  fin_cases x <;> fin_cases y <;> decide

private lemma cyclic_fin3_ne_self_add_two (x : Fin 3) : x ≠ x + 2 := by
  fin_cases x <;> decide

private lemma cyclic_fin3_add_one_ne_add_two (x : Fin 3) : x + 1 ≠ x + 2 := by
  fin_cases x <;> decide

private lemma cyclic_fin3_add_two_sub_one (x : Fin 3) : (x + 2 : Fin 3) + 1 = x := by
  fin_cases x <;> decide

private lemma logb_two_three_halves_lt_three_fifths :
    Real.logb 2 (3 / 2 : ℝ) < 3 / 5 := by
  have h1 : Real.logb 2 ((3 / 2 : ℝ) ^ (5 : ℕ)) < Real.logb 2 (8 : ℝ) :=
    Real.logb_lt_logb (by norm_num) (by positivity) (by norm_num)
  have h2 : Real.logb 2 ((3 / 2 : ℝ) ^ (5 : ℕ)) = (5 : ℝ) * Real.logb 2 (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos (by positivity), Nat.cast_ofNat]
  have h3 : Real.logb 2 (8 : ℝ) = 3 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) from by norm_num, ← Real.rpow_natCast,
      Real.logb_rpow (by norm_num) (by norm_num), Nat.cast_ofNat]
  linarith

private lemma singleLetterOutputPMF_fin3_uniform_apply
    (P_XZ : PMF (Fin 3 × Unit))
    (hP : ∀ x : Fin 3, (P_XZ (x, ())).toReal = 1 / 3)
    (W : Fin 3 × Unit → PMF (Fin 3)) (y : Fin 3) :
    (singleLetterOutputPMF P_XZ W y).toReal =
      3⁻¹ * ∑ x : Fin 3, (W (x, ()) y).toReal := by
  rw [singleLetterOutputPMF_def, toReal_channelOutputPMF_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_unique, hP, one_div, ← Finset.mul_sum]

private lemma singleLetterCondMutualInfo_fin3_uniform_ge_logb
    (P_XZ : PMF (Fin 3 × Unit))
    (hP : ∀ x : Fin 3, (P_XZ (x, ())).toReal = 1 / 3)
    (D : Fin 3 → Fin 3 → ℝ)
    (hD_def : ∀ x y : Fin 3, D x y = if y = x ∨ y = x + 1 then 0 else 1)
    {W : Fin 3 × Unit → PMF (Fin 3)}
    (hΔ : singleLetterDistortion P_XZ D W ≤ 0) :
    Real.logb 2 (3 / 2 : ℝ) ≤ singleLetterCondMutualInfo P_XZ W := by
  have hzero : ∀ x : Fin 3, (W (x, ()) (x + 2)).toReal = 0 := fun x ↦ by
    have hnn : ∀ (a b : Fin 3), 0 ≤ (P_XZ (a, ())).toReal * (W (a, ()) b).toReal * D a b :=
      fun a b ↦ by
        refine mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_
        rw [hD_def]; split_ifs <;> norm_num
    rw [singleLetterDistortion_def, Fintype.sum_prod_type] at hΔ
    simp only [Fintype.sum_unique] at hΔ
    change ∑ a : Fin 3, ∑ b : Fin 3, (P_XZ (a, ())).toReal * (W (a, ()) b).toReal * D a b ≤ 0 at hΔ
    have hle : (P_XZ (x, ())).toReal * (W (x, ()) (x + 2)).toReal * D x (x + 2) ≤
        ∑ b : Fin 3, (P_XZ (x, ())).toReal * (W (x, ()) b).toReal * D x b :=
      Finset.single_le_sum (fun b _ ↦ hnn x b) (Finset.mem_univ (x + 2))
    have hle2 : (∑ b : Fin 3, (P_XZ (x, ())).toReal * (W (x, ()) b).toReal * D x b) ≤
        ∑ a : Fin 3, ∑ b : Fin 3, (P_XZ (a, ())).toReal * (W (a, ()) b).toReal * D a b :=
      Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hnn a b) (Finset.mem_univ x)
    have hD1 : D x (x + 2) = 1 := by
      rw [hD_def, ite_eq_right]
      rintro (h1 | h1)
      · exact cyclic_fin3_ne_self_add_two x h1.symm
      · exact cyclic_fin3_add_one_ne_add_two x h1.symm
    have hmul : (1 / 3 : ℝ) * (W (x, ()) (x + 2)).toReal ≤ 0 := by
      have ht : (P_XZ (x, ())).toReal * (W (x, ()) (x + 2)).toReal * D x (x + 2) ≤ 0 :=
        (hle.trans hle2).trans hΔ
      rwa [hP x, hD1, mul_one] at ht
    linarith [ENNReal.toReal_nonneg (a := W (x, ()) (x + 2))]
  have hpy : ∀ y : Fin 3,
      (singleLetterOutputPMF P_XZ W y).toReal =
        (3⁻¹ : ℝ) * ((W (y, ()) y).toReal + (W (y + 2, ()) y).toReal) := fun y ↦ by
    rw [singleLetterOutputPMF_fin3_uniform_apply P_XZ hP W y, Fin.sum_univ_three]
    fin_cases y
    · have hz := hzero 1
      change (W (1, ()) 0).toReal = 0 at hz
      change (3⁻¹ : ℝ) * ((W (0, ()) 0).toReal + (W (1, ()) 0).toReal + (W (2, ()) 0).toReal) =
        (3⁻¹ : ℝ) * ((W (0, ()) 0).toReal + (W (2, ()) 0).toReal)
      rw [hz]; ring
    · have hz := hzero 2
      change (W (2, ()) 1).toReal = 0 at hz
      change (3⁻¹ : ℝ) * ((W (0, ()) 1).toReal + (W (1, ()) 1).toReal + (W (2, ()) 1).toReal) =
        (3⁻¹ : ℝ) * ((W (1, ()) 1).toReal + (W (0, ()) 1).toReal)
      rw [hz]; ring
    · have hz := hzero 0
      change (W (0, ()) 2).toReal = 0 at hz
      change (3⁻¹ : ℝ) * ((W (0, ()) 2).toReal + (W (1, ()) 2).toReal + (W (2, ()) 2).toReal) =
        (3⁻¹ : ℝ) * ((W (2, ()) 2).toReal + (W (1, ()) 2).toReal)
      rw [hz]; ring
  have hconv : ∀ y : Fin 3,
      (2⁻¹ : ℝ) * ((W (y, ()) y).toReal * Real.log (W (y, ()) y).toReal +
          (W (y + 2, ()) y).toReal * Real.log (W (y + 2, ()) y).toReal) ≥
        ((2⁻¹ : ℝ) * ((W (y, ()) y).toReal + (W (y + 2, ()) y).toReal)) *
          Real.log ((2⁻¹ : ℝ) * ((W (y, ()) y).toReal + (W (y + 2, ()) y).toReal)) := fun y ↦ by
    have h_jensen := Real.convexOn_mul_log.2
      (show (W (y, ()) y).toReal ∈ Set.Ici (0 : ℝ) from ENNReal.toReal_nonneg)
      (show (W (y + 2, ()) y).toReal ∈ Set.Ici (0 : ℝ) from ENNReal.toReal_nonneg)
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2⁻¹ : ℝ) + 2⁻¹ = 1)
    simp only [smul_eq_mul] at h_jensen
    have hlhs : 2⁻¹ * (W (y, ()) y).toReal + 2⁻¹ * (W (y + 2, ()) y).toReal =
        2⁻¹ * ((W (y, ()) y).toReal + (W (y + 2, ()) y).toReal) := by ring
    have hrhs : 2⁻¹ * ((W (y, ()) y).toReal * Real.log (W (y, ()) y).toReal) +
          2⁻¹ * ((W (y + 2, ()) y).toReal * Real.log (W (y + 2, ()) y).toReal) =
        2⁻¹ * ((W (y, ()) y).toReal * Real.log (W (y, ()) y).toReal +
          (W (y + 2, ()) y).toReal * Real.log (W (y + 2, ()) y).toReal) := by ring
    rwa [hlhs, hrhs] at h_jensen
  have hent_out_eq :
      pmfShannonEntropyReal ((channelJointPMF P_XZ W).map (fun xzy ↦ (xzy.2, xzy.1.2))) =
        ∑ y : Fin 3, Real.negMulLog (singleLetterOutputPMF P_XZ W y).toReal := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_unique]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    congr 1
    rw [PMF.map_apply, tsum_fintype, singleLetterOutputPMF_def, toReal_channelOutputPMF_apply]
    have hsum_y : (∑ a : (Fin 3 × Unit) × Fin 3,
        (if (y, (default : Unit)) = (a.2, a.1.2) then channelJointPMF P_XZ W a else 0)) =
        ∑ xz : Fin 3 × Unit, channelJointPMF P_XZ W (xz, y) := by
      classical
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun xz _ ↦ ?_
      rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ hy'; simp [hy'.symm]
      · intro hy; exact False.elim (hy (Finset.mem_univ y))
    rw [show (∑ a : (Fin 3 × Unit) × Fin 3,
          @ite ℝ≥0∞ ((y, (default : Unit)) = (a.2, a.1.2))
            (Classical.propDecidable _) (channelJointPMF P_XZ W a) 0) =
        ∑ a : (Fin 3 × Unit) × Fin 3,
          if (y, (default : Unit)) = (a.2, a.1.2) then channelJointPMF P_XZ W a else 0 from
      Finset.sum_congr rfl fun a _ ↦ by
        by_cases h : (y, (default : Unit)) = (a.2, a.1.2) <;> simp [h]]
    rw [hsum_y, ENNReal.toReal_sum fun xz _ ↦ (channelJointPMF P_XZ W).apply_ne_top _]
    exact Finset.sum_congr rfl fun xz _ ↦ by rw [channelJointPMF_apply, ENNReal.toReal_mul]
  have hent_joint_eq :
      pmfShannonEntropyReal (channelJointPMF P_XZ W) =
        pmfShannonEntropyReal P_XZ +
          3⁻¹ * ∑ x : Fin 3, ∑ y : Fin 3, Real.negMulLog (W (x, ()) y).toReal := by
    rw [pmfShannonEntropyReal_channelJointPMF, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_unique, hP, one_div, ← Finset.mul_sum, pmfShannonEntropyReal_def]
  have hent_z_eq : pmfShannonEntropyReal (P_XZ.map Prod.snd) = 0 := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_unique]
    have h1 : (P_XZ.map Prod.snd ()).toReal = 1 := by
      have hs := (P_XZ.map Prod.snd).sum_toReal_eq_one
      rwa [Fintype.sum_unique] at hs
    rw [h1, Real.negMulLog_one]
  have hlog_ineq :
      Real.log (3 / 2 : ℝ) ≤
        ∑ y : Fin 3, Real.negMulLog (singleLetterOutputPMF P_XZ W y).toReal -
          3⁻¹ * ∑ x : Fin 3, ∑ y : Fin 3, Real.negMulLog (W (x, ()) y).toReal := by
    have h3_sum : (∑ x : Fin 3, ∑ y : Fin 3, Real.negMulLog (W (x, ()) y).toReal) =
        ∑ y : Fin 3,
          (Real.negMulLog (W (y, ()) y).toReal +
            Real.negMulLog (W (y + 2, ()) y).toReal) := by
      have hz0 := hzero 0; change (W (0, ()) 2).toReal = 0 at hz0
      have hz1 := hzero 1; change (W (1, ()) 0).toReal = 0 at hz1
      have hz2 := hzero 2; change (W (2, ()) 1).toReal = 0 at hz2
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      simp_rw [Fin.sum_univ_three]
      change (Real.negMulLog (W (0, ()) 0).toReal + Real.negMulLog (W (0, ()) 1).toReal +
          Real.negMulLog (W (0, ()) 2).toReal) +
          (Real.negMulLog (W (1, ()) 0).toReal + Real.negMulLog (W (1, ()) 1).toReal +
            Real.negMulLog (W (1, ()) 2).toReal) +
          (Real.negMulLog (W (2, ()) 0).toReal + Real.negMulLog (W (2, ()) 1).toReal +
            Real.negMulLog (W (2, ()) 2).toReal) =
        (Real.negMulLog (W (0, ()) 0).toReal + Real.negMulLog (W (2, ()) 0).toReal) +
          (Real.negMulLog (W (1, ()) 1).toReal + Real.negMulLog (W (0, ()) 1).toReal) +
          (Real.negMulLog (W (2, ()) 2).toReal + Real.negMulLog (W (1, ()) 2).toReal)
      rw [hz0, hz1, hz2, Real.negMulLog_zero]
      ring
    have hy_term : ∀ y : Fin 3,
        Real.negMulLog (singleLetterOutputPMF P_XZ W y).toReal -
            3⁻¹ * (Real.negMulLog (W (y, ()) y).toReal +
              Real.negMulLog (W (y + 2, ()) y).toReal) ≥
          Real.log (3 / 2 : ℝ) *
            (3⁻¹ * ((W (y, ()) y).toReal + (W (y + 2, ()) y).toReal)) := fun y ↦ by
      set a := (W (y, ()) y).toReal
      set b := (W (y + 2, ()) y).toReal
      have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
      have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
      have hconv_y := hconv y
      change 2⁻¹ * (a * Real.log a + b * Real.log b) ≥
        (2⁻¹ * (a + b)) * Real.log (2⁻¹ * (a + b)) at hconv_y
      rw [hpy y]
      simp only [Real.negMulLog_eq_neg]
      have hlog_split : (3⁻¹ * (a + b)) * Real.log (3⁻¹ * (a + b)) =
          3⁻¹ * (a + b) * Real.log (2 / 3 : ℝ) +
            (2 / 3 : ℝ) * ((2⁻¹ * (a + b)) * Real.log (2⁻¹ * (a + b))) := by
        by_cases hab : a + b = 0
        · simp [hab]
        · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha0 hb0) (Ne.symm hab)
          rw [show (3⁻¹ : ℝ) * (a + b) = (2 / 3 : ℝ) * (2⁻¹ * (a + b)) from by ring,
            Real.log_mul (by norm_num) (by positivity)]
          ring
      have hlog_inv : Real.log (3 / 2 : ℝ) = -Real.log (2 / 3 : ℝ) := by
        rw [show (3 / 2 : ℝ) = (2 / 3 : ℝ)⁻¹ from by norm_num, Real.log_inv]
      nlinarith
    have hsum_y_one : (∑ y : Fin 3, (3⁻¹ : ℝ) * ((W (y, ()) y).toReal + (W (y + 2, ()) y).toReal)) =
        1 := by
      simp_rw [← hpy, singleLetterOutputPMF_fin3_uniform_apply P_XZ hP W]
      have hswap : (∑ y : Fin 3, (3⁻¹ : ℝ) * ∑ x : Fin 3, (W (x, ()) y).toReal) =
          (3⁻¹ : ℝ) * ∑ x : Fin 3, ∑ y : Fin 3, (W (x, ()) y).toReal := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      rw [hswap]
      simp_rw [(W (_, ())).sum_toReal_eq_one]
      norm_num
    rw [h3_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc Real.log (3 / 2 : ℝ)
        = Real.log (3 / 2 : ℝ) *
            ∑ y : Fin 3, (3⁻¹ : ℝ) * ((W (y, ()) y).toReal + (W (y + 2, ()) y).toReal) := by
          rw [hsum_y_one, mul_one]
      _ = ∑ y : Fin 3,
            Real.log (3 / 2 : ℝ) * (3⁻¹ * ((W (y, ()) y).toReal + (W (y + 2, ()) y).toReal)) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ y : Fin 3,
            (Real.negMulLog (singleLetterOutputPMF P_XZ W y).toReal -
              3⁻¹ * (Real.negMulLog (W (y, ()) y).toReal +
                Real.negMulLog (W (y + 2, ()) y).toReal)) :=
          Finset.sum_le_sum fun y _ ↦ hy_term y
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [singleLetterCondMutualInfo_def, pmfEntropyBase_def, pmfEntropyBase_def,
    pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
    ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def,
    hent_out_eq, hent_joint_eq, hent_z_eq, Real.logb]
  have hadd_div :
      pmfShannonEntropyReal P_XZ / Real.log 2 +
          (∑ y : Fin 3, (singleLetterOutputPMF P_XZ W y).toReal.negMulLog) / Real.log 2 -
          0 / Real.log 2 -
          (pmfShannonEntropyReal P_XZ +
            3⁻¹ * ∑ x : Fin 3, ∑ y : Fin 3, (W (x, ()) y).toReal.negMulLog) / Real.log 2 =
        (∑ y : Fin 3, (singleLetterOutputPMF P_XZ W y).toReal.negMulLog -
          3⁻¹ * ∑ x : Fin 3, ∑ y : Fin 3, (W (x, ()) y).toReal.negMulLog) / Real.log 2 := by
    ring
  rw [hadd_div]
  exact div_le_div_of_nonneg_right hlog_ineq hlog2_pos.le

private lemma fin3_sum_u_v_prod_le (q : Fin 3 → ℝ) (hq1 : ∑ a, q a = 1) :
    (∑ x : Fin 3, if q (x + 2) ≤ (1 / 12000 : ℝ) then (1 : ℝ) else (1 / 64 : ℝ)) *
        (∑ y : Fin 3, if (1 / 12000 : ℝ) < q y then (1 : ℝ) else (1 / 64 : ℝ)) ≤
      (3 / 2 : ℝ) ^ (2 : ℕ) := by
  rw [Fin.sum_univ_three] at hq1
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  change ((if q 2 ≤ (1 / 12000 : ℝ) then (1 : ℝ) else 1 / 64) +
      (if q 0 ≤ (1 / 12000 : ℝ) then (1 : ℝ) else 1 / 64) +
      (if q 1 ≤ (1 / 12000 : ℝ) then (1 : ℝ) else 1 / 64)) *
      ((if (1 / 12000 : ℝ) < q 0 then (1 : ℝ) else 1 / 64) +
      (if (1 / 12000 : ℝ) < q 1 then (1 : ℝ) else 1 / 64) +
      (if (1 / 12000 : ℝ) < q 2 then (1 : ℝ) else 1 / 64)) ≤ (3 / 2 : ℝ) ^ (2 : ℕ)
  by_cases h0 : (1 / 12000 : ℝ) < q 0 <;>
    by_cases h1 : (1 / 12000 : ℝ) < q 1 <;>
      by_cases h2 : (1 / 12000 : ℝ) < q 2
  · rw [ite_eq_right (not_le.mpr h2), ite_eq_right (not_le.mpr h0),
      ite_eq_right (not_le.mpr h1), ite_eq_left h0, ite_eq_left h1,
      ite_eq_left h2]; norm_num
  · rw [ite_eq_right (not_le.mpr h0), ite_eq_right (not_le.mpr h1),
      ite_eq_left (not_lt.mp h2), ite_eq_left h0, ite_eq_left h1,
      ite_eq_right h2]; norm_num
  · rw [ite_eq_right (not_le.mpr h0), ite_eq_left (not_lt.mp h1),
      ite_eq_right (not_le.mpr h2), ite_eq_left h0, ite_eq_right h1,
      ite_eq_left h2]; norm_num
  · rw [ite_eq_right (not_le.mpr h0), ite_eq_left (not_lt.mp h1),
      ite_eq_left (not_lt.mp h2), ite_eq_left h0, ite_eq_right h1,
      ite_eq_right h2]; norm_num
  · rw [ite_eq_left (not_lt.mp h0), ite_eq_right (not_le.mpr h1),
      ite_eq_right (not_le.mpr h2), ite_eq_right h0, ite_eq_left h1,
      ite_eq_left h2]; norm_num
  · rw [ite_eq_left (not_lt.mp h0), ite_eq_right (not_le.mpr h1),
      ite_eq_left (not_lt.mp h2), ite_eq_right h0, ite_eq_left h1,
      ite_eq_right h2]; norm_num
  · rw [ite_eq_left (not_lt.mp h0), ite_eq_left (not_lt.mp h1),
      ite_eq_right (not_le.mpr h2), ite_eq_right h0, ite_eq_right h1,
      ite_eq_left h2]; norm_num
  · exfalso; linarith [not_lt.mp h0, not_lt.mp h1, not_lt.mp h2]

private lemma pow_prod_good_card_le {n : ℕ} (w : Fin n → Fin 3 → ℝ)
    (hw0 : ∀ i a, 0 ≤ w i a)
    (K : ℕ) (hK_min : ∀ i (x : Fin n → Fin 3),
      (x i ∈ Finset.univ.filter (fun a ↦ w i a = 1)) ∨ w i (x i) = (1 / 64 : ℝ))
    (hsum_prod : (∏ i : Fin n, ∑ a : Fin 3, w i a) ≤ (3 / 2 : ℝ) ^ n) :
    ((Finset.univ.filter fun x : Fin n → Fin 3 ↦
        (Finset.univ.filter fun i : Fin n ↦ w i (x i) ≠ 1).card ≤ K).card : ℝ) ≤
      ((64 : ℝ) ^ K) * (3 / 2 : ℝ) ^ n := by
  let Good := Finset.univ.filter fun x : Fin n → Fin 3 ↦
    (Finset.univ.filter fun i : Fin n ↦ w i (x i) ≠ 1).card ≤ K
  have hlower : ∀ x ∈ Good, ((64 : ℝ)⁻¹) ^ K ≤ ∏ i : Fin n, w i (x i) := fun x hx ↦ by
    have hcard : (Finset.univ.filter fun i : Fin n ↦ w i (x i) ≠ 1).card ≤ K :=
      (Finset.mem_filter.mp hx).2
    let Bad := Finset.univ.filter fun i : Fin n ↦ w i (x i) ≠ 1
    have hsplit : (∏ i : Fin n, w i (x i)) =
        (∏ i ∈ Bad, w i (x i)) * ∏ i ∈ Finset.univ \ Bad, w i (x i) := by
      rw [← Finset.prod_sdiff (Finset.subset_univ Bad), mul_comm]
    have hgood1 : (∏ i ∈ Finset.univ \ Bad, w i (x i)) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hnot : i ∉ Bad := (Finset.mem_sdiff.mp hi).2
      simpa [Bad] using hnot
    have hbad_eq : (∏ i ∈ Bad, w i (x i)) = ((64 : ℝ)⁻¹) ^ Bad.card := by
      have hval : ∀ i ∈ Bad, w i (x i) = (64 : ℝ)⁻¹ := fun i hi ↦ by
        have hne : w i (x i) ≠ 1 := (Finset.mem_filter.mp hi).2
        rcases hK_min i x with hmem | h64
        · exact False.elim (hne (Finset.mem_filter.mp hmem).2)
        · linarith
      rw [Finset.prod_congr rfl hval, Finset.prod_const]
    rw [hsplit, hgood1, mul_one, hbad_eq]
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) hcard
  have hsum_good :
      (Good.card : ℝ) * ((64 : ℝ)⁻¹) ^ K ≤ ∑ x : Fin n → Fin 3, ∏ i : Fin n, w i (x i) := by
    calc (Good.card : ℝ) * ((64 : ℝ)⁻¹) ^ K
        = ∑ _x ∈ Good, ((64 : ℝ)⁻¹) ^ K := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Good, ∏ i : Fin n, w i (x i) := Finset.sum_le_sum fun x hx ↦ hlower x hx
      _ ≤ ∑ x : Fin n → Fin 3, ∏ i : Fin n, w i (x i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Good)
            fun x _ _ ↦ Finset.prod_nonneg fun i _ ↦ hw0 i (x i)
  have hprod_sum : (∑ x : Fin n → Fin 3, ∏ i : Fin n, w i (x i)) =
      ∏ i : Fin n, ∑ a : Fin 3, w i a := (Fintype.prod_sum fun i a ↦ w i a).symm
  have hle_rhs : (Good.card : ℝ) * ((64 : ℝ)⁻¹) ^ K ≤ (3 / 2 : ℝ) ^ n :=
    hsum_good.trans (hprod_sum ▸ hsum_prod)
  have h64_pos : (0 : ℝ) < (64 : ℝ) ^ K := by positivity
  calc (Good.card : ℝ)
      = ((Good.card : ℝ) * ((64 : ℝ)⁻¹) ^ K) * (64 : ℝ) ^ K := by
        rw [inv_pow, mul_assoc, inv_mul_cancel₀ h64_pos.ne', mul_one]
    _ ≤ (3 / 2 : ℝ) ^ n * (64 : ℝ) ^ K := mul_le_mul_of_nonneg_right hle_rhs h64_pos.le
    _ = (64 : ℝ) ^ K * (3 / 2 : ℝ) ^ n := mul_comm _ _

private lemma exists_mem_strongPlus_goodSet_prob {n M M₀ K : ℕ}
    (pX : PMF (Fin 3)) (hsrc_apply : ∀ x : Fin n → Fin 3, (PMF.pi (fun _ : Fin n ↦ pX) x).toReal =
      (1 / 3 : ℝ) ^ n)
    (w : Fin M → Fin M₀ → Fin n → Fin 3 → ℝ)
    (hw0 : ∀ m k i a, 0 ≤ w m k i a)
    (hK_min : ∀ m k i (x : Fin n → Fin 3),
      (x i ∈ Finset.univ.filter (fun a ↦ w m k i a = 1)) ∨ w m k i (x i) = (1 / 64 : ℝ))
    (isClass : Fin M × Fin M₀ → Bool) (flag : Bool)
    (hsum_prod : ∀ mk : Fin M × Fin M₀, isClass mk = flag →
      (∏ i : Fin n, ∑ a : Fin 3, w mk.1 mk.2 i a) ≤ (3 / 2 : ℝ) ^ n)
    (hMM₀_pow : (M : ℝ) * (M₀ : ℝ) * (64 : ℝ) ^ K * (1 / 2 : ℝ) ^ n ≤ 1 / 4096) :
    let goodS : Finset (Fin n → Fin 3) :=
      (Finset.univ.filter fun mk : Fin M × Fin M₀ ↦ isClass mk = flag).biUnion fun mk ↦
        Finset.univ.filter fun x : Fin n → Fin 3 ↦
          (Finset.univ.filter fun i : Fin n ↦ w mk.1 mk.2 i (x i) ≠ 1).card ≤ K
    pmfSetProb (PMF.pi fun _ : Fin n ↦ pX) (goodS : Set (Fin n → Fin 3)) ≤ 1 / 4096 := by
  intro goodS
  rw [pmfSetProb_def]
  have hsum_eq :
      (∑ x : Fin n → Fin 3, (goodS : Set (Fin n → Fin 3)).indicator
        (fun a ↦ (PMF.pi (fun _ : Fin n ↦ pX) a).toReal) x) =
      (goodS.card : ℝ) * (1 / 3 : ℝ) ^ n := by
    have hterm : ∀ x : Fin n → Fin 3,
        (goodS : Set (Fin n → Fin 3)).indicator
          (fun a ↦ (PMF.pi (fun _ : Fin n ↦ pX) a).toReal) x =
          if x ∈ goodS then (1 / 3 : ℝ) ^ n else 0 := fun x ↦ by
      by_cases hx : x ∈ goodS
      · rw [Set.indicator_of_mem hx, ite_eq_left hx]; exact hsrc_apply x
      · simp [hx]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq]
  have hcard_le : (goodS.card : ℝ) ≤ (M : ℝ) * (M₀ : ℝ) * (64 : ℝ) ^ K * (3 / 2 : ℝ) ^ n := by
    have hbi := Finset.card_biUnion_le
      (s := Finset.univ.filter fun mk : Fin M × Fin M₀ ↦ isClass mk = flag)
      (t := fun mk ↦ Finset.univ.filter fun x : Fin n → Fin 3 ↦
        (Finset.univ.filter fun i : Fin n ↦ w mk.1 mk.2 i (x i) ≠ 1).card ≤ K)
    have h1 : (goodS.card : ℝ) ≤
        ∑ mk ∈ Finset.univ.filter (fun mk : Fin M × Fin M₀ ↦ isClass mk = flag),
          ((Finset.univ.filter fun x : Fin n → Fin 3 ↦
            (Finset.univ.filter fun i : Fin n ↦ w mk.1 mk.2 i (x i) ≠ 1).card ≤ K).card : ℝ) := by
      exact_mod_cast hbi
    have h2 :
        (∑ mk ∈ Finset.univ.filter (fun mk : Fin M × Fin M₀ ↦ isClass mk = flag),
          ((Finset.univ.filter fun x : Fin n → Fin 3 ↦
            (Finset.univ.filter fun i : Fin n ↦ w mk.1 mk.2 i (x i) ≠ 1).card ≤ K).card : ℝ)) ≤
        ∑ _mk : Fin M × Fin M₀, (64 : ℝ) ^ K * (3 / 2 : ℝ) ^ n := by
      calc _ ≤ ∑ mk ∈ Finset.univ.filter (fun mk : Fin M × Fin M₀ ↦ isClass mk = flag),
            (64 : ℝ) ^ K * (3 / 2 : ℝ) ^ n :=
          Finset.sum_le_sum fun mk hmk ↦ pow_prod_good_card_le (w mk.1 mk.2) (hw0 mk.1 mk.2) K
            (hK_min mk.1 mk.2) (hsum_prod mk (Finset.mem_filter.mp hmk).2)
        _ ≤ ∑ _mk : Fin M × Fin M₀, (64 : ℝ) ^ K * (3 / 2 : ℝ) ^ n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
            positivity
    calc (goodS.card : ℝ)
        ≤ ∑ _mk : Fin M × Fin M₀, (64 : ℝ) ^ K * (3 / 2 : ℝ) ^ n := h1.trans h2
      _ = (M : ℝ) * (M₀ : ℝ) * ((64 : ℝ) ^ K * (3 / 2 : ℝ) ^ n) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      _ = (M : ℝ) * (M₀ : ℝ) * (64 : ℝ) ^ K * (3 / 2 : ℝ) ^ n := by ring
  calc (goodS.card : ℝ) * (1 / 3 : ℝ) ^ n
      ≤ ((M : ℝ) * (M₀ : ℝ) * (64 : ℝ) ^ K * (3 / 2 : ℝ) ^ n) * (1 / 3 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = (M : ℝ) * (M₀ : ℝ) * (64 : ℝ) ^ K * (1 / 2 : ℝ) ^ n := by
        rw [mul_assoc ((M : ℝ) * (M₀ : ℝ) * (64 : ℝ) ^ K), ← mul_pow]
        norm_num
    _ ≤ 1 / 4096 := hMM₀_pow

private lemma decLaw_blockDistortion_lower {n : ℕ} [NeZero n] (K : ℕ)
    (hK_lt : (n : ℝ) / 60 < (K : ℝ) + 1)
    (decP : PMF (Fin n → Fin 3))
    (x : Fin n → Fin 3)
    (hbad_gt : K < (Finset.univ.filter fun i : Fin n ↦
      (1 / 12000 : ℝ) < ((decP.map (fun y ↦ y i) (x i + 2)).toReal)).card) :
    (1 / 720000 : ℝ) ≤
      ∑ y : Fin n → Fin 3, (decP y).toReal *
        blockDistortion (fun a b : Fin 3 ↦ if b = a ∨ b = a + 1 then 0 else 1) x y := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let D : Fin 3 → Fin 3 → ℝ := fun a b ↦ if b = a ∨ b = a + 1 then 0 else 1
  let Bad := Finset.univ.filter fun i : Fin n ↦
    (1 / 12000 : ℝ) < ((decP.map (fun y ↦ y i) (x i + 2)).toReal)
  have hbad_ge : (n : ℝ) / 60 < (Bad.card : ℝ) :=
    hK_lt.trans_le (by exact_mod_cast Nat.succ_le_of_lt hbad_gt)
  have hcoord_swap :
      (∑ y : Fin n → Fin 3, (decP y).toReal * blockDistortion D x y) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ y : Fin n → Fin 3, (decP y).toReal * D (x i) (y i) := by
    have hterm : ∀ y : Fin n → Fin 3,
        (decP y).toReal * blockDistortion D x y =
          (n : ℝ)⁻¹ * ∑ i : Fin n, (decP y).toReal * D (x i) (y i) := fun y ↦ by
      rw [blockDistortion_def, mul_left_comm ((decP y).toReal), Finset.mul_sum]
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have hcoord_ge : ∀ i ∈ Bad, (1 / 12000 : ℝ) ≤
      ∑ y : Fin n → Fin 3, (decP y).toReal * D (x i) (y i) := fun i hi ↦ by
    have hq_gt : (1 / 12000 : ℝ) < (decP.map (fun y ↦ y i) (x i + 2)).toReal :=
      (Finset.mem_filter.mp hi).2
    have hD1 : D (x i) (x i + 2) = 1 := by
      dsimp [D]; rw [ite_eq_right]
      rintro (h | h)
      · exact cyclic_fin3_ne_self_add_two (x i) h.symm
      · exact cyclic_fin3_add_one_ne_add_two (x i) h.symm
    have hterm_le : (decP.map (fun y ↦ y i) (x i + 2)).toReal ≤
        ∑ y : Fin n → Fin 3, (decP y).toReal * D (x i) (y i) := by
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum fun y _ ↦ by
          split_ifs <;> [exact decP.apply_ne_top y; exact ENNReal.zero_ne_top]]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      split_ifs with hy
      · rw [← hy, hD1, mul_one]
      · simp only [ENNReal.toReal_zero]
        refine mul_nonneg ENNReal.toReal_nonneg ?_
        dsimp [D]; split_ifs <;> norm_num
    linarith
  rw [hcoord_swap]
  have hsum_i : (Bad.card : ℝ) * (1 / 12000 : ℝ) ≤
      ∑ i : Fin n, ∑ y : Fin n → Fin 3, (decP y).toReal * D (x i) (y i) := by
    calc (Bad.card : ℝ) * (1 / 12000 : ℝ)
        = ∑ _i ∈ Bad, (1 / 12000 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Bad, ∑ y : Fin n → Fin 3, (decP y).toReal * D (x i) (y i) :=
          Finset.sum_le_sum hcoord_ge
      _ ≤ ∑ i : Fin n, ∑ y : Fin n → Fin 3, (decP y).toReal * D (x i) (y i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Bad) fun i _ _ ↦
            Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg
              (by dsimp [D]; split_ifs <;> norm_num)
  calc (1 / 720000 : ℝ)
      = (n : ℝ)⁻¹ * ((n : ℝ) / 60 * (1 / 12000 : ℝ)) := by
        field_simp [hn_pos.ne']
        norm_num
    _ ≤ (n : ℝ)⁻¹ * ((Bad.card : ℝ) * (1 / 12000 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hbad_ge.le (by norm_num)) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ y : Fin n → Fin 3, (decP y).toReal * D (x i) (y i) :=
        mul_le_mul_of_nonneg_left hsum_i (inv_nonneg.mpr hn_pos.le)

private lemma decLaw_markov_goodY {n : ℕ} [NeZero n] (K : ℕ)
    (hK_lt : (n : ℝ) / 60 < (K : ℝ) + 1)
    (decP : PMF (Fin n → Fin 3))
    (goodYk : Finset (Fin n → Fin 3))
    (hgoodYk : goodYk = Finset.univ.filter fun y : Fin n → Fin 3 ↦
      (Finset.univ.filter fun i : Fin n ↦
        (if (1 / 12000 : ℝ) < (decP.map (fun z ↦ z i) (y i)).toReal
          then (1 : ℝ) else 1 / 64) ≠ 1).card ≤ K) :
    (99 / 100 : ℝ) ≤ ∑ y ∈ goodYk, (decP y).toReal := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let q : Fin n → Fin 3 → ℝ := fun i a ↦ (decP.map (fun z ↦ z i) a).toReal
  have hq1 : ∀ i, ∑ a : Fin 3, q i a = 1 := fun i ↦ (decP.map (fun z ↦ z i)).sum_toReal_eq_one
  let v : Fin n → Fin 3 → ℝ := fun i a ↦ if (1 / 12000 : ℝ) < q i a then 1 else 1 / 64
  have hexp_bad :
      (∑ y : Fin n → Fin 3, (decP y).toReal *
        ((Finset.univ.filter fun i : Fin n ↦ v i (y i) ≠ 1).card : ℝ)) ≤
      2 * (1 / 12000 : ℝ) * (n : ℝ) := by
    have hcard_eq : ∀ y : Fin n → Fin 3,
        ((Finset.univ.filter fun i : Fin n ↦ v i (y i) ≠ 1).card : ℝ) =
          ∑ i : Fin n, if v i (y i) ≠ 1 then (1 : ℝ) else 0 := fun y ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hcard_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcoord : ∀ i : Fin n,
        (∑ y : Fin n → Fin 3, (decP y).toReal * (if v i (y i) ≠ 1 then (1 : ℝ) else 0)) ≤
          2 * (1 / 12000 : ℝ) := fun i ↦ by
      let T := Finset.univ.filter fun a : Fin 3 ↦ (1 / 12000 : ℝ) < q i a
      have hT_nonempty : T.Nonempty := by
        by_contra h0
        rw [Finset.not_nonempty_iff_eq_empty] at h0
        have hsum_le : ∑ a : Fin 3, q i a ≤ 3 * (1 / 12000 : ℝ) :=
          (Finset.sum_le_sum fun a _ ↦ by
            by_contra hgt; push Not at hgt
            have hmem : a ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
            rw [h0] at hmem; exact (Finset.notMem_empty a) hmem).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num)
        linarith [hq1 i]
      have hcomp_card : (Finset.univ.filter fun a : Fin 3 ↦ q i a ≤ (1 / 12000 : ℝ)).card ≤ 2 := by
        obtain ⟨a₀, ha₀⟩ := hT_nonempty
        have hsub : (Finset.univ.filter fun a : Fin 3 ↦ q i a ≤ (1 / 12000 : ℝ)) ⊆
            Finset.univ.erase a₀ := fun a ha ↦ by
          refine Finset.mem_erase.mpr ⟨fun h_eq ↦ ?_, Finset.mem_univ a⟩
          rw [h_eq] at ha
          have h1 := (Finset.mem_filter.mp ha).2
          have h2 := (Finset.mem_filter.mp ha₀).2
          linarith
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin])
      have hsum_q :
          (∑ y : Fin n → Fin 3, (decP y).toReal * (if v i (y i) ≠ 1 then (1 : ℝ) else 0)) =
          ∑ a : Fin 3, if q i a ≤ (1 / 12000 : ℝ) then q i a else 0 := by
        have hpt : ∀ a : Fin 3,
            q i a = ∑ y : Fin n → Fin 3, if a = y i then (decP y).toReal else 0 := fun a ↦ by
          dsimp [q]
          rw [PMF.map_apply, tsum_fintype,
            ENNReal.toReal_sum fun y _ ↦ by
              split_ifs <;> [exact decP.apply_ne_top y; exact ENNReal.zero_ne_top]]
          exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
        have hite_eq : ∀ y : Fin n → Fin 3,
            (if v i (y i) ≠ 1 then (1 : ℝ) else 0) =
              if q i (y i) ≤ (1 / 12000 : ℝ) then 1 else 0 := fun y ↦ by
          by_cases hlt : (1 / 12000 : ℝ) < q i (y i)
          · have hv1 : v i (y i) = 1 := ite_eq_left hlt
            have hnotle : ¬ q i (y i) ≤ (1 / 12000 : ℝ) := not_le.mpr hlt
            rw [hv1, ite_eq_right (by simp), ite_eq_right hnotle]
          · have hv64 : v i (y i) = 1 / 64 := ite_eq_right hlt
            have hle : q i (y i) ≤ (1 / 12000 : ℝ) := not_lt.mp hlt
            rw [hv64, ite_eq_left (by norm_num), ite_eq_left hle]
        simp_rw [hite_eq]
        calc (∑ y : Fin n → Fin 3, (decP y).toReal *
              (if q i (y i) ≤ 1 / 12000 then (1 : ℝ) else 0))
            = ∑ y : Fin n → Fin 3, ∑ a : Fin 3,
                (if a = y i then (decP y).toReal else 0) *
                  (if q i a ≤ 1 / 12000 then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [Finset.sum_eq_single (y i)]
              · simp
              · intro a _ ha; simp [ha]
              · intro ha; exact False.elim (ha (Finset.mem_univ (y i)))
          _ = ∑ a : Fin 3, (∑ y : Fin n → Fin 3, if a = y i then (decP y).toReal else 0) *
                (if q i a ≤ 1 / 12000 then (1 : ℝ) else 0) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.sum_mul]
          _ = ∑ a : Fin 3, if q i a ≤ 1 / 12000 then q i a else 0 := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [← hpt a]; split_ifs <;> simp
      rw [hsum_q, ← Finset.sum_filter]
      calc ∑ a ∈ Finset.univ.filter (fun a : Fin 3 ↦ q i a ≤ 1 / 12000), q i a
          ≤ ∑ _a ∈ Finset.univ.filter (fun a : Fin 3 ↦ q i a ≤ 1 / 12000),
              (1 / 12000 : ℝ) :=
            Finset.sum_le_sum fun a ha ↦ (Finset.mem_filter.mp ha).2
        _ = ((Finset.univ.filter fun a : Fin 3 ↦ q i a ≤ 1 / 12000).card : ℝ) *
              (1 / 12000 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (1 / 12000 : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcomp_card) (by norm_num)
    calc ∑ i : Fin n, ∑ y : Fin n → Fin 3,
          (decP y).toReal * (if v i (y i) ≠ 1 then (1 : ℝ) else 0)
        ≤ ∑ _i : Fin n, (2 * (1 / 12000 : ℝ)) := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = 2 * (1 / 12000 : ℝ) * (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hnot_good :
      ((n : ℝ) / 60) * ∑ y ∈ Finset.univ \ goodYk, (decP y).toReal ≤
        2 * (1 / 12000 : ℝ) * (n : ℝ) := by
    calc ((n : ℝ) / 60) * ∑ y ∈ Finset.univ \ goodYk, (decP y).toReal
        = ∑ y ∈ Finset.univ \ goodYk, (decP y).toReal * ((n : ℝ) / 60) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
      _ ≤ ∑ y ∈ Finset.univ \ goodYk, (decP y).toReal *
            ((Finset.univ.filter fun i : Fin n ↦ v i (y i) ≠ 1).card : ℝ) := by
          refine Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hy_not : y ∉ goodYk := (Finset.mem_sdiff.mp hy).2
          have hlt : K < (Finset.univ.filter fun i : Fin n ↦ v i (y i) ≠ 1).card := by
            by_contra hle; push Not at hle
            exact hy_not (hgoodYk ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ y, hle⟩)
          exact hK_lt.le.trans (by exact_mod_cast Nat.succ_le_of_lt hlt)
      _ ≤ ∑ y : Fin n → Fin 3, (decP y).toReal *
            ((Finset.univ.filter fun i : Fin n ↦ v i (y i) ≠ 1).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset) fun y _ _ ↦
            mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
      _ ≤ 2 * (1 / 12000 : ℝ) * (n : ℝ) := hexp_bad
  have hcomp_le : (∑ y ∈ Finset.univ \ goodYk, (decP y).toReal) ≤ 1 / 100 := by
    have hdiv : ((n : ℝ) / 60) * (1 / 100 : ℝ) = 2 * (1 / 12000 : ℝ) * (n : ℝ) := by ring
    rw [← hdiv] at hnot_good
    exact le_of_mul_le_mul_left hnot_good (by positivity)
  have hsplit : (∑ y ∈ goodYk, (decP y).toReal) +
      (∑ y ∈ Finset.univ \ goodYk, (decP y).toReal) = 1 := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ goodYk)]
    exact decP.sum_toReal_eq_one
  linarith

private lemma wStar_condMutualInfo_eq
    (P_XZ : PMF (Fin 3 × Unit))
    (hP_unif : ∀ x : Fin 3, (P_XZ (x, ())).toReal = 1 / 3)
    (W_star : Fin 3 × Unit → PMF (Fin 3))
    (hW_star_apply : ∀ (x y : Fin 3),
      (W_star (x, ()) y).toReal = if y = x ∨ y = x + 1 then 1 / 2 else 0) :
    singleLetterCondMutualInfo P_XZ W_star = Real.logb 2 (3 / 2 : ℝ) := by
  have hent_out :
      pmfShannonEntropyReal
          ((channelJointPMF P_XZ W_star).map (fun xzy ↦ (xzy.2, xzy.1.2))) =
        Real.log 3 := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_unique]
    have hterm : ∀ y : Fin 3,
        (((channelJointPMF P_XZ W_star).map (fun xzy ↦ (xzy.2, xzy.1.2)) (y, ())).toReal) =
          1 / 3 := fun y ↦ by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_unique]
      have hinner : ∀ x : Fin 3,
          (∑ y' : Fin 3,
            @ite ℝ≥0∞ ((y, (default : Unit)) = (y', (default : Unit)))
              (Classical.propDecidable _)
              (channelJointPMF P_XZ W_star ((x, (default : Unit)), y')) 0) =
          channelJointPMF P_XZ W_star ((x, ()), y) := fun x ↦ by
        rw [Finset.sum_eq_single y]
        · simp
        · intro y' _ hy'
          exact ite_eq_right fun h ↦ hy' (congrArg Prod.fst h).symm
        · intro hy; exact False.elim (hy (Finset.mem_univ y))
      simp_rw [hinner,
        ENNReal.toReal_sum fun x _ ↦ (channelJointPMF P_XZ W_star).apply_ne_top _,
        channelJointPMF_apply, ENNReal.toReal_mul, hP_unif, ← Finset.mul_sum, hW_star_apply]
      fin_cases y <;> (rw [Fin.sum_univ_three]; norm_num)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.negMulLog_eq_neg]
    rw [show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ from one_div _, Real.log_inv]; ring
  have hent_xz : pmfShannonEntropyReal P_XZ = Real.log 3 := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_unique, hP_unif, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Real.negMulLog_eq_neg]
    rw [show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ from one_div _, Real.log_inv]; ring
  have hent_joint :
      pmfShannonEntropyReal (channelJointPMF P_XZ W_star) = Real.log 3 + Real.log 2 := by
    rw [pmfShannonEntropyReal_channelJointPMF, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_unique, hP_unif, one_div, ← Finset.mul_sum]
    have hw_ent : ∀ x : Fin 3, pmfShannonEntropyReal (W_star (x, ())) = Real.log 2 := fun x ↦ by
      rw [pmfShannonEntropyReal_def]
      simp_rw [hW_star_apply]
      fin_cases x <;>
        (rw [Fin.sum_univ_three]; simp [Real.negMulLog_eq_neg]; ring)
    rw [hent_xz]; simp_rw [hw_ent, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring
  have hent_z : pmfShannonEntropyReal (P_XZ.map Prod.snd) = 0 := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_unique]
    have h1 : (P_XZ.map Prod.snd ()).toReal = 1 := by
      have hs := (P_XZ.map Prod.snd).sum_toReal_eq_one
      rwa [Fintype.sum_unique] at hs
    rw [h1, Real.negMulLog_one]
  rw [singleLetterCondMutualInfo_def, pmfEntropyBase_def, pmfEntropyBase_def,
    pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
    ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def,
    hent_xz, hent_out, hent_z, hent_joint, Real.logb]
  have hlog32 : Real.log 3 - Real.log 2 = Real.log (3 / 2 : ℝ) :=
    (Real.log_div (by norm_num) (by norm_num)).symm
  rw [← hlog32]; ring

private lemma code_joint_fin3_unit_apply {n M M₀ : ℕ} [NeZero M₀]
    (P_XZ : PMF (Fin 3 × Unit)) (pX : PMF (Fin 3))
    (hP_fst : P_XZ.map Prod.fst = pX)
    (hP_unif : ∀ x : Fin 3, (P_XZ (x, ())).toReal = 1 / 3)
    (C : CondRDPCode (Fin 3) Unit n M M₀)
    (hcodeSrc : codeSourcePMF n P_XZ = PMF.pi fun _ : Fin n ↦ pX)
    (hsrc_apply : ∀ x : Fin n → Fin 3,
      (PMF.pi (fun _ : Fin n ↦ pX) x).toReal = (1 / 3 : ℝ) ^ n)
    (x y : Fin n → Fin 3) (k : Fin M₀) (m : Fin M) :
    (codeJointPMF P_XZ C (x, (fun _ ↦ ()), k, m, y)).toReal =
      (codeSourcePMF n P_XZ x).toReal * (M₀ : ℝ)⁻¹ *
        (C.enc x (fun _ ↦ ()) k m).toReal * (C.dec m (fun _ ↦ ()) k y).toReal := by
  have _ := hP_fst
  rw [codeJointPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hpi : (PMF.pi (fun _ : Fin n ↦ P_XZ) (fun i ↦ (x i, ()))).toReal =
      (codeSourcePMF n P_XZ x).toReal := by
    rw [hcodeSrc, hsrc_apply x, PMF.pi_apply, ENNReal.toReal_prod]
    simp_rw [hP_unif, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpi]

private lemma code_expectedDistortion_decomp {n M M₀ : ℕ} [NeZero M₀]
    (P_XZ : PMF (Fin 3 × Unit)) (D : Fin 3 → Fin 3 → ℝ)
    (C : CondRDPCode (Fin 3) Unit n M M₀)
    (decLaw : Fin M → Fin M₀ → PMF (Fin n → Fin 3))
    (hdec : ∀ m k, decLaw m k = C.dec m (fun _ ↦ ()) k)
    (w_mk : Fin M × Fin M₀ → (Fin n → Fin 3) → ℝ)
    (hjoint_eq : ∀ x y k m, (codeJointPMF P_XZ C (x, (fun _ ↦ ()), k, m, y)).toReal =
      w_mk (m, k) x * (decLaw m k y).toReal) :
    codeExpectedDistortion P_XZ D C =
      ∑ mk : Fin M × Fin M₀, ∑ x : Fin n → Fin 3,
        w_mk mk x * ∑ y : Fin n → Fin 3, (decLaw mk.1 mk.2 y).toReal * blockDistortion D x y := by
  have _ := hdec
  rw [codeExpectedDistortion_def]
  have hlhs :
      (∑ xy : (Fin n → Fin 3) × (Fin n → Fin 3),
        (codeSourceOutputPMF P_XZ C xy).toReal * blockDistortion D xy.1 xy.2) =
      ∑ x : Fin n → Fin 3, ∑ y : Fin n → Fin 3,
        ∑ k : Fin M₀, ∑ m : Fin M,
          (codeJointPMF P_XZ C (x, (fun _ ↦ ()), k, m, y)).toReal * blockDistortion D x y := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only
    simp_rw [← Finset.sum_mul]
    refine congrArg (· * blockDistortion D x y) ?_
    rw [codeSourceOutputPMF_def, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun w _ ↦ by
        split_ifs <;> [exact (codeJointPMF P_XZ C).apply_ne_top w; exact ENNReal.zero_ne_top],
      Fintype.sum_prod_type, Finset.sum_eq_single x]
    · rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ hy'
        rw [ite_eq_right fun h ↦ hy' (congrArg Prod.snd h).symm, ENNReal.toReal_zero]
      · intro hy; exact False.elim (hy (Finset.mem_univ y))
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      rw [ite_eq_right fun h ↦ hx' (congrArg Prod.fst h).symm, ENNReal.toReal_zero]
    · intro hx; exact False.elim (hx (Finset.mem_univ x))
  rw [hlhs, Fintype.sum_prod_type]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → Fin 3)))
    (t := (Finset.univ : Finset (Fin n → Fin 3)))]
  have h1 : ∀ y : Fin n → Fin 3,
      (∑ x : Fin n → Fin 3, ∑ k : Fin M₀, ∑ m : Fin M,
        (codeJointPMF P_XZ C (x, (fun _ ↦ ()), k, m, y)).toReal * blockDistortion D x y) =
      ∑ m : Fin M, ∑ k : Fin M₀, ∑ x : Fin n → Fin 3,
        w_mk (m, k) x * ((decLaw m k y).toReal * blockDistortion D x y) := fun y ↦ by
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin M₀)))
      (t := (Finset.univ : Finset (Fin M)))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hjoint_eq x y k m, mul_assoc]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]

private lemma codeOutput_setProb_eq {n M M₀ : ℕ} [NeZero M₀]
    (P_XZ : PMF (Fin 3 × Unit)) (C : CondRDPCode (Fin 3) Unit n M M₀)
    (decLaw : Fin M → Fin M₀ → PMF (Fin n → Fin 3))
    (w_mk : Fin M × Fin M₀ → (Fin n → Fin 3) → ℝ)
    (hjoint_eq : ∀ x y k m, (codeJointPMF P_XZ C (x, (fun _ ↦ ()), k, m, y)).toReal =
      w_mk (m, k) x * (decLaw m k y).toReal)
    (S : Finset (Fin n → Fin 3)) :
    pmfSetProb (codeOutputPMF P_XZ C) (S : Set (Fin n → Fin 3)) =
      ∑ mk : Fin M × Fin M₀, (∑ x : Fin n → Fin 3, w_mk mk x) *
        ∑ y ∈ S, (decLaw mk.1 mk.2 y).toReal := by
  rw [pmfSetProb_def]
  have hterm : ∀ y : Fin n → Fin 3,
      (S : Set (Fin n → Fin 3)).indicator (fun a ↦ (codeOutputPMF P_XZ C a).toReal) y =
        if y ∈ S then ∑ mk : Fin M × Fin M₀,
          (∑ x : Fin n → Fin 3, w_mk mk x) * (decLaw mk.1 mk.2 y).toReal else 0 := fun y ↦ by
    by_cases hy : y ∈ S
    · simp only [Set.indicator_of_mem hy, hy, ↓reduceIte]
      rw [codeOutputPMF_def, PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum fun w _ ↦ by
          split_ifs <;> [exact (codeJointPMF P_XZ C).apply_ne_top w; exact ENNReal.zero_ne_top]]
      rw [Fintype.sum_prod_type]
      trans ∑ x : Fin n → Fin 3, ∑ k : Fin M₀, ∑ m : Fin M,
          (codeJointPMF P_XZ C (x, (fun _ ↦ ()), k, m, y)).toReal
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_eq_single y]
        · simp
        · intro y' _ hy'
          rw [ite_eq_right fun h ↦ hy' h.symm, ENNReal.toReal_zero]
        · intro hy'; exact False.elim (hy' (Finset.mem_univ y))
      · rw [Finset.sum_comm]
        calc (∑ k : Fin M₀, ∑ x : Fin n → Fin 3, ∑ m : Fin M,
              (codeJointPMF P_XZ C (x, (fun _ ↦ ()), k, m, y)).toReal)
            = ∑ m : Fin M, ∑ k : Fin M₀, ∑ x : Fin n → Fin 3,
                w_mk (m, k) x * (decLaw m k y).toReal := by
              simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → Fin 3)))
                (t := (Finset.univ : Finset (Fin M)))]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ ↦
                Finset.sum_congr rfl fun k _ ↦
                  Finset.sum_congr rfl fun x _ ↦ hjoint_eq x y k m
        _ = ∑ mk : Fin M × Fin M₀,
              (∑ x : Fin n → Fin 3, w_mk mk x) * (decLaw mk.1 mk.2 y).toReal := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_mul]
    · simp [hy]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun mk _ ↦ ?_
  rw [← Finset.mul_sum]

/-- **Counterexample to dropping `1 ≤ Π` in `strongPlusRegionGamma` under Theorem 2.1**:
for the uniform source on `Fin 3` with side information `Unit` and cyclic 0-1 distortion
$D(x, y) = 0 \iff y \in \{x, x + 1\}$, the tuple $(13/20, 0, 0, 1/4)$ belongs to
$\mathcal{R}_{1/20}^{(s)+}(P_{XZ}, D)$ (with $f(0) = 0 \le 1/4$) yet is not operationally
achievable under strong perception. -/
theorem exists_mem_strongPlusRegionGamma_not_isAchievableStrong :
    ∃ (P_XZ : PMF (Fin 3 × Unit)) (D : Fin 3 → Fin 3 → ℝ) (γ R R₀ Δ «Π» : ℝ),
      0 < γ ∧ IsBoundedDistortion D 1 ∧
      (R, R₀, Δ, «Π») ∈ strongPlusRegionGamma P_XZ D γ ∧
      ¬ IsAchievableStrong P_XZ D R R₀ Δ «Π» := by
  let pX : PMF (Fin 3) := PMF.uniformFintype (Fin 3)
  let P_XZ : PMF (Fin 3 × Unit) := pX.map (fun x ↦ (x, ()))
  let D : Fin 3 → Fin 3 → ℝ := fun x y ↦ if y = x ∨ y = x + 1 then 0 else 1
  have hP_unif : ∀ x : Fin 3, (P_XZ (x, ())).toReal = 1 / 3 := fun x ↦ by
    dsimp [P_XZ, pX]
    rw [PMF.map_apply, tsum_eq_single x]
    · simp [PMF.uniformFintype_apply, Fintype.card_fin]
    · intro x' hx'; simp [hx'.symm]
  have hP_fst : P_XZ.map Prod.fst = pX := by
    rw [PMF.map_comp]; exact pX.map_id
  have hD : IsBoundedDistortion D 1 :=
    ⟨fun x y ↦ by dsimp [D]; split_ifs <;> norm_num,
      fun x y ↦ by dsimp [D]; split_ifs <;> norm_num⟩
  let W_star : Fin 3 × Unit → PMF (Fin 3) := fun xz ↦
    PMF.ofFintype
      (fun y : Fin 3 ↦ if y = xz.1 ∨ y = xz.1 + 1 then ENNReal.ofReal (1 / 2) else 0) (by
        have hsum : ∀ x : Fin 3,
            (∑ y : Fin 3, if y = x ∨ y = x + 1 then ENNReal.ofReal (1 / 2) else 0) = 1 :=
          fun x ↦ by
            fin_cases x <;>
              rw [Fin.sum_univ_three] <;>
              simp [ENNReal.ofReal_inv_of_pos, ENNReal.inv_two_add_inv_two]
        exact hsum xz.1)
  have hW_star_apply : ∀ (x y : Fin 3),
      (W_star (x, ()) y).toReal = if y = x ∨ y = x + 1 then 1 / 2 else 0 := fun x y ↦ by
    dsimp [W_star]
    split_ifs <;> simp
  have hW_star_dist : singleLetterDistortion P_XZ D W_star ≤ 0 := by
    rw [singleLetterDistortion_def, Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    have hzero : ∀ x y : Fin 3,
        (P_XZ (x, ())).toReal * (W_star (x, ()) y).toReal * D x y = 0 := fun x y ↦ by
      rw [hW_star_apply]; dsimp [D]; split_ifs <;> ring
    simp [hzero]
  have hW_star_out : singleLetterOutputPMF P_XZ W_star = P_XZ.map Prod.fst := by
    ext y
    refine (ENNReal.toReal_eq_toReal_iff'
      ((singleLetterOutputPMF P_XZ W_star).apply_ne_top y)
      ((P_XZ.map Prod.fst).apply_ne_top y)).mp ?_
    rw [singleLetterOutputPMF_fin3_uniform_apply P_XZ hP_unif W_star y,
      hP_fst, PMF.uniformFintype_apply, Fintype.card_fin]
    have hy : (∑ x : Fin 3, (W_star (x, ()) y).toReal) = 1 := by
      simp_rw [hW_star_apply]
      fin_cases y <;> (rw [Fin.sum_univ_three]; norm_num)
    rw [hy]; simp
  have hW_star_I_eq : singleLetterCondMutualInfo P_XZ W_star = Real.logb 2 (3 / 2 : ℝ) :=
    wStar_condMutualInfo_eq P_XZ hP_unif W_star hW_star_apply
  have hW_star_I : singleLetterCondMutualInfo P_XZ W_star ≤ 3 / 5 :=
    hW_star_I_eq.le.trans logb_two_three_halves_lt_three_fifths.le
  have hW_star_I_le_RD : singleLetterCondMutualInfo P_XZ W_star ≤ condRateDistortion P_XZ D 0 := by
    rw [hW_star_I_eq, condRateDistortion_def]
    exact le_csInf ⟨singleLetterCondMutualInfo P_XZ W_star, W_star, hW_star_dist, rfl⟩
      fun _ ⟨W, hΔW, hr⟩ ↦
        hr ▸ singleLetterCondMutualInfo_fin3_uniform_ge_logb P_XZ hP_unif D (fun _ _ ↦ rfl) hΔW
  have hf_zero : perceptionThreshold P_XZ D 0 ≤ 1 / 4 := by
    have hf0 : perceptionThreshold P_XZ D 0 = 0 := by
      rw [perceptionThreshold_def, perceptionThresholdAux_def]
      exact le_antisymm
        (csInf_le ⟨0, fun _ ⟨W, _, _, hp⟩ ↦
          hp ▸ (pmfTVDist_nonneg _ _).trans (pmfTVDist_le_asympProductTV _ _)⟩
          ⟨W_star, hW_star_I_le_RD, hW_star_dist, by rw [hW_star_out, asympProductTV_self]⟩)
        (le_csInf
          ⟨0, W_star, hW_star_I_le_RD, hW_star_dist, by rw [hW_star_out, asympProductTV_self]⟩
          fun _ ⟨W, _, _, hp⟩ ↦ hp ▸ (pmfTVDist_nonneg _ _).trans (pmfTVDist_le_asympProductTV _ _))
    linarith
  have hmem : ((13 / 20 : ℝ), (0 : ℝ), (0 : ℝ), (1 / 4 : ℝ)) ∈
      strongPlusRegionGamma P_XZ D (1 / 20) :=
    ⟨W_star, hf_zero, le_rfl, by linarith, hW_star_dist⟩
  refine ⟨P_XZ, D, 1 / 20, 13 / 20, 0, 0, 1 / 4, by norm_num, hD, hmem, ?_⟩
  rintro ⟨_, _, hcode⟩
  let ε : ℝ := 1 / 2000000
  have hε : 0 < ε := by norm_num [ε]
  have hev : ∀ᶠ n : ℕ in atTop,
      ∃ (_ : NeZero n) (M M₀ : ℕ) (_ : NeZero M₀) (C : CondRDPCode (Fin 3) Unit n M M₀),
        (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * ((13 / 20 : ℝ) + ε)) ∧
        (M₀ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * ((0 : ℝ) + ε)) ∧
        codeExpectedDistortion P_XZ D C ≤ 0 + ε ∧
        codeStrongPerception P_XZ C ≤ 1 / 4 + ε := hcode ε hε
  obtain ⟨n, hn_ge, _, M, M₀, hM₀, C, hM_le, hM₀_le, hΔ_le, hPi_le⟩ :=
    ((Filter.eventually_ge_atTop 60).and hev).exists
  let _ : NeZero n := ⟨by omega⟩
  let K : ℕ := n / 60
  have hK_le : (K : ℝ) ≤ (n : ℝ) / 60 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 60),
      show (K : ℝ) * (60 : ℝ) = ((K * 60 : ℕ) : ℝ) by norm_num, Nat.cast_le]
    exact Nat.div_mul_le_self n 60
  have hK_lt : (n : ℝ) / 60 < (K : ℝ) + 1 := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 60), add_mul, one_mul,
      ← Nat.cast_ofNat (n := 60), ← Nat.cast_mul, ← Nat.cast_add, Nat.cast_lt]
    exact Nat.lt_div_mul_add (by norm_num : 0 < 60)
  let decLaw : Fin M → Fin M₀ → PMF (Fin n → Fin 3) := fun m k ↦
    C.dec m (fun _ ↦ ()) k
  let q : Fin M → Fin M₀ → Fin n → Fin 3 → ℝ := fun m k i a ↦
    ((decLaw m k).map (fun y ↦ y i) a).toReal
  have hq1 : ∀ m k i, ∑ a : Fin 3, q m k i a = 1 := fun m k i ↦
    ((decLaw m k).map (fun y ↦ y i)).sum_toReal_eq_one
  let u : Fin M → Fin M₀ → Fin n → Fin 3 → ℝ := fun m k i a ↦
    if q m k i (a + 2) ≤ (1 / 12000 : ℝ) then 1 else 1 / 64
  let v : Fin M → Fin M₀ → Fin n → Fin 3 → ℝ := fun m k i a ↦
    if (1 / 12000 : ℝ) < q m k i a then 1 else 1 / 64
  have hsplit_mk : ∀ m k,
      (∏ i : Fin n, ∑ x : Fin 3, u m k i x) ≤ (3 / 2 : ℝ) ^ n ∨
      (∏ i : Fin n, ∑ y : Fin 3, v m k i y) ≤ (3 / 2 : ℝ) ^ n := fun m k ↦ by
    have hprod_le :
        (∏ i : Fin n, ∑ x : Fin 3, u m k i x) * (∏ i : Fin n, ∑ y : Fin 3, v m k i y) ≤
          ((3 / 2 : ℝ) ^ n) * ((3 / 2 : ℝ) ^ n) := by
      rw [← Finset.prod_mul_distrib]
      have hi : ∀ i : Fin n,
          (∑ x : Fin 3, u m k i x) * (∑ y : Fin 3, v m k i y) ≤ (3 / 2 : ℝ) ^ (2 : ℕ) :=
        fun i ↦ fin3_sum_u_v_prod_le (q m k i) (hq1 m k i)
      calc ∏ i : Fin n, (∑ x : Fin 3, u m k i x) * (∑ y : Fin 3, v m k i y)
          ≤ ∏ _i : Fin n, (3 / 2 : ℝ) ^ (2 : ℕ) :=
            Finset.prod_le_prod₀
              (fun i _ ↦ mul_nonneg
                (Finset.sum_nonneg fun x _ ↦ by dsimp [u]; split_ifs <;> positivity)
                (Finset.sum_nonneg fun y _ ↦ by dsimp [v]; split_ifs <;> positivity))
              fun i _ ↦ hi i
        _ = ((3 / 2 : ℝ) ^ (2 : ℕ)) ^ n := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = (3 / 2 : ℝ) ^ n * (3 / 2 : ℝ) ^ n := by
            rw [← pow_mul, mul_comm 2 n, pow_mul]; ring
    by_contra hboth
    rw [not_or, not_le, not_le] at hboth
    have h1 := mul_lt_mul' hboth.1.le hboth.2 (by positivity) (by positivity)
    linarith
  let isClassA : Fin M × Fin M₀ → Bool := fun mk ↦
    decide ((∏ i : Fin n, ∑ x : Fin 3, u mk.1 mk.2 i x) ≤ (3 / 2 : ℝ) ^ n)
  let goodX : Fin M → Fin M₀ → Finset (Fin n → Fin 3) := fun m k ↦
    Finset.univ.filter fun x : Fin n → Fin 3 ↦
      (Finset.univ.filter fun i : Fin n ↦ u m k i (x i) ≠ 1).card ≤ K
  let goodY : Fin M → Fin M₀ → Finset (Fin n → Fin 3) := fun m k ↦
    Finset.univ.filter fun y : Fin n → Fin 3 ↦
      (Finset.univ.filter fun i : Fin n ↦ v m k i (y i) ≠ 1).card ≤ K
  let goodXA : Finset (Fin n → Fin 3) :=
    (Finset.univ.filter fun mk : Fin M × Fin M₀ ↦ isClassA mk = true).biUnion
      fun mk ↦ goodX mk.1 mk.2
  let goodYB : Finset (Fin n → Fin 3) :=
    (Finset.univ.filter fun mk : Fin M × Fin M₀ ↦ isClassA mk = false).biUnion
      fun mk ↦ goodY mk.1 mk.2
  have hMM₀_pow : (M : ℝ) * (M₀ : ℝ) * (64 : ℝ) ^ K * (1 / 2 : ℝ) ^ n ≤ 1 / 4096 := by
    have h1 : (M : ℝ) * (M₀ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (13 / 20 + 2 * ε)) := by
      calc (M : ℝ) * (M₀ : ℝ)
          ≤ (2 : ℝ) ^ ((n : ℝ) * (13 / 20 + ε)) * (2 : ℝ) ^ ((n : ℝ) * (0 + ε)) :=
            mul_le_mul hM_le hM₀_le (Nat.cast_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ ((n : ℝ) * (13 / 20 + ε) + (n : ℝ) * (0 + ε)) :=
            (Real.rpow_add (by norm_num) _ _).symm
        _ = (2 : ℝ) ^ ((n : ℝ) * (13 / 20 + 2 * ε)) := by congr 1; ring
    have h2 : (64 : ℝ) ^ K ≤ (2 : ℝ) ^ ((n : ℝ) * (1 / 10 : ℝ)) := by
      calc (64 : ℝ) ^ K
          = (2 : ℝ) ^ ((6 : ℝ) * (K : ℝ)) := by
            rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) from by norm_num, ← pow_mul, ← Real.rpow_natCast,
              Nat.cast_mul, Nat.cast_ofNat]
        _ ≤ (2 : ℝ) ^ ((n : ℝ) * (1 / 10 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h3 : (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℝ)) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_neg (by norm_num)]
    calc (M : ℝ) * (M₀ : ℝ) * (64 : ℝ) ^ K * (1 / 2 : ℝ) ^ n
        ≤ (2 : ℝ) ^ ((n : ℝ) * (13 / 20 + 2 * ε)) * (2 : ℝ) ^ ((n : ℝ) * (1 / 10 : ℝ)) *
            (2 : ℝ) ^ (-(n : ℝ)) := by
          rw [h3]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℝ) ^ ((n : ℝ) * (13 / 20 + 2 * ε + 1 / 10 - 1)) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1; ring
      _ ≤ (2 : ℝ) ^ (-12 : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hn60 : (60 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
          dsimp [ε]
          nlinarith
      _ = 1 / 4096 := by
          rw [show (-12 : ℝ) = -((12 : ℕ) : ℝ) from by norm_num, Real.rpow_neg (by norm_num),
            Real.rpow_natCast]
          norm_num
  have hcodeSrc : codeSourcePMF n P_XZ = PMF.pi fun _ : Fin n ↦ pX := by
    rw [codeSourcePMF_def, ← hP_fst]
    ext x
    rw [PMF.map_apply, tsum_fintype, PMF.pi_apply]
    let e : (Fin n → Fin 3 × Unit) ≃ (Fin n → Fin 3) :=
      { toFun := fun xz i ↦ (xz i).1
        invFun := fun x' i ↦ (x' i, ())
        left_inv := fun xz ↦ funext fun i ↦ Prod.ext rfl rfl
        right_inv := fun _ ↦ rfl }
    rw [← e.symm.sum_comp]
    refine (Finset.sum_eq_single x ?_ (fun h ↦ False.elim (h (Finset.mem_univ x)))).trans ?_
    · intro x' _ hx'; simp [e, hx'.symm]
    · simp only [e, Equiv.coe_fn_symm_mk, ↓reduceIte, PMF.pi_apply]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hP_fst]
      dsimp only [P_XZ]
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (x i)]
      · simp
      · intro b _ hb
        exact ite_eq_right fun h ↦ hb (congrArg Prod.fst h).symm
      · intro hx_mem; exact False.elim (hx_mem (Finset.mem_univ (x i)))
  have hsrc_apply : ∀ x : Fin n → Fin 3,
      (PMF.pi (fun _ : Fin n ↦ pX) x).toReal = (1 / 3 : ℝ) ^ n := fun x ↦ by
    rw [PMF.pi_apply, ENNReal.toReal_prod]
    have hpt : ∀ i : Fin n, (pX (x i)).toReal = 1 / 3 := fun i ↦ by
      simp [pX, PMF.uniformFintype_apply, Fintype.card_fin]
    simp_rw [hpt, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hgoodXA_prob :
      pmfSetProb (codeSourcePMF n P_XZ) (goodXA : Set (Fin n → Fin 3)) ≤ 1 / 4096 := by
    rw [hcodeSrc]
    exact exists_mem_strongPlus_goodSet_prob pX hsrc_apply u
      (fun _ _ _ _ ↦ by dsimp [u]; split_ifs <;> positivity)
      (fun m k i x ↦ by
        dsimp [u]
        split_ifs with h
        · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by norm_num at h ⊢; exact h⟩
        · right; rfl)
      isClassA true (fun mk hA ↦ by simpa [isClassA] using hA) hMM₀_pow
  have hgoodYB_prob :
      pmfSetProb (codeSourcePMF n P_XZ) (goodYB : Set (Fin n → Fin 3)) ≤ 1 / 4096 := by
    rw [hcodeSrc]
    exact exists_mem_strongPlus_goodSet_prob pX hsrc_apply v
      (fun _ _ _ _ ↦ by dsimp [v]; split_ifs <;> positivity)
      (fun m k i y ↦ by
        dsimp [v]
        split_ifs with h
        · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by norm_num at h ⊢; exact h⟩
        · right; rfl)
      isClassA false
      (fun mk hB ↦ (hsplit_mk mk.1 mk.2).resolve_left (by simpa [isClassA] using hB))
      hMM₀_pow
  have hcode_joint_apply : ∀ (x y : Fin n → Fin 3) (k : Fin M₀) (m : Fin M),
      (codeJointPMF P_XZ C (x, (fun _ ↦ ()), k, m, y)).toReal =
        (codeSourcePMF n P_XZ x).toReal * (M₀ : ℝ)⁻¹ *
          (C.enc x (fun _ ↦ ()) k m).toReal * (decLaw m k y).toReal := fun x y k m ↦
    code_joint_fin3_unit_apply P_XZ pX hP_fst hP_unif C hcodeSrc hsrc_apply x y k m
  let w_mk : Fin M × Fin M₀ → (Fin n → Fin 3) → ℝ := fun mk x ↦
    (codeSourcePMF n P_XZ x).toReal * (M₀ : ℝ)⁻¹ * (C.enc x (fun _ ↦ ()) mk.2 mk.1).toReal
  have hw_mk0 : ∀ mk x, 0 ≤ w_mk mk x := fun _ _ ↦
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)))
      ENNReal.toReal_nonneg
  have hw_mk_sum : ∀ x : Fin n → Fin 3,
      (∑ mk : Fin M × Fin M₀, w_mk mk x) = (codeSourcePMF n P_XZ x).toReal := fun x ↦ by
    rw [Fintype.sum_prod_type]
    change (∑ m : Fin M, ∑ k : Fin M₀,
        (codeSourcePMF n P_XZ x).toReal * (M₀ : ℝ)⁻¹ * (C.enc x (fun _ ↦ ()) k m).toReal) = _
    rw [Finset.sum_comm]
    have hm : ∀ k : Fin M₀,
        (∑ m : Fin M, (codeSourcePMF n P_XZ x).toReal * (M₀ : ℝ)⁻¹ *
          (C.enc x (fun _ ↦ ()) k m).toReal) =
        (codeSourcePMF n P_XZ x).toReal * (M₀ : ℝ)⁻¹ := fun k ↦ by
      rw [← Finset.mul_sum, (C.enc x (fun _ ↦ ()) k).sum_toReal_eq_one, mul_one]
    simp_rw [hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hM₀_ne : (M₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M₀)
    rw [mul_left_comm, mul_inv_cancel₀ hM₀_ne, mul_one]
  have hdist_lower : ∀ (mk : Fin M × Fin M₀) (x : Fin n → Fin 3),
      isClassA mk = true → x ∉ goodXA →
      (1 / 720000 : ℝ) ≤ ∑ y : Fin n → Fin 3, (decLaw mk.1 mk.2 y).toReal * blockDistortion D x y :=
    fun ⟨m, k⟩ x hA hx ↦ by
      have hx_mk : x ∉ goodX m k := fun hmem ↦
        hx (Finset.mem_biUnion.mpr ⟨(m, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩, hmem⟩)
      have hbad_gt : K < (Finset.univ.filter fun i : Fin n ↦
          (1 / 12000 : ℝ) < q m k i (x i + 2)).card := by
        by_contra hle; push Not at hle
        apply hx_mk
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
        refine (Finset.card_le_card fun i hi ↦ ?_).trans hle
        have hne1 : u m k i (x i) ≠ 1 := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hle'; push Not at hle'
        apply hne1; dsimp [u]; exact ite_eq_left hle'
      exact decLaw_blockDistortion_lower K hK_lt (decLaw m k) x hbad_gt
  have hcode_exp_dist :
      codeExpectedDistortion P_XZ D C =
        ∑ mk : Fin M × Fin M₀, ∑ x : Fin n → Fin 3,
          w_mk mk x * ∑ y : Fin n → Fin 3, (decLaw mk.1 mk.2 y).toReal * blockDistortion D x y :=
    code_expectedDistortion_decomp P_XZ D C decLaw (fun _ _ ↦ rfl) w_mk hcode_joint_apply
  let pA : ℝ :=
    ∑ mk ∈ Finset.univ.filter (fun mk : Fin M × Fin M₀ ↦ isClassA mk = true),
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 3 ↦ x ∉ goodXA), w_mk mk x
  have hpA_le : pA ≤ 9 / 25 := by
    have hlow : (1 / 720000 : ℝ) * pA ≤ codeExpectedDistortion P_XZ D C := by
      rw [hcode_exp_dist, Finset.mul_sum]
      calc ∑ mk ∈ Finset.univ.filter (fun mk : Fin M × Fin M₀ ↦ isClassA mk = true),
            (1 / 720000 : ℝ) * ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 3 ↦ x ∉ goodXA),
              w_mk mk x
          = ∑ mk ∈ Finset.univ.filter (fun mk : Fin M × Fin M₀ ↦ isClassA mk = true),
              ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 3 ↦ x ∉ goodXA),
                w_mk mk x * (1 / 720000 : ℝ) := by
            refine Finset.sum_congr rfl fun mk _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ ↦ by ring
        _ ≤ ∑ mk ∈ Finset.univ.filter (fun mk : Fin M × Fin M₀ ↦ isClassA mk = true),
              ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 3 ↦ x ∉ goodXA),
                w_mk mk x * ∑ y : Fin n → Fin 3,
                  (decLaw mk.1 mk.2 y).toReal * blockDistortion D x y :=
            Finset.sum_le_sum fun mk hmk ↦ Finset.sum_le_sum fun x hx ↦
              mul_le_mul_of_nonneg_left
                (hdist_lower mk x (Finset.mem_filter.mp hmk).2 (Finset.mem_filter.mp hx).2)
                (hw_mk0 mk x)
        _ ≤ ∑ mk ∈ Finset.univ.filter (fun mk : Fin M × Fin M₀ ↦ isClassA mk = true),
              ∑ x : Fin n → Fin 3,
                w_mk mk x * ∑ y : Fin n → Fin 3,
                  (decLaw mk.1 mk.2 y).toReal * blockDistortion D x y :=
            Finset.sum_le_sum fun mk _ ↦
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ ↦
                mul_nonneg (hw_mk0 mk x) (Finset.sum_nonneg fun y _ ↦ mul_nonneg
                  ENNReal.toReal_nonneg (blockDistortion_nonneg hD.nonneg x y))
        _ ≤ ∑ mk : Fin M × Fin M₀, ∑ x : Fin n → Fin 3,
              w_mk mk x * ∑ y : Fin n → Fin 3,
                (decLaw mk.1 mk.2 y).toReal * blockDistortion D x y :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun mk _ _ ↦ Finset.sum_nonneg fun x _ ↦ mul_nonneg (hw_mk0 mk x)
                (Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg
                  (blockDistortion_nonneg hD.nonneg x y)))
    have hD_eps : codeExpectedDistortion P_XZ D C ≤ 1 / 2000000 := hΔ_le.trans (by norm_num [ε])
    linarith
  let wB : ℝ :=
    ∑ mk ∈ Finset.univ.filter (fun mk : Fin M × Fin M₀ ↦ isClassA mk = false),
      ∑ x : Fin n → Fin 3, w_mk mk x
  have hwB_ge : 1 - 1 / 4096 - 9 / 25 ≤ wB := by
    have htotal : (∑ mk : Fin M × Fin M₀, ∑ x : Fin n → Fin 3, w_mk mk x) = 1 := by
      rw [Finset.sum_comm]
      simp_rw [hw_mk_sum]
      exact (codeSourcePMF n P_XZ).sum_toReal_eq_one
    have hsplitA :
        (∑ mk : Fin M × Fin M₀, ∑ x : Fin n → Fin 3, w_mk mk x) =
          (∑ mk ∈ Finset.univ.filter (fun mk : Fin M × Fin M₀ ↦ isClassA mk = true),
            ∑ x : Fin n → Fin 3, w_mk mk x) + wB := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin M × Fin M₀)))
        (p := fun mk ↦ isClassA mk = true)]
      exact congrArg (_ + ·)
        (Finset.sum_congr (Finset.filter_congr fun mk _ ↦ by simp) fun _ _ ↦ rfl)
    have hA_split :
        (∑ mk ∈ Finset.univ.filter (fun mk : Fin M × Fin M₀ ↦ isClassA mk = true),
          ∑ x : Fin n → Fin 3, w_mk mk x) =
        (∑ mk ∈ Finset.univ.filter (fun mk : Fin M × Fin M₀ ↦ isClassA mk = true),
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 3 ↦ x ∈ goodXA), w_mk mk x) + pA := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun mk _ ↦ ?_
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hgoodXA_w :
        (∑ mk ∈ Finset.univ.filter (fun mk : Fin M × Fin M₀ ↦ isClassA mk = true),
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 3 ↦ x ∈ goodXA), w_mk mk x) ≤
        1 / 4096 := by
      calc _ ≤ ∑ mk : Fin M × Fin M₀,
            ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 3 ↦ x ∈ goodXA), w_mk mk x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
            Finset.sum_nonneg fun x _ ↦ hw_mk0 _ x
        _ = ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 3 ↦ x ∈ goodXA),
            ∑ mk : Fin M × Fin M₀, w_mk mk x := Finset.sum_comm
        _ = ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 3 ↦ x ∈ goodXA),
            (codeSourcePMF n P_XZ x).toReal := Finset.sum_congr rfl fun x _ ↦ hw_mk_sum x
        _ = pmfSetProb (codeSourcePMF n P_XZ) (goodXA : Set (Fin n → Fin 3)) := by
            rw [pmfSetProb_def]
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            by_cases hx : x ∈ goodXA <;> simp [hx]
        _ ≤ 1 / 4096 := hgoodXA_prob
    linarith
  have hmarkov : ∀ mk : Fin M × Fin M₀, isClassA mk = false →
      (99 / 100 : ℝ) ≤ ∑ y ∈ goodYB, (decLaw mk.1 mk.2 y).toReal := fun ⟨m, k⟩ hB ↦ by
    have hsub : goodY m k ⊆ goodYB := fun y hy ↦
      Finset.mem_biUnion.mpr ⟨(m, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩, hy⟩
    have hmono : ∑ y ∈ goodY m k, (decLaw m k y).toReal ≤
        ∑ y ∈ goodYB, (decLaw m k y).toReal :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ENNReal.toReal_nonneg
    exact (decLaw_markov_goodY K hK_lt (decLaw m k) (goodY m k) rfl).trans hmono
  have hcodeOut_goodYB :
      (99 / 100 : ℝ) * wB ≤
        pmfSetProb (codeOutputPMF P_XZ C) (goodYB : Set (Fin n → Fin 3)) := by
    rw [codeOutput_setProb_eq P_XZ C decLaw w_mk hcode_joint_apply goodYB]
    calc (99 / 100 : ℝ) * wB
        = ∑ mk ∈ Finset.univ.filter (fun mk : Fin M × Fin M₀ ↦ isClassA mk = false),
            (∑ x : Fin n → Fin 3, w_mk mk x) * (99 / 100 : ℝ) := by
          dsimp [wB]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun mk _ ↦ mul_comm _ _
      _ ≤ ∑ mk ∈ Finset.univ.filter (fun mk : Fin M × Fin M₀ ↦ isClassA mk = false),
            (∑ x : Fin n → Fin 3, w_mk mk x) * ∑ y ∈ goodYB, (decLaw mk.1 mk.2 y).toReal :=
          Finset.sum_le_sum fun mk hmk ↦ mul_le_mul_of_nonneg_left
            (hmarkov mk (Finset.mem_filter.mp hmk).2) (Finset.sum_nonneg fun x _ ↦ hw_mk0 mk x)
      _ ≤ ∑ mk : Fin M × Fin M₀,
            (∑ x : Fin n → Fin 3, w_mk mk x) * ∑ y ∈ goodYB, (decLaw mk.1 mk.2 y).toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun mk _ _ ↦
            mul_nonneg (Finset.sum_nonneg fun x _ ↦ hw_mk0 mk x)
              (Finset.sum_nonneg fun y _ ↦ ENNReal.toReal_nonneg)
  have htv_sub :
      pmfSetProb (codeOutputPMF P_XZ C) (goodYB : Set (Fin n → Fin 3)) -
        pmfSetProb (codeSourcePMF n P_XZ) (goodYB : Set (Fin n → Fin 3)) ≤
      codeStrongPerception P_XZ C := by
    rw [codeStrongPerception_def, pmfTVDist_comm, pmfTVDist_eq_iSup_abs_sub]
    have hbdd : BddAbove (Set.range fun S : Set (Fin n → Fin 3) ↦
        |pmfSetProb (codeOutputPMF P_XZ C) S - pmfSetProb (codeSourcePMF n P_XZ) S|) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨S, rfl⟩
      have h0 : ∀ P : PMF (Fin n → Fin 3), 0 ≤ pmfSetProb P S := fun P ↦ by
        rw [pmfSetProb_def]
        exact Finset.sum_nonneg fun x _ ↦ Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) x
      have h1 : ∀ P : PMF (Fin n → Fin 3), pmfSetProb P S ≤ 1 := fun P ↦ by
        rw [pmfSetProb_def]
        exact (Finset.sum_le_sum fun x _ ↦
          Set.indicator_le_self' (fun _ _ ↦ ENNReal.toReal_nonneg) x).trans_eq P.sum_toReal_eq_one
      exact abs_le.mpr ⟨by linarith [h0 (codeOutputPMF P_XZ C), h1 (codeSourcePMF n P_XZ)],
        by linarith [h1 (codeOutputPMF P_XZ C), h0 (codeSourcePMF n P_XZ)]⟩
    exact (le_abs_self _).trans (le_ciSup hbdd (goodYB : Set (Fin n → Fin 3)))
  linarith [hPi_le]

/-- **Literal Theorem 2.1 refutation on $\mathcal{R}_\gamma^{(s)}$**: since
$\mathcal{R}_\gamma^{(s)+} \subseteq \mathcal{R}_\gamma^{(s)}$, the explicit witness from
`exists_mem_strongPlusRegionGamma_not_isAchievableStrong` directly refutes unconstrained
achievability of $\mathcal{R}_\gamma^{(s)}$ for $\Pi < 1$. -/
theorem exists_mem_strongRegionGamma_not_isAchievableStrong :
    ∃ (P_XZ : PMF (Fin 3 × Unit)) (D : Fin 3 → Fin 3 → ℝ) (γ R R₀ Δ «Π» : ℝ),
      0 < γ ∧ IsBoundedDistortion D 1 ∧
      (R, R₀, Δ, «Π») ∈ strongRegionGamma P_XZ D γ ∧
      ¬ IsAchievableStrong P_XZ D R R₀ Δ «Π» := by
  obtain ⟨P_XZ, D, γ, R, R₀, Δ, «Π», hγ, hD, hmem, hnot⟩ :=
    exists_mem_strongPlusRegionGamma_not_isAchievableStrong
  exact ⟨P_XZ, D, γ, R, R₀, Δ, «Π», hγ, hD, Or.inr hmem, hnot⟩

end StrongPlusCounterexample

end Papers.arxiv_2305_09318
end
