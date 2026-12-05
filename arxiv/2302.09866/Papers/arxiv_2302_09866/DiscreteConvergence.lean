module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Barret, Niccolò Torri,
   "Hydrodynamic limit of the Schelling model with spontaneous Glauber and Kawasaki dynamics",
   arXiv:2302.09866v4, https://arxiv.org/abs/2302.09866, DOI: https://doi.org/10.1214/24-ejp1078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.LatticeWalk.TorusLocalLimit
public import Papers.arxiv_2302_09866.DiscretePDE

import PaperLib.Probability.Percolation.CorrelationInequality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multilinear Torus Interpolation, Discrete Mild Semigroup, and Drift Oscillation Bounds

Formalizes Assumption 2(4) (`\label{ass2}`), the discrete mild semigroup framework of Section 7.1
(`\label{sec:conv_discrPDE}`, `\label{eq:defS^N}`, `\label{eq:defS^N_2}`,
`\label{def:mild_sol_dis}`), and the centered discrete drift monotonicity, logarithmic radius
scaling (`\label{ass1}`(1)), and positive-time parabolic oscillation bounds in `arXiv:2302.09866v4`.
All results are proved under standard Lean axioms.

## Main declarations

- **Multilinear torus interpolation and initial-condition convergence (`\label{ass2}`(4))**:
  `circleHatWeight`, `torusMultilinearInterp`, `continuous_torusMultilinearInterp`,
  `torusMultilinearInterp_torusEmbed`, `torusMultilinearInterp_mem_Icc`,
  `torusMultilinearInterp_affine`, `abs_torusMultilinearInterp_sub_torusFloor_le`,
  `integral_torusMultilinearInterp_eq`, `TendstoDiscreteInit`,
  `abs_integral_mul_torusMultilinearInterp_sub_sum_le`,
  `abs_integral_discreteProfileMeasure_sub_torusMultilinearInterp_le`,
  `abs_integral_kernel_torusMultilinearInterp_sub_torusFloor_le`,
  `tendsto_integral_discreteProfileMeasure_eventually`,
  `tendsto_integral_discreteProfileMeasure`, and
  `tendsto_integral_discreteProfileMeasure_of_torusFloor`.
- **Discrete damped semigroup and discrete mild representation (`\label{eq:defS^N}`,
  `\label{eq:defS^N_2}`, `\label{def:mild_sol_dis}`)**:
  `discreteTorusDampedSemigroup`, `discreteTorusDampedSemigroup_eq_integral`,
  `abs_discreteTorusDampedSemigroup_le`, `schellingCenteredDiscreteSol_torusFloor_eq_mild`,
  `abs_torusMultilinearInterp_schellingDiscreteSol_sub_torusFloor_le`,
  `abs_torusMultilinearInterp_schellingCenteredDiscreteSol_sub_torusFloor_le`,
  `continuous_schellingCenteredDrift_sol`, `measurable_schellingCenteredDrift_torusFloor`, and
  `measurable_torusMultilinearInterp_schellingCenteredDrift`.
- **Centered drift monotonicity, radius scaling, and parabolic oscillation**:
  `schellingCenteredDrift_const`, `schellingCenteredDrift_mono`, `schellingH_mono`,
  `dist_torusEmbed_zero_le_torusBoxRadius`, `tendsto_torusBoxRadius_div_of_isLogBoundedRadius`,
  `HasUniformDiscreteGradBound.tendsto_discreteGradSup`,
  `tendstoDiscreteInit_torusEmbed_of_continuous`,
  `discreteGradSup_schellingDiscreteSol_le_of_pos`,
  `abs_add_sub_le_torusBoxRadius_mul_discreteGradSup`, and
  `abs_schellingCenteredDiscreteSol_add_sub_le_of_pos`.

## Source correspondence

Corresponds to `schelling_arxiv_jan2024.tex`:
- Section 3 (`\label{ass1}`(1), `\label{ass2}`(2, 4)): `torusMultilinearInterp`,
  `TendstoDiscreteInit`, `tendsto_torusBoxRadius_div_of_isLogBoundedRadius`,
  `HasUniformDiscreteGradBound.tendsto_discreteGradSup`,
  `tendstoDiscreteInit_torusEmbed_of_continuous`, `tendsto_integral_discreteProfileMeasure`,
  `tendsto_integral_discreteProfileMeasure_eventually`.
- Section 5 (`\label{prop:gradient_est}`) and Section 7.1 (`\label{eq:defS^N}`,
  `\label{eq:defS^N_2}`, `\label{def:mild_sol_dis}`): `discreteTorusDampedSemigroup`,
  `discreteTorusDampedSemigroup_eq_integral`, `schellingCenteredDiscreteSol_torusFloor_eq_mild`,
  `schellingCenteredDrift_const`, `schellingCenteredDrift_mono`, `schellingH_mono`,
  `discreteGradSup_schellingDiscreteSol_le_of_pos`,
  `abs_schellingCenteredDiscreteSol_add_sub_le_of_pos`.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_09866

open Filter Function MeasureTheory Metric ProbabilityTheory Real Set Topology
open PaperLib.Probability hiding discreteTorusHeatKernel discreteTorusHeatKernel_zero
  discreteTorusHeatKernel_nonneg discreteTorusHeatKernel_add_right
  sum_discreteTorusHeatKernel_eq_one continuousOn_discreteTorusHeatKernel_Ici
  sum_abs_discreteTorusHeatKernel_sub_step_le
open scoped BigOperators NNReal ENNReal

/-! ### 1. Multilinear Torus Interpolation and Initial-Data Convergence (`\label{ass2}`(4)) -/

section TorusMultilinearInterp

/-- One-dimensional periodic tent basis weight on `UnitAddCircle` centered at `ZMod.toAddCircle j`,
equal to `1` for `N = 1` and `max 0 (1 - N * dist u (ZMod.toAddCircle j))` for `N ≠ 1`. -/
def circleHatWeight (N : ℕ) [NeZero N] (j : ZMod N) (u : UnitAddCircle) : ℝ :=
  if N = 1 then 1 else max 0 (1 - (N : ℝ) * dist u (ZMod.toAddCircle j))

/-- Definitional expansion of `circleHatWeight`. -/
theorem circleHatWeight_def (N : ℕ) [NeZero N] (j : ZMod N) (u : UnitAddCircle) :
    circleHatWeight N j u =
      if N = 1 then 1 else max 0 (1 - (N : ℝ) * dist u (ZMod.toAddCircle j)) := by rfl

private lemma norm_coe_unitAddCircle_eq_abs {x : ℝ} (hx : |x| ≤ 1 / 2) :
    ‖(x : UnitAddCircle)‖ = |x| := by
  rw [UnitAddCircle.norm_eq]
  apply le_antisymm (by simpa using round_le x 0)
  set n : ℤ := round x
  rcases eq_or_ne n 0 with hn | hn
  · simp [hn]
  · have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have htri : |(n : ℝ)| ≤ |x| + |x - (n : ℝ)| := by
      have h := abs_add_le x ((n : ℝ) - x)
      rw [add_sub_cancel, abs_sub_comm] at h
      exact h
    linarith

/-- Nonnegativity of the tent basis weight `circleHatWeight`. -/
theorem circleHatWeight_nonneg (N : ℕ) [NeZero N] (j : ZMod N) (u : UnitAddCircle) :
    0 ≤ circleHatWeight N j u := by
  rw [circleHatWeight_def]; split_ifs <;> positivity

/-- Continuity of the tent basis weight `circleHatWeight N j` on `UnitAddCircle`. -/
@[fun_prop]
theorem continuous_circleHatWeight (N : ℕ) [NeZero N] (j : ZMod N) :
    Continuous (circleHatWeight N j) := by
  rw [funext (circleHatWeight_def N j)]; split_ifs <;> fun_prop

/-- Translation identity expressing `circleHatWeight N j u` via the origin tent weight. -/
theorem circleHatWeight_sub_toAddCircle (N : ℕ) [NeZero N] (j : ZMod N) (u : UnitAddCircle) :
    circleHatWeight N j u = circleHatWeight N 0 (u - ZMod.toAddCircle j) := by
  rw [circleHatWeight_def, circleHatWeight_def]
  simp [dist_eq_norm]

private lemma circleFloor_val_eq_floor {N : ℕ} [NeZero N] (u : UnitAddCircle) :
    (((torusFloor (d := 1) N (fun _ ↦ u) 0).val : ℕ) : ℤ) =
      ⌊(N : ℝ) * (AddCircle.equivIco 1 0 u : ℝ)⌋ := by
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  set r : ℝ := (AddCircle.equivIco 1 0 u : ℝ)
  have hr0 : 0 ≤ r := (AddCircle.equivIco 1 0 u).2.1
  have hr1 : r < 1 := by simpa using (AddCircle.equivIco 1 0 u).2.2
  set k : ℤ := ⌊(N : ℝ) * r⌋
  have hk0 : 0 ≤ k := Int.floor_nonneg.mpr (mul_nonneg hN_real.le hr0)
  have hkN : k < (N : ℤ) := Int.floor_lt.mpr (by simpa using mul_lt_of_lt_one_right hN_real hr1)
  have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
  have hzmod : (k : ZMod N) = (k.toNat : ZMod N) := by
    conv_lhs => rw [← hk_eq, Int.cast_natCast]
  rw [torusFloor_apply]
  change ((k : ZMod N).val : ℤ) = k
  conv_lhs => rw [hzmod, ZMod.val_natCast_of_lt (by omega)]
  exact hk_eq

private lemma circleHatWeight_eval_cases {N : ℕ} [NeZero N] (hN1 : N ≠ 1) (u : UnitAddCircle) :
    let m : ZMod N := (⌊(N : ℝ) * (AddCircle.equivIco 1 0 u : ℝ)⌋ : ZMod N)
    let θ : ℝ := (N : ℝ) * (AddCircle.equivIco 1 0 u : ℝ) - (m.val : ℝ)
    circleHatWeight N m u = 1 - θ ∧ circleHatWeight N (m + 1) u = θ ∧
      ∀ j : ZMod N, j ≠ m → j ≠ m + 1 → circleHatWeight N j u = 0 := by
  intro m θ
  have hN_ge2 : 2 ≤ N := by have := NeZero.pos N; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge2
  set r : ℝ := (AddCircle.equivIco 1 0 u : ℝ)
  have hu_coe : ((r : ℝ) : UnitAddCircle) = u := AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0)
  have hm_int : (m.val : ℤ) = ⌊(N : ℝ) * r⌋ := by
    simpa [m, torusFloor_apply] using circleFloor_val_eq_floor (N := N) u
  have hm_real : (m.val : ℝ) = (⌊(N : ℝ) * r⌋ : ℝ) := by exact_mod_cast hm_int
  have hθ0 : 0 ≤ θ := by dsimp [θ]; rw [hm_real]; linarith [Int.floor_le ((N : ℝ) * r)]
  have hθ1 : θ < 1 := by dsimp [θ]; rw [hm_real]; linarith [Int.lt_floor_add_one ((N : ℝ) * r)]
  have hr_eq : r = ((m.val : ℝ) + θ) / (N : ℝ) := by dsimp [θ]; field_simp [hN_pos.ne']; ring
  have hm_coe := ZMod.toAddCircle_apply m
  have h1_coe : ZMod.toAddCircle (1 : ZMod N) = ((1 / (N : ℝ) : ℝ) : UnitAddCircle) := by
    simpa using ZMod.toAddCircle_intCast (N := N) 1
  refine ⟨?_, ?_, fun j hjm hjm1 ↦ ?_⟩
  · rw [circleHatWeight_def, ite_eq_right_iff.mpr fun h ↦ (hN1 h).elim, dist_eq_norm, ← hu_coe,
      hm_coe, ← AddCircle.coe_sub,
      show r - (m.val : ℝ) / (N : ℝ) = θ / (N : ℝ) by rw [hr_eq]; ring]
    have habs : |θ / (N : ℝ)| ≤ 1 / 2 := by
      rw [abs_of_nonneg (by positivity), div_le_div_iff₀ hN_pos two_pos]; nlinarith
    rw [norm_coe_unitAddCircle_eq_abs habs, abs_of_nonneg (by positivity),
      mul_div_cancel₀ _ hN_pos.ne', max_eq_right (by linarith)]
  · rw [circleHatWeight_def, ite_eq_right_iff.mpr fun h ↦ (hN1 h).elim, dist_eq_norm, map_add,
      hm_coe, h1_coe, ← hu_coe, ← AddCircle.coe_add, ← AddCircle.coe_sub,
      show r - ((m.val : ℝ) / (N : ℝ) + 1 / (N : ℝ)) = (θ - 1) / (N : ℝ) by rw [hr_eq]; ring]
    have habs : |(θ - 1) / (N : ℝ)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hN_pos, abs_of_neg (by linarith),
        div_le_div_iff₀ hN_pos two_pos]; nlinarith
    rw [norm_coe_unitAddCircle_eq_abs habs, abs_div, abs_of_pos hN_pos, abs_of_neg (by linarith),
      mul_div_cancel₀ _ hN_pos.ne', show 1 - -(θ - 1) = θ by ring, max_eq_right hθ0]
  · rw [circleHatWeight_def, ite_eq_right_iff.mpr fun h ↦ (hN1 h).elim, max_eq_left_iff,
      sub_nonpos]
    suffices hdist : 1 / (N : ℝ) ≤ dist u (ZMod.toAddCircle j) by
      simpa [mul_one_div_cancel hN_pos.ne'] using mul_le_mul_of_nonneg_left hdist hN_pos.le
    rw [dist_eq_norm, ← hu_coe, ZMod.toAddCircle_apply j, ← AddCircle.coe_sub,
      UnitAddCircle.norm_eq]
    set n : ℤ := round (r - (j.val : ℝ) / (N : ℝ))
    set M : ℤ := (m.val : ℤ) - (j.val : ℤ) - (N : ℤ) * n
    have hM_ne0 : M ≠ 0 := fun h0 ↦ hjm (by
      have hc : (M : ZMod N) = 0 := by rw [h0, Int.cast_zero]
      simp only [M, Int.cast_sub, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul,
        sub_zero, ZMod.natCast_zmod_val] at hc
      exact (sub_eq_zero.mp hc).symm)
    have hM_ne_neg1 : M ≠ -1 := fun h1 ↦ hjm1 (by
      have hc : (M : ZMod N) = -1 := by rw [h1, Int.cast_neg, Int.cast_one]
      simp only [M, Int.cast_sub, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul,
        sub_zero, ZMod.natCast_zmod_val] at hc
      exact eq_add_of_sub_eq' (by linear_combination -hc))
    have hrew : (r - (j.val : ℝ) / (N : ℝ)) - (n : ℝ) = ((M : ℝ) + θ) / (N : ℝ) := by
      simp only [M, Int.cast_sub, Int.cast_mul, Int.cast_natCast, hr_eq]
      field_simp [hN_pos.ne']; ring
    rw [hrew, abs_div, abs_of_pos hN_pos, div_le_div_iff_of_pos_right hN_pos]
    rcases lt_or_gt_of_ne hM_ne0 with hlt | hgt
    · have hM_r : (M : ℝ) ≤ -2 := by exact_mod_cast (show M ≤ -2 by omega)
      rw [abs_of_neg (by linarith)]; linarith
    · have hM_r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
      rw [abs_of_nonneg (by linarith)]; linarith

private lemma sum_circleHatWeight_mul {N : ℕ} [NeZero N] (u : UnitAddCircle) (g : ZMod N → ℝ) :
    let m : ZMod N := (⌊(N : ℝ) * (AddCircle.equivIco 1 0 u : ℝ)⌋ : ZMod N)
    let θ : ℝ := (N : ℝ) * (AddCircle.equivIco 1 0 u : ℝ) - (m.val : ℝ)
    ∑ j : ZMod N, circleHatWeight N j u * g j = (1 - θ) * g m + θ * g (m + 1) := by
  intro m θ
  by_cases hN1 : N = 1
  · subst hN1
    rw [Fintype.sum_subsingleton _ m, Subsingleton.elim (m + 1) m, circleHatWeight_def]
    simp only [↓reduceIte]; ring
  · obtain ⟨h1, h2, h0⟩ := circleHatWeight_eval_cases hN1 u
    have hne : m ≠ m + 1 := fun heq ↦
      hN1 (ZMod.one_eq_zero_iff.mp (by linear_combination -heq : (1 : ZMod N) = 0))
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ (m + 1)⟩),
      Finset.sum_eq_zero fun j hj ↦ by
        rcases Finset.mem_erase.mp hj with ⟨hjm1, hj'⟩
        rw [h0 j (Finset.mem_erase.mp hj').1 hjm1, zero_mul]]
    dsimp only [m, θ] at h1 h2 ⊢; rw [h1, h2, add_zero]

private lemma sum_circleHatWeight_eq_one {N : ℕ} [NeZero N] (u : UnitAddCircle) :
    ∑ j : ZMod N, circleHatWeight N j u = 1 := by
  simpa using sum_circleHatWeight_mul u (fun _ ↦ (1 : ℝ))

private lemma circleHatWeight_toAddCircle {N : ℕ} [NeZero N] (j i : ZMod N) :
    circleHatWeight N j (ZMod.toAddCircle i) = if j = i then 1 else 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hmem : ((i.val : ℝ) / (N : ℝ)) ∈ Ico (0 : ℝ) (0 + 1) :=
    ⟨by positivity, by rw [zero_add, div_lt_one hN_pos]; exact Nat.cast_lt.mpr (ZMod.val_lt i)⟩
  have heq_r : (AddCircle.equivIco 1 0 (ZMod.toAddCircle i) : ℝ) = (i.val : ℝ) / (N : ℝ) := by
    rw [ZMod.toAddCircle_apply, AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := 0) hmem]
  have hsum := sum_circleHatWeight_mul (ZMod.toAddCircle i) (fun k ↦ if k = j then (1 : ℝ) else 0)
  dsimp only at hsum
  have hm : (⌊(N : ℝ) * (AddCircle.equivIco 1 0 (ZMod.toAddCircle i) : ℝ)⌋ : ZMod N) = i := by
    rw [heq_r, mul_div_cancel₀ _ hN_pos.ne', Int.floor_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val]
  rw [hm, heq_r, mul_div_cancel₀ _ hN_pos.ne', sub_self, sub_zero, one_mul, zero_mul,
    add_zero] at hsum
  simpa [eq_comm] using hsum

private lemma circleHatWeight_ne_zero_imp {N : ℕ} [NeZero N] {j : ZMod N} {u : UnitAddCircle}
    (h : circleHatWeight N j u ≠ 0) :
    j = (⌊(N : ℝ) * (AddCircle.equivIco 1 0 u : ℝ)⌋ : ZMod N) ∨
      j = (⌊(N : ℝ) * (AddCircle.equivIco 1 0 u : ℝ)⌋ : ZMod N) + 1 := by
  by_cases hN1 : N = 1
  · subst hN1; left; exact Subsingleton.elim _ _
  · by_contra hnot; push Not at hnot
    exact h ((circleHatWeight_eval_cases hN1 u).2.2 j hnot.1 hnot.2)

/-- Support radius bound `dist u 0 ≤ 1 / N` for the origin tent basis `circleHatWeight N 0` when
`N ≠ 1`. -/
theorem dist_zero_le_of_circleHatWeight_zero_ne_zero {N : ℕ} [NeZero N] (hN1 : N ≠ 1)
    {u : UnitAddCircle} (h : circleHatWeight N 0 u ≠ 0) : dist u 0 ≤ 1 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [circleHatWeight_def, ite_eq_right_iff.mpr fun h1 ↦ (hN1 h1).elim, map_zero] at h
  by_contra hgt; push Not at hgt
  have hmul := mul_lt_mul_of_pos_left hgt hN_pos
  rw [mul_one_div_cancel hN_pos.ne'] at hmul
  exact h (max_eq_left (by linarith))

/-- Continuous multilinear interpolation `ũ^N : UnitAddTorus (Fin d) → ℝ` of a discrete grid
profile `w : (Fin d → ZMod N) → ℝ`, formed as the tensor-product hat-basis expansion over
`Fin d → ZMod N`. -/
def torusMultilinearInterp {d N : ℕ} [NeZero N] (w : (Fin d → ZMod N) → ℝ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  ∑ j : Fin d → ZMod N, (∏ k : Fin d, circleHatWeight N (j k) (x k)) * w j

/-- Definitional expansion of `torusMultilinearInterp`. -/
theorem torusMultilinearInterp_def {d N : ℕ} [NeZero N] (w : (Fin d → ZMod N) → ℝ)
    (x : UnitAddTorus (Fin d)) :
    torusMultilinearInterp w x =
      ∑ j : Fin d → ZMod N, (∏ k : Fin d, circleHatWeight N (j k) (x k)) * w j := by rfl

private lemma sum_prod_circleHatWeight {d N : ℕ} [NeZero N] (x : UnitAddTorus (Fin d)) :
    (∑ j : Fin d → ZMod N, ∏ k : Fin d, circleHatWeight N (j k) (x k)) = 1 := by
  rw [← Fintype.prod_sum (fun k r ↦ circleHatWeight N r (x k))]
  exact Finset.prod_eq_one fun k _ ↦ sum_circleHatWeight_eq_one (x k)

/-- Nonnegativity of the tensor-product hat basis weight on `UnitAddTorus (Fin d)`. -/
theorem prod_circleHatWeight_nonneg {d N : ℕ} [NeZero N] (j : Fin d → ZMod N)
    (x : UnitAddTorus (Fin d)) :
    0 ≤ ∏ k : Fin d, circleHatWeight N (j k) (x k) :=
  Finset.prod_nonneg fun k _ ↦ circleHatWeight_nonneg N (j k) (x k)

/-- Continuity of `torusMultilinearInterp w` on `UnitAddTorus (Fin d)`. -/
@[fun_prop]
theorem continuous_torusMultilinearInterp {d N : ℕ} [NeZero N] (w : (Fin d → ZMod N) → ℝ) :
    Continuous (torusMultilinearInterp w) := by
  rw [funext (torusMultilinearInterp_def w)]
  have hc (j : Fin d → ZMod N) (k : Fin d) :
      Continuous (fun x : UnitAddTorus (Fin d) ↦ circleHatWeight N (j k) (x k)) :=
    (continuous_circleHatWeight N (j k)).comp (continuous_apply k)
  fun_prop

/-- Exact grid interpolation: `torusMultilinearInterp w (torusEmbed i) = w i`. -/
@[simp]
theorem torusMultilinearInterp_torusEmbed {d N : ℕ} [NeZero N] (w : (Fin d → ZMod N) → ℝ)
    (i : Fin d → ZMod N) :
    torusMultilinearInterp w (torusEmbed i) = w i := by
  rw [torusMultilinearInterp_def, Finset.sum_eq_single i]
  · have hp : (∏ k : Fin d, circleHatWeight N (i k) (torusEmbed i k)) = 1 :=
      Finset.prod_eq_one fun k _ ↦ by simp [torusEmbed_apply, circleHatWeight_toAddCircle]
    rw [hp, one_mul]
  · intro j _ hji
    obtain ⟨k, hk⟩ : ∃ k : Fin d, j k ≠ i k := by contrapose! hji; ext k; exact hji k
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by
      simp [torusEmbed_apply, circleHatWeight_toAddCircle, hk]), zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Constant grid profiles interpolate to constant functions on `UnitAddTorus (Fin d)`. -/
@[simp]
theorem torusMultilinearInterp_const {d N : ℕ} [NeZero N] (c : ℝ) (x : UnitAddTorus (Fin d)) :
    torusMultilinearInterp (fun _ : Fin d → ZMod N ↦ c) x = c := by
  rw [torusMultilinearInterp_def, ← Finset.sum_mul, sum_prod_circleHatWeight, one_mul]

/-- Additivity of `torusMultilinearInterp` in the grid profile. -/
theorem torusMultilinearInterp_add {d N : ℕ} [NeZero N] (w₁ w₂ : (Fin d → ZMod N) → ℝ)
    (x : UnitAddTorus (Fin d)) :
    torusMultilinearInterp (w₁ + w₂) x =
      torusMultilinearInterp w₁ x + torusMultilinearInterp w₂ x := by
  simp only [torusMultilinearInterp_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `torusMultilinearInterp`. -/
theorem torusMultilinearInterp_smul {d N : ℕ} [NeZero N] (c : ℝ) (w : (Fin d → ZMod N) → ℝ)
    (x : UnitAddTorus (Fin d)) :
    torusMultilinearInterp (c • w) x = c * torusMultilinearInterp w x := by
  simp only [torusMultilinearInterp_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Affine equivariance `torusMultilinearInterp (a * w + b) x = a * torusMultilinearInterp w x + b`
relating centered (`v = 2u - 1`) and `[0, 1]`-density (`u`) interpolations. -/
theorem torusMultilinearInterp_affine {d N : ℕ} [NeZero N] (a b : ℝ) (w : (Fin d → ZMod N) → ℝ)
    (x : UnitAddTorus (Fin d)) :
    torusMultilinearInterp (fun i ↦ a * w i + b) x = a * torusMultilinearInterp w x + b := by
  have heq : (fun i ↦ a * w i + b) = a • w + fun _ ↦ b := by ext i; simp
  rw [heq, torusMultilinearInterp_add, torusMultilinearInterp_smul, torusMultilinearInterp_const]

/-- Pointwise monotonicity of `torusMultilinearInterp`. -/
theorem torusMultilinearInterp_mono {d N : ℕ} [NeZero N] {w₁ w₂ : (Fin d → ZMod N) → ℝ}
    (hle : ∀ i, w₁ i ≤ w₂ i) (x : UnitAddTorus (Fin d)) :
    torusMultilinearInterp w₁ x ≤ torusMultilinearInterp w₂ x := by
  rw [torusMultilinearInterp_def, torusMultilinearInterp_def]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (hle j) (prod_circleHatWeight_nonneg j x)

/-- Convex-hull range preservation: if `w i ∈ Icc a b` for all `i`, then
`torusMultilinearInterp w x ∈ Icc a b` for all `x ∈ UnitAddTorus (Fin d)`. -/
theorem torusMultilinearInterp_mem_Icc {d N : ℕ} [NeZero N] {a b : ℝ}
    {w : (Fin d → ZMod N) → ℝ} (hw : ∀ i, w i ∈ Icc a b) (x : UnitAddTorus (Fin d)) :
    torusMultilinearInterp w x ∈ Icc a b :=
  ⟨by simpa using torusMultilinearInterp_mono (fun i ↦ (hw i).1) x,
   by simpa using torusMultilinearInterp_mono (fun i ↦ (hw i).2) x⟩

/-- `L^∞` contraction bound `|torusMultilinearInterp w x| ≤ M` whenever `∀ i, |w i| ≤ M`. -/
theorem abs_torusMultilinearInterp_le {d N : ℕ} [NeZero N] {M : ℝ}
    {w : (Fin d → ZMod N) → ℝ} (hw : ∀ i, |w i| ≤ M) (x : UnitAddTorus (Fin d)) :
    |torusMultilinearInterp w x| ≤ M :=
  abs_le.mpr (torusMultilinearInterp_mem_Icc (fun i ↦ abs_le.mp (hw i)) x)

private lemma abs_sub_le_card_mul_discreteGradSup {d N : ℕ} [NeZero N]
    (w : (Fin d → ZMod N) → ℝ) :
    ∀ (S : Finset (Fin d)) {i j : Fin d → ZMod N},
      (∀ k, j k = i k ∨ j k = i k + 1) →
      (∀ k, k ∉ S → j k = i k) →
      |w j - w i| ≤ (S.card : ℝ) * discreteGradSup w := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro i j _ hout
    have hji : j = i := funext fun k ↦ hout k (Finset.notMem_empty k)
    simp [hji]
  | @insert k S hk ih =>
    intro i j hstep hout
    rcases eq_or_ne (j k) (i k) with heq | hne
    · have hle := ih hstep fun m hm ↦ by
        rcases eq_or_ne m k with rfl | hmk
        · exact heq
        · exact hout m (by simp [hmk, hm])
      exact hle.trans (by
        rw [Finset.card_insert_of_notMem hk, Nat.cast_add, Nat.cast_one]
        linarith [discreteGradSup_nonneg w])
    · have hjk : j k = i k + 1 := (hstep k).resolve_left hne
      let j' : Fin d → ZMod N := Function.update j k (i k)
      have hj_eq : j = j' + Pi.single k 1 := by
        ext m; by_cases hmk : m = k
        · subst hmk; simp [j', hjk]
        · simp [j', hmk]
      have hj'_step (m : Fin d) : j' m = i m ∨ j' m = i m + 1 := by
        by_cases hmk : m = k
        · subst hmk; left; simp [j']
        · simpa [j', hmk] using hstep m
      have hj'_out (m : Fin d) (hm : m ∉ S) : j' m = i m := by
        by_cases hmk : m = k
        · subst hmk; simp [j']
        · simpa [j', hmk] using hout m (by simp [hmk, hm])
      calc |w j - w i|
          ≤ |w j - w j'| + |w j' - w i| := abs_sub_le _ _ _
        _ = |w (j' + Pi.single k 1) - w j'| + |w j' - w i| := by rw [← hj_eq]
        _ ≤ discreteGradSup w + (S.card : ℝ) * discreteGradSup w :=
            add_le_add (abs_sub_le_discreteGradSup w j' k) (ih hj'_step hj'_out)
        _ = ((insert k S).card : ℝ) * discreteGradSup w := by
            rw [Finset.card_insert_of_notMem hk, Nat.cast_add, Nat.cast_one]; ring

/-- Uniform comparison between the multilinear interpolation `torusMultilinearInterp w x` and the
piecewise-constant quantization `w (torusFloor N x)` controlled by `discreteGradSup w`. -/
theorem abs_torusMultilinearInterp_sub_torusFloor_le {d N : ℕ} [NeZero N]
    (w : (Fin d → ZMod N) → ℝ) (x : UnitAddTorus (Fin d)) :
    |torusMultilinearInterp w x - w (torusFloor N x)| ≤ (d : ℝ) * discreteGradSup w := by
  have h1 : w (torusFloor N x) =
      ∑ j : Fin d → ZMod N,
        (∏ k : Fin d, circleHatWeight N (j k) (x k)) * w (torusFloor N x) := by
    rw [← Finset.sum_mul, sum_prod_circleHatWeight, one_mul]
  rw [torusMultilinearInterp_def]
  conv_lhs => rw [h1, ← Finset.sum_sub_distrib]
  calc |∑ j : Fin d → ZMod N,
        ((∏ k : Fin d, circleHatWeight N (j k) (x k)) * w j -
          (∏ k : Fin d, circleHatWeight N (j k) (x k)) * w (torusFloor N x))|
      ≤ ∑ j : Fin d → ZMod N,
          (∏ k : Fin d, circleHatWeight N (j k) (x k)) * |w j - w (torusFloor N x)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (prod_circleHatWeight_nonneg j x)]
    _ ≤ ∑ j : Fin d → ZMod N,
          (∏ k : Fin d, circleHatWeight N (j k) (x k)) * ((d : ℝ) * discreteGradSup w) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hp : (∏ k : Fin d, circleHatWeight N (j k) (x k)) = 0
        · simp [hp]
        · refine mul_le_mul_of_nonneg_left ?_ (prod_circleHatWeight_nonneg j x)
          have hstep (k : Fin d) :
              j k = torusFloor N x k ∨ j k = torusFloor N x k + 1 := by
            simpa [torusFloor_apply] using circleHatWeight_ne_zero_imp (fun hk0 ↦
              hp (Finset.prod_eq_zero (Finset.mem_univ k) hk0))
          simpa using abs_sub_le_card_mul_discreteGradSup w Finset.univ hstep
            (fun k hk ↦ absurd (Finset.mem_univ k) hk)
    _ = (d : ℝ) * discreteGradSup w := by
        rw [← Finset.sum_mul, sum_prod_circleHatWeight, one_mul]

/-- Continuity of the origin tensor-product hat basis weight on `UnitAddTorus (Fin d)`. -/
theorem continuous_hatZero (d N : ℕ) [NeZero N] :
    Continuous (fun z : UnitAddTorus (Fin d) ↦ ∏ k : Fin d, circleHatWeight N 0 (z k)) := by
  have hc (k : Fin d) : Continuous (fun z : UnitAddTorus (Fin d) ↦ circleHatWeight N 0 (z k)) :=
    (continuous_circleHatWeight N 0).comp (continuous_apply k)
  fun_prop

/-- Exact Haar integral `N⁻ᵈ` of the origin tensor-product hat basis weight. -/
theorem integral_prod_circleHatWeight_zero {d N : ℕ} [NeZero N] :
    (∫ z : UnitAddTorus (Fin d), ∏ k : Fin d, circleHatWeight N 0 (z k)) = ((N : ℝ) ^ d)⁻¹ := by
  let hat0 : UnitAddTorus (Fin d) → ℝ := fun z ↦ ∏ k : Fin d, circleHatWeight N 0 (z k)
  have hint : Integrable hat0 :=
    (continuous_hatZero d N).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsum :
      (∑ j : Fin d → ZMod N, ∫ z : UnitAddTorus (Fin d), hat0 (z - torusEmbed j)) = 1 := by
    have hswap : (∑ j : Fin d → ZMod N, ∫ z : UnitAddTorus (Fin d), hat0 (z - torusEmbed j)) =
        ∫ z : UnitAddTorus (Fin d), ∑ j : Fin d → ZMod N, hat0 (z - torusEmbed j) :=
      (integral_finsetSum Finset.univ fun j _ ↦ hint.comp_sub_right (torusEmbed j)).symm
    rw [hswap]
    have hpt (z : UnitAddTorus (Fin d)) :
        (∑ j : Fin d → ZMod N, hat0 (z - torusEmbed j)) = 1 := by
      have heq (j : Fin d → ZMod N) :
          hat0 (z - torusEmbed j) = ∏ k : Fin d, circleHatWeight N (j k) (z k) :=
        Finset.prod_congr rfl fun k _ ↦ (circleHatWeight_sub_toAddCircle N (j k) (z k)).symm
      simp_rw [heq]; exact sum_prod_circleHatWeight z
    simp [hpt]
  have htrans (j : Fin d → ZMod N) :
      (∫ z : UnitAddTorus (Fin d), hat0 (z - torusEmbed j)) = ∫ z, hat0 z :=
    integral_sub_right_eq_self hat0 (torusEmbed j)
  simp_rw [htrans, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
    Finset.card_fin, ZMod.card, nsmul_eq_mul, Nat.cast_pow] at hsum
  exact eq_inv_of_mul_eq_one_right hsum

/-- Exact Haar integral of `torusMultilinearInterp w`: equals the normalized grid average
`N⁻ᵈ ∑ j, w j`. -/
theorem integral_torusMultilinearInterp_eq {d N : ℕ} [NeZero N] (w : (Fin d → ZMod N) → ℝ) :
    (∫ x : UnitAddTorus (Fin d), torusMultilinearInterp w x) =
      ((N : ℝ) ^ d)⁻¹ * ∑ j : Fin d → ZMod N, w j := by
  let hat0 : UnitAddTorus (Fin d) → ℝ := fun z ↦ ∏ k : Fin d, circleHatWeight N 0 (z k)
  simp_rw [torusMultilinearInterp_def]
  have hterm_cont (j : Fin d → ZMod N) :
      Continuous (fun x : UnitAddTorus (Fin d) ↦
        (∏ k : Fin d, circleHatWeight N (j k) (x k)) * w j) := by
    have hc (k : Fin d) :
        Continuous (fun x : UnitAddTorus (Fin d) ↦ circleHatWeight N (j k) (x k)) :=
      (continuous_circleHatWeight N (j k)).comp (continuous_apply k)
    fun_prop
  rw [integral_finsetSum Finset.univ fun j _ ↦
      (hterm_cont j).integrable_of_hasCompactSupport (.of_compactSpace _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : (fun x : UnitAddTorus (Fin d) ↦
        (∏ k : Fin d, circleHatWeight N (j k) (x k)) * w j) =
      fun x ↦ hat0 (x - torusEmbed j) * w j := by
    ext x; congr 1
    exact Finset.prod_congr rfl fun k _ ↦ circleHatWeight_sub_toAddCircle N (j k) (x k)
  rw [heq, integral_mul_const, integral_sub_right_eq_self hat0 (torusEmbed j),
    integral_prod_circleHatWeight_zero]

/-- Initial-condition convergence predicate: `u₀Lim` is continuous on `UnitAddTorus (Fin d)` and
the multilinear interpolations `torusMultilinearInterp (u₀ N)` converge uniformly to `u₀Lim` as
`N → ∞`. -/
def TendstoDiscreteInit {d : ℕ} (u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ)
    (u₀Lim : UnitAddTorus (Fin d) → ℝ) : Prop :=
  Continuous u₀Lim ∧
    TendstoUniformly (fun N : ℕ+ ↦ torusMultilinearInterp (u₀ N)) u₀Lim atTop

/-- Definitional expansion of `TendstoDiscreteInit`. -/
theorem tendstoDiscreteInit_def {d : ℕ} (u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ)
    (u₀Lim : UnitAddTorus (Fin d) → ℝ) :
    TendstoDiscreteInit u₀ u₀Lim =
      (Continuous u₀Lim ∧
        TendstoUniformly (fun N : ℕ+ ↦ torusMultilinearInterp (u₀ N)) u₀Lim atTop) := by rfl

@[simp]
theorem tendstoDiscreteInit_iff {d : ℕ} {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ}
    {u₀Lim : UnitAddTorus (Fin d) → ℝ} :
    TendstoDiscreteInit u₀ u₀Lim ↔
      Continuous u₀Lim ∧
        TendstoUniformly (fun N : ℕ+ ↦ torusMultilinearInterp (u₀ N)) u₀Lim atTop := by rfl

/-- Centered counterpart of `TendstoDiscreteInit`: uniform convergence of `2 * ũ₀^N - 1` to
`2 * u₀Lim - 1`. -/
theorem TendstoDiscreteInit.centered {d : ℕ} {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ}
    {u₀Lim : UnitAddTorus (Fin d) → ℝ} (h : TendstoDiscreteInit u₀ u₀Lim) :
    Continuous (fun x ↦ 2 * u₀Lim x - 1) ∧
      TendstoUniformly
        (fun N : ℕ+ ↦ torusMultilinearInterp (fun i ↦ 2 * u₀ N i - 1))
        (fun x ↦ 2 * u₀Lim x - 1) atTop := by
  refine ⟨(continuous_const.mul h.1).sub continuous_const, ?_⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp h.2 (ε / 2) (half_pos hε)] with N hN x
  have hsub : (fun i ↦ 2 * u₀ N i - 1) = fun i ↦ 2 * u₀ N i + (-1) := by ext i; ring
  rw [hsub, torusMultilinearInterp_affine 2 (-1) (u₀ N) x, Real.dist_eq]
  have hx : |u₀Lim x - torusMultilinearInterp (u₀ N) x| < ε / 2 := by
    simpa [Real.dist_eq] using hN x
  rw [show (2 * u₀Lim x - 1) - (2 * torusMultilinearInterp (u₀ N) x + -1) =
    2 * (u₀Lim x - torusMultilinearInterp (u₀ N) x) by ring, abs_mul, abs_of_pos two_pos]
  linarith

/-- Eventual `[a, b]` grid bounds on `u₀ N` transfer to `u₀Lim` under `TendstoDiscreteInit`. -/
theorem TendstoDiscreteInit.mem_Icc_eventually {d : ℕ} {a b : ℝ}
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} {u₀Lim : UnitAddTorus (Fin d) → ℝ}
    (h : TendstoDiscreteInit u₀ u₀Lim)
    (hu₀ : ∀ᶠ N : ℕ+ in atTop, ∀ i : Fin d → ZMod N, u₀ N i ∈ Icc a b)
    (x : UnitAddTorus (Fin d)) :
    u₀Lim x ∈ Icc a b :=
  isClosed_Icc.mem_of_tendsto (h.2.tendsto_at x)
    (hu₀.mono fun _ hN ↦ torusMultilinearInterp_mem_Icc hN x)

/-- Uniform `[a, b]` bounds on `u₀ N` transfer to `u₀Lim` under `TendstoDiscreteInit`. -/
theorem TendstoDiscreteInit.mem_Icc {d : ℕ} {a b : ℝ} {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ}
    {u₀Lim : UnitAddTorus (Fin d) → ℝ} (h : TendstoDiscreteInit u₀ u₀Lim)
    (hu₀ : ∀ (N : ℕ+) (i : Fin d → ZMod N), u₀ N i ∈ Icc a b) (x : UnitAddTorus (Fin d)) :
    u₀Lim x ∈ Icc a b :=
  h.mem_Icc_eventually (Filter.Eventually.of_forall hu₀) x

/-- Quantitative `O(M * ω)` bound between `∫ x, ϕ x * torusMultilinearInterp w x` and the Riemann
sum `(N^d)⁻¹ * ∑ j, ϕ (torusEmbed j) * w j` for any signed grid profile `|w j| ≤ M`. -/
theorem abs_integral_mul_torusMultilinearInterp_sub_sum_le {d N : ℕ} [NeZero N]
    (hN1 : N ≠ 1) {w : (Fin d → ZMod N) → ℝ} {M : ℝ} (hw : ∀ i, |w i| ≤ M)
    {ϕ : UnitAddTorus (Fin d) → ℝ} (hϕ : Continuous ϕ) {ω : ℝ} (hω : 0 ≤ ω)
    (hϕ_mod : ∀ z₁ z₂ : UnitAddTorus (Fin d), dist z₁ z₂ ≤ 1 / (N : ℝ) → |ϕ z₁ - ϕ z₂| ≤ ω) :
    |(∫ x : UnitAddTorus (Fin d), ϕ x * torusMultilinearInterp w x) -
        ((N : ℝ) ^ d)⁻¹ * ∑ j : Fin d → ZMod N, ϕ (torusEmbed j) * w j| ≤ M * ω := by
  let hat0 : UnitAddTorus (Fin d) → ℝ := fun z ↦ ∏ k : Fin d, circleHatWeight N 0 (z k)
  have hhat_cont : Continuous hat0 := continuous_hatZero d N
  have hhat_nn (z : UnitAddTorus (Fin d)) : 0 ≤ hat0 z := prod_circleHatWeight_nonneg 0 z
  have hgrid : ((N : ℝ) ^ d)⁻¹ * ∑ j : Fin d → ZMod N, ϕ (torusEmbed j) * w j =
      ∑ j : Fin d → ZMod N, (∫ z : UnitAddTorus (Fin d), ϕ (torusEmbed j) * hat0 z) * w j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_prod_circleHatWeight_zero]; ring
  have hinterp : (∫ x : UnitAddTorus (Fin d), ϕ x * torusMultilinearInterp w x) =
      ∑ j : Fin d → ZMod N,
        (∫ z : UnitAddTorus (Fin d), ϕ (z + torusEmbed j) * hat0 z) * w j := by
    simp_rw [torusMultilinearInterp_def, Finset.mul_sum]
    have hint_term (j : Fin d → ZMod N) : Integrable (fun x : UnitAddTorus (Fin d) ↦
        ϕ x * ((∏ k : Fin d, circleHatWeight N (j k) (x k)) * w j)) := by
      have hc (k : Fin d) :
          Continuous (fun x : UnitAddTorus (Fin d) ↦ circleHatWeight N (j k) (x k)) :=
        (continuous_circleHatWeight N (j k)).comp (continuous_apply k)
      exact (by fun_prop : Continuous fun x : UnitAddTorus (Fin d) ↦
        ϕ x * ((∏ k : Fin d, circleHatWeight N (j k) (x k)) * w j)
        ).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_term j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : (fun x : UnitAddTorus (Fin d) ↦
          ϕ x * ((∏ k : Fin d, circleHatWeight N (j k) (x k)) * w j)) =
        fun x ↦ (ϕ x * hat0 (x - torusEmbed j)) * w j := by
      ext x; rw [← mul_assoc]; congr 2
      exact Finset.prod_congr rfl fun k _ ↦ circleHatWeight_sub_toAddCircle N (j k) (x k)
    rw [heq, integral_mul_const]; congr 1
    rw [← integral_sub_right_eq_self
      (fun z : UnitAddTorus (Fin d) ↦ ϕ (z + torusEmbed j) * hat0 z) (torusEmbed j)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [sub_add_cancel])
  rw [hinterp, hgrid, ← Finset.sum_sub_distrib]
  have hterm (j : Fin d → ZMod N) :
      |((∫ z : UnitAddTorus (Fin d), ϕ (z + torusEmbed j) * hat0 z) * w j) -
        ((∫ z : UnitAddTorus (Fin d), ϕ (torusEmbed j) * hat0 z) * w j)| ≤
        M * ω * ((N : ℝ) ^ d)⁻¹ := by
    have hi1 : Integrable (fun z : UnitAddTorus (Fin d) ↦ ϕ (z + torusEmbed j) * hat0 z) :=
      ((hϕ.comp (continuous_id.add continuous_const)).mul
        hhat_cont).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hi2 : Integrable (fun z : UnitAddTorus (Fin d) ↦ ϕ (torusEmbed j) * hat0 z) :=
      (continuous_const.mul hhat_cont).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [← sub_mul, ← integral_sub hi1 hi2, abs_mul]
    have hdom : Integrable (fun z : UnitAddTorus (Fin d) ↦ ω * hat0 z) :=
      (continuous_const.mul hhat_cont).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hint_le : |∫ z : UnitAddTorus (Fin d),
        (ϕ (z + torusEmbed j) * hat0 z - ϕ (torusEmbed j) * hat0 z)| ≤ ω * ((N : ℝ) ^ d)⁻¹ := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le hdom (ae_of_all _ fun z ↦ ?_)).trans_eq
        (by rw [integral_const_mul, integral_prod_circleHatWeight_zero])
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (hhat_nn z)]
      by_cases hz : hat0 z = 0
      · simp [hz]
      · refine mul_le_mul_of_nonneg_right (hϕ_mod _ _ ?_) (hhat_nn z)
        rw [show dist (z + torusEmbed j) (torusEmbed j) = dist z 0 by
          rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_right, sub_zero]]
        exact (dist_pi_le_iff (by positivity)).mpr fun k ↦
          dist_zero_le_of_circleHatWeight_zero_ne_zero hN1 fun hk0 ↦
            hz (Finset.prod_eq_zero (Finset.mem_univ k) hk0)
    exact (mul_le_mul hint_le (hw j) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  calc |∑ j : Fin d → ZMod N, (((∫ z, ϕ (z + torusEmbed j) * hat0 z) * w j) -
          ((∫ z, ϕ (torusEmbed j) * hat0 z) * w j))|
      ≤ ∑ _j : Fin d → ZMod N, M * ω * ((N : ℝ) ^ d)⁻¹ :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm j)
    _ = M * ω := by
        have hN_ne : (N : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne N))
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
          Fintype.card_fin, ZMod.card, nsmul_eq_mul, Nat.cast_pow]
        field_simp [hN_ne]

/-- Finite-`N` quantitative bound between `∫ x, ϕ x ∂(discreteProfileMeasure w)` and
`∫ x, ϕ x * torusMultilinearInterp w x` in terms of the `1 / N`-modulus of continuity of `ϕ`. -/
theorem abs_integral_discreteProfileMeasure_sub_torusMultilinearInterp_le {d N : ℕ} [NeZero N]
    (hN1 : N ≠ 1) {w : (Fin d → ZMod N) → ℝ} {M : ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_bd : ∀ i, w i ≤ M)
    {ϕ : UnitAddTorus (Fin d) → ℝ} (hϕ : Continuous ϕ) {ω : ℝ} (hω : 0 ≤ ω)
    (hϕ_mod : ∀ z₁ z₂ : UnitAddTorus (Fin d), dist z₁ z₂ ≤ 1 / (N : ℝ) → |ϕ z₁ - ϕ z₂| ≤ ω) :
    |(∫ x, ϕ x ∂(discreteProfileMeasure w : Measure (UnitAddTorus (Fin d)))) -
        ∫ x : UnitAddTorus (Fin d), ϕ x * torusMultilinearInterp w x| ≤ M * ω := by
  rw [integral_discreteProfileMeasure hw_nn hϕ, abs_sub_comm]
  simpa only [mul_comm (w _)] using abs_integral_mul_torusMultilinearInterp_sub_sum_le hN1
    (fun i ↦ by rw [abs_of_nonneg (hw_nn i)]; exact hw_bd i) hϕ hω hϕ_mod

/-- Convolution discrepancy bound between `torusMultilinearInterp h` and the piecewise-constant step
profile `h (torusFloor N ·)` against any continuous kernel `K` with `1 / N`-modulus `ω`. -/
theorem abs_integral_kernel_torusMultilinearInterp_sub_torusFloor_le {d N : ℕ} [NeZero N]
    (hN1 : N ≠ 1) {K : UnitAddTorus (Fin d) → ℝ} (hK_cont : Continuous K) {ω : ℝ} (hω : 0 ≤ ω)
    (hK_mod : ∀ z₁ z₂ : UnitAddTorus (Fin d), dist z₁ z₂ ≤ 1 / (N : ℝ) → |K z₁ - K z₂| ≤ ω)
    {h : (Fin d → ZMod N) → ℝ} (hh : ∀ j, |h j| ≤ 1) (x : UnitAddTorus (Fin d)) :
    |(∫ y : UnitAddTorus (Fin d), K (x - y) * torusMultilinearInterp h y) -
        ∫ y : UnitAddTorus (Fin d), K (x - y) * h (torusFloor N y)| ≤ 2 * ω := by
  let ϕ : UnitAddTorus (Fin d) → ℝ := fun y ↦ K (x - y)
  have hϕ_cont : Continuous ϕ := hK_cont.comp (continuous_const.sub continuous_id)
  have hϕ_mod (z₁ z₂ : UnitAddTorus (Fin d)) (hz : dist z₁ z₂ ≤ 1 / (N : ℝ)) :
      |ϕ z₁ - ϕ z₂| ≤ ω := hK_mod (x - z₁) (x - z₂) (by
    rw [dist_eq_norm, show (x - z₁) - (x - z₂) = -(z₁ - z₂) by abel, norm_neg, ← dist_eq_norm]
    exact hz)
  set gridSum : ℝ := ((N : ℝ) ^ d)⁻¹ * ∑ j : Fin d → ZMod N, ϕ (torusEmbed j) * h j
  have hp1 : |(∫ y : UnitAddTorus (Fin d), ϕ y * torusMultilinearInterp h y) - gridSum| ≤ ω := by
    simpa only [one_mul] using
      abs_integral_mul_torusMultilinearInterp_sub_sum_le hN1 hh hϕ_cont hω hϕ_mod
  have hp2 : |(∫ y : UnitAddTorus (Fin d), ϕ y * h (torusFloor N y)) - gridSum| ≤ ω := by
    have hK_i : Integrable ϕ := hϕ_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hi1 : Integrable (fun y : UnitAddTorus (Fin d) ↦ ϕ y * h (torusFloor N y)) :=
      hK_i.norm.mono' (hK_i.aestronglyMeasurable.mul
        (integrable_torusFloor_comp h).aestronglyMeasurable) (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hh _))
    have hi2 : Integrable (fun y : UnitAddTorus (Fin d) ↦
        ϕ (torusEmbed (torusFloor N y)) * h (torusFloor N y)) :=
      integrable_torusFloor_comp (fun j ↦ ϕ (torusEmbed j) * h j)
    rw [show gridSum = ∫ y, ϕ (torusEmbed (torusFloor N y)) * h (torusFloor N y) from
      (integral_torusFloor_eq (fun j ↦ ϕ (torusEmbed j) * h j)).symm,
      ← integral_sub hi1 hi2, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const ω) (ae_of_all _ fun y ↦ ?_)).trans_eq
      (by simp)
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hh _)).trans
      (hϕ_mod y (torusEmbed (torusFloor N y))
        (by rw [dist_comm]; exact dist_toAddCircle_torusFloor_le N y))
  have htri := abs_sub_le (∫ y, ϕ y * torusMultilinearInterp h y) gridSum
    (∫ y, ϕ y * h (torusFloor N y))
  rw [abs_sub_comm gridSum] at htri; linarith

/-- Eventual-bound pairing bridge between `discreteProfileMeasure (uSeq N)` and `∫ ϕ * u`: if
eventually `0 ≤ uSeq N i ≤ M` and `torusMultilinearInterp (uSeq N) → u` uniformly on `𝕋^d`, then
`∫ x, ϕ x ∂(discreteProfileMeasure (uSeq N)) → ∫ x, ϕ x * u x` for every continuous `ϕ`. -/
theorem tendsto_integral_discreteProfileMeasure_eventually {d : ℕ}
    {uSeq : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} {M : ℝ}
    (hu_nn : ∀ᶠ N : ℕ+ in atTop, ∀ i : Fin d → ZMod N, 0 ≤ uSeq N i)
    (hu_bd : ∀ᶠ N : ℕ+ in atTop, ∀ i : Fin d → ZMod N, uSeq N i ≤ M)
    {u : UnitAddTorus (Fin d) → ℝ}
    (hunif : TendstoUniformly (fun N : ℕ+ ↦ torusMultilinearInterp (uSeq N)) u atTop)
    {ϕ : UnitAddTorus (Fin d) → ℝ} (hϕ : Continuous ϕ) :
    Tendsto
      (fun N : ℕ+ ↦ ∫ x, ϕ x ∂(discreteProfileMeasure (uSeq N) : Measure (UnitAddTorus (Fin d))))
      atTop (𝓝 (∫ x : UnitAddTorus (Fin d), ϕ x * u x)) := by
  have hu_cont : Continuous u := hunif.continuous
    ((Filter.Eventually.of_forall fun N ↦ continuous_torusMultilinearInterp (uSeq N)).frequently)
  obtain ⟨N₀_b, hN₀_b⟩ := (hu_nn.and hu_bd).exists_forall_of_atTop
  have hM0 : 0 ≤ M := ((hN₀_b N₀_b le_rfl).1 0).trans ((hN₀_b N₀_b le_rfl).2 0)
  set Cϕ : ℝ := ‖(⟨ϕ, hϕ⟩ : C(UnitAddTorus (Fin d), ℝ))‖
  have hCϕ1_pos : 0 < Cϕ + 1 := by linarith [norm_nonneg (⟨ϕ, hϕ⟩ : C(UnitAddTorus (Fin d), ℝ))]
  have hM1_pos : 0 < M + 1 := by linarith
  have hϕ_bd (x : UnitAddTorus (Fin d)) : |ϕ x| ≤ Cϕ :=
    (ContinuousMap.mk ϕ hϕ).norm_coe_le_norm x
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δϕ, hδϕ, hδϕ_spec⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hϕ) (ε / (3 * (M + 1))) (by positivity)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / δϕ)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendstoUniformly_iff.mp hunif
    (ε / (3 * (Cϕ + 1))) (by positivity)).exists_forall_of_atTop
  refine ⟨max N₀_b (max ⟨max (N₁ + 1) 2, by omega⟩ N₂), fun N hN ↦ ?_⟩
  obtain ⟨hnnN, hbdN⟩ := hN₀_b N (le_of_max_le_left hN)
  have hN_mid := le_of_max_le_left (le_of_max_le_right hN)
  have hN1 : (N : ℕ) ≠ 1 := by have : 2 ≤ (N : ℕ) := (le_max_right (N₁ + 1) 2).trans hN_mid; omega
  have hinv_lt : 1 / (N : ℝ) < δϕ := (one_div_lt (Nat.cast_pos.mpr N.pos) hδϕ).mpr
    (hN₁.trans_le (by exact_mod_cast Nat.le_of_succ_le ((le_max_left (N₁ + 1) 2).trans hN_mid)))
  have hpart1 : |(∫ x, ϕ x ∂(discreteProfileMeasure (uSeq N) : Measure (UnitAddTorus (Fin d)))) -
      ∫ x : UnitAddTorus (Fin d), ϕ x * torusMultilinearInterp (uSeq N) x| ≤ ε / 3 :=
    (abs_integral_discreteProfileMeasure_sub_torusMultilinearInterp_le hN1 hnnN hbdN hϕ
      (by positivity : 0 ≤ ε / (3 * (M + 1))) fun z₁ z₂ hdz ↦ by
        simpa [Real.dist_eq] using (hδϕ_spec (hdz.trans_lt hinv_lt)).le).trans
      ((mul_le_mul_of_nonneg_right (by linarith : M ≤ M + 1) (by positivity)).trans_eq
        (by field_simp [hM1_pos.ne']))
  have hi1 : Integrable (fun x : UnitAddTorus (Fin d) ↦ ϕ x * torusMultilinearInterp (uSeq N) x) :=
    (hϕ.mul (continuous_torusMultilinearInterp (uSeq N))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hi2 : Integrable (fun x : UnitAddTorus (Fin d) ↦ ϕ x * u x) :=
    (hϕ.mul hu_cont).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hpart2 : |(∫ x : UnitAddTorus (Fin d), ϕ x * torusMultilinearInterp (uSeq N) x) -
      ∫ x : UnitAddTorus (Fin d), ϕ x * u x| ≤ ε / 3 := by
    rw [← integral_sub hi1 hi2, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const (ε / 3))
      (ae_of_all _ fun x ↦ ?_)).trans_eq (by simp)
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    have hu_x : |torusMultilinearInterp (uSeq N) x - u x| < ε / (3 * (Cϕ + 1)) := by
      simpa [Real.dist_eq, abs_sub_comm] using hN₂ N (le_of_max_le_right (le_of_max_le_right hN)) x
    exact (mul_le_mul (hϕ_bd x) hu_x.le (abs_nonneg _)
      (by linarith [abs_nonneg (ϕ x), hϕ_bd x])).trans
      ((mul_le_mul_of_nonneg_right (by linarith : Cϕ ≤ Cϕ + 1) (by positivity)).trans_eq
        (by field_simp [hCϕ1_pos.ne']))
  rw [Real.dist_eq]
  linarith [abs_sub_le
    (∫ x, ϕ x ∂(discreteProfileMeasure (uSeq N) : Measure (UnitAddTorus (Fin d))))
    (∫ x : UnitAddTorus (Fin d), ϕ x * torusMultilinearInterp (uSeq N) x)
    (∫ x : UnitAddTorus (Fin d), ϕ x * u x)]

/-- Riemann-sum / `discreteProfileMeasure` pairing bridge: if nonnegative uniformly bounded grid
profiles `uSeq N` satisfy `torusMultilinearInterp (uSeq N) → u` uniformly on `UnitAddTorus (Fin d)`,
then `∫ x, ϕ x ∂(discreteProfileMeasure (uSeq N)) → ∫ x, u x * ϕ x` for every continuous `ϕ`. -/
theorem tendsto_integral_discreteProfileMeasure {d : ℕ}
    {uSeq : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} {M : ℝ}
    (hu_nn : ∀ (N : ℕ+) (i : Fin d → ZMod N), 0 ≤ uSeq N i)
    (hu_bd : ∀ (N : ℕ+) (i : Fin d → ZMod N), uSeq N i ≤ M)
    {u : UnitAddTorus (Fin d) → ℝ}
    (hunif : TendstoUniformly (fun N : ℕ+ ↦ torusMultilinearInterp (uSeq N)) u atTop)
    {ϕ : UnitAddTorus (Fin d) → ℝ} (hϕ : Continuous ϕ) :
    Tendsto
      (fun N : ℕ+ ↦ ∫ x, ϕ x ∂(discreteProfileMeasure (uSeq N) : Measure (UnitAddTorus (Fin d))))
      atTop (𝓝 (∫ x : UnitAddTorus (Fin d), u x * ϕ x)) := by
  simpa only [mul_comm (ϕ _)] using tendsto_integral_discreteProfileMeasure_eventually
    (Filter.Eventually.of_forall hu_nn) (Filter.Eventually.of_forall hu_bd) hunif hϕ

/-- Step-profile `torusFloor` variant of `tendsto_integral_discreteProfileMeasure_eventually`: if
eventually `0 ≤ uSeq N i ≤ M` and `x ↦ uSeq N (torusFloor N x)` converges uniformly to `u` on
`UnitAddTorus (Fin d)`, then `∫ x, ϕ x ∂(discreteProfileMeasure (uSeq N)) → ∫ x, ϕ x * u x` for
every continuous `ϕ`. -/
theorem tendsto_integral_discreteProfileMeasure_of_torusFloor {d : ℕ}
    {uSeq : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} {M : ℝ}
    (hu_nn : ∀ᶠ N : ℕ+ in atTop, ∀ i : Fin d → ZMod N, 0 ≤ uSeq N i)
    (hu_bd : ∀ᶠ N : ℕ+ in atTop, ∀ i : Fin d → ZMod N, uSeq N i ≤ M)
    {u : UnitAddTorus (Fin d) → ℝ}
    (hunif : TendstoUniformly (fun (N : ℕ+) x ↦ uSeq N (torusFloor N x)) u atTop)
    {ϕ : UnitAddTorus (Fin d) → ℝ} (hϕ : Continuous ϕ) :
    Tendsto
      (fun N : ℕ+ ↦ ∫ x, ϕ x ∂(discreteProfileMeasure (uSeq N) : Measure (UnitAddTorus (Fin d))))
      atTop (𝓝 (∫ x : UnitAddTorus (Fin d), ϕ x * u x)) := by
  obtain ⟨N₀_b, hN₀_b⟩ := (hu_nn.and hu_bd).exists_forall_of_atTop
  have hM0 : 0 ≤ M := ((hN₀_b N₀_b le_rfl).1 0).trans ((hN₀_b N₀_b le_rfl).2 0)
  have hu_m : AEStronglyMeasurable u := aestronglyMeasurable_of_tendsto_ae atTop
    (fun N ↦ (integrable_torusFloor_comp (uSeq N)).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ hunif.tendsto_at x)
  have hu_abs (x : UnitAddTorus (Fin d)) : |u x| ≤ M :=
    ((isClosed_Icc (a := (0 : ℝ)) (b := M)).mem_of_tendsto (hunif.tendsto_at x).abs (by
      filter_upwards [hu_nn, hu_bd] with N hnn hbd
      exact ⟨abs_nonneg _, by rw [abs_of_nonneg (hnn _)]; exact hbd _⟩)).2
  set Cϕ : ℝ := ‖(⟨ϕ, hϕ⟩ : C(UnitAddTorus (Fin d), ℝ))‖
  have hCϕ1_pos : 0 < Cϕ + 1 := by linarith [norm_nonneg (⟨ϕ, hϕ⟩ : C(UnitAddTorus (Fin d), ℝ))]
  have hM1_pos : 0 < M + 1 := by linarith
  have hϕ_bd (x : UnitAddTorus (Fin d)) : |ϕ x| ≤ Cϕ :=
    (ContinuousMap.mk ϕ hϕ).norm_coe_le_norm x
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δϕ, hδϕ, hδϕ_spec⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hϕ) (ε / (3 * (M + 1))) (by positivity)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / δϕ)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendstoUniformly_iff.mp hunif
    (ε / (3 * (Cϕ + 1))) (by positivity)).exists_forall_of_atTop
  refine ⟨max N₀_b (max ⟨N₁ + 1, Nat.succ_pos N₁⟩ N₂), fun N hN ↦ ?_⟩
  obtain ⟨hnnN, hbdN⟩ := hN₀_b N (le_of_max_le_left hN)
  have hN₁_le : N₁ + 1 ≤ (N : ℕ) := le_of_max_le_left (le_of_max_le_right hN)
  have hinv_lt : 1 / (N : ℝ) < δϕ := (one_div_lt (Nat.cast_pos.mpr N.pos) hδϕ).mpr
    (hN₁.trans_le (by exact_mod_cast Nat.le_of_succ_le hN₁_le))
  have hint_step : Integrable (fun x : UnitAddTorus (Fin d) ↦
      uSeq N (torusFloor N x) * ϕ (torusEmbed (torusFloor N x))) :=
    integrable_torusFloor_comp (fun i ↦ uSeq N i * ϕ (torusEmbed i))
  have hint_lim : Integrable (fun x : UnitAddTorus (Fin d) ↦ ϕ x * u x) :=
    (integrable_const (Cϕ * M)).mono' (hϕ.aestronglyMeasurable.mul hu_m) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hϕ_bd x) (hu_abs x) (abs_nonneg _)
        (by linarith [abs_nonneg (ϕ x), hϕ_bd x]))
  rw [integral_discreteProfileMeasure hnnN hϕ,
    ← integral_torusFloor_eq (fun i ↦ uSeq N i * ϕ (torusEmbed i)),
    Real.dist_eq, ← integral_sub hint_step hint_lim]
  have hle : |∫ x : UnitAddTorus (Fin d),
      (uSeq N (torusFloor N x) * ϕ (torusEmbed (torusFloor N x)) - ϕ x * u x)| ≤
      2 * (ε / 3) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const (2 * (ε / 3)))
      (ae_of_all _ fun x ↦ ?_)).trans_eq (by simp)
    rw [Real.norm_eq_abs]
    have hdz : dist (torusEmbed (torusFloor N x)) x < δϕ :=
      (dist_toAddCircle_torusFloor_le N x).trans_lt hinv_lt
    have hϕ_diff : |ϕ (torusEmbed (torusFloor N x)) - ϕ x| < ε / (3 * (M + 1)) := by
      simpa [Real.dist_eq] using hδϕ_spec hdz
    have hu_diff : |uSeq N (torusFloor N x) - u x| < ε / (3 * (Cϕ + 1)) := by
      simpa [Real.dist_eq, abs_sub_comm] using hN₂ N (le_of_max_le_right (le_of_max_le_right hN)) x
    have hu_N_abs : |uSeq N (torusFloor N x)| ≤ M := by
      rw [abs_of_nonneg (hnnN _)]; exact hbdN _
    have h1 : |uSeq N (torusFloor N x) * (ϕ (torusEmbed (torusFloor N x)) - ϕ x)| ≤ ε / 3 := by
      rw [abs_mul]
      exact (mul_le_mul hu_N_abs hϕ_diff.le (abs_nonneg _) hM0).trans
        ((mul_le_mul_of_nonneg_right (by linarith : M ≤ M + 1) (by positivity)).trans_eq
          (by field_simp [hM1_pos.ne']))
    have h2 : |ϕ x * (uSeq N (torusFloor N x) - u x)| ≤ ε / 3 := by
      rw [abs_mul]
      exact (mul_le_mul (hϕ_bd x) hu_diff.le (abs_nonneg _)
        (by linarith [abs_nonneg (ϕ x), hϕ_bd x])).trans
        ((mul_le_mul_of_nonneg_right (by linarith : Cϕ ≤ Cϕ + 1) (by positivity)).trans_eq
          (by field_simp [hCϕ1_pos.ne']))
    rw [show uSeq N (torusFloor N x) * ϕ (torusEmbed (torusFloor N x)) - ϕ x * u x =
      uSeq N (torusFloor N x) * (ϕ (torusEmbed (torusFloor N x)) - ϕ x) +
        ϕ x * (uSeq N (torusFloor N x) - u x) by ring]
    linarith [abs_add_le
      (uSeq N (torusFloor N x) * (ϕ (torusEmbed (torusFloor N x)) - ϕ x))
      (ϕ x * (uSeq N (torusFloor N x) - u x))]
  linarith

end TorusMultilinearInterp

/-! ### 2. Discrete Damped Semigroup and Discrete Mild Representation (`\label{eq:defS^N}`) -/

section DiscreteSemigroupAndMild

/-- Rescaled discrete damped heat semigroup $S_t^{N, \lambda, 4 N^2 \alpha}$ lifted to
`UnitAddTorus (Fin d)`:
$$
  (S_t^{N, \lambda} w)(x) = e^{-\lambda t} \sum_{j \in (\mathbb{Z}/N\mathbb{Z})^d}
    p_N(t, \lfloor N x \rfloor, j) w_j.
$$ -/
def discreteTorusDampedSemigroup (d N : ℕ) [NeZero N] (lam α t : ℝ)
    (w : (Fin d → ZMod N) → ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
  Real.exp (-lam * t) *
    ∑ j : Fin d → ZMod N, discreteTorusHeatKernel d N α t (torusFloor N x) j * w j

/-- Definitional expansion of `discreteTorusDampedSemigroup`. -/
theorem discreteTorusDampedSemigroup_def (d N : ℕ) [NeZero N] (lam α t : ℝ)
    (w : (Fin d → ZMod N) → ℝ) (x : UnitAddTorus (Fin d)) :
    discreteTorusDampedSemigroup d N lam α t w x =
      Real.exp (-lam * t) *
        ∑ j : Fin d → ZMod N, discreteTorusHeatKernel d N α t (torusFloor N x) j * w j := by rfl

/-- At `t = 0` (`0 < α`), `discreteTorusDampedSemigroup` evaluates `w` at `torusFloor N x`. -/
@[simp]
theorem discreteTorusDampedSemigroup_zero {d N : ℕ} [NeZero N] (lam : ℝ) {α : ℝ} (hα : 0 < α)
    (w : (Fin d → ZMod N) → ℝ) (x : UnitAddTorus (Fin d)) :
    discreteTorusDampedSemigroup d N lam α 0 w x = w (torusFloor N x) := by
  simp [discreteTorusDampedSemigroup_def, discreteTorusHeatKernel_zero hα]

/-- Haar integral representation of `discreteTorusDampedSemigroup`. -/
theorem discreteTorusDampedSemigroup_eq_integral {d N : ℕ} [NeZero N] (lam α t : ℝ)
    (w : (Fin d → ZMod N) → ℝ) (x : UnitAddTorus (Fin d)) :
    discreteTorusDampedSemigroup d N lam α t w x =
      Real.exp (-lam * t) *
        ∫ y : UnitAddTorus (Fin d),
          (N : ℝ) ^ d * discreteTorusHeatKernel d N α t (torusFloor N x) (torusFloor N y) *
            w (torusFloor N y) := by
  have hN_ne : (N : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [discreteTorusDampedSemigroup_def,
    integral_torusFloor_eq (fun j ↦
      (N : ℝ) ^ d * discreteTorusHeatKernel d N α t (torusFloor N x) j * w j)]
  congr 1; simp_rw [mul_assoc]; rw [← Finset.mul_sum, inv_mul_cancel_left₀ hN_ne]

/-- Pointwise `L^∞` bound `|discreteTorusDampedSemigroup d N lam α t w x| ≤ exp(-lam * t) * M`
for `0 < α` and `0 ≤ t`. -/
theorem abs_discreteTorusDampedSemigroup_le {d N : ℕ} [NeZero N] (lam : ℝ) {α t M : ℝ}
    (hα : 0 < α) (ht : 0 ≤ t) {w : (Fin d → ZMod N) → ℝ} (hw : ∀ j, |w j| ≤ M)
    (x : UnitAddTorus (Fin d)) :
    |discreteTorusDampedSemigroup d N lam α t w x| ≤ Real.exp (-lam * t) * M := by
  rw [discreteTorusDampedSemigroup_def, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  calc |∑ j : Fin d → ZMod N, discreteTorusHeatKernel d N α t (torusFloor N x) j * w j|
      ≤ ∑ j : Fin d → ZMod N, discreteTorusHeatKernel d N α t (torusFloor N x) j * |w j| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (discreteTorusHeatKernel_nonneg d N α t _ j)]
    _ ≤ ∑ j : Fin d → ZMod N, discreteTorusHeatKernel d N α t (torusFloor N x) j * M :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hw j) (discreteTorusHeatKernel_nonneg d N α t _ j)
    _ = M := by
        rw [← Finset.sum_mul, sum_discreteTorusHeatKernel_eq_one hα ht (torusFloor N x), one_mul]

/-- Discrete mild representation of the piecewise-constant quantized centered solution
`schellingCenteredDiscreteSol V T α β u₀ t (torusFloor N x)`. -/
theorem schellingCenteredDiscreteSol_torusFloor_eq_mild {d N : ℕ} [NeZero N]
    {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty) (T : ℝ) {α : ℝ} (hα : 0 < α) (β : ℝ)
    (u₀ : (Fin d → ZMod N) → ℝ) {t : ℝ} (ht : 0 ≤ t) (x : UnitAddTorus (Fin d)) :
    schellingCenteredDiscreteSol V T α β u₀ t (torusFloor N x) =
      discreteTorusDampedSemigroup d N (2 * β + 1) α t (fun j ↦ 2 * u₀ j - 1) x +
        ∫ s in (0 : ℝ)..t, discreteTorusDampedSemigroup d N (2 * β + 1) α (t - s)
          (fun j ↦ schellingCenteredDrift V T j (schellingCenteredDiscreteSol V T α β u₀ s))
          x := by
  simpa only [discreteTorusDampedSemigroup_def] using
    schellingCenteredDiscreteSol_eq_damped_duhamel hV T hα β u₀ ht (torusFloor N x)

/-- Uniform `O(‖∇u₀‖_∞ + √τ / N)` bound between the multilinearly interpolated discrete density
solution `torusMultilinearInterp (schellingDiscreteSol ... t) x` and its `torusFloor` step profile
on `[0, τ] × 𝕋^d`. -/
theorem abs_torusMultilinearInterp_schellingDiscreteSol_sub_torusFloor_le {d N : ℕ} [NeZero N]
    {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty) (T : ℝ) {α β τ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    {u₀ : (Fin d → ZMod N) → ℝ} (hu₀ : ∀ i, u₀ i ∈ Icc 0 1) {t : ℝ} (ht : t ∈ Icc 0 τ)
    (x : UnitAddTorus (Fin d)) :
    |torusMultilinearInterp (schellingDiscreteSol V T α β u₀ t) x -
        schellingDiscreteSol V T α β u₀ t (torusFloor N x)| ≤
      (d : ℝ) * (discreteGradSup u₀ + 4 * (β + 1) * Real.sqrt τ / ((N : ℝ) * Real.sqrt α)) := by
  refine (abs_torusMultilinearInterp_sub_torusFloor_le _ x).trans ?_
  refine mul_le_mul_of_nonneg_left ((discreteGradSup_schellingDiscreteSol_le hV T hα hβ hu₀
    ht.1).trans ?_) (Nat.cast_nonneg d)
  gcongr; exact ht.2

/-- Uniform `O(‖∇u₀‖_∞ + √τ / N)` bound between the multilinearly interpolated centered discrete
solution `torusMultilinearInterp (schellingCenteredDiscreteSol ... t) x` and its `torusFloor` step
profile on `[0, τ] × 𝕋^d`. -/
theorem abs_torusMultilinearInterp_schellingCenteredDiscreteSol_sub_torusFloor_le {d N : ℕ}
    [NeZero N] {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty) (T : ℝ) {α β τ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) {u₀ : (Fin d → ZMod N) → ℝ} (hu₀ : ∀ i, u₀ i ∈ Icc 0 1)
    {t : ℝ} (ht : t ∈ Icc 0 τ) (x : UnitAddTorus (Fin d)) :
    |torusMultilinearInterp (schellingCenteredDiscreteSol V T α β u₀ t) x -
        schellingCenteredDiscreteSol V T α β u₀ t (torusFloor N x)| ≤
      2 * (d : ℝ) *
        (discreteGradSup u₀ + 4 * (β + 1) * Real.sqrt τ / ((N : ℝ) * Real.sqrt α)) := by
  have haff : torusMultilinearInterp (schellingCenteredDiscreteSol V T α β u₀ t) x -
      schellingCenteredDiscreteSol V T α β u₀ t (torusFloor N x) =
      2 * (torusMultilinearInterp (schellingDiscreteSol V T α β u₀ t) x -
        schellingDiscreteSol V T α β u₀ t (torusFloor N x)) := by
    have heq : schellingCenteredDiscreteSol V T α β u₀ t =
        fun i ↦ 2 * schellingDiscreteSol V T α β u₀ t i + (-1) := by
      ext i; rw [schellingCenteredDiscreteSol_def]; ring
    rw [heq, torusMultilinearInterp_affine 2 (-1) _ x]; ring
  rw [haff, abs_mul, abs_of_pos two_pos, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (abs_torusMultilinearInterp_schellingDiscreteSol_sub_torusFloor_le hV T hα hβ hu₀ ht x)
    zero_le_two

/-- Time continuity of the centered discrete drift `s ↦ H(j, v^N(s))` along
`schellingCenteredDiscreteSol`. -/
theorem continuous_schellingCenteredDrift_sol {d N : ℕ} [NeZero N]
    {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty) (T α β : ℝ) (u₀ : (Fin d → ZMod N) → ℝ)
    (j : Fin d → ZMod N) :
    Continuous (fun s : ℝ ↦
      schellingCenteredDrift V T j (schellingCenteredDiscreteSol V T α β u₀ s)) := by
  have hv_full : Continuous (schellingCenteredDiscreteSol V T α β u₀) :=
    continuous_pi fun k ↦ continuous_schellingCenteredDiscreteSol hV T α β u₀ k
  have hG : Continuous (fun w : (Fin d → ZMod N) → ℝ ↦
      schellingDrift V T j (fun k ↦ (w k + 1) / 2)) :=
    (continuous_apply j).comp ((lipschitzWith_schellingDrift hV T).continuous.comp
      (continuous_pi fun k ↦ ((continuous_apply k).add continuous_const).div_const 2))
  exact ((continuous_const.mul hG).add (continuous_apply j)).comp hv_full

/-- Joint measurability on `ℝ × UnitAddTorus (Fin d)` of the quantized discrete forcing
`(s, y) ↦ H(⌊N y⌋, v^N(s))`. -/
theorem measurable_schellingCenteredDrift_torusFloor {d N : ℕ} [NeZero N]
    {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty) (T α β : ℝ) (u₀ : (Fin d → ZMod N) → ℝ) :
    Measurable (Function.uncurry fun (s : ℝ) (y : UnitAddTorus (Fin d)) ↦
      schellingCenteredDrift V T (torusFloor N y)
        (schellingCenteredDiscreteSol V T α β u₀ s)) := by
  have heq : (Function.uncurry fun (s : ℝ) (y : UnitAddTorus (Fin d)) ↦
        schellingCenteredDrift V T (torusFloor N y)
          (schellingCenteredDiscreteSol V T α β u₀ s)) =
      fun p : ℝ × UnitAddTorus (Fin d) ↦ ∑ j : Fin d → ZMod N,
        (if torusFloor N p.2 = j then (1 : ℝ) else 0) *
          schellingCenteredDrift V T j (schellingCenteredDiscreteSol V T α β u₀ p.1) := by
    ext ⟨s, y⟩; simp [Function.uncurry]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    (Measurable.ite ((measurableSet_singleton j).preimage
      ((measurable_torusFloor N).comp measurable_snd)) measurable_const measurable_const).mul
      ((continuous_schellingCenteredDrift_sol hV T α β u₀ j).comp continuous_fst).measurable

/-- Joint measurability on `ℝ × UnitAddTorus (Fin d)` of the multilinearly interpolated discrete
forcing `(s, y) ↦ torusMultilinearInterp (fun j ↦ H(j, v^N(s))) y`. -/
theorem measurable_torusMultilinearInterp_schellingCenteredDrift {d N : ℕ} [NeZero N]
    {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty) (T α β : ℝ) (u₀ : (Fin d → ZMod N) → ℝ) :
    Measurable (Function.uncurry fun (s : ℝ) (y : UnitAddTorus (Fin d)) ↦
      torusMultilinearInterp (fun j ↦ schellingCenteredDrift V T j
        (schellingCenteredDiscreteSol V T α β u₀ s)) y) := by
  refine Continuous.measurable ?_
  have hc1 (j : Fin d → ZMod N) (k : Fin d) :
      Continuous (fun p : ℝ × UnitAddTorus (Fin d) ↦ circleHatWeight N (j k) (p.2 k)) :=
    (continuous_circleHatWeight N (j k)).comp ((continuous_apply k).comp continuous_snd)
  have hc2 (j : Fin d → ZMod N) :
      Continuous (fun p : ℝ × UnitAddTorus (Fin d) ↦
        schellingCenteredDrift V T j (schellingCenteredDiscreteSol V T α β u₀ p.1)) :=
    (continuous_schellingCenteredDrift_sol hV T α β u₀ j).comp continuous_fst
  have heq : (Function.uncurry fun (s : ℝ) (y : UnitAddTorus (Fin d)) ↦
        torusMultilinearInterp (fun j ↦ schellingCenteredDrift V T j
          (schellingCenteredDiscreteSol V T α β u₀ s)) y) =
      fun p : ℝ × UnitAddTorus (Fin d) ↦ ∑ j : Fin d → ZMod N,
        (∏ k : Fin d, circleHatWeight N (j k) (p.2 k)) *
          schellingCenteredDrift V T j (schellingCenteredDiscreteSol V T α β u₀ p.1) := by
    ext ⟨s, y⟩; simp [Function.uncurry, torusMultilinearInterp_def]
  rw [heq]; fun_prop

end DiscreteSemigroupAndMild

/-! ### 3. Centered Drift Monotonicity, Radius Scaling, and Parabolic Oscillation -/

section DriftMonotonicityAndOscillation

private lemma tendsto_pnat_val_atTop : Tendsto (fun N : ℕ+ ↦ (N : ℕ)) atTop atTop :=
  Filter.tendsto_atTop.mpr fun b ↦
    eventually_atTop.mpr ⟨⟨b + 1, Nat.succ_pos b⟩, fun _ hN ↦ Nat.le_of_succ_le hN⟩

/-- On constant centered profiles `v ≡ c ∈ [-1, 1]`, the centered discrete drift
`schellingCenteredDrift V T i (fun _ ↦ c)` equals `schellingH V.card T c`. -/
theorem schellingCenteredDrift_const {d N : ℕ} {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty)
    (T : ℝ) (i : Fin d → ZMod N) {c : ℝ} (hc : c ∈ Icc (-1) 1) :
    schellingCenteredDrift V T i (fun _ ↦ c) = schellingH V.card T c := by
  rw [schellingCenteredDrift_def,
    schellingDrift_const hV T i (⟨by linarith [hc.1], by linarith [hc.2]⟩ : (c + 1) / 2 ∈ Icc 0 1),
    schellingH_eq_two_mul_schellingG_add V.card T hc]

/-- **Full coordinate monotonicity of the centered discrete drift `H(i, ·)` on `[-1, 1]`**:
if `v₁ i, v₂ i ∈ [-1, 1]`, `v₁ i ≤ v₂ i`, and `v₁ (i + j) ≤ v₂ (i + j)` for all `j ∈ V`, then
`schellingCenteredDrift V T i v₁ ≤ schellingCenteredDrift V T i v₂` (since `c_i^+ + c_i^- ≤ 1`
gives nonnegative derivative `1 - c_i^+ - c_i^- ≥ 0` in `v_i` as well as in `v_{i + j}`). -/
theorem schellingCenteredDrift_mono {d N : ℕ} [NeZero N] {V : Finset (Fin d → ZMod N)}
    (hV : V.Nonempty) (T : ℝ) (i : Fin d → ZMod N) {v₁ v₂ : (Fin d → ZMod N) → ℝ}
    (hv₁ : v₁ i ∈ Icc (-1) 1) (hv₂ : v₂ i ∈ Icc (-1) 1) (h0 : v₁ i ≤ v₂ i)
    (hV_le : ∀ j ∈ V, v₁ (i + j) ≤ v₂ (i + j)) :
    schellingCenteredDrift V T i v₁ ≤ schellingCenteredDrift V T i v₂ := by
  let u₁ : (Fin d → ZMod N) → ℝ := fun k ↦ (v₁ k + 1) / 2
  let u₂ : (Fin d → ZMod N) → ℝ := fun k ↦ (v₂ k + 1) / 2
  let S : Finset (Fin d → ZMod N) := V.image (fun j ↦ i + j)
  let uMid : (Fin d → ZMod N) → ℝ := fun k ↦ if k ∈ S then u₂ k else u₁ k
  have hp_le : (fun k ↦ Set.projIcc 0 1 zero_le_one (u₁ k)) ≤
      fun k ↦ Set.projIcc 0 1 zero_le_one (uMid k) := fun k ↦ by
    dsimp only [uMid]; split_ifs with hk
    · rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      exact Set.monotone_projIcc zero_le_one (by dsimp [u₁, u₂]; linarith [hV_le j hj])
    · exact le_rfl
  have hcp_mid : cPlusProfile V T i u₂ = cPlusProfile V T i uMid := by
    have hb := abs_cPlusProfile_sub_le V T i u₂ uMid
    have hsum0 : ∑ j ∈ V, |u₂ (i + j) - uMid (i + j)| = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [uMid, S, hj]
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (hb.trans_eq hsum0))
  have hcm_mid : cMinusProfile V T i u₂ = cMinusProfile V T i uMid := by
    have hb := abs_cMinusProfile_sub_le V T i u₂ uMid
    have hsum0 : ∑ j ∈ V, |u₂ (i + j) - uMid (i + j)| = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [uMid, S, hj]
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (hb.trans_eq hsum0))
  have hcp_le : cPlusProfile V T i u₁ ≤ cPlusProfile V T i u₂ := by
    rw [hcp_mid, cPlusProfile_def, cPlusProfile_def, bernoulliProdProfile_def,
      bernoulliProdProfile_def]
    exact integral_bernoulliProdMeasure_mono hp_le (cPlusConfig_mono V T i)
      ((hasCylinderSupport_cPlusConfig V T i).integrable _)
      ((hasCylinderSupport_cPlusConfig V T i).integrable _)
  have hcm_le : cMinusProfile V T i u₂ ≤ cMinusProfile V T i u₁ := by
    rw [hcm_mid, cMinusProfile_def, cMinusProfile_def, bernoulliProdProfile_def,
      bernoulliProdProfile_def]
    exact integral_bernoulliProdMeasure_anti hp_le (cMinusConfig_anti V T i)
      ((hasCylinderSupport_cMinusConfig V T i).integrable _)
      ((hasCylinderSupport_cMinusConfig V T i).integrable _)
  have hu₁_i : u₁ i ∈ Icc 0 1 := ⟨by dsimp [u₁]; linarith [hv₁.1], by dsimp [u₁]; linarith [hv₁.2]⟩
  have hu₂_i : u₂ i ∈ Icc 0 1 := ⟨by dsimp [u₂]; linarith [hv₂.1], by dsimp [u₂]; linarith [hv₂.2]⟩
  rw [schellingCenteredDrift_def, schellingCenteredDrift_def,
    schellingDrift_eq_of_mem_Icc V T i hu₁_i, schellingDrift_eq_of_mem_Icc V T i hu₂_i]
  have hsum1 : cPlusProfile V T i u₁ + cMinusProfile V T i u₁ ≤ 1 :=
    cPlusProfile_add_cMinusProfile_le_one hV T i u₁
  dsimp only [u₁, u₂]
  nlinarith [hv₂.1, hv₂.2]

/-- **Monotonicity of the scalar centered nonlinearity `schellingH K T` on `ℝ`** for every
`K : ℕ` and `T : ℝ`. -/
theorem schellingH_mono (K : ℕ) (T : ℝ) : Monotone (schellingH K T) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · intro x y hxy
    have h0 (r : ℝ) : binomCdf 0 r (schellingKappa 0 T) = 0 := by
      rw [binomCdf_def]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_le := (Finset.mem_filter.mp hk).2
      have hk_lt := two_mul_schellingKappa_lt 0 T
      omega
    simp only [schellingH_def, schellingRDeriv_def, schellingG_def, h0, mul_zero, sub_self,
      neg_zero, zero_add]
    split_ifs <;> linarith
  · have : NeZero K := ⟨hK.ne'⟩
    let V : Finset (Fin 1 → ZMod K) := Finset.univ
    have hV : V.Nonempty := ⟨0, Finset.mem_univ 0⟩
    have hcard : V.card = K := by simp [V]
    have hclamp (q : ℝ) : schellingH K T q = schellingH K T (max (-1) (min 1 q)) := by
      rcases lt_or_ge q (-1) with h1 | h1
      · rw [min_eq_right (by linarith), max_eq_left h1.le, schellingH_def,
          ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          schellingH_eq_two_mul_schellingG_add K T ⟨le_rfl, by norm_num⟩]
        simp [schellingG_zero hK T]
      · rcases le_or_gt q 1 with h2 | h2
        · rw [min_eq_right h2, max_eq_right h1]
        · rw [min_eq_left h2.le, max_eq_right (by norm_num), schellingH_def,
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (by linarith)),
            ite_eq_right_iff.mpr fun h ↦ absurd h2 (not_lt.mpr h),
            schellingH_eq_two_mul_schellingG_add K T ⟨by norm_num, le_rfl⟩]
          norm_num [schellingG_one hK T]
    intro x y hxy
    rw [hclamp x, hclamp y, ← hcard]
    set cx : ℝ := max (-1) (min 1 x)
    set cy : ℝ := max (-1) (min 1 y)
    have hcx : cx ∈ Icc (-1) 1 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hcy : cy ∈ Icc (-1) 1 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hcxy : cx ≤ cy := max_le_max_left (-1) (min_le_min_left 1 hxy)
    rw [← schellingCenteredDrift_const hV T 0 hcx, ← schellingCenteredDrift_const hV T 0 hcy]
    exact schellingCenteredDrift_mono hV T 0 hcx hcy hcxy fun _ _ ↦ hcxy

/-- Every offset `j ∈ V` embeds into `UnitAddTorus (Fin d)` within distance
`torusBoxRadius V / N` of `0`. -/
theorem dist_torusEmbed_zero_le_torusBoxRadius {d N : ℕ} [NeZero N]
    {V : Finset (Fin d → ZMod N)} {j : Fin d → ZMod N} (hj : j ∈ V) :
    dist (torusEmbed j) 0 ≤ (torusBoxRadius V : ℝ) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [dist_pi_le_iff (by positivity)]
  intro k
  rw [torusEmbed_apply, Pi.zero_apply, dist_zero_right]
  set m : ℤ := (j k).valMinAbs
  have hm : (m : ZMod N) = j k := ZMod.coe_valMinAbs (j k)
  rw [← hm, ZMod.toAddCircle_intCast, UnitAddCircle.norm_eq]
  have h0_le : |(m : ℝ) / (N : ℝ) - (round ((m : ℝ) / (N : ℝ)) : ℝ)| ≤ |(m : ℝ) / (N : ℝ)| := by
    simpa using round_le ((m : ℝ) / (N : ℝ)) 0
  refine h0_le.trans ?_
  have h1 : |(m : ℝ)| = (m.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [abs_div, abs_of_pos hN_pos, h1]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast natAbs_valMinAbs_le_torusBoxRadius hj k) hN_pos.le

/-- Under `IsLogBoundedRadius δ V`, the rescaled neighborhood box radius `torusBoxRadius (V N) / N`
converges to `0` as `N → ∞` in every dimension `d : ℕ`. -/
theorem tendsto_torusBoxRadius_div_of_isLogBoundedRadius {d : ℕ} {δ : ℝ}
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)} (hV : IsLogBoundedRadius δ V) :
    Tendsto (fun N : ℕ+ ↦ (torusBoxRadius (V N) : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have hδ : 0 < δ := hV.1
  have hinv_sqrt : Tendsto (fun N : ℕ+ ↦ 2 * δ * (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) := by
    have htop : Tendsto (fun N : ℕ+ ↦ (N : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp tendsto_pnat_val_atTop
    simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp htop)).const_mul (2 * δ)
  refine squeeze_zero (fun N ↦ by positivity) (fun N ↦ ?_) hinv_sqrt
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr N.pos
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr N.pos)
  have hrpow_le : Real.log (N : ℝ) ^ (1 / (d : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [hlog_nn]
    · have h1d_nn : 0 ≤ 1 / (d : ℝ) := by positivity
      have h1d_le : 1 / (d : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (Nat.one_le_cast.mpr hd) (Nat.cast_nonneg d)
      rcases le_or_gt (Real.log (N : ℝ)) 1 with hle1 | hgt1
      · linarith [Real.rpow_le_one hlog_nn hle1 h1d_nn]
      · linarith [(Real.rpow_le_rpow_of_exponent_le hgt1.le h1d_le).trans_eq (Real.rpow_one _)]
  have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hlog_sqrt : 1 + Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
    have hmul : Real.log (N : ℝ) = 2 * Real.log (Real.sqrt (N : ℝ)) := by
      conv_lhs => rw [← Real.mul_self_sqrt hN_pos.le, Real.log_mul hsq_pos.ne' hsq_pos.ne']
      ring
    linarith [Real.log_le_sub_one_of_pos hsq_pos]
  have hinv_mul : (Real.sqrt (N : ℝ))⁻¹ * (N : ℝ) = Real.sqrt (N : ℝ) := by
    rw [inv_mul_eq_iff_eq_mul₀ hsq_pos.ne', Real.mul_self_sqrt hN_pos.le]
  calc (torusBoxRadius (V N) : ℝ) / (N : ℝ)
      ≤ δ * Real.log (N : ℝ) ^ (1 / (d : ℝ)) / (N : ℝ) :=
        div_le_div_of_nonneg_right (hV.2 N) hN_pos.le
    _ ≤ δ * (2 * Real.sqrt (N : ℝ)) / (N : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hrpow_le.trans hlog_sqrt) hδ.le) hN_pos.le
    _ = 2 * δ * (Real.sqrt (N : ℝ))⁻¹ := by
        rw [div_eq_iff hN_pos.ne', mul_assoc, hinv_mul]; ring

/-- Under `HasUniformDiscreteGradBound C₀ u₀`, `discreteGradSup (u₀ N) → 0`. -/
theorem HasUniformDiscreteGradBound.tendsto_discreteGradSup {d : ℕ} {C₀ : ℝ}
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} (hu₀ : HasUniformDiscreteGradBound C₀ u₀) :
    Tendsto (fun N : ℕ+ ↦ discreteGradSup (u₀ N)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ+ ↦ C₀ / (N : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ+ ↦ ((N : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp tendsto_pnat_val_atTop)
    exact (by simpa using hinv.const_mul C₀ :
      Tendsto (fun N : ℕ+ ↦ C₀ * (N : ℝ)⁻¹) atTop (𝓝 0)).congr fun _ ↦ by ring
  exact squeeze_zero (fun N ↦ discreteGradSup_nonneg (u₀ N)) hu₀.2 h1

/-- Sampling any continuous torus profile `u₀Lim` on `torusEmbed` satisfies
`TendstoDiscreteInit`. -/
theorem tendstoDiscreteInit_torusEmbed_of_continuous {d : ℕ} {u₀Lim : UnitAddTorus (Fin d) → ℝ}
    (hu₀ : Continuous u₀Lim) :
    TendstoDiscreteInit (fun (N : ℕ+) (i : Fin d → ZMod N) ↦ u₀Lim (torusEmbed i)) u₀Lim := by
  refine tendstoDiscreteInit_iff.mpr ⟨hu₀, Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hu₀) (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  refine eventually_atTop.mpr ⟨⟨max (N₀ + 1) 2, by omega⟩, fun N hN x ↦ ?_⟩
  have hN1 : (N : ℕ) ≠ 1 := by have : 2 ≤ (N : ℕ) := (le_max_right (N₀ + 1) 2).trans hN; omega
  have hinv_lt : 1 / (N : ℝ) < δ := (one_div_lt (Nat.cast_pos.mpr N.pos) hδ).mpr
    (hN₀.trans_le (by exact_mod_cast Nat.le_of_succ_le ((le_max_left (N₀ + 1) 2).trans hN)))
  rw [Real.dist_eq, abs_sub_comm]
  have hdecomp : torusMultilinearInterp (fun j : Fin d → ZMod N ↦ u₀Lim (torusEmbed j)) x -
      u₀Lim x = ∑ j : Fin d → ZMod N,
        (∏ k : Fin d, circleHatWeight N (j k) (x k)) * (u₀Lim (torusEmbed j) - u₀Lim x) := by
    have h1 := torusMultilinearInterp_const (d := d) (N := N) (u₀Lim x) x
    conv_lhs => rw [← h1]
    simp_rw [torusMultilinearInterp_def]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdecomp]
  have hterm (j : Fin d → ZMod N) :
      |(∏ k : Fin d, circleHatWeight N (j k) (x k)) * (u₀Lim (torusEmbed j) - u₀Lim x)| ≤
        (∏ k : Fin d, circleHatWeight N (j k) (x k)) * (ε / 2) := by
    rw [abs_mul, abs_of_nonneg (prod_circleHatWeight_nonneg j x)]
    by_cases hw : (∏ k : Fin d, circleHatWeight N (j k) (x k)) = 0
    · simp [hw]
    · refine mul_le_mul_of_nonneg_left ?_ (prod_circleHatWeight_nonneg j x)
      have hdz : dist (torusEmbed j) x ≤ 1 / (N : ℝ) := by
        refine (dist_pi_le_iff (by positivity)).mpr fun k ↦ ?_
        have hk_ne : circleHatWeight N 0 (x k - ZMod.toAddCircle (j k)) ≠ 0 := by
          rw [← circleHatWeight_sub_toAddCircle]
          exact fun hk0 ↦ hw (Finset.prod_eq_zero (Finset.mem_univ k) hk0)
        simpa [torusEmbed_apply, dist_eq_norm, norm_sub_rev] using
          dist_zero_le_of_circleHatWeight_zero_ne_zero hN1 hk_ne
      have hlt : |u₀Lim (torusEmbed j) - u₀Lim x| < ε / 2 := by
        simpa [Real.dist_eq] using hδ_spec (hdz.trans_lt hinv_lt)
      exact hlt.le
  have hle : |∑ j : Fin d → ZMod N,
        (∏ k : Fin d, circleHatWeight N (j k) (x k)) * (u₀Lim (torusEmbed j) - u₀Lim x)| ≤
      ε / 2 := by
    calc |∑ j : Fin d → ZMod N,
            (∏ k : Fin d, circleHatWeight N (j k) (x k)) * (u₀Lim (torusEmbed j) - u₀Lim x)|
        ≤ ∑ j : Fin d → ZMod N, (∏ k : Fin d, circleHatWeight N (j k) (x k)) * (ε / 2) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm j)
      _ = torusMultilinearInterp (fun _ : Fin d → ZMod N ↦ ε / 2) x := by
          rw [torusMultilinearInterp_def]
      _ = ε / 2 := torusMultilinearInterp_const (ε / 2) x
  linarith

/-- **Positive-time parabolic discrete gradient smoothing** for `schellingDiscreteSol`: for any
`0 < t`, `0 < α`, `0 ≤ β`, nonempty `V`, and `u₀ i ∈ [0, 1]`,
`discreteGradSup (u^N(t)) ≤ (2 / √(α t) + 4 (β + 1) √t / √α) / N` without any initial-gradient
assumption on `u₀`. -/
theorem discreteGradSup_schellingDiscreteSol_le_of_pos {d N : ℕ} [NeZero N]
    {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty) (T : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    {u₀ : (Fin d → ZMod N) → ℝ} (hu₀ : ∀ i, u₀ i ∈ Icc 0 1) {t : ℝ} (ht : 0 < t) :
    discreteGradSup (schellingDiscreteSol V T α β u₀ t) ≤
      (2 / Real.sqrt (α * t) + 4 * (β + 1) * Real.sqrt t / Real.sqrt α) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [discreteGradSup_le_iff (by positivity)]
  intro i k
  have hstep {s M : ℝ} (hs : 0 < s) (hM : 0 ≤ M) {g : (Fin d → ZMod N) → ℝ}
      (hg : ∀ j, |g j| ≤ M) :
      |(∑ j : Fin d → ZMod N, discreteTorusHeatKernel d N α s (i + Pi.single k 1) j * g j) -
          (∑ j : Fin d → ZMod N, discreteTorusHeatKernel d N α s i j * g j)| ≤
        2 * M / ((N : ℝ) * Real.sqrt (α * s)) := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ j : Fin d → ZMod N,
          (discreteTorusHeatKernel d N α s (i + Pi.single k 1) j * g j -
            discreteTorusHeatKernel d N α s i j * g j)|
        ≤ ∑ j : Fin d → ZMod N,
            |discreteTorusHeatKernel d N α s (i + Pi.single k 1) j -
              discreteTorusHeatKernel d N α s i j| * M := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [← sub_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (hg j) (abs_nonneg _)
      _ = (∑ j : Fin d → ZMod N, |discreteTorusHeatKernel d N α s (i + Pi.single k 1) j -
            discreteTorusHeatKernel d N α s i j|) * M := by rw [← Finset.sum_mul]
      _ ≤ (2 / ((N : ℝ) * Real.sqrt (α * s))) * M :=
          mul_le_mul_of_nonneg_right (sum_abs_discreteTorusHeatKernel_sub_step_le hα hs k i) hM
      _ = 2 * M / ((N : ℝ) * Real.sqrt (α * s)) := by ring
  let u := schellingDiscreteSol V T α β u₀
  let F : ℝ → (Fin d → ZMod N) → ℝ := fun s j ↦ β * (1 - 2 * u s j) + schellingDrift V T j (u s)
  have hF_bd : ∀ s ∈ Icc 0 t, ∀ j, |F s j| ≤ β + 1 := fun s hs j ↦ by
    have hu_m := schellingDiscreteSol_mem_Icc_zero_one hV T hα.le hβ hu₀ hs.1 j
    have h1 : |β * (1 - 2 * u s j)| ≤ β := by
      rw [abs_mul, abs_of_nonneg hβ]
      exact mul_le_of_le_one_right hβ (abs_le.mpr ⟨by linarith [hu_m.2], by linarith [hu_m.1]⟩)
    have h2 : |schellingDrift V T j (u s)| ≤ 1 := by
      rw [schellingDrift_eq_of_mem_Icc V T j hu_m, abs_le]
      have hcp := cPlusProfile_nonneg V T j (u s)
      have hcm := cMinusProfile_nonneg V T j (u s)
      have hcs := cPlusProfile_add_cMinusProfile_le_one hV T j (u s)
      constructor <;> nlinarith [hu_m.1, hu_m.2]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hinit_diff :
      |(∑ j : Fin d → ZMod N, discreteTorusHeatKernel d N α t (i + Pi.single k 1) j * u₀ j) -
        (∑ j : Fin d → ZMod N, discreteTorusHeatKernel d N α t i j * u₀ j)| ≤
        (2 / Real.sqrt (α * t)) / (N : ℝ) :=
    (hstep ht zero_le_one fun j ↦ abs_le.mpr ⟨by linarith [(hu₀ j).1], (hu₀ j).2⟩).trans_eq
      (by ring)
  have hu_cont := continuous_schellingDiscreteSol hV T α β u₀
  have hF_cont (j : Fin d → ZMod N) : Continuous (fun s ↦ F s j) :=
    (continuous_const.mul (continuous_const.sub (continuous_const.mul
      ((continuous_apply j).comp hu_cont)))).add
      ((continuous_apply j).comp ((lipschitzWith_schellingDrift hV T).continuous.comp hu_cont))
  have hker_cont (z j : Fin d → ZMod N) :
      ContinuousOn (fun s ↦ discreteTorusHeatKernel d N α (t - s) z j * F s j) (Icc 0 t) :=
    ((continuousOn_discreteTorusHeatKernel_Ici hα z j).comp
      ((continuous_const.sub continuous_id).continuousOn (s := Icc 0 t))
      fun _ hs ↦ sub_nonneg.mpr hs.2).mul (hF_cont j).continuousOn
  have hI1 := (continuousOn_finsetSum Finset.univ fun j _ ↦
    hker_cont (i + Pi.single k 1) j).intervalIntegrable_of_Icc (μ := volume) ht.le
  have hI0 := (continuousOn_finsetSum Finset.univ fun j _ ↦
    hker_cont i j).intervalIntegrable_of_Icc (μ := volume) ht.le
  have hint_diff :
      |(∫ s in (0 : ℝ)..t, ∑ j, discreteTorusHeatKernel d N α (t - s) (i + Pi.single k 1) j *
          F s j) -
        (∫ s in (0 : ℝ)..t, ∑ j, discreteTorusHeatKernel d N α (t - s) i j * F s j)| ≤
        (4 * (β + 1) * Real.sqrt t / Real.sqrt α) / (N : ℝ) := by
    rw [← intervalIntegral.integral_sub hI1 hI0, ← Real.norm_eq_abs]
    let C : ℝ := 2 * (β + 1) / ((N : ℝ) * Real.sqrt α)
    have hdom : IntervalIntegrable (fun s : ℝ ↦ C * (t - s) ^ (-(1 / 2 : ℝ))) volume 0 t := by
      have hr : IntervalIntegrable (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ))) volume 0 t :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      exact ((by simpa using (hr.comp_sub_left t).symm :
        IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ))) volume 0 t)).const_mul C
    have hmono : (∫ s in (0 : ℝ)..t,
          ‖(∑ j, discreteTorusHeatKernel d N α (t - s) (i + Pi.single k 1) j * F s j) -
            (∑ j, discreteTorusHeatKernel d N α (t - s) i j * F s j)‖) ≤
        ∫ s in (0 : ℝ)..t, C * (t - s) ^ (-(1 / 2 : ℝ)) := by
      refine intervalIntegral.integral_mono_ae_restrict ht.le (hI1.sub hI0).norm hdom ?_
      have hIco : ∀ᵐ s ∂volume.restrict (Icc 0 t), s ∈ Ico 0 t := by
        rw [← Measure.restrict_congr_set Ico_ae_eq_Icc]; exact ae_restrict_mem measurableSet_Ico
      filter_upwards [hIco] with s hs
      have hts : 0 < t - s := sub_pos.mpr hs.2
      rw [Real.norm_eq_abs]
      refine (hstep hts (by positivity) (hF_bd s ⟨hs.1, hs.2.le⟩)).trans_eq ?_
      rw [Real.sqrt_mul hα.le, Real.sqrt_eq_rpow (t - s), Real.rpow_neg hts.le]
      dsimp only [C]
      field_simp [hN_pos.ne', (Real.sqrt_pos.mpr hα).ne',
        (Real.rpow_pos_of_pos hts (1 / 2 : ℝ)).ne']
    have heval : (∫ s in (0 : ℝ)..t, C * (t - s) ^ (-(1 / 2 : ℝ))) =
        (4 * (β + 1) * Real.sqrt t / Real.sqrt α) / (N : ℝ) := by
      have hsub := intervalIntegral.integral_comp_sub_left (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ)))
        (a := (0 : ℝ)) (b := t) t
      rw [sub_zero, sub_self, integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num),
        sub_zero, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hsub
      rw [intervalIntegral.integral_const_mul, hsub]; dsimp only [C]; ring
    exact (intervalIntegral.norm_integral_le_abs_integral_norm.trans
      (by rw [abs_of_nonneg (intervalIntegral.integral_nonneg ht.le fun _ _ ↦ norm_nonneg _)]
          exact hmono)).trans_eq heval
  rw [schellingDiscreteSol_eq_duhamel hV T hα β u₀ ht.le (i + Pi.single k 1),
    schellingDiscreteSol_eq_duhamel hV T hα β u₀ ht.le i, add_div]
  have hrew :
      ((∑ j, discreteTorusHeatKernel d N α t (i + Pi.single k 1) j * u₀ j) +
        ∫ s in (0 : ℝ)..t, ∑ j,
          discreteTorusHeatKernel d N α (t - s) (i + Pi.single k 1) j * F s j) -
      ((∑ j, discreteTorusHeatKernel d N α t i j * u₀ j) +
        ∫ s in (0 : ℝ)..t, ∑ j, discreteTorusHeatKernel d N α (t - s) i j * F s j) =
      ((∑ j, discreteTorusHeatKernel d N α t (i + Pi.single k 1) j * u₀ j) -
        ∑ j, discreteTorusHeatKernel d N α t i j * u₀ j) +
      ((∫ s in (0 : ℝ)..t, ∑ j,
          discreteTorusHeatKernel d N α (t - s) (i + Pi.single k 1) j * F s j) -
        ∫ s in (0 : ℝ)..t, ∑ j, discreteTorusHeatKernel d N α (t - s) i j * F s j) := by ring
  change |((∑ j, discreteTorusHeatKernel d N α t (i + Pi.single k 1) j * u₀ j) + _) -
    ((∑ j, discreteTorusHeatKernel d N α t i j * u₀ j) + _)| ≤ _
  rw [hrew]
  exact (abs_add_le _ _).trans (add_le_add hinit_diff hint_diff)

/-- Discrete oscillation over any offset `j ∈ V` bounded by
`d * torusBoxRadius V * discreteGradSup`. -/
theorem abs_add_sub_le_torusBoxRadius_mul_discreteGradSup {d N : ℕ} [NeZero N]
    {V : Finset (Fin d → ZMod N)} (f : (Fin d → ZMod N) → ℝ) (i : Fin d → ZMod N)
    {j : Fin d → ZMod N} (hj : j ∈ V) :
    |f (i + j) - f i| ≤ (d : ℝ) * (torusBoxRadius V : ℝ) * discreteGradSup f := by
  let e (k : Fin d) (z : ZMod N) : Fin d → ZMod N := Pi.single k z
  have hnat (n : ℕ) (x : Fin d → ZMod N) (k : Fin d) :
      |f (x + e k (n : ZMod N)) - f x| ≤ (n : ℝ) * discreteGradSup f := by
    induction n with
    | zero => simp [e]
    | succ n ih =>
      have hsingle : e k ((n + 1 : ℕ) : ZMod N) = e k (n : ZMod N) + e k 1 := by
        dsimp [e]; push_cast; rw [Pi.single_add]
      rw [hsingle, ← add_assoc]
      have h1 : |f (x + e k (n : ZMod N) + e k 1) - f (x + e k (n : ZMod N))| ≤
          discreteGradSup f := abs_sub_le_discreteGradSup f (x + e k (n : ZMod N)) k
      have htri := abs_sub_le (f (x + e k (n : ZMod N) + e k 1)) (f (x + e k (n : ZMod N))) (f x)
      push_cast; linarith
  have hint (m : ℤ) (x : Fin d → ZMod N) (k : Fin d) :
      |f (x + e k (m : ZMod N)) - f x| ≤ (m.natAbs : ℝ) * discreteGradSup f := by
    rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
    · simpa using hnat n x k
    · rw [Int.cast_neg, Int.cast_natCast, show e k (-(n : ZMod N)) = -e k (n : ZMod N) by
        ext l; simp [e, Pi.single_apply]; split_ifs <;> simp, ← sub_eq_add_neg, abs_sub_comm]
      simpa [sub_add_cancel] using hnat n (x - e k (n : ZMod N)) k
  have hsum (S : Finset (Fin d)) :
      |f (i + ∑ k ∈ S, e k (j k)) - f i| ≤
        (S.card : ℝ) * (torusBoxRadius V : ℝ) * discreteGradSup f := by
    induction S using Finset.induction with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
        show i + (e a (j a) + ∑ k ∈ S, e k (j k)) = (i + ∑ k ∈ S, e k (j k)) + e a (j a) by abel]
      have hstep : |f ((i + ∑ k ∈ S, e k (j k)) + e a (j a)) - f (i + ∑ k ∈ S, e k (j k))| ≤
          (torusBoxRadius V : ℝ) * discreteGradSup f := by
        conv_lhs => rw [← ZMod.coe_valMinAbs (j a)]
        refine (hint (j a).valMinAbs _ a).trans ?_
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast natAbs_valMinAbs_le_torusBoxRadius hj a) (discreteGradSup_nonneg f)
      have htri := abs_sub_le (f ((i + ∑ k ∈ S, e k (j k)) + e a (j a)))
        (f (i + ∑ k ∈ S, e k (j k))) (f i)
      push_cast; linarith
  have hj_eq : (∑ k : Fin d, e k (j k)) = j := by
    ext k; simp [e, Finset.sum_apply, Pi.single_apply]
  simpa [hj_eq] using hsum Finset.univ

/-- Positive-time neighborhood oscillation bound for `schellingCenteredDiscreteSol`: for `0 < s`
and `j ∈ V`, `|v^N(s, i + j) - v^N(s, i)|` is controlled by `torusBoxRadius V / N`. -/
theorem abs_schellingCenteredDiscreteSol_add_sub_le_of_pos {d N : ℕ} [NeZero N]
    {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty) (T : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    {u₀ : (Fin d → ZMod N) → ℝ} (hu₀ : ∀ i, u₀ i ∈ Icc 0 1) {s : ℝ} (hs : 0 < s)
    (i : Fin d → ZMod N) {j : Fin d → ZMod N} (hj : j ∈ V) :
    |schellingCenteredDiscreteSol V T α β u₀ s (i + j) -
        schellingCenteredDiscreteSol V T α β u₀ s i| ≤
      2 * (d : ℝ) * (2 / Real.sqrt (α * s) + 4 * (β + 1) * Real.sqrt s / Real.sqrt α) *
        ((torusBoxRadius V : ℝ) / (N : ℝ)) := by
  have hdiff : schellingCenteredDiscreteSol V T α β u₀ s (i + j) -
      schellingCenteredDiscreteSol V T α β u₀ s i =
      2 * (schellingDiscreteSol V T α β u₀ s (i + j) - schellingDiscreteSol V T α β u₀ s i) := by
    rw [schellingCenteredDiscreteSol_def, schellingCenteredDiscreteSol_def]; ring
  rw [hdiff, abs_mul, abs_of_pos two_pos]
  calc 2 * |schellingDiscreteSol V T α β u₀ s (i + j) - schellingDiscreteSol V T α β u₀ s i|
      ≤ 2 * ((d : ℝ) * (torusBoxRadius V : ℝ) *
          discreteGradSup (schellingDiscreteSol V T α β u₀ s)) :=
        mul_le_mul_of_nonneg_left
          (abs_add_sub_le_torusBoxRadius_mul_discreteGradSup _ i hj) zero_le_two
    _ ≤ 2 * ((d : ℝ) * (torusBoxRadius V : ℝ) *
          ((2 / Real.sqrt (α * s) + 4 * (β + 1) * Real.sqrt s / Real.sqrt α) / (N : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (discreteGradSup_schellingDiscreteSol_le_of_pos hV T hα hβ hu₀ hs) (by positivity))
          zero_le_two
    _ = 2 * (d : ℝ) * (2 / Real.sqrt (α * s) + 4 * (β + 1) * Real.sqrt s / Real.sqrt α) *
          ((torusBoxRadius V : ℝ) / (N : ℝ)) := by ring

end DriftMonotonicityAndOscillation

end Papers.arxiv_2302_09866
