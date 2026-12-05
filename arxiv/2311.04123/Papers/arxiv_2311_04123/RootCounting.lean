module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Carlo Morelli, Carmine Giordano, Riccardo Bonalli, Francesco Topputo,
"Characterization of Singular Arcs in Spacecraft Trajectory Optimization",
arXiv:2311.04123 (2023-11-07), https://arxiv.org/abs/2311.04123. Original paper copyright (c)
2023 the author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2311_04123.AlgebraicSurface

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Root Counting for the Algebraic Singular-Arc Surface

Formalization of the root-counting bounds and sharpness witnesses for
the algebraic singular-arc surface $\Psi(e, \theta, \beta) = 0$ on $I_\beta^1 \cup I_\beta^2$
in Morelli, Giordano, Bonalli, and Topputo (`03_strategy.tex`
and `04_results.tex`, `arXiv:2311.04123`).

## Main declarations

* `existsUnique_psiOpp_eq_zero_betaIntervalOne`,
  `existsUnique_psiNeg_eq_zero_betaIntervalOne`,
  `ncard_zeros_psiPos_betaIntervalOne_bounds`: per-branch root counts on $I_\beta^1$.
* `corollary2_branch_count`, `corollary2_branch_count_elliptic`,
  `corollary2_distinct_angle_count`, `corollary2_distinct_angle_count_elliptic`,
  `coupled_distinct_angle_count`, `coupled_distinct_angle_count_elliptic`:
  root-count bounds on $I_\beta^1 \cup I_\beta^2$ (`6 ≤ ... ≤ 10`, and `4 ≤ ... ≤ 8` for
  same-sign branches).
* `circular_branch_and_distinct_count_witness`, `elliptic_ten_distinct_roots_witness`,
  `hyperbolic_two_distinct_roots_witness`: sharpness and attainment witnesses.

## Source correspondence

* `03_strategy.tex`:
  `corollary2_branch_count`, `corollary2_distinct_angle_count`,
  `coupled_distinct_angle_count`, and branch-wise counts.
* `04_results.tex` (Section 4.1):
  `circular_branch_and_distinct_count_witness`, `elliptic_ten_distinct_roots_witness`,
  `hyperbolic_two_distinct_roots_witness`.

## Formalization Notes

- `03_strategy.tex`, Corollary 2 (`\label{corollary2}`, line 264) implicitly requires the
  elliptic bound $0 < 1 + e\cos\theta < 4$, as shown by the hyperbolic witness $e = 4$,
  $\theta = 0$ having only $2$ distinct roots on $I_\beta^1 \cup I_\beta^2$
  (`hyperbolic_two_distinct_roots_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2311_04123

section NormalizedQuotients

private lemma mem_uIoo_bounds {u : ℝ}
    (hu : u ∈ Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3))) :
    u ^ 2 < 1 / 3 ∧ 0 < 1 - 3 * u ^ 2 ∧ 0 < 1 - u ^ 2 := by
  have hsq : u ^ 2 < 1 / 3 := by
    nlinarith [hu.1, hu.2, Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 3 by norm_num)]
  exact ⟨hsq, by linarith, by linarith⟩

private noncomputable def gRatioOne (u : ℝ) : ℝ := u * Real.sqrt (1 - u ^ 2) / (1 - 3 * u ^ 2)
private noncomputable def gRatioTwo (u : ℝ) : ℝ :=
  u * Real.sqrt (1 - u ^ 2) / Real.sqrt (1 - 3 * u ^ 2)
private noncomputable def fOpp (u : ℝ) : ℝ := -2 * gRatioOne u
private noncomputable def fNeg (D u : ℝ) : ℝ := -2 * gRatioOne u - (4 / Real.sqrt D) * gRatioTwo u
private noncomputable def fPos (D u : ℝ) : ℝ := -2 * gRatioOne u + (4 / Real.sqrt D) * gRatioTwo u
private noncomputable def phiNum (D s : ℝ) : ℝ :=
  -2 * (1 + s) + (4 / Real.sqrt D) * (1 - 2 * s + 3 * s ^ 2) * Real.sqrt (1 - 3 * s)

private lemma gRatioOne_neg (u : ℝ) : gRatioOne (-u) = -gRatioOne u := by
  simp only [gRatioOne, neg_sq]; ring
private lemma gRatioTwo_neg (u : ℝ) : gRatioTwo (-u) = -gRatioTwo u := by
  simp only [gRatioTwo, neg_sq]; ring
private lemma fOpp_neg (u : ℝ) : fOpp (-u) = -fOpp u := by simp only [fOpp, gRatioOne_neg]; ring
private lemma fNeg_neg (D u : ℝ) : fNeg D (-u) = -fNeg D u := by
  simp only [fNeg, gRatioOne_neg, gRatioTwo_neg]; ring
private lemma fPos_neg (D u : ℝ) : fPos D (-u) = -fPos D u := by
  simp only [fPos, gRatioOne_neg, gRatioTwo_neg]; ring

private lemma continuousOn_gRatioOne :
    ContinuousOn gRatioOne (Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3))) :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hu ↦ (mem_uIoo_bounds hu).2.1.ne'

private lemma continuousOn_gRatioTwo :
    ContinuousOn gRatioTwo (Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3))) :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hu ↦
    (Real.sqrt_pos.mpr (mem_uIoo_bounds hu).2.1).ne'

private lemma continuousOn_fOpp :
    ContinuousOn fOpp (Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3))) :=
  continuousOn_const.mul continuousOn_gRatioOne

private lemma continuousOn_fNeg (D : ℝ) :
    ContinuousOn (fNeg D) (Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3))) :=
  (continuousOn_const.mul continuousOn_gRatioOne).sub
    (continuousOn_const.mul continuousOn_gRatioTwo)

private lemma continuousOn_fPos (D : ℝ) :
    ContinuousOn (fPos D) (Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3))) :=
  (continuousOn_const.mul continuousOn_gRatioOne).add
    (continuousOn_const.mul continuousOn_gRatioTwo)

private lemma hasDerivAt_num {u : ℝ}
    (hu : u ∈ Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3))) :
    HasDerivAt (fun x : ℝ ↦ x * Real.sqrt (1 - x ^ 2))
      ((1 - 2 * u ^ 2) / Real.sqrt (1 - u ^ 2)) u := by
  have hb := mem_uIoo_bounds hu
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * u) u :=
    ((hasDerivAt_pow 2 u).const_sub (1 : ℝ)).congr_deriv (by ring)
  have hmul := (hasDerivAt_id' u).fun_mul (h1.sqrt hb.2.2.ne')
  have hsq : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt hb.2.2.le
  have hne : Real.sqrt (1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hb.2.2).ne'
  refine hmul.congr_deriv ?_
  field_simp; rw [hsq]; ring

private lemma hasDerivAt_gRatioOne {u : ℝ}
    (hu : u ∈ Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3))) :
    HasDerivAt gRatioOne ((1 + u ^ 2) / (Real.sqrt (1 - u ^ 2) * (1 - 3 * u ^ 2) ^ 2)) u := by
  have hb := mem_uIoo_bounds hu
  have hd : HasDerivAt (fun x : ℝ ↦ 1 - 3 * x ^ 2) (-6 * u) u :=
    (((hasDerivAt_pow 2 u).const_mul 3).const_sub (1 : ℝ)).congr_deriv (by ring)
  have hsq1 : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt hb.2.2.le
  have hne1 : Real.sqrt (1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hb.2.2).ne'
  have hne2 : 1 - 3 * u ^ 2 ≠ 0 := hb.2.1.ne'
  refine ((hasDerivAt_num hu).fun_div hd hb.2.1.ne').congr_deriv ?_
  field_simp; rw [hsq1]; ring

private lemma hasDerivAt_gRatioTwo {u : ℝ}
    (hu : u ∈ Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3))) :
    HasDerivAt gRatioTwo ((1 - 2 * u ^ 2 + 3 * u ^ 4) /
        (Real.sqrt (1 - u ^ 2) * (1 - 3 * u ^ 2) * Real.sqrt (1 - 3 * u ^ 2))) u := by
  have hb := mem_uIoo_bounds hu
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 - 3 * x ^ 2) (-6 * u) u :=
    (((hasDerivAt_pow 2 u).const_mul 3).const_sub (1 : ℝ)).congr_deriv (by ring)
  have hne1 : Real.sqrt (1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hb.2.2).ne'
  have hne2 : Real.sqrt (1 - 3 * u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hb.2.1).ne'
  have hne3 : 1 - 3 * u ^ 2 ≠ 0 := hb.2.1.ne'
  have hsq1 : Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - u ^ 2) = 1 - u ^ 2 :=
    Real.mul_self_sqrt hb.2.2.le
  have hsq2 : Real.sqrt (1 - 3 * u ^ 2) * Real.sqrt (1 - 3 * u ^ 2) = 1 - 3 * u ^ 2 :=
    Real.mul_self_sqrt hb.2.1.le
  refine ((hasDerivAt_num hu).fun_div (hlin.sqrt hb.2.1.ne') hne2).congr_deriv ?_
  rw [div_eq_div_iff (pow_ne_zero 2 hne2) (mul_ne_zero (mul_ne_zero hne1 hne3) hne2)]
  set r1 := Real.sqrt (1 - u ^ 2); set r2 := Real.sqrt (1 - 3 * u ^ 2)
  have hL : ((1 - 2 * u ^ 2) / r1 * r2 - u * r1 * (-6 * u / (2 * r2))) *
      (r1 * (1 - 3 * u ^ 2) * r2) =
      (1 - 2 * u ^ 2) * (1 - 3 * u ^ 2) * (r2 * r2) + 3 * u ^ 2 * (r1 * r1) * (1 - 3 * u ^ 2) := by
    calc ((1 - 2 * u ^ 2) / r1 * r2 - u * r1 * (-6 * u / (2 * r2))) *
          (r1 * (1 - 3 * u ^ 2) * r2)
        = (1 - 2 * u ^ 2) * (r1 / r1) * (1 - 3 * u ^ 2) * (r2 * r2) +
            3 * u ^ 2 * (r1 * r1) * (1 - 3 * u ^ 2) * (r2 / r2) := by ring
      _ = _ := by rw [div_self hne1, div_self hne2]; ring
  rw [hL, show (1 - 2 * u ^ 2 + 3 * u ^ 4) * r2 ^ 2 = (1 - 2 * u ^ 2 + 3 * u ^ 4) * (r2 * r2)
    by ring, hsq1, hsq2]; ring

private lemma hasDerivAt_fPos {D u : ℝ} (_hD : 0 < D)
    (hu : u ∈ Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3))) :
    HasDerivAt (fPos D) (phiNum D (u ^ 2) / (Real.sqrt (1 - u ^ 2) * (1 - 3 * u ^ 2) ^ 2)) u := by
  have hb := mem_uIoo_bounds hu
  have h := ((hasDerivAt_gRatioOne hu).const_mul (-2)).fun_add
    ((hasDerivAt_gRatioTwo hu).const_mul (4 / Real.sqrt D))
  have hsq2 : Real.sqrt (1 - 3 * u ^ 2) * Real.sqrt (1 - 3 * u ^ 2) = 1 - 3 * u ^ 2 :=
    Real.mul_self_sqrt hb.2.1.le
  have hne2 : Real.sqrt (1 - 3 * u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hb.2.1).ne'
  refine h.congr_deriv ?_
  set r1 := Real.sqrt (1 - u ^ 2); set r2 := Real.sqrt (1 - 3 * u ^ 2)
  have hterm : (1 - 2 * u ^ 2 + 3 * u ^ 4) / (r1 * (1 - 3 * u ^ 2) * r2) =
      ((1 - 2 * u ^ 2 + 3 * u ^ 4) * r2) / (r1 * (1 - 3 * u ^ 2) ^ 2) := by
    rw [← mul_div_mul_right _ _ hne2]; rw [show r1 * (1 - 3 * u ^ 2) * r2 * r2 =
      r1 * (1 - 3 * u ^ 2) * (r2 * r2) by ring, hsq2]; ring_nf
  rw [hterm, phiNum]; ring

private lemma strictMonoOn_gRatioOne :
    StrictMonoOn gRatioOne (Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3))) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo _ _) continuousOn_gRatioOne
    (fun u hu ↦ by rw [interior_Ioo] at hu; exact (hasDerivAt_gRatioOne hu).hasDerivWithinAt)
    (fun u hu ↦ by
      rw [interior_Ioo] at hu; have hb := mem_uIoo_bounds hu
      exact div_pos (by positivity) (mul_pos (Real.sqrt_pos.mpr hb.2.2) (sq_pos_of_pos hb.2.1)))

private lemma strictMonoOn_gRatioTwo :
    StrictMonoOn gRatioTwo (Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3))) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo _ _) continuousOn_gRatioTwo
    (fun u hu ↦ by rw [interior_Ioo] at hu; exact (hasDerivAt_gRatioTwo hu).hasDerivWithinAt)
    (fun u hu ↦ by
      rw [interior_Ioo] at hu; have hb := mem_uIoo_bounds hu
      exact div_pos (by nlinarith [sq_nonneg (1 - u ^ 2), sq_nonneg (u ^ 2)])
        (mul_pos (mul_pos (Real.sqrt_pos.mpr hb.2.2) hb.2.1) (Real.sqrt_pos.mpr hb.2.1)))

private lemma strictAntiOn_fOpp :
    StrictAntiOn fOpp (Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3))) := fun u₁ hu₁ u₂ hu₂ hlt ↦
  by simp only [fOpp]; linarith [strictMonoOn_gRatioOne hu₁ hu₂ hlt]

private lemma strictAntiOn_fNeg {D : ℝ} (hD : 0 < D) :
    StrictAntiOn (fNeg D) (Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3))) := by
  intro u₁ hu₁ u₂ hu₂ hlt; simp only [fNeg]
  have hm := mul_lt_mul_of_pos_left (strictMonoOn_gRatioTwo hu₁ hu₂ hlt)
    (show (0 : ℝ) < 4 / Real.sqrt D by positivity)
  linarith [strictMonoOn_gRatioOne hu₁ hu₂ hlt]

private lemma strictAntiOn_phiNum {D : ℝ} (hD : 0 < D) :
    StrictAntiOn (phiNum D) (Set.Icc 0 (1 / 3)) := by
  let q : ℝ → ℝ := fun s ↦ (1 - 2 * s + 3 * s ^ 2) * Real.sqrt (1 - 3 * s)
  let q' : ℝ → ℝ := fun s ↦ (-45 * (s - 1 / 3) ^ 2 - 2) / (2 * Real.sqrt (1 - 3 * s))
  have hq : StrictAntiOn q (Set.Icc 0 (1 / 3)) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := q') (convex_Icc 0 (1 / 3))
      (by fun_prop) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs; have hpos : 0 < 1 - 3 * s := by linarith [hs.2]
      have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x + 3 * x ^ 2) (-2 + 6 * s) s :=
        ((((hasDerivAt_id' s).const_mul 2).const_sub (1 : ℝ)).fun_add
          ((hasDerivAt_pow 2 s).const_mul 3)).congr_deriv (by ring)
      have hlin : HasDerivAt (fun x : ℝ ↦ 1 - 3 * x) (-3) s :=
        (((hasDerivAt_id' s).const_mul 3).const_sub (1 : ℝ)).congr_deriv (by ring)
      have hsq : Real.sqrt (1 - 3 * s) * Real.sqrt (1 - 3 * s) = 1 - 3 * s :=
        Real.mul_self_sqrt hpos.le
      have hne : Real.sqrt (1 - 3 * s) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      refine ((hd1.fun_mul (hlin.sqrt hpos.ne')).congr_deriv ?_).hasDerivWithinAt
      dsimp only [q']; rw [eq_div_iff (mul_ne_zero (by norm_num) hne)]
      set r := Real.sqrt (1 - 3 * s)
      calc ((-2 + 6 * s) * r + (1 - 2 * s + 3 * s ^ 2) * (-3 / (2 * r))) * (2 * r)
          = 2 * (-2 + 6 * s) * (r * r) - 3 * (1 - 2 * s + 3 * s ^ 2) * (r / r) := by ring
        _ = 2 * (-2 + 6 * s) * (1 - 3 * s) - 3 * (1 - 2 * s + 3 * s ^ 2) := by
            rw [hsq, div_self hne, mul_one]
        _ = -45 * (s - 1 / 3) ^ 2 - 2 := by ring
    · rw [interior_Icc] at hs; have hpos : 0 < 1 - 3 * s := by linarith [hs.2]
      exact div_neg_of_neg_of_pos (by nlinarith [sq_nonneg (s - 1 / 3)]) (by positivity)
  intro s₁ hs₁ s₂ hs₂ hlt
  have hm := mul_lt_mul_of_pos_left (hq hs₁ hs₂ hlt) (show (0 : ℝ) < 4 / Real.sqrt D by positivity)
  simp only [phiNum, mul_assoc] at *; linarith

private lemma exists_phiNum_root {D : ℝ} (hD : 0 < D) (hD4 : D < 4) :
    ∃ s₀ ∈ Set.Ioo 0 (1 / 3 : ℝ), phiNum D s₀ = 0 := by
  let sEnd : ℝ := (1 - D / 8) / 3
  have hsEnd0 : 0 < sEnd := by simp only [sEnd]; linarith
  have hsEnd1 : sEnd < 1 / 3 := by simp only [sEnd]; linarith
  have h0_pos : 0 < phiNum D 0 := by
    have h0 : phiNum D 0 = -2 + 4 / Real.sqrt D := by simp [phiNum]
    have hsqrt2 : Real.sqrt D < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
    have h4 : 2 < 4 / Real.sqrt D := (lt_div_iff₀ (Real.sqrt_pos.mpr hD)).mpr (by linarith)
    linarith
  have hsEnd_neg : phiNum D sEnd < 0 := by
    have hpoly : 1 - 2 * sEnd + 3 * sEnd ^ 2 ≤ 1 := by nlinarith [hsEnd0, hsEnd1]
    have hpoly0 : 0 ≤ 1 - 2 * sEnd + 3 * sEnd ^ 2 := by
      nlinarith [sq_nonneg (1 - sEnd), sq_nonneg sEnd]
    have h13 : 1 - 3 * sEnd = D / 8 := by simp only [sEnd]; ring
    have hsqrt_lt : Real.sqrt (1 - 3 * sEnd) < Real.sqrt D / 2 := by
      rw [h13, Real.sqrt_lt' (by positivity), div_pow, Real.sq_sqrt hD.le]; linarith
    have hmul : (4 / Real.sqrt D) * (1 - 2 * sEnd + 3 * sEnd ^ 2) *
        Real.sqrt (1 - 3 * sEnd) < 2 := by
      calc (4 / Real.sqrt D) * (1 - 2 * sEnd + 3 * sEnd ^ 2) * Real.sqrt (1 - 3 * sEnd)
          ≤ (4 / Real.sqrt D) * 1 * Real.sqrt (1 - 3 * sEnd) := by gcongr
        _ < (4 / Real.sqrt D) * 1 * (Real.sqrt D / 2) := by gcongr
        _ = 2 := by field_simp; ring
    rw [phiNum]; linarith
  have hcont : ContinuousOn (phiNum D) (Set.Icc 0 sEnd) := by
    change ContinuousOn (fun s ↦ -2 * (1 + s) +
      (4 / Real.sqrt D) * (1 - 2 * s + 3 * s ^ 2) * Real.sqrt (1 - 3 * s)) (Set.Icc 0 sEnd)
    fun_prop
  obtain ⟨s₀, hs₀, hval⟩ := intermediate_value_Icc' hsEnd0.le hcont ⟨hsEnd_neg.le, h0_pos.le⟩
  refine ⟨s₀, ⟨lt_of_le_of_ne hs₀.1 (fun h ↦ by rw [← h] at hval; linarith),
    hs₀.2.trans_lt hsEnd1⟩, hval⟩

private lemma exists_uHi_bounds (a D M : ℝ) (ha0 : 1 / 2 ≤ a) (ha1 : a < Real.sqrt (1 / 3))
    (hD : 0 < D) (hM : 0 < M) :
    ∃ u ∈ Set.Ioo a (Real.sqrt (1 / 3)),
      M < gRatioOne u ∧ fPos D u < -M ∧ fOpp u < -M ∧ fNeg D u < -M := by
  have ha_sq : a ^ 2 < 1 / 3 := by
    calc a ^ 2 < (Real.sqrt (1 / 3)) ^ 2 := by nlinarith [ha0, ha1]
      _ = 1 / 3 := Real.sq_sqrt (by norm_num)
  let ε : ℝ := min ((1 - 3 * a ^ 2) / 2) (min (D / 32) (1 / (8 * M)))
  have hε0 : 0 < ε := lt_min (by linarith) (lt_min (by positivity) (by positivity))
  have hε1 : ε ≤ (1 - 3 * a ^ 2) / 2 := min_le_left _ _
  have hε2 : ε ≤ D / 32 := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ 1 / (8 * M) := (min_le_right _ _).trans (min_le_right _ _)
  have hε_le_half : ε ≤ 1 / 8 := by nlinarith [ha0, hε1]
  let u : ℝ := Real.sqrt ((1 - ε) / 3)
  have hu_sq : u ^ 2 = (1 - ε) / 3 := Real.sq_sqrt (by linarith)
  have hua : a < u := Real.lt_sqrt_of_sq_lt (by linarith)
  have hu_lt : u < Real.sqrt (1 / 3) := by
    rw [Real.sqrt_lt' (by positivity), Real.sq_sqrt (by norm_num)]; linarith
  have h13u : 1 - 3 * u ^ 2 = ε := by rw [hu_sq]; ring
  have hsqrt1u : 1 / 2 < Real.sqrt (1 - u ^ 2) := Real.lt_sqrt_of_sq_lt (by rw [hu_sq]; linarith)
  have hnum : 1 / 4 < u * Real.sqrt (1 - u ^ 2) := by nlinarith
  have hg1 : M < gRatioOne u := by
    rw [gRatioOne, h13u]
    have hq : 2 * M ≤ 1 / (4 * ε) := by
      rw [le_div_iff₀ (by positivity)]; linarith [(le_div_iff₀ (by positivity)).mp hε3]
    have hq2 : 1 / (4 * ε) < (u * Real.sqrt (1 - u ^ 2)) / ε := by
      rw [div_lt_div_iff₀ (by positivity) hε0]; nlinarith
    linarith
  have hfopp : fOpp u < -M := by rw [fOpp]; linarith
  have hg2 : 0 < gRatioTwo u := by
    rw [gRatioTwo, h13u]; exact div_pos (by linarith) (Real.sqrt_pos.mpr hε0)
  have hfneg : fNeg D u < -M := by
    rw [fNeg]; rw [fOpp] at hfopp
    have hc : 0 ≤ (4 / Real.sqrt D) * gRatioTwo u := by positivity
    linarith
  have hfpos : fPos D u < -M := by
    have hsqrt_eps : Real.sqrt ε < Real.sqrt D / 4 := by
      rw [Real.sqrt_lt' (by positivity), div_pow, Real.sq_sqrt hD.le]; linarith
    have hcoef : (4 / Real.sqrt D) * Real.sqrt ε < 1 := by
      calc (4 / Real.sqrt D) * Real.sqrt ε < (4 / Real.sqrt D) * (Real.sqrt D / 4) :=
            mul_lt_mul_of_pos_left hsqrt_eps (by positivity)
        _ = 1 := by field_simp
    have hrel : gRatioTwo u = Real.sqrt ε * gRatioOne u := by
      rw [gRatioTwo, gRatioOne, h13u]
      have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε0.le
      have hne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε0).ne'
      field_simp; rw [hsq]
    rw [fPos, hrel]
    have hfac : (-2 + (4 / Real.sqrt D) * Real.sqrt ε) * gRatioOne u =
        -2 * gRatioOne u + 4 / Real.sqrt D * (Real.sqrt ε * gRatioOne u) := by ring
    rw [← hfac]; nlinarith
  exact ⟨u, ⟨hua, hu_lt⟩, hg1, hfpos, hfopp, hfneg⟩

private lemma existsUnique_of_strictAntiOn_uIoo {F : ℝ → ℝ} (Γ : ℝ)
    (hanti : StrictAntiOn F (Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3))))
    (hcont : ContinuousOn F (Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3))))
    (hodd : ∀ u, F (-u) = -F u)
    (hbound : ∃ uHi ∈ Set.Ioo (1 / 2 : ℝ) (Real.sqrt (1 / 3)), F uHi < -(|Γ| + 1)) :
    ∃! u ∈ Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3)), F u = Γ := by
  obtain ⟨uHi, huHi, hFhi⟩ := hbound
  have hneg : -Real.sqrt (1 / 3) < -uHi := neg_lt_neg huHi.2
  have hsub : Set.Icc (-uHi) uHi ⊆ Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3)) :=
    fun _ hx ↦ ⟨lt_of_lt_of_le hneg hx.1, lt_of_le_of_lt hx.2 huHi.2⟩
  have hmem : Γ ∈ Set.Icc (F uHi) (F (-uHi)) :=
    ⟨by linarith [neg_le_abs Γ], by rw [hodd]; linarith [le_abs_self Γ]⟩
  obtain ⟨u, hu, hval⟩ := intermediate_value_Icc' (by linarith [huHi.1]) (hcont.mono hsub) hmem
  refine ⟨u, ⟨hsub hu, hval⟩, fun v ⟨hv, hvval⟩ ↦ ?_⟩
  rcases lt_trichotomy v u with hlt | rfl | hgt
  · exact False.elim ((hanti hv (hsub hu) hlt).ne (hvval.trans hval.symm).symm)
  · rfl
  · exact False.elim ((hanti (hsub hu) hv hgt).ne (hval.trans hvval.symm).symm)

private lemma fOpp_existsUnique_u (Γ : ℝ) :
    ∃! u ∈ Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3)), fOpp u = Γ := by
  have hhalf : (1 / 2 : ℝ) < Real.sqrt (1 / 3) := Real.lt_sqrt_of_sq_lt (by norm_num)
  obtain ⟨uHi, huHi, _, _, hfopp, _⟩ :=
    exists_uHi_bounds (1 / 2) 1 (|Γ| + 1) le_rfl hhalf one_pos (by positivity)
  exact existsUnique_of_strictAntiOn_uIoo Γ strictAntiOn_fOpp continuousOn_fOpp fOpp_neg
    ⟨uHi, huHi, hfopp⟩

private lemma fNeg_existsUnique_u {D : ℝ} (hD : 0 < D) (Γ : ℝ) :
    ∃! u ∈ Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3)), fNeg D u = Γ := by
  have hhalf : (1 / 2 : ℝ) < Real.sqrt (1 / 3) := Real.lt_sqrt_of_sq_lt (by norm_num)
  obtain ⟨uHi, huHi, _, _, _, hfneg⟩ :=
    exists_uHi_bounds (1 / 2) D (|Γ| + 1) le_rfl hhalf hD (by positivity)
  exact existsUnique_of_strictAntiOn_uIoo Γ (strictAntiOn_fNeg hD) (continuousOn_fNeg D)
    (fNeg_neg D) ⟨uHi, huHi, hfneg⟩

private lemma fPos_finite_and_bounds_u {D : ℝ} (hD : 0 < D) (hD4 : D < 4) (Γ : ℝ) :
    let S := {u ∈ Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3)) | fPos D u = Γ}
    S.Finite ∧ 1 ≤ S.ncard ∧ S.ncard ≤ 3 ∧ (Γ = 0 → S.ncard = 3) := by
  intro S
  obtain ⟨s₀, hs₀, hs₀_zero⟩ := exists_phiNum_root hD hD4
  let u₁ : ℝ := Real.sqrt s₀
  have hu₁0 : 0 < u₁ := Real.sqrt_pos.mpr hs₀.1
  have hu₁_sq : u₁ ^ 2 = s₀ := Real.sq_sqrt hs₀.1.le
  have hu₁_lt : u₁ < Real.sqrt (1 / 3) := Real.sqrt_lt_sqrt hs₀.1.le hs₀.2
  have hIoc_sub : Set.Ioc (-Real.sqrt (1 / 3)) (-u₁) ⊆
      Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3)) :=
    fun _ hx ↦ ⟨hx.1, by linarith [hx.2, hu₁0]⟩
  have hIcc_sub : Set.Icc (-u₁) u₁ ⊆ Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3)) :=
    fun _ hx ↦ ⟨by linarith [hx.1, hu₁_lt], by linarith [hx.2, hu₁_lt]⟩
  have hIco_sub : Set.Ico u₁ (Real.sqrt (1 / 3)) ⊆
      Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3)) :=
    fun _ hx ↦ ⟨by linarith [hx.1, hu₁0, Real.sqrt_nonneg (1 / 3 : ℝ)], hx.2⟩
  have hanti_of : ∀ {T : Set ℝ} (hcv : Convex ℝ T)
      (hsub : T ⊆ Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3))),
      (∀ u ∈ interior T, s₀ < u ^ 2) → StrictAntiOn (fPos D) T := by
    intro T hcv hsub hgt
    refine strictAntiOn_of_hasDerivWithinAt_neg hcv ((continuousOn_fPos D).mono hsub)
      (fun u hu ↦ (hasDerivAt_fPos hD (hsub (interior_subset hu))).hasDerivWithinAt)
      (fun u hu ↦ ?_)
    have hb := mem_uIoo_bounds (hsub (interior_subset hu))
    have hphi : phiNum D (u ^ 2) < 0 := hs₀_zero ▸
      strictAntiOn_phiNum hD ⟨hs₀.1.le, hs₀.2.le⟩ ⟨sq_nonneg u, hb.1.le⟩ (hgt u hu)
    exact div_neg_of_neg_of_pos hphi (mul_pos (Real.sqrt_pos.mpr hb.2.2) (sq_pos_of_pos hb.2.1))
  have hanti1 := hanti_of (convex_Ioc _ _) hIoc_sub fun u hu ↦ by
    rw [interior_Ioc] at hu; rw [← hu₁_sq]; nlinarith [hu.2, hu₁0]
  have hanti3 := hanti_of (convex_Ico _ _) hIco_sub fun u hu ↦ by
    rw [interior_Ico] at hu; rw [← hu₁_sq]; nlinarith [hu.1, hu₁0]
  have hmono2 : StrictMonoOn (fPos D) (Set.Icc (-u₁) u₁) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) ((continuousOn_fPos D).mono hIcc_sub)
      (fun u hu ↦ (hasDerivAt_fPos hD (hIcc_sub (interior_subset hu))).hasDerivWithinAt)
      (fun u hu ↦ by
        rw [interior_Icc] at hu
        have hb := mem_uIoo_bounds (hIcc_sub (Set.Ioo_subset_Icc_self hu))
        have husq : u ^ 2 < s₀ := by rw [← hu₁_sq]; nlinarith [hu.1, hu.2]
        have hphi : 0 < phiNum D (u ^ 2) := hs₀_zero ▸
          strictAntiOn_phiNum hD ⟨sq_nonneg u, hb.1.le⟩ ⟨hs₀.1.le, hs₀.2.le⟩ husq
        exact div_pos hphi (mul_pos (Real.sqrt_pos.mpr hb.2.2) (sq_pos_of_pos hb.2.1)))
  let S1 := {u ∈ Set.Ioc (-Real.sqrt (1 / 3)) (-u₁) | fPos D u = Γ}
  let S2 := {u ∈ Set.Icc (-u₁) u₁ | fPos D u = Γ}
  let S3 := {u ∈ Set.Ico u₁ (Real.sqrt (1 / 3)) | fPos D u = Γ}
  have hS1_sub : S1.Subsingleton := fun _ hx _ hy ↦ hanti1.injOn hx.1 hy.1 (hx.2.trans hy.2.symm)
  have hS2_sub : S2.Subsingleton := fun _ hx _ hy ↦ hmono2.injOn hx.1 hy.1 (hx.2.trans hy.2.symm)
  have hS3_sub : S3.Subsingleton := fun _ hx _ hy ↦ hanti3.injOn hx.1 hy.1 (hx.2.trans hy.2.symm)
  have hS_sub : S ⊆ S1 ∪ (S2 ∪ S3) := fun u ⟨hu, hval⟩ ↦ by
    rcases le_or_gt u (-u₁) with hle1 | hgt1
    · exact Or.inl ⟨⟨hu.1, hle1⟩, hval⟩
    · rcases le_or_gt u u₁ with hle2 | hgt2
      · exact Or.inr (Or.inl ⟨⟨hgt1.le, hle2⟩, hval⟩)
      · exact Or.inr (Or.inr ⟨⟨hgt2.le, hu.2⟩, hval⟩)
  have hfin123 : (S1 ∪ (S2 ∪ S3)).Finite :=
    hS1_sub.finite.union (hS2_sub.finite.union hS3_sub.finite)
  have hS_fin : S.Finite := hfin123.subset hS_sub
  have sub_ncard_le_one {T : Set ℝ} (hT : T.Subsingleton) : T.ncard ≤ 1 := by
    rcases hT.eq_empty_or_singleton with rfl | ⟨_, rfl⟩ <;> simp
  have hS_le3 : S.ncard ≤ 3 := by
    calc S.ncard ≤ (S1 ∪ (S2 ∪ S3)).ncard := Set.ncard_le_ncard hS_sub hfin123
      _ ≤ S1.ncard + (S2 ∪ S3).ncard := Set.ncard_union_le _ _
      _ ≤ S1.ncard + (S2.ncard + S3.ncard) := Nat.add_le_add_left (Set.ncard_union_le _ _) _
      _ ≤ 1 + (1 + 1) := Nat.add_le_add (sub_ncard_le_one hS1_sub)
          (Nat.add_le_add (sub_ncard_le_one hS2_sub) (sub_ncard_le_one hS3_sub))
      _ = 3 := by norm_num
  have hhalf_lt : (1 / 2 : ℝ) < Real.sqrt (1 / 3) := Real.lt_sqrt_of_sq_lt (by norm_num)
  obtain ⟨uHi, huHi, _, hfposHi, _, _⟩ :=
    exists_uHi_bounds (max u₁ (1 / 2)) D (|Γ| + 1) (le_max_right _ _) (max_lt hu₁_lt hhalf_lt)
      hD (by positivity)
  have huHi_lt : uHi < Real.sqrt (1 / 3) := huHi.2
  have hu₁_lt_uHi : u₁ < uHi := (le_max_left _ _).trans_lt huHi.1
  have hneg_uHi_lt : -Real.sqrt (1 / 3) < -uHi := neg_lt_neg huHi_lt
  have hcont_big : ContinuousOn (fPos D) (Set.Icc (-uHi) uHi) :=
    (continuousOn_fPos D).mono fun _ hx ↦
      ⟨lt_of_lt_of_le hneg_uHi_lt hx.1, lt_of_le_of_lt hx.2 huHi_lt⟩
  have hmem_big : Γ ∈ Set.Icc (fPos D uHi) (fPos D (-uHi)) :=
    ⟨by linarith [neg_le_abs Γ], by rw [fPos_neg]; linarith [le_abs_self Γ]⟩
  obtain ⟨u0, hu0, hu0_val⟩ :=
    intermediate_value_Icc' (by linarith [hu₁0, hu₁_lt_uHi]) hcont_big hmem_big
  have hS_ge1 : 1 ≤ S.ncard := (Set.ncard_pos hS_fin).mpr
    ⟨u0, ⟨lt_of_lt_of_le hneg_uHi_lt hu0.1, lt_of_le_of_lt hu0.2 huHi_lt⟩, hu0_val⟩
  refine ⟨hS_fin, hS_ge1, hS_le3, ?_⟩
  rintro rfl
  have hfpos0 : fPos D 0 = 0 := by simp [fPos, gRatioOne, gRatioTwo]
  have h0_mem : (0 : ℝ) ∈ S := ⟨⟨by linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 1 / 3 by norm_num)],
    Real.sqrt_pos.mpr (by norm_num)⟩, hfpos0⟩
  have hfu₁_pos : 0 < fPos D u₁ :=
    hfpos0 ▸ hmono2 ⟨by linarith [hu₁0], hu₁0.le⟩ ⟨by linarith [hu₁0], le_rfl⟩ hu₁0
  have hcont_pos : ContinuousOn (fPos D) (Set.Icc u₁ uHi) :=
    (continuousOn_fPos D).mono fun _ hx ↦
      ⟨by linarith [hx.1, hu₁0, Real.sqrt_nonneg (1 / 3 : ℝ)], lt_of_le_of_lt hx.2 huHi_lt⟩
  have hmem_pos : (0 : ℝ) ∈ Set.Icc (fPos D uHi) (fPos D u₁) :=
    ⟨by linarith [abs_nonneg (0 : ℝ)], hfu₁_pos.le⟩
  obtain ⟨up, hup, hup_val⟩ := intermediate_value_Icc' hu₁_lt_uHi.le hcont_pos hmem_pos
  have hup_pos : 0 < up := lt_of_lt_of_le hu₁0 hup.1
  have hup_mem : up ∈ S :=
    ⟨⟨by linarith [Real.sqrt_nonneg (1 / 3 : ℝ)], lt_of_le_of_lt hup.2 huHi_lt⟩, hup_val⟩
  have hneg_up_mem : -up ∈ S :=
    ⟨⟨neg_lt_neg (lt_of_le_of_lt hup.2 huHi_lt), by linarith [Real.sqrt_nonneg (1 / 3 : ℝ)]⟩,
      by rw [fPos_neg, hup_val, neg_zero]⟩
  have hsub3 : ({-up, 0, up} : Set ℝ) ⊆ S := by
    intro _ hx; rcases hx with rfl | rfl | rfl <;> assumption
  have hne1 : (-up : ℝ) ∉ ({0, up} : Set ℝ) := by
    simp [show -up ≠ 0 by linarith, show -up ≠ up by linarith]
  have hne2 : (0 : ℝ) ∉ ({up} : Set ℝ) := by simp [show (0 : ℝ) ≠ up by linarith]
  have hcard3 : ({-up, 0, up} : Set ℝ).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem hne1, Set.ncard_insert_of_notMem hne2, Set.ncard_singleton]
  have hge3 : 3 ≤ S.ncard := hcard3 ▸ Set.ncard_le_ncard hsub3 hS_fin
  omega

end NormalizedQuotients

section CorollaryTwo

private lemma bijOn_cos_betaIoo_uIoo :
    Set.BijOn Real.cos (Set.Ioo betaZero (Real.pi - betaZero))
      (Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3))) := by
  have h0_mem : betaZero ∈ Set.Icc 0 Real.pi :=
    ⟨betaZero_pos.le, by linarith [betaZero_lt_pi_div_two, Real.pi_pos]⟩
  have h1_mem : Real.pi - betaZero ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [betaZero_lt_pi_div_two, Real.pi_pos], by linarith [betaZero_pos]⟩
  have hsub : Set.Ioo betaZero (Real.pi - betaZero) ⊆ Set.Icc 0 Real.pi :=
    fun _ h ↦ ⟨betaZero_pos.le.trans h.1.le, h.2.le.trans (by linarith [betaZero_pos])⟩
  refine ⟨fun β hβ ↦ ?_, Real.strictAntiOn_cos.injOn.mono hsub, fun u hu ↦ ?_⟩
  · rw [Set.mem_Ioo, ← cos_pi_sub_betaZero, ← cos_betaZero]
    exact ⟨Real.strictAntiOn_cos (hsub hβ) h1_mem hβ.2, Real.strictAntiOn_cos h0_mem (hsub hβ) hβ.1⟩
  · have hrt : Real.sqrt (1 / 3) < 1 := Real.sqrt_lt' one_pos |>.mpr (by norm_num)
    have hu1 : u ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    refine ⟨Real.arccos u, ⟨?_, ?_⟩, Real.cos_arccos hu1.1 hu1.2⟩
    · calc betaZero = Real.arccos (Real.cos betaZero) := (Real.arccos_cos h0_mem.1 h0_mem.2).symm
        _ < Real.arccos u := Real.strictAntiOn_arccos hu1 (Real.cos_mem_Icc _)
            (by rw [cos_betaZero]; exact hu.2)
    · calc Real.arccos u < Real.arccos (Real.cos (Real.pi - betaZero)) :=
            Real.strictAntiOn_arccos (Real.cos_mem_Icc _) hu1
              (by rw [cos_pi_sub_betaZero]; exact hu.1)
        _ = Real.pi - betaZero := Real.arccos_cos h1_mem.1 h1_mem.2

private lemma sin_eq_sqrt_of_mem_betaIoo {β : ℝ}
    (hβ : β ∈ Set.Ioo betaZero (Real.pi - betaZero)) :
    0 < Real.sin β ∧ Real.sin β = Real.sqrt (1 - (Real.cos β) ^ 2) := by
  have hpos : 0 < Real.sin β :=
    Real.sin_pos_of_mem_Ioo ⟨betaZero_pos.trans hβ.1, hβ.2.trans (by linarith [betaZero_pos])⟩
  exact ⟨hpos, by rw [← Real.sin_sq β, Real.sqrt_sq hpos.le]⟩

private lemma psiParams_eq_zero_iff_quotients {D Γ β : ℝ} (_hD : 0 < D)
    (hβ : β ∈ Set.Ioo betaZero (Real.pi - betaZero)) :
    (psiParams 1 (-1) D Γ β = 0 ↔ fOpp (Real.cos β) = Γ) ∧
      (psiParams (-1) (-1) D Γ β = 0 ↔ fNeg D (Real.cos β) = Γ) ∧
      (psiParams 1 1 D Γ β = 0 ↔ fPos D (Real.cos β) = Γ) := by
  have hb := mem_uIoo_bounds (bijOn_cos_betaIoo_uIoo.mapsTo hβ)
  have hsin := (sin_eq_sqrt_of_mem_betaIoo hβ).2
  have hne : 1 - 3 * (Real.cos β) ^ 2 ≠ 0 := hb.2.1.ne'
  have hne_rt : Real.sqrt (1 - 3 * (Real.cos β) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hb.2.1).ne'
  have hsq_rt : Real.sqrt (1 - 3 * (Real.cos β) ^ 2) * Real.sqrt (1 - 3 * (Real.cos β) ^ 2) =
      1 - 3 * (Real.cos β) ^ 2 := Real.mul_self_sqrt hb.2.1.le
  have hrt_div : Real.sqrt ((1 - 3 * (Real.cos β) ^ 2) / D) =
      Real.sqrt (1 - 3 * (Real.cos β) ^ 2) / Real.sqrt D := Real.sqrt_div hb.2.1.le D
  set c := Real.cos β; set s := Real.sin β; set q := 1 - 3 * c ^ 2; set r := Real.sqrt q
  have hmul : q * (c * Real.sqrt (1 - c ^ 2) / q) = c * s := by rw [← hsin, mul_div_cancel₀ _ hne]
  have hmul2 : q * ((4 / Real.sqrt D) * (c * Real.sqrt (1 - c ^ 2) / r)) =
      4 * c * s * (r / Real.sqrt D) := by
    calc q * ((4 / Real.sqrt D) * (c * Real.sqrt (1 - c ^ 2) / r))
        = (4 * c * s / Real.sqrt D) * ((r * r) / r) := by rw [← hsin, hsq_rt]; ring
      _ = 4 * c * s * (r / Real.sqrt D) := by rw [mul_div_cancel_right₀ _ hne_rt]; ring
  have hopp : psiParams 1 (-1) D Γ β = q * (fOpp c - Γ) := by
    rw [psiParams_def, fOpp, gRatioOne]
    have h1 : 2 * c * s * (-1 + (1 + -1) * Real.sqrt (q / D)) = -2 * (q * (c *
        Real.sqrt (1 - c ^ 2) / q)) := by rw [hmul]; ring
    rw [h1]; ring
  have hneg : psiParams (-1) (-1) D Γ β = q * (fNeg D c - Γ) := by
    rw [psiParams_def, fNeg, gRatioOne, gRatioTwo, hrt_div]
    have h1 : 2 * c * s * (-1 + (-1 + -1) * (r / Real.sqrt D)) =
        -2 * (q * (c * Real.sqrt (1 - c ^ 2) / q)) -
          q * ((4 / Real.sqrt D) * (c * Real.sqrt (1 - c ^ 2) / r)) := by rw [hmul, hmul2]; ring
    rw [h1]; ring
  have hpos : psiParams 1 1 D Γ β = q * (fPos D c - Γ) := by
    rw [psiParams_def, fPos, gRatioOne, gRatioTwo, hrt_div]
    have h1 : 2 * c * s * (-1 + (1 + 1) * (r / Real.sqrt D)) =
        -2 * (q * (c * Real.sqrt (1 - c ^ 2) / q)) +
          q * ((4 / Real.sqrt D) * (c * Real.sqrt (1 - c ^ 2) / r)) := by rw [hmul, hmul2]; ring
    rw [h1]; ring
  simp only [hopp, hneg, hpos, mul_eq_zero, hne, false_or, sub_eq_zero, and_self]

private lemma zero_set_Icc_eq_Ioo {sRed sBlue D Γ : ℝ} :
    {β ∈ betaIntervalOne | psiParams sRed sBlue D Γ β = 0} =
      {β ∈ Set.Ioo betaZero (Real.pi - betaZero) | psiParams sRed sBlue D Γ β = 0} := by
  ext β; simp only [Set.mem_ofPred_eq, mem_betaIntervalOne_iff, Set.mem_Ioo]
  refine ⟨fun ⟨⟨h0, h1⟩, hz⟩ ↦ ⟨⟨lt_of_le_of_ne h0 fun h ↦ ?_, lt_of_le_of_ne h1 fun h ↦ ?_⟩, hz⟩,
    fun ⟨⟨h0, h1⟩, hz⟩ ↦ ⟨⟨h0.le, h1.le⟩, hz⟩⟩
  · exact psiParams_ne_zero_betaZero sRed sBlue D Γ (h ▸ hz)
  · exact psiParams_ne_zero_pi_sub_betaZero sRed sBlue D Γ (h.symm ▸ hz)

private lemma existsUnique_betaIntervalOne_of_uIoo {Q R : ℝ → Prop}
    (hiff : ∀ β ∈ Set.Ioo betaZero (Real.pi - betaZero), Q β ↔ R (Real.cos β))
    (h0 : ¬ Q betaZero) (h1 : ¬ Q (Real.pi - betaZero))
    (hu : ∃! u ∈ Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3)), R u) :
    ∃! β ∈ betaIntervalOne, Q β := by
  obtain ⟨u, ⟨hu_mem, hRu⟩, hu_uniq⟩ := hu
  obtain ⟨β, hβ_mem, hcos⟩ := bijOn_cos_betaIoo_uIoo.surjOn hu_mem
  refine ⟨β, ⟨⟨hβ_mem.1.le, hβ_mem.2.le⟩, (hiff β hβ_mem).mpr (hcos ▸ hRu)⟩, ?_⟩
  rintro β' ⟨hβ'_Icc, hQ'⟩
  have hβ'_Ioo : β' ∈ Set.Ioo betaZero (Real.pi - betaZero) :=
    ⟨lt_of_le_of_ne hβ'_Icc.1 (fun h ↦ h0 (h ▸ hQ')),
     lt_of_le_of_ne hβ'_Icc.2 (fun h ↦ h1 (h.symm ▸ hQ'))⟩
  have hcos_eq : Real.cos β' = u := hu_uniq (Real.cos β')
    ⟨bijOn_cos_betaIoo_uIoo.mapsTo hβ'_Ioo, (hiff β' hβ'_Ioo).mp hQ'⟩
  exact bijOn_cos_betaIoo_uIoo.injOn hβ'_Ioo hβ_mem (hcos_eq.trans hcos.symm)

private lemma bijOn_zeros_Ioo_to_uIoo {Q R : ℝ → Prop}
    (hiff : ∀ β ∈ Set.Ioo betaZero (Real.pi - betaZero), Q β ↔ R (Real.cos β)) :
    Set.BijOn Real.cos {β ∈ Set.Ioo betaZero (Real.pi - betaZero) | Q β}
      {u ∈ Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3)) | R u} := by
  refine ⟨fun β ⟨hβ, hQ⟩ ↦ ⟨bijOn_cos_betaIoo_uIoo.mapsTo hβ, (hiff β hβ).mp hQ⟩,
    bijOn_cos_betaIoo_uIoo.injOn.mono fun _ h ↦ h.1, fun u ⟨hu, hR⟩ ↦ ?_⟩
  obtain ⟨β, hβ, rfl⟩ := bijOn_cos_betaIoo_uIoo.surjOn hu
  exact ⟨β, ⟨hβ, (hiff β hβ).mpr hR⟩, rfl⟩

private lemma finite_and_ncard_union_pi_shift {P : ℝ → Prop}
    (hper : ∀ β, P (β + Real.pi) ↔ P β) :
    ({β ∈ betaIntervalOne ∪ betaIntervalTwo | P β}.Finite ↔
        {β ∈ betaIntervalOne | P β}.Finite) ∧
      {β ∈ betaIntervalOne ∪ betaIntervalTwo | P β}.ncard =
        2 * {β ∈ betaIntervalOne | P β}.ncard := by
  let S1 := {β ∈ betaIntervalOne | P β}; let S2 := {β ∈ betaIntervalTwo | P β}
  have hS2_eq : S2 = (· + Real.pi) '' S1 := by
    ext β; simp only [S1, S2, Set.mem_image, Set.mem_ofPred_eq]; constructor
    · rintro ⟨hβ, hP⟩
      refine ⟨β - Real.pi, ⟨add_pi_mem_betaIntervalTwo_iff.mp (by simpa using hβ),
        (hper (β - Real.pi)).mp (by simpa using hP)⟩, by ring⟩
    · rintro ⟨x, ⟨hx, hPx⟩, rfl⟩
      exact ⟨add_pi_mem_betaIntervalTwo_iff.mpr hx, (hper x).mpr hPx⟩
  have hU_eq : {β ∈ betaIntervalOne ∪ betaIntervalTwo | P β} = S1 ∪ S2 := by
    ext β; simp only [S1, S2, Set.mem_union, Set.mem_ofPred_eq]; tauto
  have hdisj : Disjoint S1 S2 :=
    disjoint_betaIntervalOne_betaIntervalTwo.mono (fun _ h ↦ h.1) (fun _ h ↦ h.1)
  have hinj : Function.Injective (· + Real.pi : ℝ → ℝ) := fun _ _ h ↦ by linarith
  have hfin_iff : (S1 ∪ S2).Finite ↔ S1.Finite := by
    rw [hS2_eq, Set.finite_union]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.image _⟩⟩
  rw [hU_eq, hfin_iff]; refine ⟨Iff.rfl, ?_⟩
  by_cases hfin : S1.Finite
  · rw [Set.ncard_union_eq hdisj hfin (hS2_eq ▸ hfin.image _), hS2_eq,
      Set.ncard_image_of_injective _ hinj, two_mul]
  · have hinf1 : S1.Infinite := hfin
    have hinfU : (S1 ∪ S2).Infinite := fun h ↦ hinf1 (h.subset Set.subset_union_left)
    rw [hinf1.ncard, hinfU.ncard, mul_zero]

private lemma elliptic_denominator_bounds {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (θ : ℝ) :
    0 < 1 + e * Real.cos θ ∧ 1 + e * Real.cos θ < 4 := by
  have := Real.neg_one_le_cos θ; have := Real.cos_le_one θ; constructor <;> nlinarith

/-- For any `(e, θ)` with `1 + e * cos θ > 0`, the opposite-signs branch `psiOpp` has a unique
zero in `betaIntervalOne`. -/
theorem existsUnique_psiOpp_eq_zero_betaIntervalOne {e θ : ℝ} (hD : 0 < 1 + e * Real.cos θ) :
    ∃! β ∈ betaIntervalOne, psiOpp e θ β = 0 := by
  simp_rw [psiOpp_def, psiGeneral_eq_psiParams]
  exact existsUnique_betaIntervalOne_of_uIoo
    (fun β hβ ↦ (psiParams_eq_zero_iff_quotients hD hβ).1)
    (psiParams_ne_zero_betaZero _ _ _ _) (psiParams_ne_zero_pi_sub_betaZero _ _ _ _)
    (fOpp_existsUnique_u _)

/-- For any `(e, θ)` with `1 + e * cos θ > 0`, `psiOpp` has exact zero count `1` on
`betaIntervalOne`. -/
theorem ncard_zeros_psiOpp_betaIntervalOne {e θ : ℝ} (hD : 0 < 1 + e * Real.cos θ) :
    {β ∈ betaIntervalOne | psiOpp e θ β = 0}.ncard = 1 := by
  obtain ⟨β, hβ, huniq⟩ := existsUnique_psiOpp_eq_zero_betaIntervalOne hD
  have heq : {β' ∈ betaIntervalOne | psiOpp e θ β' = 0} = {β} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨hβ, fun _ h ↦ huniq _ h⟩
  rw [heq, Set.ncard_singleton]

/-- For any `(e, θ)` with `1 + e * cos θ > 0`, the both-negative branch `psiNeg` has a unique
zero in `betaIntervalOne`. -/
theorem existsUnique_psiNeg_eq_zero_betaIntervalOne {e θ : ℝ} (hD : 0 < 1 + e * Real.cos θ) :
    ∃! β ∈ betaIntervalOne, psiNeg e θ β = 0 := by
  simp_rw [psiNeg_def, psiGeneral_eq_psiParams]
  exact existsUnique_betaIntervalOne_of_uIoo
    (fun β hβ ↦ (psiParams_eq_zero_iff_quotients hD hβ).2.1)
    (psiParams_ne_zero_betaZero _ _ _ _) (psiParams_ne_zero_pi_sub_betaZero _ _ _ _)
    (fNeg_existsUnique_u hD _)

/-- For any `(e, θ)` with `1 + e * cos θ > 0`, `psiNeg` has exact zero count `1` on
`betaIntervalOne`. -/
theorem ncard_zeros_psiNeg_betaIntervalOne {e θ : ℝ} (hD : 0 < 1 + e * Real.cos θ) :
    {β ∈ betaIntervalOne | psiNeg e θ β = 0}.ncard = 1 := by
  obtain ⟨β, hβ, huniq⟩ := existsUnique_psiNeg_eq_zero_betaIntervalOne hD
  have heq : {β' ∈ betaIntervalOne | psiNeg e θ β' = 0} = {β} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨hβ, fun _ h ↦ huniq _ h⟩
  rw [heq, Set.ncard_singleton]

private lemma psiParamsPos_betaIntervalOne_stats {D : ℝ} (Γ : ℝ) (hD : 0 < D) (hD4 : D < 4) :
    let S := {β ∈ betaIntervalOne | psiParams 1 1 D Γ β = 0}
    S.Finite ∧ 1 ≤ S.ncard ∧ S.ncard ≤ 3 ∧ (Γ = 0 → S.ncard = 3) := by
  intro S
  have hS : S = {β ∈ Set.Ioo betaZero (Real.pi - betaZero) | psiParams 1 1 D Γ β = 0} :=
    zero_set_Icc_eq_Ioo
  have hbij := bijOn_zeros_Ioo_to_uIoo (Q := fun β ↦ psiParams 1 1 D Γ β = 0)
    (R := fun u ↦ fPos D u = Γ) (fun β hβ ↦ (psiParams_eq_zero_iff_quotients hD hβ).2.2)
  have hu := fPos_finite_and_bounds_u hD hD4 Γ
  have hfin : S.Finite := by
    rw [hS]; exact Set.Finite.of_finite_image (hbij.image_eq.symm ▸ hu.1) hbij.injOn
  have hcard : S.ncard =
      {u ∈ Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3)) | fPos D u = Γ}.ncard := by
    rw [hS]; exact hbij.ncard_eq
  rw [hcard]; exact ⟨hfin, hu.2.1, hu.2.2.1, hu.2.2.2⟩

/-- For `0 < 1 + e * cos θ < 4`, the zero set of `psiPos` on `betaIntervalOne` is finite. -/
theorem finite_zeros_psiPos_betaIntervalOne {e θ : ℝ}
    (hD : 0 < 1 + e * Real.cos θ) (hD4 : 1 + e * Real.cos θ < 4) :
    {β ∈ betaIntervalOne | psiPos e θ β = 0}.Finite := by
  simp_rw [psiPos_def, psiGeneral_eq_psiParams]
  exact (psiParamsPos_betaIntervalOne_stats _ hD hD4).1

/-- For `0 < 1 + e * cos θ < 4`, `psiPos` has at least `1` and at most `3` zeros on
`betaIntervalOne`. -/
theorem ncard_zeros_psiPos_betaIntervalOne_bounds {e θ : ℝ}
    (hD : 0 < 1 + e * Real.cos θ) (hD4 : 1 + e * Real.cos θ < 4) :
    1 ≤ {β ∈ betaIntervalOne | psiPos e θ β = 0}.ncard ∧
      {β ∈ betaIntervalOne | psiPos e θ β = 0}.ncard ≤ 3 := by
  simp_rw [psiPos_def, psiGeneral_eq_psiParams]
  have h := psiParamsPos_betaIntervalOne_stats (e * Real.sin θ / (1 + e * Real.cos θ)) hD hD4
  exact ⟨h.2.1, h.2.2.1⟩

/-- Branch-summed root counting on `betaIntervalOne ∪ betaIntervalTwo`: when
`0 < 1 + e * cos θ < 4`, all three branches have finite zero sets on `betaIntervalOne ∪
betaIntervalTwo`, and the sum of their cardinalities lies in `{6, 8, 10}` (in particular
between `6` and `10`). -/
theorem corollary2_branch_count {e θ : ℝ}
    (hD : 0 < 1 + e * Real.cos θ) (hD4 : 1 + e * Real.cos θ < 4) :
    let U := betaIntervalOne ∪ betaIntervalTwo
    let n := {β ∈ U | psiPos e θ β = 0}.ncard + {β ∈ U | psiNeg e θ β = 0}.ncard +
      {β ∈ U | psiOpp e θ β = 0}.ncard
    {β ∈ U | psiPos e θ β = 0}.Finite ∧ {β ∈ U | psiNeg e θ β = 0}.Finite ∧
      {β ∈ U | psiOpp e θ β = 0}.Finite ∧ n ∈ ({6, 8, 10} : Set ℕ) ∧ 6 ≤ n ∧ n ≤ 10 := by
  intro U n
  have htrPos := finite_and_ncard_union_pi_shift (P := fun β ↦ psiPos e θ β = 0)
    (fun β ↦ by rw [psiPos_pi_shift])
  have htrNeg := finite_and_ncard_union_pi_shift (P := fun β ↦ psiNeg e θ β = 0)
    (fun β ↦ by rw [psiNeg_pi_shift])
  have htrOpp := finite_and_ncard_union_pi_shift (P := fun β ↦ psiOpp e θ β = 0)
    (fun β ↦ by rw [psiOpp_pi_shift])
  have hfinPos := htrPos.1.mpr (finite_zeros_psiPos_betaIntervalOne hD hD4)
  have hfinNeg : {β ∈ U | psiNeg e θ β = 0}.Finite := htrNeg.1.mpr (by
    obtain ⟨β, _, huniq⟩ := existsUnique_psiNeg_eq_zero_betaIntervalOne hD
    exact (Set.finite_singleton β).subset fun β' h ↦ huniq β' h)
  have hfinOpp : {β ∈ U | psiOpp e θ β = 0}.Finite := htrOpp.1.mpr (by
    obtain ⟨β, _, huniq⟩ := existsUnique_psiOpp_eq_zero_betaIntervalOne hD
    exact (Set.finite_singleton β).subset fun β' h ↦ huniq β' h)
  have h1 := ncard_zeros_psiPos_betaIntervalOne_bounds hD hD4
  have h2 := ncard_zeros_psiNeg_betaIntervalOne hD
  have h3 := ncard_zeros_psiOpp_betaIntervalOne hD
  have hn : n = 2 * ({β ∈ betaIntervalOne | psiPos e θ β = 0}.ncard + 2) := by
    dsimp only [n]; rw [htrPos.2, htrNeg.2, htrOpp.2, h2, h3]; omega
  have hmem : n ∈ ({6, 8, 10} : Set ℕ) := by
    rw [hn]; rcases (by omega : {β ∈ betaIntervalOne | psiPos e θ β = 0}.ncard = 1 ∨
        {β ∈ betaIntervalOne | psiPos e θ β = 0}.ncard = 2 ∨
        {β ∈ betaIntervalOne | psiPos e θ β = 0}.ncard = 3) with h | h | h <;> · rw [h]; simp
  refine ⟨hfinPos, hfinNeg, hfinOpp, hmem, ?_, ?_⟩ <;> omega

/-- Elliptic-orbit specialization of `corollary2_branch_count` for `0 ≤ e < 1` and any `θ`. -/
theorem corollary2_branch_count_elliptic {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (θ : ℝ) :
    let U := betaIntervalOne ∪ betaIntervalTwo
    let n := {β ∈ U | psiPos e θ β = 0}.ncard + {β ∈ U | psiNeg e θ β = 0}.ncard +
      {β ∈ U | psiOpp e θ β = 0}.ncard
    {β ∈ U | psiPos e θ β = 0}.Finite ∧ {β ∈ U | psiNeg e θ β = 0}.Finite ∧
      {β ∈ U | psiOpp e θ β = 0}.Finite ∧ n ∈ ({6, 8, 10} : Set ℕ) ∧ 6 ≤ n ∧ n ≤ 10 :=
  have ⟨hD, hD4⟩ := elliptic_denominator_bounds he0 he1 θ
  corollary2_branch_count hD hD4

private lemma distinct_betaIntervalOne_stats {D : ℝ} (Γ : ℝ) (hD : 0 < D) (hD4 : D < 4) :
    let A := {β ∈ betaIntervalOne | psiParams 1 1 D Γ β = 0}
    let S3 := {β ∈ betaIntervalOne |
      psiParams 1 1 D Γ β = 0 ∨ psiParams (-1) (-1) D Γ β = 0 ∨ psiParams 1 (-1) D Γ β = 0}
    let S2 := {β ∈ betaIntervalOne |
      psiParams 1 1 D Γ β = 0 ∨ psiParams (-1) (-1) D Γ β = 0}
    S3.Finite ∧ S3.ncard ∈ ({3, 4, 5} : Set ℕ) ∧ (Γ ≠ 0 → S3.ncard = A.ncard + 2) ∧
      S2.Finite ∧ S2.ncard ∈ ({2, 3, 4} : Set ℕ) := by
  intro A S3 S2
  let B := {β ∈ betaIntervalOne | psiParams (-1) (-1) D Γ β = 0}
  let C := {β ∈ betaIntervalOne | psiParams 1 (-1) D Γ β = 0}
  have hA := psiParamsPos_betaIntervalOne_stats Γ hD hD4
  obtain ⟨βB, hβB, hB_uniq⟩ := existsUnique_betaIntervalOne_of_uIoo
    (fun β hβ ↦ (psiParams_eq_zero_iff_quotients hD hβ).2.1)
    (psiParams_ne_zero_betaZero _ _ _ _) (psiParams_ne_zero_pi_sub_betaZero _ _ _ _)
    (fNeg_existsUnique_u hD Γ)
  obtain ⟨βC, hβC, hC_uniq⟩ := existsUnique_betaIntervalOne_of_uIoo
    (fun β hβ ↦ (psiParams_eq_zero_iff_quotients hD hβ).1)
    (psiParams_ne_zero_betaZero _ _ _ _) (psiParams_ne_zero_pi_sub_betaZero _ _ _ _)
    (fOpp_existsUnique_u Γ)
  have hB_eq : B = {βB} := Set.ext fun x ↦ ⟨fun h ↦ hB_uniq x h, fun h ↦ h ▸ hβB⟩
  have hC_eq : C = {βC} := Set.ext fun x ↦ ⟨fun h ↦ hC_uniq x h, fun h ↦ h ▸ hβC⟩
  have hB_fin : B.Finite := hB_eq ▸ Set.finite_singleton _
  have hC_fin : C.Finite := hC_eq ▸ Set.finite_singleton _
  have hB_card : B.ncard = 1 := by rw [hB_eq, Set.ncard_singleton]
  have hC_card : C.ncard = 1 := by rw [hC_eq, Set.ncard_singleton]
  have hS3_eq : S3 = A ∪ B ∪ C := by
    ext β; simp only [S3, A, B, C, Set.mem_union, Set.mem_ofPred_eq]; tauto
  have hS2_eq : S2 = A ∪ B := by
    ext β; simp only [S2, A, B, Set.mem_union, Set.mem_ofPred_eq]; tauto
  have hS3_fin : S3.Finite := hS3_eq ▸ (hA.1.union hB_fin).union hC_fin
  have hS2_fin : S2.Finite := hS2_eq ▸ hA.1.union hB_fin
  by_cases hΓ : Γ = 0
  · subst hΓ
    have hpi2_mem : Real.pi / 2 ∈ Set.Ioo betaZero (Real.pi - betaZero) :=
      ⟨betaZero_lt_pi_div_two, by linarith [betaZero_lt_pi_div_two]⟩
    have hpi2_Icc : Real.pi / 2 ∈ betaIntervalOne := ⟨hpi2_mem.1.le, hpi2_mem.2.le⟩
    have hf0 : fOpp (Real.cos (Real.pi / 2)) = 0 ∧ fNeg D (Real.cos (Real.pi / 2)) = 0 ∧
        fPos D (Real.cos (Real.pi / 2)) = 0 := by
      simp [Real.cos_pi_div_two, fOpp, fNeg, fPos, gRatioOne, gRatioTwo]
    have hq := psiParams_eq_zero_iff_quotients (Γ := 0) hD hpi2_mem
    have hpi2A : Real.pi / 2 ∈ A := ⟨hpi2_Icc, hq.2.2.mpr hf0.2.2⟩
    have hB_sub : B ⊆ A := fun x hx ↦
      (hB_uniq x hx).trans (hB_uniq _ ⟨hpi2_Icc, hq.2.1.mpr hf0.2.1⟩).symm ▸ hpi2A
    have hC_sub : C ⊆ A := fun x hx ↦
      (hC_uniq x hx).trans (hC_uniq _ ⟨hpi2_Icc, hq.1.mpr hf0.1⟩).symm ▸ hpi2A
    have hA3 : A.ncard = 3 := hA.2.2.2 rfl
    refine ⟨hS3_fin, ?_, fun h ↦ (h rfl).elim, hS2_fin, ?_⟩
    · rw [hS3_eq, Set.union_eq_left.mpr hB_sub, Set.union_eq_left.mpr hC_sub, hA3]; simp
    · rw [hS2_eq, Set.union_eq_left.mpr hB_sub, hA3]; simp
  · have h_mem_Ioo : ∀ {s1 s2 β}, β ∈ betaIntervalOne → psiParams s1 s2 D Γ β = 0 →
        β ∈ Set.Ioo betaZero (Real.pi - betaZero) := fun hβ hz ↦
      ⟨lt_of_le_of_ne hβ.1 (fun h ↦ psiParams_ne_zero_betaZero _ _ _ _ (h ▸ hz)),
       lt_of_le_of_ne hβ.2 (fun h ↦ psiParams_ne_zero_pi_sub_betaZero _ _ _ _ (h.symm ▸ hz))⟩
    have hg2_ne : ∀ β ∈ Set.Ioo betaZero (Real.pi - betaZero),
        (fPos D (Real.cos β) = Γ ∨ fNeg D (Real.cos β) = Γ ∨ fOpp (Real.cos β) = Γ) →
        gRatioTwo (Real.cos β) ≠ 0 := by
      intro β hβ hval hg2
      have hb := mem_uIoo_bounds (bijOn_cos_betaIoo_uIoo.mapsTo hβ)
      have hnum : Real.cos β * Real.sqrt (1 - Real.cos β ^ 2) = 0 := by
        rw [gRatioTwo, div_eq_zero_iff] at hg2
        exact hg2.resolve_right (Real.sqrt_pos.mpr hb.2.1).ne'
      have hcos0 : Real.cos β = 0 :=
        (mul_eq_zero.mp hnum).resolve_right (Real.sqrt_pos.mpr hb.2.2).ne'
      have hf0 : fPos D 0 = 0 ∧ fNeg D 0 = 0 ∧ fOpp 0 = 0 := by
        simp [fPos, fNeg, fOpp, gRatioOne, gRatioTwo]
      rw [hcos0] at hval; rcases hval with h | h | h <;> [exact hΓ (h.symm.trans hf0.1);
        exact hΓ (h.symm.trans hf0.2.1); exact hΓ (h.symm.trans hf0.2.2)]
    have hdisjAB : Disjoint A B := Set.disjoint_left.mpr fun β hAβ hBβ ↦ by
      have hβ := h_mem_Ioo hAβ.1 hAβ.2; have hq := psiParams_eq_zero_iff_quotients (Γ := Γ) hD hβ
      have hdiff : (4 / Real.sqrt D) * gRatioTwo (Real.cos β) = 0 := by
        have hsub : fPos D (Real.cos β) - fNeg D (Real.cos β) = 0 := by
          linarith [hq.2.2.mp hAβ.2, hq.2.1.mp hBβ.2]
        rw [fPos, fNeg] at hsub; linarith
      exact hg2_ne β hβ (Or.inl (hq.2.2.mp hAβ.2))
        ((mul_eq_zero.mp hdiff).resolve_left (by positivity))
    have hdisjAC : Disjoint A C := Set.disjoint_left.mpr fun β hAβ hCβ ↦ by
      have hβ := h_mem_Ioo hAβ.1 hAβ.2; have hq := psiParams_eq_zero_iff_quotients (Γ := Γ) hD hβ
      have hdiff : (4 / Real.sqrt D) * gRatioTwo (Real.cos β) = 0 := by
        have hsub : fPos D (Real.cos β) - fOpp (Real.cos β) = 0 := by
          linarith [hq.2.2.mp hAβ.2, hq.1.mp hCβ.2]
        rw [fPos, fOpp] at hsub; linarith
      exact hg2_ne β hβ (Or.inl (hq.2.2.mp hAβ.2))
        ((mul_eq_zero.mp hdiff).resolve_left (by positivity))
    have hdisjBC : Disjoint B C := Set.disjoint_left.mpr fun β hBβ hCβ ↦ by
      have hβ := h_mem_Ioo hBβ.1 hBβ.2; have hq := psiParams_eq_zero_iff_quotients (Γ := Γ) hD hβ
      have hdiff : (4 / Real.sqrt D) * gRatioTwo (Real.cos β) = 0 := by
        have hsub : fOpp (Real.cos β) - fNeg D (Real.cos β) = 0 := by
          linarith [hq.2.1.mp hBβ.2, hq.1.mp hCβ.2]
        rw [fNeg, fOpp] at hsub; linarith
      exact hg2_ne β hβ (Or.inr (Or.inl (hq.2.1.mp hBβ.2)))
        ((mul_eq_zero.mp hdiff).resolve_left (by positivity))
    have hS2_card : S2.ncard = A.ncard + 1 := by
      rw [hS2_eq, Set.ncard_union_eq hdisjAB hA.1 hB_fin, hB_card]
    have hS3_card : S3.ncard = A.ncard + 2 := by
      rw [hS3_eq, Set.ncard_union_eq (Disjoint.union_left hdisjAC hdisjBC)
          (hA.1.union hB_fin) hC_fin, Set.ncard_union_eq hdisjAB hA.1 hB_fin, hB_card, hC_card]
    have hA_cases : A.ncard = 1 ∨ A.ncard = 2 ∨ A.ncard = 3 := by
      have h1 : 1 ≤ A.ncard := hA.2.1; have h3 : A.ncard ≤ 3 := hA.2.2.1; omega
    refine ⟨hS3_fin, ?_, fun _ ↦ hS3_card, hS2_fin, ?_⟩
    · rw [hS3_card]; rcases hA_cases with h | h | h <;> · rw [h]; simp
    · rw [hS2_card]; rcases hA_cases with h | h | h <;> · rw [h]; simp

/-- Distinct-angle root counting on `betaIntervalOne ∪ betaIntervalTwo`: when
`0 < 1 + e * cos θ < 4`, the set of angles `β` solving at least one of the three reduced
branches is finite and has cardinality in `{6, 8, 10}` (in particular between `6` and `10`). -/
theorem corollary2_distinct_angle_count {e θ : ℝ}
    (hD : 0 < 1 + e * Real.cos θ) (hD4 : 1 + e * Real.cos θ < 4) :
    let U := betaIntervalOne ∪ betaIntervalTwo
    let S := {β ∈ U | psiPos e θ β = 0 ∨ psiNeg e θ β = 0 ∨ psiOpp e θ β = 0}
    S.Finite ∧ S.ncard ∈ ({6, 8, 10} : Set ℕ) ∧ 6 ≤ S.ncard ∧ S.ncard ≤ 10 := by
  intro U S
  have htr := finite_and_ncard_union_pi_shift
    (P := fun β ↦ psiPos e θ β = 0 ∨ psiNeg e θ β = 0 ∨ psiOpp e θ β = 0)
    (fun β ↦ by simp only [psiPos_pi_shift, psiNeg_pi_shift, psiOpp_pi_shift])
  have h1 := distinct_betaIntervalOne_stats (e * Real.sin θ / (1 + e * Real.cos θ)) hD hD4
  have hS1_eq : {β ∈ betaIntervalOne | psiPos e θ β = 0 ∨ psiNeg e θ β = 0 ∨ psiOpp e θ β = 0} =
      {β ∈ betaIntervalOne |
        psiParams 1 1 (1 + e * Real.cos θ) (e * Real.sin θ / (1 + e * Real.cos θ)) β = 0 ∨
        psiParams (-1) (-1) (1 + e * Real.cos θ) (e * Real.sin θ / (1 + e * Real.cos θ)) β = 0 ∨
        psiParams 1 (-1) (1 + e * Real.cos θ) (e * Real.sin θ / (1 + e * Real.cos θ)) β = 0} := by
    simp_rw [psiPos_def, psiNeg_def, psiOpp_def, psiGeneral_eq_psiParams]
  have hfin : S.Finite := htr.1.mpr (hS1_eq ▸ h1.1)
  have hmem : S.ncard ∈ ({6, 8, 10} : Set ℕ) := by
    rw [htr.2, hS1_eq]; rcases h1.2.1 with h | h | h <;> · rw [h]; simp
  refine ⟨hfin, hmem, ?_, ?_⟩ <;> rcases hmem with h | h | h <;> rw [h] <;> norm_num

/-- Elliptic-orbit specialization of `corollary2_distinct_angle_count` for `0 ≤ e < 1`. -/
theorem corollary2_distinct_angle_count_elliptic {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (θ : ℝ) :
    let U := betaIntervalOne ∪ betaIntervalTwo
    let S := {β ∈ U | psiPos e θ β = 0 ∨ psiNeg e θ β = 0 ∨ psiOpp e θ β = 0}
    S.Finite ∧ S.ncard ∈ ({6, 8, 10} : Set ℕ) ∧ 6 ≤ S.ncard ∧ S.ncard ≤ 10 :=
  have ⟨hD, hD4⟩ := elliptic_denominator_bounds he0 he1 θ
  corollary2_distinct_angle_count hD hD4

/-- Coupled-branch distinct-angle root counting on `betaIntervalOne ∪ betaIntervalTwo` for the
same-sign branches `psiPos` and `psiNeg`: when `0 < 1 + e * cos θ < 4`, the zero union is
finite with cardinality in `{4, 6, 8}` (between `4` and `8`). -/
theorem coupled_distinct_angle_count {e θ : ℝ}
    (hD : 0 < 1 + e * Real.cos θ) (hD4 : 1 + e * Real.cos θ < 4) :
    let U := betaIntervalOne ∪ betaIntervalTwo
    let S := {β ∈ U | psiPos e θ β = 0 ∨ psiNeg e θ β = 0}
    S.Finite ∧ S.ncard ∈ ({4, 6, 8} : Set ℕ) ∧ 4 ≤ S.ncard ∧ S.ncard ≤ 8 := by
  intro U S
  have htr := finite_and_ncard_union_pi_shift
    (P := fun β ↦ psiPos e θ β = 0 ∨ psiNeg e θ β = 0)
    (fun β ↦ by simp only [psiPos_pi_shift, psiNeg_pi_shift])
  have h1 := distinct_betaIntervalOne_stats (e * Real.sin θ / (1 + e * Real.cos θ)) hD hD4
  have hS1_eq : {β ∈ betaIntervalOne | psiPos e θ β = 0 ∨ psiNeg e θ β = 0} =
      {β ∈ betaIntervalOne |
        psiParams 1 1 (1 + e * Real.cos θ) (e * Real.sin θ / (1 + e * Real.cos θ)) β = 0 ∨
        psiParams (-1) (-1) (1 + e * Real.cos θ) (e * Real.sin θ / (1 + e * Real.cos θ)) β = 0} :=
    by simp_rw [psiPos_def, psiNeg_def, psiGeneral_eq_psiParams]
  have hfin : S.Finite := htr.1.mpr (hS1_eq ▸ h1.2.2.2.1)
  have hmem : S.ncard ∈ ({4, 6, 8} : Set ℕ) := by
    rw [htr.2, hS1_eq]; rcases h1.2.2.2.2 with h | h | h <;> · rw [h]; simp
  refine ⟨hfin, hmem, ?_, ?_⟩ <;> rcases hmem with h | h | h <;> rw [h] <;> norm_num

/-- Elliptic-orbit specialization of `coupled_distinct_angle_count` for `0 ≤ e < 1`. -/
theorem coupled_distinct_angle_count_elliptic {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (θ : ℝ) :
    let U := betaIntervalOne ∪ betaIntervalTwo
    let S := {β ∈ U | psiPos e θ β = 0 ∨ psiNeg e θ β = 0}
    S.Finite ∧ S.ncard ∈ ({4, 6, 8} : Set ℕ) ∧ 4 ≤ S.ncard ∧ S.ncard ≤ 8 :=
  have ⟨hD, hD4⟩ := elliptic_denominator_bounds he0 he1 θ
  coupled_distinct_angle_count hD hD4

end CorollaryTwo

section Witnesses

private lemma mem_betaIntervalOne_pi_div_two : Real.pi / 2 ∈ betaIntervalOne :=
  ⟨betaZero_lt_pi_div_two.le, by linarith [betaZero_lt_pi_div_two]⟩

/-- Attainment witness at `e = 0, θ = 0` (`Γ = 0`): on `betaIntervalOne ∪ betaIntervalTwo`, the
branch-summed root count equals `10` (attaining the upper bound) while the distinct-angle root
count equals `6` (attaining the lower bound). -/
theorem circular_branch_and_distinct_count_witness :
    let U := betaIntervalOne ∪ betaIntervalTwo
    ({β ∈ U | psiPos 0 0 β = 0}.ncard + {β ∈ U | psiNeg 0 0 β = 0}.ncard +
        {β ∈ U | psiOpp 0 0 β = 0}.ncard = 10) ∧
      ({β ∈ U | psiPos 0 0 β = 0 ∨ psiNeg 0 0 β = 0 ∨ psiOpp 0 0 β = 0}.ncard = 6) := by
  intro U; have hD : (0 : ℝ) < 1 + 0 * Real.cos 0 := by norm_num
  have htrPos := finite_and_ncard_union_pi_shift (P := fun β ↦ psiPos 0 0 β = 0)
    (fun β ↦ by rw [psiPos_pi_shift])
  have htrNeg := finite_and_ncard_union_pi_shift (P := fun β ↦ psiNeg 0 0 β = 0)
    (fun β ↦ by rw [psiNeg_pi_shift])
  have htrOpp := finite_and_ncard_union_pi_shift (P := fun β ↦ psiOpp 0 0 β = 0)
    (fun β ↦ by rw [psiOpp_pi_shift])
  have htrUnion := finite_and_ncard_union_pi_shift
    (P := fun β ↦ psiPos 0 0 β = 0 ∨ psiNeg 0 0 β = 0 ∨ psiOpp 0 0 β = 0)
    (fun β ↦ by simp only [psiPos_pi_shift, psiNeg_pi_shift, psiOpp_pi_shift])
  have hPos_card : {β ∈ betaIntervalOne | psiPos 0 0 β = 0}.ncard = 3 := by
    have heq : {β ∈ betaIntervalOne | psiPos 0 0 β = 0} =
        {β ∈ betaIntervalOne | psiParams 1 1 1 0 β = 0} := by
      simp_rw [psiPos_def, psiGeneral_eq_psiParams]; norm_num
    rw [heq]; exact (psiParamsPos_betaIntervalOne_stats (D := 1) 0 one_pos (by norm_num)).2.2.2 rfl
  have hNeg_card := ncard_zeros_psiNeg_betaIntervalOne hD
  have hOpp_card := ncard_zeros_psiOpp_betaIntervalOne hD
  have hUnion1 : {β ∈ betaIntervalOne |
      psiPos 0 0 β = 0 ∨ psiNeg 0 0 β = 0 ∨ psiOpp 0 0 β = 0}.ncard = 3 := by
    have hpi2 := mem_betaIntervalOne_pi_div_two
    have hzNeg : psiNeg 0 0 (Real.pi / 2) = 0 := by simp [psiNeg_eq, Real.cos_pi_div_two]
    have hzOpp : psiOpp 0 0 (Real.pi / 2) = 0 := by simp [psiOpp_eq, Real.cos_pi_div_two]
    have hzPos : psiPos 0 0 (Real.pi / 2) = 0 := by simp [psiPos_eq, Real.cos_pi_div_two]
    obtain ⟨_, _, huniqN⟩ := existsUnique_psiNeg_eq_zero_betaIntervalOne hD
    obtain ⟨_, _, huniqO⟩ := existsUnique_psiOpp_eq_zero_betaIntervalOne hD
    have heqPos : {β ∈ betaIntervalOne |
        psiPos 0 0 β = 0 ∨ psiNeg 0 0 β = 0 ∨ psiOpp 0 0 β = 0} =
        {β ∈ betaIntervalOne | psiPos 0 0 β = 0} := by
      ext β; simp only [Set.mem_ofPred_eq]
      refine ⟨fun ⟨hβ, h⟩ ↦ ⟨hβ, ?_⟩, fun ⟨hβ, h⟩ ↦ ⟨hβ, Or.inl h⟩⟩
      rcases h with h | h | h
      · exact h
      · rw [(huniqN β ⟨hβ, h⟩).trans (huniqN _ ⟨hpi2, hzNeg⟩).symm]; exact hzPos
      · rw [(huniqO β ⟨hβ, h⟩).trans (huniqO _ ⟨hpi2, hzOpp⟩).symm]; exact hzPos
    rw [heqPos, hPos_card]
  exact ⟨by rw [htrPos.2, htrNeg.2, htrOpp.2, hPos_card, hNeg_card, hOpp_card],
    by rw [htrUnion.2, hUnion1]⟩

private lemma fPos_one_eq_mul {u : ℝ} (hu : 0 < 1 - 3 * u ^ 2) :
    fPos 1 u = (-2 + 4 * Real.sqrt (1 - 3 * u ^ 2)) *
      (u * Real.sqrt (1 - u ^ 2) / (1 - 3 * u ^ 2)) := by
  have hne : Real.sqrt (1 - 3 * u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  have hsq : Real.sqrt (1 - 3 * u ^ 2) * Real.sqrt (1 - 3 * u ^ 2) = 1 - 3 * u ^ 2 :=
    Real.mul_self_sqrt hu.le
  rw [fPos, gRatioOne, gRatioTwo, Real.sqrt_one, div_one]; set r := Real.sqrt (1 - 3 * u ^ 2)
  have hterm : u * Real.sqrt (1 - u ^ 2) / r = r * (u * Real.sqrt (1 - u ^ 2) / (1 - 3 * u ^ 2)) :=
    by rw [← mul_div_mul_left _ _ hne, hsq]; ring
  rw [hterm]; ring

/-- Attainment witness at `e = 1 / 5, θ = π / 2`: `0 ≤ e < 1` and the distinct-angle root
count on `betaIntervalOne ∪ betaIntervalTwo` equals `10` (attaining the upper bound). -/
theorem elliptic_ten_distinct_roots_witness :
    let e : ℝ := 1 / 5
    let θ : ℝ := Real.pi / 2
    let U := betaIntervalOne ∪ betaIntervalTwo
    (0 ≤ e ∧ e < 1) ∧
      {β ∈ U | psiPos e θ β = 0 ∨ psiNeg e θ β = 0 ∨ psiOpp e θ β = 0}.ncard = 10 := by
  intro e θ U; refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  have hD : 1 + e * Real.cos θ = 1 := by simp [e, θ, Real.cos_pi_div_two]
  have hG : e * Real.sin θ / (1 + e * Real.cos θ) = 1 / 5 := by
    simp [e, θ, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hf_neg57 : 1 / 5 < fPos 1 (-57 / 100 : ℝ) := by
    rw [fPos_one_eq_mul (by norm_num)]
    have hrt13 : Real.sqrt (1 - 3 * (-57 / 100 : ℝ) ^ 2) < 1 / 4 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hrt1u : (1 / 2 : ℝ) < Real.sqrt (1 - (-57 / 100 : ℝ) ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have h1 : (-57 / 100 : ℝ) * Real.sqrt (1 - (-57 / 100 : ℝ) ^ 2) /
        (1 - 3 * (-57 / 100 : ℝ) ^ 2) < -1 := by rw [div_lt_iff₀ (by norm_num)]; nlinarith
    nlinarith
  have hf_0 : fPos 1 (0 : ℝ) = 0 := by simp [fPos, gRatioOne, gRatioTwo]
  have hf_14 : 1 / 5 < fPos 1 (1 / 4 : ℝ) := by
    rw [fPos_one_eq_mul (by norm_num)]
    have hrt13 : (7 / 8 : ℝ) < Real.sqrt (1 - 3 * (1 / 4 : ℝ) ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have hrt1u : (3 / 4 : ℝ) < Real.sqrt (1 - (1 / 4 : ℝ) ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have h1 : (3 / 16 : ℝ) / (13 / 16) <
        (1 / 4 : ℝ) * Real.sqrt (1 - (1 / 4 : ℝ) ^ 2) / (1 - 3 * (1 / 4 : ℝ) ^ 2) := by
      rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
    nlinarith
  have hf_12 : fPos 1 (1 / 2 : ℝ) = 0 := by
    rw [fPos_one_eq_mul (by norm_num), show (1 - 3 * (1 / 2 : ℝ) ^ 2) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  have hsub_of : ∀ {a b : ℝ}, (-a) ^ 2 < 1 / 3 → b ^ 2 < 1 / 3 →
      Set.Icc a b ⊆ Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3)) := fun ha hb _ hx ↦
    ⟨lt_of_lt_of_le (by linarith [Real.lt_sqrt_of_sq_lt ha]) hx.1,
     lt_of_le_of_lt hx.2 (Real.lt_sqrt_of_sq_lt hb)⟩
  have hsub1 : Set.Icc (-57 / 100 : ℝ) 0 ⊆ Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3)) :=
    hsub_of (by norm_num) (by norm_num)
  have hsub2 : Set.Icc (0 : ℝ) (1 / 4) ⊆ Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3)) :=
    hsub_of (by norm_num) (by norm_num)
  have hsub3 : Set.Icc (1 / 4 : ℝ) (1 / 2) ⊆ Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3)) :=
    hsub_of (by norm_num) (by norm_num)
  obtain ⟨u1, hu1, hu1_val⟩ := intermediate_value_Icc' (by norm_num : (-57 / 100 : ℝ) ≤ 0)
    ((continuousOn_fPos 1).mono hsub1)
    (show (1 / 5 : ℝ) ∈ Set.Icc (fPos 1 0) (fPos 1 (-57 / 100)) from ⟨by linarith, by linarith⟩)
  obtain ⟨u2, hu2, hu2_val⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 4)
    ((continuousOn_fPos 1).mono hsub2)
    (show (1 / 5 : ℝ) ∈ Set.Icc (fPos 1 0) (fPos 1 (1 / 4)) from ⟨by linarith, by linarith⟩)
  obtain ⟨u3, hu3, hu3_val⟩ := intermediate_value_Icc' (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
    ((continuousOn_fPos 1).mono hsub3)
    (show (1 / 5 : ℝ) ∈ Set.Icc (fPos 1 (1 / 2)) (fPos 1 (1 / 4)) from ⟨by linarith, by linarith⟩)
  have hu1_lt0 : u1 < 0 := lt_of_le_of_ne hu1.2 (fun h ↦ by linarith [h ▸ hu1_val])
  have hu2_gt0 : 0 < u2 := lt_of_le_of_ne hu2.1 (fun h ↦ by linarith [h ▸ hu2_val])
  have hu2_lt14 : u2 < 1 / 4 := lt_of_le_of_ne hu2.2 (fun h ↦ by linarith [h ▸ hu2_val])
  have hu3_gt14 : 1 / 4 < u3 := lt_of_le_of_ne hu3.1 (fun h ↦ by linarith [h ▸ hu3_val])
  have hu_stats := fPos_finite_and_bounds_u (D := 1) one_pos (by norm_num) (1 / 5)
  have hsub3_u : ({u1, u2, u3} : Set ℝ) ⊆
      {u ∈ Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3)) | fPos 1 u = 1 / 5} := by
    intro u hu; rcases hu with rfl | rfl | rfl
    · exact ⟨hsub1 hu1, hu1_val⟩
    · exact ⟨hsub2 hu2, hu2_val⟩
    · exact ⟨hsub3 hu3, hu3_val⟩
  have hcard3_u : ({u1, u2, u3} : Set ℝ).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [show u1 ≠ u2 by linarith, show u1 ≠ u3 by linarith]),
      Set.ncard_insert_of_notMem (by simp [show u2 ≠ u3 by linarith]), Set.ncard_singleton]
  have hSu_card :
      {u ∈ Set.Ioo (-Real.sqrt (1 / 3)) (Real.sqrt (1 / 3)) | fPos 1 u = 1 / 5}.ncard = 3 := by
    have hge := hcard3_u ▸ Set.ncard_le_ncard hsub3_u hu_stats.1
    have hle := hu_stats.2.2.1; change _ ≤ 3 at hle; omega
  have hbij := bijOn_zeros_Ioo_to_uIoo (Q := fun β ↦ psiParams 1 1 1 (1 / 5) β = 0)
    (R := fun u ↦ fPos 1 u = 1 / 5) (fun β hβ ↦ (psiParams_eq_zero_iff_quotients one_pos hβ).2.2)
  have hA_card : {β ∈ betaIntervalOne | psiParams 1 1 1 (1 / 5) β = 0}.ncard = 3 := by
    rw [zero_set_Icc_eq_Ioo, hbij.ncard_eq, hSu_card]
  have hstats := distinct_betaIntervalOne_stats (D := 1) (1 / 5) one_pos (by norm_num)
  have hUnion1 : {β ∈ betaIntervalOne |
      psiPos e θ β = 0 ∨ psiNeg e θ β = 0 ∨ psiOpp e θ β = 0}.ncard = 5 := by
    have hS1_eq : {β ∈ betaIntervalOne |
        psiPos e θ β = 0 ∨ psiNeg e θ β = 0 ∨ psiOpp e θ β = 0} =
        {β ∈ betaIntervalOne | psiParams 1 1 1 (1 / 5) β = 0 ∨
          psiParams (-1) (-1) 1 (1 / 5) β = 0 ∨ psiParams 1 (-1) 1 (1 / 5) β = 0} := by
      ext β
      simp only [Set.mem_ofPred_eq, psiPos_def, psiNeg_def, psiOpp_def, psiGeneral_eq_psiParams]
      rw [hD]; simp only [e, θ, Real.sin_pi_div_two]; norm_num
    rw [hS1_eq, hstats.2.2.1 (by norm_num), hA_card]
  have htrUnion := finite_and_ncard_union_pi_shift
    (P := fun β ↦ psiPos e θ β = 0 ∨ psiNeg e θ β = 0 ∨ psiOpp e θ β = 0)
    (fun β ↦ by simp only [psiPos_pi_shift, psiNeg_pi_shift, psiOpp_pi_shift])
  rw [htrUnion.2, hUnion1]

/-- Hyperbolic sharpness witness at `e = 4, θ = 0` (`1 + e * cos θ = 5 ≥ 4`): the distinct-angle
zero set on `betaIntervalOne ∪ betaIntervalTwo` is `{π / 2, 3 * π / 2}`, which has cardinality `2`
rather than `≥ 6`. -/
theorem hyperbolic_two_distinct_roots_witness :
    let U := betaIntervalOne ∪ betaIntervalTwo
    {β ∈ U | psiPos 4 0 β = 0 ∨ psiNeg 4 0 β = 0 ∨ psiOpp 4 0 β = 0} =
        {Real.pi / 2, 3 * Real.pi / 2} ∧
      {β ∈ U | psiPos 4 0 β = 0 ∨ psiNeg 4 0 β = 0 ∨ psiOpp 4 0 β = 0}.ncard = 2 := by
  intro U
  have hI1 : {β ∈ betaIntervalOne | psiPos 4 0 β = 0 ∨ psiNeg 4 0 β = 0 ∨ psiOpp 4 0 β = 0} =
      {Real.pi / 2} := by
    ext β; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hβ, hzero⟩
      have hIoo : β ∈ Set.Ioo betaZero (Real.pi - betaZero) := by
        refine ⟨lt_of_le_of_ne hβ.1 fun h ↦ ?_, lt_of_le_of_ne hβ.2 fun h ↦ ?_⟩
        · subst h; rcases hzero with hz | hz | hz
          · exact psiGeneral_ne_zero_betaZero 1 1 4 0 hz
          · exact psiGeneral_ne_zero_betaZero (-1) (-1) 4 0 hz
          · exact psiGeneral_ne_zero_betaZero 1 (-1) 4 0 hz
        · have h' : Real.pi - betaZero = β := h.symm
          rw [← h'] at hzero; rcases hzero with hz | hz | hz
          · exact psiGeneral_ne_zero_pi_sub_betaZero 1 1 4 0 hz
          · exact psiGeneral_ne_zero_pi_sub_betaZero (-1) (-1) 4 0 hz
          · exact psiGeneral_ne_zero_pi_sub_betaZero 1 (-1) 4 0 hz
      have hsin := (sin_eq_sqrt_of_mem_betaIoo hIoo).1
      have hcos0 : Real.cos β = 0 := by
        have hlt1 : 1 - 3 * (Real.cos β) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.cos β)]
        have hrt_lt : 2 * Real.sqrt ((1 - 3 * (Real.cos β) ^ 2) / (1 + 4)) < 1 := by
          rw [mul_comm, ← lt_div_iff₀ two_pos, Real.sqrt_lt' (by norm_num)]; linarith
        have hfactor : ∀ a b : ℝ, (a * Real.cos β * Real.sin β) * b = 0 → a ≠ 0 → b ≠ 0 →
            Real.cos β = 0 := fun a b h ha hb ↦ by
          have h1 : a * Real.cos β * Real.sin β = 0 := (mul_eq_zero.mp h).resolve_right hb
          have h2 : a * Real.cos β = 0 := (mul_eq_zero.mp h1).resolve_right hsin.ne'
          exact (mul_eq_zero.mp h2).resolve_left ha
        rcases hzero with hz | hz | hz
        · simp only [psiPos_eq, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, zero_div,
            sub_zero] at hz
          exact hfactor 2 _ hz (by norm_num) (by linarith)
        · simp only [psiNeg_eq, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, zero_div,
            sub_zero] at hz
          have hnn : 0 ≤ Real.sqrt ((1 - 3 * Real.cos β ^ 2) / (1 + 4)) := Real.sqrt_nonneg _
          exact hfactor 2 _ hz (by norm_num) (by linarith)
        · simp only [psiOpp_eq, Real.sin_zero, mul_zero, zero_div, sub_zero] at hz
          exact hfactor (-2) 1 (by linarith) (by norm_num) one_ne_zero
      exact Real.strictAntiOn_cos.injOn
        ⟨betaZero_pos.le.trans hβ.1, hβ.2.trans (by linarith [betaZero_pos])⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (hcos0.trans Real.cos_pi_div_two.symm)
    · rintro rfl; exact ⟨mem_betaIntervalOne_pi_div_two,
        Or.inr (Or.inr (by simp [psiOpp_eq, Real.cos_pi_div_two]))⟩
  have hSet : {β ∈ U | psiPos 4 0 β = 0 ∨ psiNeg 4 0 β = 0 ∨ psiOpp 4 0 β = 0} =
      {Real.pi / 2, 3 * Real.pi / 2} := by
    ext β
    simp only [U, Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hβ1 | hβ2, hz⟩
      · left; exact (hI1.subset ⟨hβ1, hz⟩)
      · right
        have hsub : β - Real.pi ∈ betaIntervalOne := by
          rw [← add_pi_mem_betaIntervalTwo_iff, sub_add_cancel]; exact hβ2
        have hz' : psiPos 4 0 (β - Real.pi) = 0 ∨ psiNeg 4 0 (β - Real.pi) = 0 ∨
            psiOpp 4 0 (β - Real.pi) = 0 := by
          rw [← psiPos_pi_shift 4 0 (β - Real.pi), ← psiNeg_pi_shift 4 0 (β - Real.pi),
            ← psiOpp_pi_shift 4 0 (β - Real.pi)]; simpa using hz
        have hmem : β - Real.pi ∈ ({Real.pi / 2} : Set ℝ) := hI1 ▸ ⟨hsub, hz'⟩
        rw [Set.mem_singleton_iff] at hmem; linarith
    · rintro (rfl | rfl)
      · exact ⟨Or.inl mem_betaIntervalOne_pi_div_two,
          Or.inr (Or.inr (by simp [psiOpp_eq, Real.cos_pi_div_two]))⟩
      · refine ⟨Or.inr ?_, Or.inr (Or.inr ?_)⟩
        · rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring]
          exact add_pi_mem_betaIntervalTwo_iff.mpr mem_betaIntervalOne_pi_div_two
        · rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, psiOpp_pi_shift]
          simp [psiOpp_eq, Real.cos_pi_div_two]
  exact ⟨hSet, by rw [hSet, Set.ncard_pair (by linarith [Real.pi_pos])]⟩

end Witnesses

end Papers.arxiv_2311_04123
