module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenz Frühwirth, Manuel Hauke, "On the
   metric upper density of Birkhoff sums for irrational rotations", arXiv:2303.15992,
   https://arxiv.org/abs/2303.15992, DOI: https://doi.org/10.1088/1361-6544/ad086f. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
 -/

public import Papers.arxiv_2303_15992.DiscontinuousCases
public import Papers.arxiv_2303_15992.GrowthReduction

import PaperLib.Algebra.GeneralisedGaussKuzmin.KhintchineLevy
import Papers.arxiv_2303_15992.DensityWindows
import Papers.arxiv_2303_15992.DiscontinuousRefined
import Papers.arxiv_2303_15992.OstrowskiComboDensity
import Papers.arxiv_2303_15992.RefinedBorelBernstein

/-!
# Proposition 3.4: Upper Density 1 for Contiguous Rational-Interval Differences

This module formalizes **Proposition 3.4** (`\label{upp_dens_wo_cond}`, lines 469–479 & Appendix
lines 1390–1465) and its companion **Remark** (`[1/4, 1/2] - [1/2, 3/4]`, lines 480–482) of
Frühwirth and Hauke (`arXiv:2303.15992`):

- `adjRatIntervalDiff`, `adjRatIntervalDiff_def`, `adjRatIntervalDiff_periodic`: the contiguous
  two-interval observable `1_{[r₁/s₁, r₂/s₂]}(Int.fract x) - 1_{[r₂/s₂, r₃/s₃]}(Int.fract x)`
  (`\label{counterexample_form}`).
- `ae_restrict_Ico_adjRatIntervalDiff_upperNaturalDensity_eq_one` (plus `_of_tendsto` and
  `_of_eventually_le` specializations): Proposition 3.4 across all 4 denominator divisibility cases
  and all rational shifts `q : ℚ`.
- `quarter_half_threeQuarters_moments_and_density`: the `[1/4, 1/2] - [1/2, 3/4]` Remark, exhibiting
  vanishing `totalBreakJump`, `meanJumpMoment`, and `tailJumpMoment` alongside upper density `1`.

## Formalization notes

None.
-/

@[expose] public section

open Dynamics Finset Filter Function GenContFract MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2303_15992

/-! ### 1. Contiguous Two-Interval Observable and Centering Equivalence -/

section ContiguousObservable

/-- Contiguous two-interval difference observable on the circle:
`1_{[r₁/s₁, r₂/s₂]}(Int.fract x) - 1_{[r₂/s₂, r₃/s₃]}(Int.fract x)`. -/
noncomputable def adjRatIntervalDiff (r₁ s₁ r₂ s₂ r₃ s₃ : ℕ) (x : ℝ) : ℝ :=
  (Set.Icc ((r₁ : ℝ) / s₁) ((r₂ : ℝ) / s₂)).indicator 1 (Int.fract x) -
    (Set.Icc ((r₂ : ℝ) / s₂) ((r₃ : ℝ) / s₃)).indicator 1 (Int.fract x)

/-- Unfolding identity for `adjRatIntervalDiff`. -/
lemma adjRatIntervalDiff_def (r₁ s₁ r₂ s₂ r₃ s₃ : ℕ) (x : ℝ) :
    adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃ x =
      (Set.Icc ((r₁ : ℝ) / s₁) ((r₂ : ℝ) / s₂)).indicator 1 (Int.fract x) -
        (Set.Icc ((r₂ : ℝ) / s₂) ((r₃ : ℝ) / s₃)).indicator 1 (Int.fract x) := rfl

lemma adjRatIntervalDiff_periodic (r₁ s₁ r₂ s₂ r₃ s₃ : ℕ) :
    Function.Periodic (adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃) 1 := fun x ↦ by
  simp only [adjRatIntervalDiff_def, Int.fract_add_one]

private noncomputable def adjRatHalfOpenCentered (r₁ s₁ r₂ s₂ r₃ s₃ : ℕ) (x : ℝ) : ℝ :=
  ((Set.Ico ((r₁ : ℝ) / s₁) ((r₂ : ℝ) / s₂)).indicator 1 (Int.fract x) -
      ((r₂ : ℝ) / s₂ - (r₁ : ℝ) / s₁)) -
    ((Set.Ico ((r₂ : ℝ) / s₂) ((r₃ : ℝ) / s₃)).indicator 1 (Int.fract x) -
      ((r₃ : ℝ) / s₃ - (r₂ : ℝ) / s₂))

private noncomputable def adjBlockWeight (r₁ s₁ r₂ s₂ r₃ s₃ K q : ℕ) : ℝ :=
  Int.fract (((r₁ : ℝ) / s₁) * (q : ℝ)) + (if Odd K ∧ s₁ ∣ q then 1 else 0) -
    2 * Int.fract (((r₂ : ℝ) / s₂) * (q : ℝ)) - 2 * (if Odd K ∧ s₂ ∣ q then (1 : ℝ) else 0) +
    Int.fract (((r₃ : ℝ) / s₃) * (q : ℝ)) + (if Odd K ∧ s₃ ∣ q then 1 else 0)

private lemma adjBlockWeight_symm (r₁ s₁ r₂ s₂ r₃ s₃ K q : ℕ) :
    adjBlockWeight r₃ s₃ r₂ s₂ r₁ s₁ K q = adjBlockWeight r₁ s₁ r₂ s₂ r₃ s₃ K q := by
  dsimp only [adjBlockWeight]; ring

private lemma integrableOn_indicator_Icc_fract_local (a b : ℝ) :
    IntegrableOn (fun x : ℝ ↦ (Set.Icc a b).indicator (1 : ℝ → ℝ) (Int.fract x))
      (Set.Ico (0 : ℝ) 1) := by
  have heq : Set.EqOn (fun x : ℝ ↦ (Set.Icc a b).indicator (1 : ℝ → ℝ) (Int.fract x))
      ((Set.Icc a b).indicator (1 : ℝ → ℝ)) (Set.Ico (0 : ℝ) 1) := fun x hx ↦ by
    dsimp only; rw [Int.fract_eq_self.mpr hx]
  exact ((integrableOn_const (hs := by simp)).indicator measurableSet_Icc).congr_fun
    heq.symm measurableSet_Ico

private lemma integrableOn_centered_indicator_Ico_local (a b : ℝ) :
    IntegrableOn (fun x : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract x) - (b - a))
      (Set.Ico (0 : ℝ) 1) := by
  have heq : Set.EqOn (fun x : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract x))
      ((Set.Ico a b).indicator (1 : ℝ → ℝ)) (Set.Ico (0 : ℝ) 1) := fun x hx ↦ by
    dsimp only; rw [Int.fract_eq_self.mpr hx]
  exact (((integrableOn_const (hs := by simp)).indicator measurableSet_Ico).congr_fun
    heq.symm measurableSet_Ico).sub (integrableOn_const (hs := by simp))

private lemma periodicBirkhoffSum_adjRatIntervalDiff_eq_centered {α : ℝ} (hα : Irrational α)
    {r₁ s₁ r₂ s₂ r₃ s₃ : ℕ} (h₁₂ : (r₁ : ℝ) / s₁ < (r₂ : ℝ) / s₂)
    (h₂₃ : (r₂ : ℝ) / s₂ < (r₃ : ℝ) / s₃) (h₃1 : (r₃ : ℝ) / s₃ ≤ 1) (q : ℚ) (N : ℕ) :
    periodicBirkhoffSum (adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃) α (q : ℝ) N =
      periodicBirkhoffSum (adjRatHalfOpenCentered r₁ s₁ r₂ s₂ r₃ s₃) α (q : ℝ) N := by
  let q₁ : ℚ := (r₁ : ℚ) / s₁; let q₂ : ℚ := (r₂ : ℚ) / s₂; let q₃ : ℚ := (r₃ : ℚ) / s₃
  have hq₁ : (q₁ : ℝ) = (r₁ : ℝ) / s₁ := by push_cast [q₁]; rfl
  have hq₂ : (q₂ : ℝ) = (r₂ : ℝ) / s₂ := by push_cast [q₂]; rfl
  have hq₃ : (q₃ : ℝ) = (r₃ : ℝ) / s₃ := by push_cast [q₃]; rfl
  have h1_nn : 0 ≤ (r₁ : ℝ) / s₁ := by positivity
  rw [show adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃ =
      fun x ↦ (Set.Icc ((r₁ : ℝ) / s₁) ((r₂ : ℝ) / s₂)).indicator 1 (Int.fract x) -
        (Set.Icc ((r₂ : ℝ) / s₂) ((r₃ : ℝ) / s₃)).indicator 1 (Int.fract x) from rfl,
    periodicBirkhoffSum_sub_fun (integrableOn_indicator_Icc_fract_local _ _)
      (integrableOn_indicator_Icc_fract_local _ _),
    show adjRatHalfOpenCentered r₁ s₁ r₂ s₂ r₃ s₃ =
      fun x ↦ ((Set.Ico ((r₁ : ℝ) / s₁) ((r₂ : ℝ) / s₂)).indicator 1 (Int.fract x) -
          ((r₂ : ℝ) / s₂ - (r₁ : ℝ) / s₁)) -
        ((Set.Ico ((r₂ : ℝ) / s₂) ((r₃ : ℝ) / s₃)).indicator 1 (Int.fract x) -
          ((r₃ : ℝ) / s₃ - (r₂ : ℝ) / s₂)) from rfl,
    periodicBirkhoffSum_sub_fun (integrableOn_centered_indicator_Ico_local _ _)
      (integrableOn_centered_indicator_Ico_local _ _),
    (periodicBirkhoffSum_indicator_Ico_fract_sub_eq h1_nn h₁₂.le (h₂₃.le.trans h₃1) α (q : ℝ) N).1,
    (periodicBirkhoffSum_indicator_Ico_fract_sub_eq (h1_nn.trans h₁₂.le) h₂₃.le h₃1 α (q : ℝ) N).1]
  have heq12 := periodicBirkhoffSum_indicator_Ico_fract_eq_Icc hα (a := q₁) (b := q₂)
    (by rwa [hq₁]) (by rw [hq₁, hq₂]; exact h₁₂.le) (by rw [hq₂]; exact h₂₃.le.trans h₃1) q N
  have heq23 := periodicBirkhoffSum_indicator_Ico_fract_eq_Icc hα (a := q₂) (b := q₃)
    (by rw [hq₂]; exact h1_nn.trans h₁₂.le) (by rw [hq₂, hq₃]; exact h₂₃.le) (by rwa [hq₃]) q N
  rw [hq₁, hq₂] at heq12; rw [hq₂, hq₃] at heq23; rw [heq12, heq23]

private lemma periodicBirkhoffSum_adjRatHalfOpenCentered_eval {α : ℝ} (hα : Irrational α)
    {r₁ s₁ r₂ s₂ r₃ s₃ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hs₃ : 1 ≤ s₃)
    (hcop₁ : Nat.Coprime r₁ s₁) (hcop₂ : Nat.Coprime r₂ s₂) (hcop₃ : Nat.Coprime r₃ s₃)
    (h₁₂ : (r₁ : ℝ) / s₁ < (r₂ : ℝ) / s₂) (h₂₃ : (r₂ : ℝ) / s₂ < (r₃ : ℝ) / s₃)
    (h₃1 : (r₃ : ℝ) / s₃ ≤ 1) {K b : ℕ} (hK : 1 ≤ K)
    (hb : (b : ℝ) ≤ (cfPartQuotNat α K : ℝ) / (2 * (s₁ : ℝ) * (s₂ : ℝ) * (s₃ : ℝ))) :
    periodicBirkhoffSum (adjRatHalfOpenCentered r₁ s₁ r₂ s₂ r₃ s₃) α 0 (b * convDen α (K - 1)) =
      (b : ℝ) * adjBlockWeight r₁ s₁ r₂ s₂ r₃ s₃ K (convDen α (K - 1)) := by
  have hs₁R : (1 : ℝ) ≤ (s₁ : ℝ) := by exact_mod_cast hs₁
  have hs₂R : (1 : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hs₂
  have hs₃R : (1 : ℝ) ≤ (s₃ : ℝ) := by exact_mod_cast hs₃
  have hle12 : 2 * (s₁ : ℝ) * (s₂ : ℝ) ≤ 2 * (s₁ : ℝ) * (s₂ : ℝ) * (s₃ : ℝ) :=
    le_mul_of_one_le_right (by positivity) hs₃R
  have hle23 : 2 * (s₂ : ℝ) * (s₃ : ℝ) ≤ 2 * (s₁ : ℝ) * (s₂ : ℝ) * (s₃ : ℝ) :=
    (le_mul_of_one_le_left (by positivity) hs₁R).trans_eq (by ring)
  have hb₁₂ := hb.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hle12)
  have hb₂₃ := hb.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hle23)
  rw [show adjRatHalfOpenCentered r₁ s₁ r₂ s₂ r₃ s₃ =
      fun x ↦ ((Set.Ico ((r₁ : ℝ) / s₁) ((r₂ : ℝ) / s₂)).indicator 1 (Int.fract x) -
          ((r₂ : ℝ) / s₂ - (r₁ : ℝ) / s₁)) -
        ((Set.Ico ((r₂ : ℝ) / s₂) ((r₃ : ℝ) / s₃)).indicator 1 (Int.fract x) -
          ((r₃ : ℝ) / s₃ - (r₂ : ℝ) / s₂)) from rfl,
    periodicBirkhoffSum_sub_fun (integrableOn_centered_indicator_Ico_local _ _)
      (integrableOn_centered_indicator_Ico_local _ _),
    periodicBirkhoffSum_centered_indicator_rat_Ico_mul_convDen hα hs₁ hs₂ hcop₁ hcop₂
      h₁₂.le (h₂₃.le.trans h₃1) hK hb₁₂,
    periodicBirkhoffSum_centered_indicator_rat_Ico_mul_convDen hα hs₂ hs₃ hcop₂ hcop₃
      h₂₃.le h₃1 hK hb₂₃]
  dsimp only [adjBlockWeight]; ring

end ContiguousObservable

/-! ### 2. Four-Case Congruence Analysis at `q = 0` -/

section FourCaseCongruence

private lemma fract_rat_mul_eq_mod_div (r s q : ℕ) (hs : 1 ≤ s) :
    Int.fract (((r : ℝ) / (s : ℝ)) * (q : ℝ)) = (((r * q) % s : ℕ) : ℝ) / (s : ℝ) := by
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hdiv : (s : ℝ) * (((r * q) / s : ℕ) : ℝ) + (((r * q) % s : ℕ) : ℝ) =
      (r : ℝ) * (q : ℝ) := by exact_mod_cast Nat.div_add_mod (r * q) s
  have hrew : ((r : ℝ) / (s : ℝ)) * (q : ℝ) =
      ((((r * q) / s : ℕ) : ℤ) : ℝ) + (((r * q) % s : ℕ) : ℝ) / (s : ℝ) := by
    rw [Int.cast_natCast]; field_simp [hsR.ne']; linarith
  rw [hrew, Int.fract_intCast_add, Int.fract_eq_self.mpr]
  exact ⟨by positivity, (div_lt_one hsR).mpr (by exact_mod_cast Nat.mod_lt (r * q) hs)⟩

private lemma fract_rat_mul_zero_of_dvd (r s q : ℕ) (hs : 1 ≤ s) (hdvd : s ∣ q) :
    Int.fract (((r : ℝ) / (s : ℝ)) * (q : ℝ)) = 0 := by
  rw [fract_rat_mul_eq_mod_div r s q hs, Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right hdvd r)]
  simp

private lemma fract_rat_mul_ge_one_div_of_not_dvd {r s q : ℕ} (hs : 1 ≤ s)
    (hcop : Nat.Coprime r s) (hndvd : ¬ s ∣ q) :
    1 / (s : ℝ) ≤ Int.fract (((r : ℝ) / (s : ℝ)) * (q : ℝ)) := by
  rw [fract_rat_mul_eq_mod_div r s q hs]
  have hrem_ne : (r * q) % s ≠ 0 := fun h0 ↦
    hndvd (hcop.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h0))
  have h1 : (1 : ℝ) ≤ (((r * q) % s : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hrem_ne
  exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg s)

private lemma fract_rat_mul_le_one_sub_one_div (r s q : ℕ) (hs : 1 ≤ s) :
    Int.fract (((r : ℝ) / (s : ℝ)) * (q : ℝ)) ≤ 1 - 1 / (s : ℝ) := by
  rw [fract_rat_mul_eq_mod_div r s q hs]
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hle : (((r * q) % s : ℕ) : ℝ) ≤ (s : ℝ) - 1 := by
    have : (((r * q) % s : ℕ) : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast Nat.mod_lt (r * q) hs
    linarith
  rw [show 1 - 1 / (s : ℝ) = ((s : ℝ) - 1) / (s : ℝ) by field_simp [hsR.ne']]
  exact div_le_div_of_nonneg_right hle hsR.le

private lemma fract_rat_mul_add_ind_le_one {r s q : ℕ} (hs : 1 ≤ s) (K : ℕ) :
    Int.fract (((r : ℝ) / (s : ℝ)) * (q : ℝ)) + (if Odd K ∧ s ∣ q then (1 : ℝ) else 0) ≤ 1 := by
  by_cases hdvd : s ∣ q
  · rw [fract_rat_mul_zero_of_dvd r s q hs hdvd, zero_add]; split_ifs <;> norm_num
  · simp only [hdvd, and_false, ↓reduceIte, add_zero]
    exact (fract_rat_mul_le_one_sub_one_div r s q hs).trans
      (by linarith [show (0 : ℝ) ≤ 1 / (s : ℝ) by positivity])

private lemma fract_rat_mul_add_ind_ge_one_div {r s q : ℕ} (hs : 1 ≤ s)
    (hcop : Nat.Coprime r s) (K : ℕ) (hK : Odd K) :
    1 / (s : ℝ) ≤ Int.fract (((r : ℝ) / (s : ℝ)) * (q : ℝ)) +
      (if Odd K ∧ s ∣ q then (1 : ℝ) else 0) := by
  by_cases hdvd : s ∣ q
  · rw [fract_rat_mul_zero_of_dvd r s q hs hdvd, zero_add, ite_eq_left ⟨hK, hdvd⟩]
    exact (div_le_one (Nat.cast_pos.mpr hs)).mpr (by exact_mod_cast hs)
  · simp only [hdvd, and_false, ↓reduceIte, add_zero]
    exact fract_rat_mul_ge_one_div_of_not_dvd hs hcop hdvd

private lemma sub_mul_mod_eq_sub {x r m : ℕ} (hm : 2 ≤ m) (hxm : x < m)
    (hu_pos : 1 ≤ (r * x) % m) : (r * (m - x)) % m = m - (r * x) % m := by
  set u : ℕ := (r * x) % m
  have hu_lt : u < m := Nat.mod_lt _ (by omega)
  have hz : (((r * (m - x) : ℕ) : ℤ) % (m : ℤ)) = ((m - u : ℕ) : ℤ) := by
    have hrx : (m : ℤ) * (((r * x) / m : ℕ) : ℤ) + (u : ℤ) = ((r * x : ℕ) : ℤ) :=
      by exact_mod_cast Nat.div_add_mod (r * x) m
    have hrew : ((r * (m - x) : ℕ) : ℤ) =
        ((m - u : ℕ) : ℤ) + (m : ℤ) * ((r : ℤ) - (((r * x) / m : ℕ) : ℤ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hxm.le, Nat.cast_sub hu_lt.le]
      have hmul : (r : ℤ) * ((m : ℤ) - (x : ℤ)) = (r : ℤ) * (m : ℤ) - ((r * x : ℕ) : ℤ) := by
        rw [Nat.cast_mul]; ring
      linarith
    rw [hrew, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  exact_mod_cast hz

private lemma exists_nat_mul_mod_eq_one {a m : ℕ} (hm : 2 ≤ m) (hcop : Nat.Coprime a m) :
    ∃ x : ℕ, 1 ≤ x ∧ x < m ∧ (x * a) % m = 1 := by
  have hbez : (a : ℤ) * Nat.gcdA a m + (m : ℤ) * Nat.gcdB a m = 1 := by
    have h := Nat.gcd_eq_gcd_ab a m; rwa [hcop.gcd_eq_one, Nat.cast_one, eq_comm] at h
  let r : ℤ := Nat.gcdA a m % (m : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hrm : r < (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
  let x : ℕ := r.toNat
  have hx_cast : (x : ℤ) = r := Int.toNat_of_nonneg hr0
  have hmod_z : ((x * a : ℕ) : ℤ) % (m : ℤ) = 1 := by
    calc ((x * a : ℕ) : ℤ) % (m : ℤ)
        = (r * (a : ℤ)) % (m : ℤ) := by rw [Nat.cast_mul, hx_cast]
      _ = (Nat.gcdA a m * (a : ℤ)) % (m : ℤ) := by rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      _ = (1 + (m : ℤ) * (-Nat.gcdB a m)) % (m : ℤ) := by congr 1; linarith
      _ = 1 := by rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  have hmod : (x * a) % m = 1 := by exact_mod_cast hmod_z
  have hx_pos : 1 ≤ x := by
    by_contra hx0; have h0 : x = 0 := by omega
    rw [h0, zero_mul, Nat.zero_mod] at hmod; omega
  exact ⟨x, hx_pos, by exact_mod_cast (hx_cast.trans_lt hrm), hmod⟩

private lemma exists_nat_mul_mod_eq_pred {a m : ℕ} (hm : 2 ≤ m) (hcop : Nat.Coprime a m) :
    ∃ x : ℕ, 1 ≤ x ∧ x < m ∧ (x * a) % m = m - 1 := by
  obtain ⟨x, hx1, hxm, hx_mod⟩ := exists_nat_mul_mod_eq_one hm hcop
  have hcomm : (a * x) % m = 1 := by rwa [mul_comm]
  exact ⟨m - x, by omega, by omega, by
    rw [mul_comm, sub_mul_mod_eq_sub hm hxm (by omega), hcomm]⟩

private lemma adjRatIntervalDiff_case_congr {r₁ s₁ r₂ s₂ r₃ s₃ : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hs₃ : 1 ≤ s₃)
    (hcop₁ : Nat.Coprime r₁ s₁) (hcop₂ : Nat.Coprime r₂ s₂) (hcop₃ : Nat.Coprime r₃ s₃)
    (h₁₂ : (r₁ : ℝ) / s₁ < (r₂ : ℝ) / s₂) (h₂₃ : (r₂ : ℝ) / s₂ < (r₃ : ℝ) / s₃)
    (h₃1 : (r₃ : ℝ) / s₃ ≤ 1) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∃ α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : ℕ,
        2 ≤ β₁ ∧ α₁ < β₁ ∧ 1 ≤ δ₁ ∧ γ₁ < δ₁ ∧ 2 ≤ β₂ ∧ α₂ < β₂ ∧ 1 ≤ δ₂ ∧ γ₂ < δ₂ ∧
        (∀ {α : ℝ}, Irrational α → ∀ {K b : ℕ}, 1 ≤ K →
          K % β₁ = α₁ → convDen α (K - 1) % δ₁ = γ₁ →
          (b : ℝ) ≤ (cfPartQuotNat α K : ℝ) / (2 * (s₁ : ℝ) * (s₂ : ℝ) * (s₃ : ℝ)) →
          (b : ℝ) * c₀ ≤
            periodicBirkhoffSum (adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃) α 0
              (b * convDen α (K - 1))) ∧
        (∀ {α : ℝ}, Irrational α → ∀ {K b : ℕ}, 1 ≤ K →
          K % β₂ = α₂ → convDen α (K - 1) % δ₂ = γ₂ →
          (b : ℝ) ≤ (cfPartQuotNat α K : ℝ) / (2 * (s₁ : ℝ) * (s₂ : ℝ) * (s₃ : ℝ)) →
          periodicBirkhoffSum (adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃) α 0
              (b * convDen α (K - 1)) ≤ -(b : ℝ) * c₀) := by
  have hmain_eq : ∀ {α : ℝ}, Irrational α → ∀ {K b : ℕ}, 1 ≤ K →
      (b : ℝ) ≤ (cfPartQuotNat α K : ℝ) / (2 * (s₁ : ℝ) * (s₂ : ℝ) * (s₃ : ℝ)) →
      periodicBirkhoffSum (adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃) α 0 (b * convDen α (K - 1)) =
        (b : ℝ) * adjBlockWeight r₁ s₁ r₂ s₂ r₃ s₃ K (convDen α (K - 1)) := by
    intro α hα K b hK hb
    have h0 := periodicBirkhoffSum_adjRatIntervalDiff_eq_centered hα h₁₂ h₂₃ h₃1 0
      (b * convDen α (K - 1))
    rw [Rat.cast_zero] at h0; rw [h0]
    exact periodicBirkhoffSum_adjRatHalfOpenCentered_eval hα hs₁ hs₂ hs₃ hcop₁ hcop₂ hcop₃
      h₁₂ h₂₃ h₃1 hK hb
  have hnot_dvd_case : ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ), 1 ≤ b₁ → 1 ≤ b₂ → 1 ≤ b₃ →
      Nat.Coprime a₁ b₁ → ¬ (b₁ ∣ b₂) →
      ∃ δ : ℕ, 1 ≤ δ ∧ b₂ < δ ∧
        (∀ K q : ℕ, K % 2 = 0 → q % δ = b₂ →
          1 / (b₁ : ℝ) ≤ adjBlockWeight a₁ b₁ a₂ b₂ a₃ b₃ K q) ∧
        (∀ K q : ℕ, K % 2 = 1 → q % δ = b₂ →
          adjBlockWeight a₁ b₁ a₂ b₂ a₃ b₃ K q ≤ -(1 / (b₁ : ℝ))) := by
    intro a₁ b₁ a₂ b₂ a₃ b₃ hb₁ hb₂ hb₃ hc₁ hndvd
    have hb₁_ge2 : 2 ≤ b₁ := by
      rcases Nat.lt_trichotomy b₁ 1 with h0 | h1 | h2
      · omega
      · exfalso; apply hndvd; rw [h1]; exact one_dvd b₂
      · exact h2
    have hq_dvds : ∀ q : ℕ, q % (b₁ * b₂) = b₂ → b₂ ∣ q ∧ ¬ b₁ ∣ q := fun q hq ↦
      ⟨Nat.dvd_of_mod_eq_zero <| by
          have h1 := congrArg (· % b₂) hq
          rwa [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left b₂ b₁), Nat.mod_self] at h1,
        fun hd ↦ hndvd <| by
          have hmod := congrArg (· % b₁) hq
          rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right b₁ b₂), Nat.dvd_iff_mod_eq_zero.mp hd] at hmod
          exact Nat.dvd_of_mod_eq_zero hmod.symm⟩
    refine ⟨b₁ * b₂, Nat.mul_pos hb₁ hb₂, by nlinarith, ?_, ?_⟩
    · intro K q hK0 hq; obtain ⟨hb₂_dvd, hb₁_ndvd⟩ := hq_dvds q hq
      have hK_not_odd : ¬ Odd K := Nat.not_odd_iff_even.mpr (Nat.even_iff.mpr hK0)
      dsimp only [adjBlockWeight]
      simp only [hK_not_odd, false_and, ↓reduceIte, add_zero, mul_zero, sub_zero]
      rw [fract_rat_mul_zero_of_dvd a₂ b₂ q hb₂ hb₂_dvd]
      linarith [fract_rat_mul_ge_one_div_of_not_dvd hb₁ hc₁ hb₁_ndvd,
        Int.fract_nonneg (((a₃ : ℝ) / b₃) * (q : ℝ))]
    · intro K q hK1 hq; obtain ⟨hb₂_dvd, hb₁_ndvd⟩ := hq_dvds q hq
      have hK_odd : Odd K := Nat.odd_iff.mpr hK1
      dsimp only [adjBlockWeight]
      simp only [hK_odd, true_and, hb₁_ndvd, hb₂_dvd, ↓reduceIte, add_zero, mul_one]
      rw [fract_rat_mul_zero_of_dvd a₂ b₂ q hb₂ hb₂_dvd]
      have hfr1 := fract_rat_mul_le_one_sub_one_div a₁ b₁ q hb₁
      have hfr3 := fract_rat_mul_add_ind_le_one hb₃ K (r := a₃) (q := q)
      simp only [hK_odd, true_and] at hfr3; linarith
  by_cases h1_dvd : ¬ (s₁ ∣ s₂)
  · obtain ⟨δ, hδ1, hlt, hpos, hneg⟩ := hnot_dvd_case r₁ s₁ r₂ s₂ r₃ s₃ hs₁ hs₂ hs₃ hcop₁ h1_dvd
    refine ⟨1 / (s₁ : ℝ), by positivity, 0, 2, s₂, δ, 1, 2, s₂, δ,
      le_rfl, by omega, hδ1, hlt, le_rfl, by omega, hδ1, hlt, ?_, ?_⟩
    · intro α hα K b hK hK0 hq hb; rw [hmain_eq hα hK hb]
      exact mul_le_mul_of_nonneg_left (hpos K _ hK0 hq) (Nat.cast_nonneg b)
    · intro α hα K b hK hK1 hq hb; rw [hmain_eq hα hK hb]
      exact (mul_le_mul_of_nonneg_left (hneg K _ hK1 hq) (Nat.cast_nonneg b)).trans_eq (by ring)
  · push Not at h1_dvd
    by_cases h3_dvd : ¬ (s₃ ∣ s₂)
    · obtain ⟨δ, hδ1, hlt, hpos, hneg⟩ := hnot_dvd_case r₃ s₃ r₂ s₂ r₁ s₁ hs₃ hs₂ hs₁ hcop₃ h3_dvd
      refine ⟨1 / (s₃ : ℝ), by positivity, 0, 2, s₂, δ, 1, 2, s₂, δ,
        le_rfl, by omega, hδ1, hlt, le_rfl, by omega, hδ1, hlt, ?_, ?_⟩
      · intro α hα K b hK hK0 hq hb; rw [hmain_eq hα hK hb, ← adjBlockWeight_symm]
        exact mul_le_mul_of_nonneg_left (hpos K _ hK0 hq) (Nat.cast_nonneg b)
      · intro α hα K b hK hK1 hq hb; rw [hmain_eq hα hK hb, ← adjBlockWeight_symm]
        exact (mul_le_mul_of_nonneg_left (hneg K _ hK1 hq) (Nat.cast_nonneg b)).trans_eq (by ring)
    · push Not at h3_dvd
      by_cases h_eq : s₁ = s₂ ∧ s₃ = s₂
      · obtain ⟨hs12, hs32⟩ := h_eq
        have hsR : (0 : ℝ) < (s₂ : ℝ) := Nat.cast_pos.mpr hs₂
        have h12' : (r₁ : ℝ) / s₂ < (r₂ : ℝ) / s₂ := by rwa [hs12] at h₁₂
        have h23' : (r₂ : ℝ) / s₂ < (r₃ : ℝ) / s₂ := by rwa [hs32] at h₂₃
        have h31' : (r₃ : ℝ) / s₂ ≤ 1 := by rwa [hs32] at h₃1
        have hc1' : Nat.Coprime r₁ s₂ := hs12 ▸ hcop₁
        have hc3' : Nat.Coprime r₃ s₂ := hs32 ▸ hcop₃
        have hr12 : r₁ < r₂ := Nat.cast_lt (α := ℝ).mp ((div_lt_div_iff_of_pos_right hsR).mp h12')
        have hr23 : r₂ < r₃ := Nat.cast_lt (α := ℝ).mp ((div_lt_div_iff_of_pos_right hsR).mp h23')
        have hr3_le : r₃ ≤ s₂ := Nat.cast_le (α := ℝ).mp ((div_le_one hsR).mp h31')
        have hs_ge2 : 2 ≤ s₂ := by omega
        have hr1_pos : 1 ≤ r₁ := by
          by_contra hr0; have h0 : r₁ = 0 := by omega
          rw [h0, Nat.coprime_zero_left] at hc1'; omega
        have hr3_lt : r₃ < s₂ := by
          rcases eq_or_lt_of_le hr3_le with heq | hlt
          · rw [heq, Nat.coprime_self] at hc3'; omega
          · exact hlt
        obtain ⟨gPos, hgPos1, hgPos_lt, hgPos_mod⟩ := exists_nat_mul_mod_eq_one hs_ge2 hcop₂
        let gNeg : ℕ := s₂ - gPos
        have hgNeg_lt : gNeg < s₂ := by omega
        have hrem_ge2 : ∀ (r : ℕ), 1 ≤ r → r < s₂ → r ≠ r₂ → Nat.Coprime r s₂ →
            2 ≤ (r * gPos) % s₂ := by
          intro r _ hrs hne hcop_r
          have hne0 : (r * gPos) % s₂ ≠ 0 := by
            intro h0
            have hd := hcop_r.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h0)
            have hγ0 : gPos % s₂ = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
            have h1 : (gPos * r₂) % s₂ = 0 := by rw [Nat.mul_mod, hγ0, zero_mul, Nat.zero_mod]
            rw [hgPos_mod] at h1; omega
          have hne1 : (r * gPos) % s₂ ≠ 1 := by
            intro h1
            have hm1 : ((r * gPos) * r₂) % s₂ = r₂ % s₂ := by
              rw [Nat.mul_mod, h1, one_mul, Nat.mod_mod]
            have hm2 : ((r * gPos) * r₂) % s₂ = r % s₂ := by
              rw [mul_assoc, Nat.mul_mod, hgPos_mod, mul_one, Nat.mod_mod]
            rw [Nat.mod_eq_of_lt (hr23.trans hr3_lt)] at hm1
            rw [Nat.mod_eq_of_lt hrs] at hm2
            exact hne (hm2.symm.trans hm1)
          omega
        have hother_pos : ∀ (r : ℕ), 1 ≤ r → r < s₂ → r ≠ r₂ → Nat.Coprime r s₂ →
            ∀ q : ℕ, q % s₂ = gPos → 2 / (s₂ : ℝ) ≤ Int.fract (((r : ℝ) / s₂) * (q : ℝ)) := by
          intro r hr1 hrs hne hcop_r q hq
          rw [fract_rat_mul_eq_mod_div r s₂ q hs₂, show (r * q) % s₂ = (r * gPos) % s₂ by
            rw [Nat.mul_mod r q, hq, Nat.mul_mod r gPos, Nat.mod_eq_of_lt hgPos_lt]]
          have hge2 : (2 : ℝ) ≤ (((r * gPos) % s₂ : ℕ) : ℝ) :=
            by exact_mod_cast hrem_ge2 r hr1 hrs hne hcop_r
          exact div_le_div_of_nonneg_right hge2 hsR.le
        have hother_neg : ∀ (r : ℕ), 1 ≤ r → r < s₂ → r ≠ r₂ → Nat.Coprime r s₂ →
            ∀ q : ℕ, q % s₂ = gNeg → Int.fract (((r : ℝ) / s₂) * (q : ℝ)) ≤ 1 - 2 / (s₂ : ℝ) := by
          intro r hr1 hrs hne hcop_r q hq
          have hge2 := hrem_ge2 r hr1 hrs hne hcop_r
          have hsub_mod : (r * q) % s₂ = s₂ - (r * gPos) % s₂ := by
            rw [show (r * q) % s₂ = (r * gNeg) % s₂ by
              rw [Nat.mul_mod r q, hq, Nat.mul_mod r gNeg, Nat.mod_eq_of_lt hgNeg_lt]]
            exact sub_mul_mod_eq_sub hs_ge2 hgPos_lt (by omega)
          rw [fract_rat_mul_eq_mod_div r s₂ q hs₂, hsub_mod]
          have hle_real : (((s₂ - (r * gPos) % s₂ : ℕ) : ℝ)) ≤ (s₂ : ℝ) - 2 := by
            have : (((s₂ - (r * gPos) % s₂ : ℕ) : ℝ)) + 2 ≤ (s₂ : ℝ) :=
              by exact_mod_cast (by omega : s₂ - (r * gPos) % s₂ + 2 ≤ s₂)
            linarith
          rw [show 1 - 2 / (s₂ : ℝ) = ((s₂ : ℝ) - 2) / (s₂ : ℝ) by field_simp [hsR.ne']]
          exact div_le_div_of_nonneg_right hle_real hsR.le
        refine ⟨2 / (s₂ : ℝ), by positivity, 0, 2, gPos, s₂, 0, 2, gNeg, s₂,
          le_rfl, by omega, hs₂, hgPos_lt, le_rfl, by omega, hs₂, hgNeg_lt, ?_, ?_⟩
        · intro α hα K b hK hK0 hq hb; rw [hmain_eq hα hK hb]
          set q := convDen α (K - 1)
          have hK_not_odd : ¬ Odd K := Nat.not_odd_iff_even.mpr (Nat.even_iff.mpr hK0)
          have hfr2 : Int.fract (((r₂ : ℝ) / s₂) * (q : ℝ)) = 1 / (s₂ : ℝ) := by
            rw [fract_rat_mul_eq_mod_div r₂ s₂ q hs₂,
              show (r₂ * q) % s₂ = (gPos * r₂) % s₂ by
                rw [Nat.mul_mod r₂ q, hq, Nat.mul_mod gPos r₂, Nat.mod_eq_of_lt hgPos_lt, mul_comm],
              hgPos_mod, Nat.cast_one]
          have hfr1 := hother_pos r₁ hr1_pos (hr12.trans (hr23.trans hr3_lt)) hr12.ne hc1' q hq
          have hfr3 := hother_pos r₃ (by omega) hr3_lt hr23.ne' hc3' q hq
          have hW_ge : 2 / (s₂ : ℝ) ≤ adjBlockWeight r₁ s₁ r₂ s₂ r₃ s₃ K q := by
            dsimp only [adjBlockWeight]; rw [hs12, hs32]
            simp only [hK_not_odd, false_and, ↓reduceIte, add_zero, mul_zero, sub_zero]
            rw [hfr2, show (2 : ℝ) * (1 / (s₂ : ℝ)) = 2 / (s₂ : ℝ) by ring]; linarith
          exact mul_le_mul_of_nonneg_left hW_ge (Nat.cast_nonneg b)
        · intro α hα K b hK hK0 hq hb; rw [hmain_eq hα hK hb]
          set q := convDen α (K - 1)
          have hK_not_odd : ¬ Odd K := Nat.not_odd_iff_even.mpr (Nat.even_iff.mpr hK0)
          have hr₂_mod : (r₂ * gPos) % s₂ = 1 := by rwa [mul_comm]
          have hfr2 : Int.fract (((r₂ : ℝ) / s₂) * (q : ℝ)) = 1 - 1 / (s₂ : ℝ) := by
            rw [fract_rat_mul_eq_mod_div r₂ s₂ q hs₂,
              show (r₂ * q) % s₂ = (r₂ * gNeg) % s₂ by
                rw [Nat.mul_mod r₂ q, hq, Nat.mul_mod r₂ gNeg, Nat.mod_eq_of_lt hgNeg_lt],
              sub_mul_mod_eq_sub hs_ge2 hgPos_lt (by omega), hr₂_mod,
              Nat.cast_sub (by omega : 1 ≤ s₂), Nat.cast_one]
            field_simp [hsR.ne']
          have hfr1 := hother_neg r₁ hr1_pos (hr12.trans (hr23.trans hr3_lt)) hr12.ne hc1' q hq
          have hfr3 := hother_neg r₃ (by omega) hr3_lt hr23.ne' hc3' q hq
          have hW_le : adjBlockWeight r₁ s₁ r₂ s₂ r₃ s₃ K q ≤ -(2 / (s₂ : ℝ)) := by
            dsimp only [adjBlockWeight]; rw [hs12, hs32]
            simp only [hK_not_odd, false_and, ↓reduceIte, add_zero, mul_zero, sub_zero]
            rw [hfr2, show (2 : ℝ) * (1 - 1 / (s₂ : ℝ)) = 2 - 2 / (s₂ : ℝ) by ring]; linarith
          exact (mul_le_mul_of_nonneg_left hW_le (Nat.cast_nonneg b)).trans_eq (by ring)
      · have hcase4_wlog : ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ),
            1 ≤ b₁ → 1 ≤ b₂ → 1 ≤ b₃ →
            Nat.Coprime a₂ b₂ → Nat.Coprime a₃ b₃ → b₁ ∣ b₂ → b₁ ≠ b₂ →
            ∃ gPos gNeg : ℕ, gPos < b₂ ∧ gNeg < b₂ ∧
              (∀ K q : ℕ, Odd K → q % b₂ = gPos →
                1 / (b₃ : ℝ) ≤ adjBlockWeight a₁ b₁ a₂ b₂ a₃ b₃ K q) ∧
              (∀ K q : ℕ, Even K → q % b₂ = gNeg →
                adjBlockWeight a₁ b₁ a₂ b₂ a₃ b₃ K q ≤ -(1 / (b₃ : ℝ))) := by
          intro a₁ b₁ a₂ b₂ a₃ b₃ hb₁ hb₂ hb₃ hc₂ hc₃ hdvd hne
          obtain ⟨m, hm_eq⟩ := hdvd
          have hm_ge2 : 2 ≤ m := by
            rcases Nat.lt_trichotomy m 1 with h0 | rfl | hgt
            · have hm0 : m = 0 := by omega
              rw [hm0, mul_zero] at hm_eq; omega
            · rw [mul_one] at hm_eq; exact absurd hm_eq.symm hne
            · exact hgt
          have hcop_m : Nat.Coprime a₂ m := hc₂.coprime_dvd_right ⟨b₁, by rw [hm_eq, mul_comm]⟩
          obtain ⟨a, ha1, ham, ha_mod⟩ := exists_nat_mul_mod_eq_one hm_ge2 hcop_m
          obtain ⟨b_rem, hb1, hbm, hb_mod⟩ := exists_nat_mul_mod_eq_pred hm_ge2 hcop_m
          have ha_lt : a * b₁ < b₁ * m := by
            rw [mul_comm b₁ m]; exact Nat.mul_lt_mul_of_pos_right ham hb₁
          have hb_lt : b_rem * b₁ < b₁ * m := by
            rw [mul_comm b₁ m]; exact Nat.mul_lt_mul_of_pos_right hbm hb₁
          have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
          have hb₁R : (0 : ℝ) < (b₁ : ℝ) := Nat.cast_pos.mpr hb₁
          have h_dvd_mul : ∀ (q c : ℕ), q % b₂ = c * b₁ → b₁ ∣ q := fun q c hq ↦ by
            have hmod := congrArg (· % b₁) hq
            rw [Nat.mod_mod_of_dvd _ ⟨m, hm_eq⟩, Nat.mul_mod_left] at hmod
            exact Nat.dvd_of_mod_eq_zero hmod
          refine ⟨a * b₁, b_rem * b₁, by rwa [hm_eq], by rwa [hm_eq], ?_, ?_⟩
          · intro K q hK hq
            have hb₁_dvd := h_dvd_mul q a hq
            have hb₂_ndvd : ¬ b₂ ∣ q := fun hd ↦ by
              have hmod0 : q % b₂ = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
              have hab_pos : 0 < a * b₁ := Nat.mul_pos ha1 hb₁
              rw [hq] at hmod0; omega
            have hfr2 : Int.fract (((a₂ : ℝ) / b₂) * (q : ℝ)) = 1 / (m : ℝ) := by
              rw [fract_rat_mul_eq_mod_div a₂ b₂ q hb₂]
              have hq' : q % (b₁ * m) = (a * b₁) % (b₁ * m) := by
                rw [← hm_eq, hq, hm_eq, Nat.mod_eq_of_lt ha_lt]
              have hmod_mul : (a₂ * q) % b₂ = b₁ := by
                rw [hm_eq, Nat.mul_mod, hq', ← Nat.mul_mod,
                  show a₂ * (a * b₁) = (a * a₂) * b₁ by ring,
                  mul_comm b₁ m, Nat.mul_mod_mul_right, ha_mod, one_mul]
              rw [hmod_mul, hm_eq, Nat.cast_mul]; field_simp [hb₁R.ne']
            have hfr1 := fract_rat_mul_zero_of_dvd a₁ b₁ q hb₁ hb₁_dvd
            have hfr3 := fract_rat_mul_add_ind_ge_one_div (r := a₃) (q := q) hb₃ hc₃ K hK
            simp only [hK, true_and] at hfr3
            have h2m_le : 2 * (1 / (m : ℝ)) ≤ 1 := by
              rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]; exact hmR
            dsimp only [adjBlockWeight]; rw [hfr1, hfr2]
            simp only [hK, true_and, hb₁_dvd, hb₂_ndvd, ↓reduceIte, zero_add, mul_zero]; linarith
          · intro K q hK hq
            have hb₁_dvd := h_dvd_mul q b_rem hq
            have hK_not_odd : ¬ Odd K := Nat.not_odd_iff_even.mpr hK
            have hfr2 : Int.fract (((a₂ : ℝ) / b₂) * (q : ℝ)) = 1 - 1 / (m : ℝ) := by
              rw [fract_rat_mul_eq_mod_div a₂ b₂ q hb₂]
              have hq' : q % (b₁ * m) = (b_rem * b₁) % (b₁ * m) := by
                rw [← hm_eq, hq, hm_eq, Nat.mod_eq_of_lt hb_lt]
              have hmod_mul : (a₂ * q) % b₂ = (m - 1) * b₁ := by
                rw [hm_eq, Nat.mul_mod, hq', ← Nat.mul_mod,
                  show a₂ * (b_rem * b₁) = (b_rem * a₂) * b₁ by ring,
                  mul_comm b₁ m, Nat.mul_mod_mul_right, hb_mod]
              rw [hmod_mul, hm_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m),
                Nat.cast_one]
              field_simp [hb₁R.ne', (by linarith : (m : ℝ) ≠ 0)]
            have hfr1 := fract_rat_mul_zero_of_dvd a₁ b₁ q hb₁ hb₁_dvd
            have hfr3 := fract_rat_mul_le_one_sub_one_div a₃ b₃ q hb₃
            have h2m_ge : 1 ≤ 2 * (1 - 1 / (m : ℝ)) := by
              have : 1 / (m : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hmR; linarith
            dsimp only [adjBlockWeight]; rw [hfr1, hfr2]
            simp only [hK_not_odd, false_and, ↓reduceIte, add_zero, mul_zero, sub_zero]; linarith
        have hne_or : s₁ ≠ s₂ ∨ s₃ ≠ s₂ := by tauto
        rcases hne_or with h1_ne | h3_ne
        · obtain ⟨gPos, gNeg, hgPos_lt, hgNeg_lt, hpos, hneg⟩ := hcase4_wlog r₁ s₁ r₂ s₂ r₃ s₃
            hs₁ hs₂ hs₃ hcop₂ hcop₃ h1_dvd h1_ne
          refine ⟨1 / (s₃ : ℝ), by positivity, 1, 2, gPos, s₂, 0, 2, gNeg, s₂,
            le_rfl, by omega, hs₂, hgPos_lt, le_rfl, by omega, hs₂, hgNeg_lt, ?_, ?_⟩
          · intro α hα K b hK hK1 hq hb; rw [hmain_eq hα hK hb]
            exact mul_le_mul_of_nonneg_left (hpos K _ (Nat.odd_iff.mpr hK1) hq) (Nat.cast_nonneg b)
          · intro α hα K b hK hK0 hq hb; rw [hmain_eq hα hK hb]
            exact (mul_le_mul_of_nonneg_left (hneg K _ (Nat.even_iff.mpr hK0) hq)
              (Nat.cast_nonneg b)).trans_eq (by ring)
        · obtain ⟨gPos, gNeg, hgPos_lt, hgNeg_lt, hpos, hneg⟩ := hcase4_wlog r₃ s₃ r₂ s₂ r₁ s₁
            hs₃ hs₂ hs₁ hcop₂ hcop₁ h3_dvd h3_ne
          refine ⟨1 / (s₁ : ℝ), by positivity, 1, 2, gPos, s₂, 0, 2, gNeg, s₂,
            le_rfl, by omega, hs₂, hgPos_lt, le_rfl, by omega, hs₂, hgNeg_lt, ?_, ?_⟩
          · intro α hα K b hK hK1 hq hb; rw [hmain_eq hα hK hb, ← adjBlockWeight_symm]
            exact mul_le_mul_of_nonneg_left (hpos K _ (Nat.odd_iff.mpr hK1) hq) (Nat.cast_nonneg b)
          · intro α hα K b hK hK0 hq hb; rw [hmain_eq hα hK hb, ← adjBlockWeight_symm]
            exact (mul_le_mul_of_nonneg_left (hneg K _ (Nat.even_iff.mpr hK0) hq)
              (Nat.cast_nonneg b)).trans_eq (by ring)

end FourCaseCongruence

/-! ### 3. Arbitrary Rational Shifts and Jump-Moment Computation -/

section RationalShifts

private lemma ratCast_fract_eq_local (q : ℚ) : ((Int.fract q : ℚ) : ℝ) = Int.fract (q : ℝ) := by
  rw [Int.fract, Int.fract, Rat.cast_sub, Rat.cast_intCast, Rat.floor_cast]

private lemma rat_cast_eq_nat_div' {q : ℚ} (hq : (0 : ℝ) ≤ (q : ℝ)) :
    (q : ℝ) = ((q.num.toNat : ℕ) : ℝ) / (q.den : ℝ) := by
  have hnum0 : 0 ≤ q.num := Rat.num_nonneg.mpr (by exact_mod_cast hq)
  have hnum : ((q.num.toNat : ℤ) : ℝ) = (q.num : ℝ) :=
    by exact_mod_cast Int.toNat_of_nonneg hnum0
  rw [Rat.cast_def, ← hnum, Int.cast_natCast]

private lemma rat_coprime_toNat' {q : ℚ} (hq : (0 : ℝ) ≤ (q : ℝ)) :
    Nat.Coprime q.num.toNat q.den := by
  have hnum0 : 0 ≤ q.num := Rat.num_nonneg.mpr (by exact_mod_cast hq)
  have hnat : q.num.natAbs = q.num.toNat := by omega
  rw [← hnat]; exact q.reduced

private lemma fract_add_of_mem_Ico {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (t : ℝ) :
    (Int.fract (t + u) = Int.fract t + u ∧ Int.fract t + u < 1) ∨
      (Int.fract (t + u) = Int.fract t + u - 1 ∧ 1 ≤ Int.fract t + u) := by
  rcases lt_or_ge (Int.fract t + u) 1 with hlt | hge
  · left
    have hp : Int.fract (t + u) = Int.fract (Int.fract t + u) := by
      have h := (Int.fract_periodic (α := ℝ)).int_mul (-⌊t⌋) (t + u)
      rw [Int.cast_neg, mul_one,
        show t + u + -(⌊t⌋ : ℝ) = Int.fract t + u by rw [Int.fract]; ring] at h
      exact h.symm
    exact ⟨by rw [hp, Int.fract_eq_self.mpr ⟨add_nonneg (Int.fract_nonneg t) hu0, hlt⟩], hlt⟩
  · right
    have hp : Int.fract (t + u) = Int.fract (Int.fract t + u - 1) := by
      have h := (Int.fract_periodic (α := ℝ)).int_mul (-⌊t⌋ - 1) (t + u)
      rw [Int.cast_sub, Int.cast_neg, Int.cast_one, mul_one,
        show t + u + (-(⌊t⌋ : ℝ) - 1) = Int.fract t + u - 1 by rw [Int.fract]; ring] at h
      exact h.symm
    exact ⟨by rw [hp, Int.fract_eq_self.mpr ⟨by linarith, by linarith [Int.fract_lt_one t]⟩], hge⟩

private lemma hasRatBreakDecomp_of_piecewise_const {f : ℝ → ℝ} (hper : Function.Periodic f 1)
    {ν : ℕ} (hν : 1 ≤ ν) (x : Fin ν → ℚ) (hx_mono : StrictMono x)
    (hx_mem : ∀ i : Fin ν, (0 : ℝ) ≤ (x i : ℝ) ∧ (x i : ℝ) < 1) (v : Fin ν → ℝ)
    (hwrap : ∀ t ∈ Set.Ioo ((x ⟨ν - 1, by omega⟩ : ℝ) - 1) (x ⟨0, by omega⟩ : ℝ),
      f t = v ⟨0, by omega⟩)
    (hmid : ∀ (i : Fin ν) (hi : 0 < i.1),
      ∀ t ∈ Set.Ioo (x ⟨i.1 - 1, by omega⟩ : ℝ) (x i : ℝ), f t = v i)
    (i₀ : Fin ν) (hne_jump : v i₀ ≠ v ⟨(i₀.1 + 1) % ν, Nat.mod_lt _ (by omega)⟩) :
    HasRatBreakDecomp f x (fun _ ↦ 0) ∧
      ∀ i : Fin ν, breakJump f x i = v i - v ⟨(i.1 + 1) % ν, Nat.mod_lt _ (by omega)⟩ := by
  have htop : ∀ t ∈ Set.Ioo (x ⟨ν - 1, by omega⟩ : ℝ) 1, f t = v ⟨0, by omega⟩ := fun t ht ↦ by
    have hsub : t - 1 ∈ Set.Ioo ((x ⟨ν - 1, by omega⟩ : ℝ) - 1) (x ⟨0, by omega⟩ : ℝ) :=
      ⟨by linarith [ht.1], by linarith [ht.2, (hx_mem ⟨0, by omega⟩).1]⟩
    have hp : f t = f (t - 1) := by have := hper (t - 1); rwa [sub_add_cancel] at this
    rw [hp, hwrap _ hsub]
  have hf_diff : ∀ t ∈ Set.Ico (0 : ℝ) 1, (∀ i : Fin ν, t ≠ (x i : ℝ)) → HasDerivAt f 0 t :=
    fun t ht hne ↦ by
      by_cases ht0 : t < (x ⟨0, by omega⟩ : ℝ)
      · have h_last := (hx_mem ⟨ν - 1, by omega⟩).2
        exact (hasDerivAt_const t (v ⟨0, by omega⟩)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioo_mem_nhds (by linarith [ht.1]) ht0) hwrap)
      · by_cases htn : (x ⟨ν - 1, by omega⟩ : ℝ) < t
        · exact (hasDerivAt_const t (v ⟨0, by omega⟩)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Ioo_mem_nhds htn ht.2) htop)
        · have ht0_lt : (x ⟨0, by omega⟩ : ℝ) < t := lt_of_le_of_ne (not_lt.mp ht0) (hne _).symm
          have htn_lt : t < (x ⟨ν - 1, by omega⟩ : ℝ) := lt_of_le_of_ne (not_lt.mp htn) (hne _)
          let S : Finset (Fin ν) := Finset.univ.filter fun i ↦ t < (x i : ℝ)
          have hS_ne : S.Nonempty := ⟨⟨ν - 1, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _, htn_lt⟩⟩
          let idx : Fin ν := S.min' hS_ne
          have hidx_gt : t < (x idx : ℝ) := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
          have hidx_pos : 0 < idx.1 := by
            by_contra h0
            have heq : idx = ⟨0, by omega⟩ := Fin.ext (by change idx.1 = 0; omega)
            rw [heq] at hidx_gt; linarith
          let prev : Fin ν := ⟨idx.1 - 1, by omega⟩
          have hprev_not : prev ∉ S := fun hm ↦ by
            have hle : idx ≤ prev := Finset.min'_le S prev hm
            change idx.1 ≤ idx.1 - 1 at hle; omega
          have hprev_le : (x prev : ℝ) ≤ t := by
            by_contra hgt; push Not at hgt
            exact hprev_not (Finset.mem_filter.mpr ⟨mem_univ _, hgt⟩)
          have hprev_lt : (x prev : ℝ) < t := lt_of_le_of_ne hprev_le (hne prev).symm
          exact (hasDerivAt_const t (v idx)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Ioo_mem_nhds hprev_lt hidx_gt) (hmid idx hidx_pos))
  have hlimL : ∀ i : Fin ν, Tendsto f (𝓝[<] (x i : ℝ)) (𝓝 (v i)) := by
    rintro ⟨iv, hiv⟩
    rcases Nat.eq_zero_or_pos iv with rfl | hipos
    · have hlt : (x ⟨ν - 1, by omega⟩ : ℝ) - 1 < (x ⟨0, hiv⟩ : ℝ) := by
        linarith [(hx_mem ⟨ν - 1, by omega⟩).2, (hx_mem ⟨0, hiv⟩).1]
      exact tendsto_const_nhds.congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT hlt) fun u hu ↦ (hwrap u hu).symm)
    · have hlt : (x ⟨iv - 1, by omega⟩ : ℝ) < (x ⟨iv, hiv⟩ : ℝ) :=
        Rat.cast_lt.mpr (hx_mono (show (⟨iv - 1, by omega⟩ : Fin ν) < ⟨iv, hiv⟩ by
          change iv - 1 < iv; omega))
      exact tendsto_const_nhds.congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT hlt) fun u hu ↦ (hmid ⟨iv, hiv⟩ hipos u hu).symm)
  have hlimR : ∀ i : Fin ν,
      Tendsto f (𝓝[>] (x i : ℝ)) (𝓝 (v ⟨(i.1 + 1) % ν, Nat.mod_lt _ (by omega)⟩)) := by
    rintro ⟨iv, hiv⟩
    change Tendsto f (𝓝[>] (x ⟨iv, hiv⟩ : ℝ)) (𝓝 (v ⟨(iv + 1) % ν, Nat.mod_lt _ (by omega)⟩))
    by_cases hlast : iv + 1 < ν
    · have hmod : (⟨(iv + 1) % ν, Nat.mod_lt _ (by omega)⟩ : Fin ν) = ⟨iv + 1, hlast⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hlast)
      rw [hmod]
      have hlt : (x ⟨iv, hiv⟩ : ℝ) < (x ⟨iv + 1, hlast⟩ : ℝ) :=
        Rat.cast_lt.mpr (hx_mono (show (⟨iv, hiv⟩ : Fin ν) < ⟨iv + 1, hlast⟩ by
          change iv < iv + 1; omega))
      exact tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hlt)
        fun u hu ↦ (hmid ⟨iv + 1, hlast⟩ (Nat.succ_pos iv) u hu).symm)
    · have hi_eq : (⟨iv, hiv⟩ : Fin ν) = ⟨ν - 1, by omega⟩ := Fin.ext (by change iv = ν - 1; omega)
      have hmod : (⟨(iv + 1) % ν, Nat.mod_lt _ (by omega)⟩ : Fin ν) = ⟨0, by omega⟩ :=
        Fin.ext (by change (iv + 1) % ν = 0; rw [show iv + 1 = ν by omega, Nat.mod_self])
      rw [hi_eq, hmod]
      exact tendsto_const_nhds.congr' (Filter.eventually_of_mem
        (Ioo_mem_nhdsGT (hx_mem ⟨ν - 1, by omega⟩).2) fun u hu ↦ (htop u hu).symm)
  have h0bv : BoundedVariationOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ico (0 : ℝ) 1) := by
    have h0 : eVariationOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ico (0 : ℝ) 1) = 0 :=
      (eVariationOn.eq_zero_iff _).mpr fun _ _ _ _ ↦ by simp
    rw [BoundedVariationOn, h0]; exact ENNReal.zero_ne_top
  refine ⟨⟨hper, hν, hx_mono, hx_mem, fun t ht hne ↦ (hf_diff t ht hne).differentiableAt,
      h0bv, fun t ht hne ↦ (hf_diff t ht hne).deriv, i₀, v i₀,
      v ⟨(i₀.1 + 1) % ν, Nat.mod_lt _ (by omega)⟩, hlimL i₀, hlimR i₀, sub_ne_zero.mpr hne_jump⟩,
    fun i ↦ by rw [breakJump_def]; exact jumpAt_eq_of_tendsto (hlimL i) (hlimR i)⟩

private lemma strictMono_vec2 {a b : ℚ} (hab : (a : ℝ) < (b : ℝ)) :
    StrictMono ![a, b] := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;>
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, lt_self_iff_false,
      not_lt_zero] at hij ⊢
  exact Rat.cast_lt.mp hab

private lemma strictMono_vec3 {a b c : ℚ} (hab : (a : ℝ) < (b : ℝ))
    (hbc : (b : ℝ) < (c : ℝ)) : StrictMono ![a, b, c] := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;>
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hij ⊢
  all_goals try omega
  · exact Rat.cast_lt.mp hab
  · exact Rat.cast_lt.mp (hab.trans hbc)
  · exact Rat.cast_lt.mp hbc

private lemma adjRatIntervalDiff_hasRatBreakDecomp {r₁ s₁ r₂ s₂ r₃ s₃ : ℕ}
    (h1_nn : 0 ≤ (r₁ : ℝ) / s₁) (h₁₂ : (r₁ : ℝ) / s₁ < (r₂ : ℝ) / s₂)
    (h₂₃ : (r₂ : ℝ) / s₂ < (r₃ : ℝ) / s₃) (h₃1 : (r₃ : ℝ) / s₃ < 1) :
    let f : ℝ → ℝ := adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃
    let x : Fin 3 → ℚ := ![(r₁ : ℚ) / s₁, (r₂ : ℚ) / s₂, (r₃ : ℚ) / s₃]
    HasRatBreakDecomp f x (fun _ ↦ 0) ∧
      breakJump f x 0 = -1 ∧ breakJump f x 1 = 2 ∧ breakJump f x 2 = -1 := by
  intro f x
  have hx_mem : ∀ i : Fin 3, (0 : ℝ) ≤ (x i : ℝ) ∧ (x i : ℝ) < 1 := fun i ↦ by
    fin_cases i <;> simp only [x, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Rat.cast_div, Rat.cast_natCast]
    · exact ⟨h1_nn, h₁₂.trans (h₂₃.trans h₃1)⟩
    · exact ⟨h1_nn.trans h₁₂.le, h₂₃.trans h₃1⟩
    · exact ⟨h1_nn.trans (h₁₂.trans h₂₃).le, h₃1⟩
  obtain ⟨hf_d, hj⟩ := hasRatBreakDecomp_of_piecewise_const
    (adjRatIntervalDiff_periodic r₁ s₁ r₂ s₂ r₃ s₃) (by omega) x
    (strictMono_vec3 (by push_cast; exact h₁₂) (by push_cast; exact h₂₃)) hx_mem ![0, 1, -1]
    (fun t ht ↦ by
      have ht' : (r₃ : ℝ) / s₃ - 1 < t ∧ t < (r₁ : ℝ) / s₁ := by
        simpa [x, Rat.cast_div, Rat.cast_natCast] using ht
      change adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃ t = 0; dsimp only [adjRatIntervalDiff]
      rcases lt_or_ge t 0 with htn | ht0
      · have hfr : Int.fract t = t + 1 :=
          Int.fract_eq_iff.mpr ⟨by linarith [ht'.1], by linarith, ⟨-1, by push_cast; ring⟩⟩
        rw [hfr, Set.indicator_of_notMem (fun h ↦ by linarith [h.2, ht'.1, h₂₃]),
          Set.indicator_of_notMem (fun h ↦ by linarith [h.2, ht'.1]), sub_self]
      · rw [Int.fract_eq_self.mpr ⟨ht0, by linarith [ht'.2]⟩,
          Set.indicator_of_notMem (fun h ↦ by linarith [h.1, ht'.2]),
          Set.indicator_of_notMem (fun h ↦ by linarith [h.1, ht'.2, h₁₂]), sub_self])
    (fun i hi t ht ↦ by
      fin_cases i
      · simp at hi
      · have ht' : (r₁ : ℝ) / s₁ < t ∧ t < (r₂ : ℝ) / s₂ := by
          simpa [x, Rat.cast_div, Rat.cast_natCast] using ht
        change adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃ t = 1; dsimp only [adjRatIntervalDiff]
        rw [Int.fract_eq_self.mpr ⟨by linarith [ht'.1], by linarith [ht'.2]⟩,
          Set.indicator_of_mem (Set.mem_Icc.mpr ⟨ht'.1.le, ht'.2.le⟩),
          Set.indicator_of_notMem (fun h ↦ by linarith [h.1, ht'.2]), Pi.one_apply, sub_zero]
      · have ht' : (r₂ : ℝ) / s₂ < t ∧ t < (r₃ : ℝ) / s₃ := by
          simpa [x, Rat.cast_div, Rat.cast_natCast] using ht
        change adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃ t = -1; dsimp only [adjRatIntervalDiff]
        rw [Int.fract_eq_self.mpr ⟨by linarith [ht'.1], by linarith [ht'.2]⟩,
          Set.indicator_of_notMem (fun h ↦ by linarith [h.2, ht'.1]),
          Set.indicator_of_mem (Set.mem_Icc.mpr ⟨ht'.1.le, ht'.2.le⟩), Pi.one_apply, zero_sub])
    0 (by norm_num)
  exact ⟨hf_d, (hj 0).trans (by norm_num), (hj 1).trans (by norm_num),
    (hj 2).trans (by norm_num)⟩

private lemma adjRatIntervalDiff_decomp_zero_one {r₁ s₁ r₂ s₂ r₃ s₃ : ℕ}
    (h0 : (r₁ : ℝ) / s₁ = 0) (h₁₂ : (r₁ : ℝ) / s₁ < (r₂ : ℝ) / s₂)
    (h₂₃ : (r₂ : ℝ) / s₂ < (r₃ : ℝ) / s₃) (h₃1 : (r₃ : ℝ) / s₃ = 1) :
    HasRatBreakDecomp (adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃) ![0, (r₂ : ℚ) / s₂] (fun _ ↦ 0) := by
  let x₀ : Fin 2 → ℚ := ![0, (r₂ : ℚ) / s₂]
  have hx_mem : ∀ i : Fin 2, (0 : ℝ) ≤ (x₀ i : ℝ) ∧ (x₀ i : ℝ) < 1 := fun i ↦ by
    fin_cases i <;> simp only [x₀, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Rat.cast_zero, Rat.cast_div, Rat.cast_natCast]
    · exact ⟨le_rfl, zero_lt_one⟩
    · exact ⟨by linarith, h₂₃.trans_eq h₃1⟩
  exact (hasRatBreakDecomp_of_piecewise_const (adjRatIntervalDiff_periodic r₁ s₁ r₂ s₂ r₃ s₃)
    (by omega) x₀ (strictMono_vec2 (by push_cast; linarith)) hx_mem ![-1, 1]
    (fun t ht ↦ by
      have ht' : (r₂ : ℝ) / s₂ - 1 < t ∧ t < 0 := by
        simpa [x₀, Rat.cast_div, Rat.cast_natCast] using ht
      change adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃ t = -1
      dsimp only [adjRatIntervalDiff]; rw [h0, h₃1]
      have hfr : Int.fract t = t + 1 := Int.fract_eq_iff.mpr
        ⟨by linarith [ht'.1], by linarith [ht'.2], ⟨-1, by push_cast; ring⟩⟩
      rw [hfr, Set.indicator_of_notMem (fun h ↦ by linarith [h.2, ht'.1]),
        Set.indicator_of_mem (Set.mem_Icc.mpr ⟨by linarith [ht'.1], by linarith [ht'.2]⟩),
        Pi.one_apply, zero_sub])
    (fun i hi t ht ↦ by
      fin_cases i
      · simp at hi
      · have ht' : 0 < t ∧ t < (r₂ : ℝ) / s₂ := by
          simpa [x₀, Rat.cast_div, Rat.cast_natCast] using ht
        change adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃ t = 1
        dsimp only [adjRatIntervalDiff]; rw [h0, h₃1]
        rw [Int.fract_eq_self.mpr ⟨ht'.1.le, by linarith [ht'.2]⟩,
          Set.indicator_of_mem (Set.mem_Icc.mpr ⟨ht'.1.le, ht'.2.le⟩),
          Set.indicator_of_notMem (fun h ↦ by linarith [h.1, ht'.2]), Pi.one_apply, sub_zero])
    0 (by norm_num)).1

private lemma adjRatIntervalDiff_decomp_pos_one {r₁ s₁ r₂ s₂ r₃ s₃ : ℕ}
    (hpos : 0 < (r₁ : ℝ) / s₁) (h₁₂ : (r₁ : ℝ) / s₁ < (r₂ : ℝ) / s₂)
    (h₂₃ : (r₂ : ℝ) / s₂ < (r₃ : ℝ) / s₃) (h₃1 : (r₃ : ℝ) / s₃ = 1) :
    let f : ℝ → ℝ := adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃
    let x₀ : Fin 3 → ℚ := ![0, (r₁ : ℚ) / s₁, (r₂ : ℚ) / s₂]
    HasRatBreakDecomp f x₀ (fun _ ↦ 0) ∧
      breakJump f x₀ 0 = -1 ∧ breakJump f x₀ 1 = -1 ∧ breakJump f x₀ 2 = 2 := by
  intro f x₀
  have hx_mem : ∀ i : Fin 3, (0 : ℝ) ≤ (x₀ i : ℝ) ∧ (x₀ i : ℝ) < 1 := fun i ↦ by
    fin_cases i <;> simp only [x₀, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Rat.cast_zero, Rat.cast_div,
      Rat.cast_natCast]
    · exact ⟨le_rfl, zero_lt_one⟩
    · exact ⟨hpos.le, h₁₂.trans (h₂₃.trans_eq h₃1)⟩
    · exact ⟨(hpos.trans h₁₂).le, h₂₃.trans_eq h₃1⟩
  obtain ⟨hf_d, hj⟩ := hasRatBreakDecomp_of_piecewise_const
    (adjRatIntervalDiff_periodic r₁ s₁ r₂ s₂ r₃ s₃) (by omega) x₀
    (strictMono_vec3 (by push_cast; exact hpos) (by push_cast; exact h₁₂)) hx_mem ![-1, 0, 1]
    (fun t ht ↦ by
      have ht' : (r₂ : ℝ) / s₂ - 1 < t ∧ t < 0 := by
        simpa [x₀, Rat.cast_div, Rat.cast_natCast] using ht
      change adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃ t = -1
      dsimp only [adjRatIntervalDiff]; rw [h₃1]
      have hfr : Int.fract t = t + 1 := Int.fract_eq_iff.mpr
        ⟨by linarith [ht'.1], by linarith [ht'.2], ⟨-1, by push_cast; ring⟩⟩
      rw [hfr, Set.indicator_of_notMem (fun h ↦ by linarith [h.2, ht'.1]),
        Set.indicator_of_mem (Set.mem_Icc.mpr ⟨by linarith [ht'.1], by linarith [ht'.2]⟩),
        Pi.one_apply, zero_sub])
    (fun i hi t ht ↦ by
      fin_cases i
      · simp at hi
      · have ht' : 0 < t ∧ t < (r₁ : ℝ) / s₁ := by
          simpa [x₀, Rat.cast_div, Rat.cast_natCast] using ht
        change adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃ t = 0
        dsimp only [adjRatIntervalDiff]; rw [h₃1]
        rw [Int.fract_eq_self.mpr ⟨ht'.1.le, by linarith [ht'.2]⟩,
          Set.indicator_of_notMem (fun h ↦ by linarith [h.1, ht'.2]),
          Set.indicator_of_notMem (fun h ↦ by linarith [h.1, ht'.2, h₁₂]), sub_self]
      · have ht' : (r₁ : ℝ) / s₁ < t ∧ t < (r₂ : ℝ) / s₂ := by
          simpa [x₀, Rat.cast_div, Rat.cast_natCast] using ht
        change adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃ t = 1
        dsimp only [adjRatIntervalDiff]; rw [h₃1]
        rw [Int.fract_eq_self.mpr ⟨by linarith [ht'.1], by linarith [ht'.2]⟩,
          Set.indicator_of_mem (Set.mem_Icc.mpr ⟨ht'.1.le, ht'.2.le⟩),
          Set.indicator_of_notMem (fun h ↦ by linarith [h.1, ht'.2]), Pi.one_apply, sub_zero])
    0 (by norm_num)
  exact ⟨hf_d, (hj 0).trans (by norm_num), (hj 1).trans (by norm_num),
    (hj 2).trans (by norm_num)⟩

private lemma boundedVariationOn_adjRatIntervalDiff_Icc {r₁ s₁ r₂ s₂ r₃ s₃ : ℕ}
    (h₁₂ : (r₁ : ℝ) / s₁ < (r₂ : ℝ) / s₂) (h₂₃ : (r₂ : ℝ) / s₂ < (r₃ : ℝ) / s₃)
    (h₃1 : (r₃ : ℝ) / s₃ ≤ 1) :
    BoundedVariationOn (adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃) (Set.Icc (0 : ℝ) 1) := by
  have h1_nn : 0 ≤ (r₁ : ℝ) / s₁ := by positivity
  rcases lt_or_eq_of_le h₃1 with hlt1 | heq1
  · exact (adjRatIntervalDiff_hasRatBreakDecomp h1_nn h₁₂ h₂₃ hlt1).1.boundedVariationOn_Icc
  · rcases eq_or_lt_of_le h1_nn with h0 | hpos
    · exact (adjRatIntervalDiff_decomp_zero_one h0.symm h₁₂ h₂₃ heq1).boundedVariationOn_Icc
    · exact (adjRatIntervalDiff_decomp_pos_one hpos h₁₂ h₂₃ heq1).1.boundedVariationOn_Icc

private lemma adjRatIntervalDiff_translate_rat {r₁ s₁ r₂ s₂ r₃ s₃ : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hs₃ : 1 ≤ s₃)
    (hcop₁ : Nat.Coprime r₁ s₁) (hcop₂ : Nat.Coprime r₂ s₂) (hcop₃ : Nat.Coprime r₃ s₃)
    (h₁₂ : (r₁ : ℝ) / s₁ < (r₂ : ℝ) / s₂) (h₂₃ : (r₂ : ℝ) / s₂ < (r₃ : ℝ) / s₃)
    (h₃1 : (r₃ : ℝ) / s₃ ≤ 1) (q : ℚ) :
    (∃ r₁' s₁' r₂' s₂' r₃' s₃' : ℕ,
      1 ≤ s₁' ∧ 1 ≤ s₂' ∧ 1 ≤ s₃' ∧
      Nat.Coprime r₁' s₁' ∧ Nat.Coprime r₂' s₂' ∧ Nat.Coprime r₃' s₃' ∧
      (r₁' : ℝ) / s₁' < (r₂' : ℝ) / s₂' ∧ (r₂' : ℝ) / s₂' < (r₃' : ℝ) / s₃' ∧
      (r₃' : ℝ) / s₃' ≤ 1 ∧
      ∀ {α : ℝ}, Irrational α → ∀ N : ℕ,
        periodicBirkhoffSum (adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃) α (q : ℝ) N =
          periodicBirkhoffSum (adjRatIntervalDiff r₁' s₁' r₂' s₂' r₃' s₃') α 0 N) ∨
    (∃ (ν : ℕ) (x' : Fin ν → ℚ) (h' : ℝ → ℝ),
      HasRatBreakDecomp (fun t ↦ adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃ (t + (q : ℝ))) x' h' ∧
      (totalBreakJump (fun t ↦ adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃ (t + (q : ℝ))) x' ≠ 0 ∨
        tailJumpMoment (fun t ↦ adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃ (t + (q : ℝ))) x' ≠ 0)) := by
  let a₁ : ℚ := (r₁ : ℚ) / s₁; let a₂ : ℚ := (r₂ : ℚ) / s₂; let a₃ : ℚ := (r₃ : ℚ) / s₃
  have ha₁ : (a₁ : ℝ) = (r₁ : ℝ) / s₁ := by push_cast [a₁]; rfl
  have ha₂ : (a₂ : ℝ) = (r₂ : ℝ) / s₂ := by push_cast [a₂]; rfl
  have ha₃ : (a₃ : ℝ) = (r₃ : ℝ) / s₃ := by push_cast [a₃]; rfl
  have h1_nn : 0 ≤ (r₁ : ℝ) / s₁ := by positivity
  have ha₁_nn : (0 : ℝ) ≤ (a₁ : ℝ) := by rwa [ha₁]
  have ha₁₂ : (a₁ : ℝ) < (a₂ : ℝ) := by rwa [ha₁, ha₂]
  have ha₂₃ : (a₂ : ℝ) < (a₃ : ℝ) := by rwa [ha₂, ha₃]
  have ha₃1 : (a₃ : ℝ) ≤ 1 := by rwa [ha₃]
  let u : ℚ := Int.fract q
  have hu0 : (0 : ℝ) ≤ (u : ℝ) := by rw [ratCast_fract_eq_local]; exact Int.fract_nonneg _
  have hu1 : (u : ℝ) < 1 := by rw [ratCast_fract_eq_local]; exact Int.fract_lt_one _
  have hper := adjRatIntervalDiff_periodic r₁ s₁ r₂ s₂ r₃ s₃
  have hshift_u : ∀ α : ℝ, ∀ N : ℕ,
      periodicBirkhoffSum (adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃) α (q : ℝ) N =
        periodicBirkhoffSum (fun t ↦ adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃ (t + (u : ℝ))) α 0 N :=
    fun α N ↦ by
      rw [← periodicBirkhoffSum_fract_phase hper α (q : ℝ) N, ← ratCast_fract_eq_local q,
        show ((Int.fract q : ℚ) : ℝ) = 0 + (u : ℝ) by simp [u],
        ← periodicBirkhoffSum_translate hper (u : ℝ) α 0 N]; simp only [zero_add]
  have hshift_q_eq_u : (fun t ↦ adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃ (t + (q : ℝ))) =
      fun t ↦ adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃ (t + (u : ℝ)) := by
    ext t
    have ht : t + (q : ℝ) = (t + (u : ℝ)) + ((⌊q⌋ : ℤ) : ℝ) * 1 := by
      dsimp only [u]; rw [ratCast_fract_eq_local, Int.fract, Rat.floor_cast]; ring
    rw [ht, hper.int_mul]
  by_cases hu_zero : u = 0
  · refine Or.inl ⟨r₁, s₁, r₂, s₂, r₃, s₃, hs₁, hs₂, hs₃, hcop₁, hcop₂, hcop₃, h₁₂, h₂₃, h₃1,
      fun _ N ↦ ?_⟩
    rw [hshift_u, hu_zero, Rat.cast_zero]; simp
  have h_icc_shift : ∀ (c x y z : ℝ),
      z + c ∈ Set.Icc x y ↔ z ∈ Set.Icc (x - c) (y - c) := fun c x y z ↦ by
    simp only [Set.mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have h_case_shifted : ∀ (b₁ b₂ b₃ : ℚ), (0 : ℝ) ≤ (b₁ : ℝ) → (b₁ : ℝ) < (b₂ : ℝ) →
      (b₂ : ℝ) < (b₃ : ℝ) → (b₃ : ℝ) ≤ 1 →
      (∀ t : ℝ, Int.fract (t + (u : ℝ)) ∉ ({(a₁ : ℝ), (a₂ : ℝ), (a₃ : ℝ)} : Set ℝ) →
        Int.fract t ∉ ({(b₁ : ℝ), (b₂ : ℝ), (b₃ : ℝ)} : Set ℝ) →
        adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃ (t + (u : ℝ)) =
          adjRatIntervalDiff b₁.num.toNat b₁.den b₂.num.toNat b₂.den b₃.num.toNat b₃.den t) →
      (∃ r₁' s₁' r₂' s₂' r₃' s₃' : ℕ,
        1 ≤ s₁' ∧ 1 ≤ s₂' ∧ 1 ≤ s₃' ∧
        Nat.Coprime r₁' s₁' ∧ Nat.Coprime r₂' s₂' ∧ Nat.Coprime r₃' s₃' ∧
        (r₁' : ℝ) / s₁' < (r₂' : ℝ) / s₂' ∧ (r₂' : ℝ) / s₂' < (r₃' : ℝ) / s₃' ∧
        (r₃' : ℝ) / s₃' ≤ 1 ∧
        ∀ {α : ℝ}, Irrational α → ∀ N : ℕ,
          periodicBirkhoffSum (adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃) α (q : ℝ) N =
            periodicBirkhoffSum (adjRatIntervalDiff r₁' s₁' r₂' s₂' r₃' s₃') α 0 N) := by
    intro b₁ b₂ b₃ hb₁_nn hb₁₂ hb₂₃ hb₃1 hagree
    have hb₂_nn := hb₁_nn.trans hb₁₂.le; have hb₃_nn := hb₂_nn.trans hb₂₃.le
    have hr1 := rat_cast_eq_nat_div' hb₁_nn; have hr2 := rat_cast_eq_nat_div' hb₂_nn
    have hr3 := rat_cast_eq_nat_div' hb₃_nn
    refine ⟨b₁.num.toNat, b₁.den, b₂.num.toNat, b₂.den, b₃.num.toNat, b₃.den,
      b₁.pos, b₂.pos, b₃.pos, rat_coprime_toNat' hb₁_nn, rat_coprime_toNat' hb₂_nn,
      rat_coprime_toNat' hb₃_nn, by rwa [← hr1, ← hr2], by rwa [← hr2, ← hr3],
      by rwa [← hr3], fun {α} hα N ↦ ?_⟩
    rw [hshift_u α N]
    refine periodicBirkhoffSum_congr_orbit (fun n hn ↦ ?_) ?_
    · have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hirr_n : Irrational ((n : ℝ) * α) := by
        simpa using hα.ratCast_mul (q := (n : ℚ)) (by exact_mod_cast (by omega : n ≠ 0))
      have hirr_t : Irrational (Int.fract ((n : ℝ) * α + 0)) := by
        rw [add_zero, Int.fract]; exact hirr_n.sub_intCast _
      have hirr_tu : Irrational (Int.fract ((n : ℝ) * α + 0 + (u : ℝ))) := by
        rw [add_zero, Int.fract]; exact (hirr_n.add_ratCast u).sub_intCast _
      refine hagree ((n : ℝ) * α + 0) ?_ ?_
      · rintro (h | h | h) <;> [exact hirr_tu ⟨a₁, h.symm⟩;
          exact hirr_tu ⟨a₂, h.symm⟩; exact hirr_tu ⟨a₃, h.symm⟩]
      · rintro (h | h | h) <;> [exact hirr_t ⟨b₁, h.symm⟩;
          exact hirr_t ⟨b₂, h.symm⟩; exact hirr_t ⟨b₃, h.symm⟩]
    · have hS1 : ({(b₁ : ℝ), (b₂ : ℝ), (b₃ : ℝ)} : Set ℝ).Countable := by simp
      let S2_big : Set ℝ := ⋃ m : ℤ,
        ({(a₁ : ℝ) - (u : ℝ) + (m : ℝ), (a₂ : ℝ) - (u : ℝ) + (m : ℝ),
          (a₃ : ℝ) - (u : ℝ) + (m : ℝ)} : Set ℝ)
      have hS2_big : S2_big.Countable := Set.countable_iUnion fun _ ↦ by simp
      have hS2 : ((fun t : ℝ ↦ Int.fract (t + (u : ℝ))) ⁻¹'
          ({(a₁ : ℝ), (a₂ : ℝ), (a₃ : ℝ)} : Set ℝ)).Countable := by
        refine hS2_big.mono fun t ht ↦ Set.mem_iUnion.mpr ⟨⌊t + (u : ℝ)⌋, ?_⟩
        simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
        have hfr : Int.fract (t + (u : ℝ)) = t + (u : ℝ) - (⌊t + (u : ℝ)⌋ : ℝ) := rfl
        rcases ht with h | h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inr (Or.inr (by linarith))
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (hS1.measure_zero volume)),
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (hS2.measure_zero volume))] with t ht hnb hna
      rw [← Int.fract_eq_self.mpr ht] at hnb; exact hagree t hna hnb
  by_cases hu_le : (u : ℝ) ≤ (a₁ : ℝ)
  · refine Or.inl (h_case_shifted (a₁ - u) (a₂ - u) (a₃ - u)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) fun t hna hnb ↦ ?_)
    have h1_eq := rat_cast_eq_nat_div' (show (0 : ℝ) ≤ ((a₁ - u : ℚ) : ℝ) by push_cast; linarith)
    have h2_eq := rat_cast_eq_nat_div' (show (0 : ℝ) ≤ ((a₂ - u : ℚ) : ℝ) by push_cast; linarith)
    have h3_eq := rat_cast_eq_nat_div' (show (0 : ℝ) ≤ ((a₃ - u : ℚ) : ℝ) by push_cast; linarith)
    dsimp only [adjRatIntervalDiff]
    rw [← h1_eq, ← h2_eq, ← h3_eq, ← ha₁, ← ha₂, ← ha₃]; push_cast
    rcases fract_add_of_mem_Ico hu0 hu1 t with ⟨heq, _⟩ | ⟨heq, hge1⟩
    · rw [heq]; simp [Set.indicator_apply, h_icc_shift (u : ℝ)]
    · have hne_b3 : Int.fract t ≠ (a₃ : ℝ) - (u : ℝ) := fun heq3 ↦
        hnb (Or.inr (Or.inr (by push_cast; exact heq3)))
      rw [heq, Set.indicator_of_notMem (fun h ↦ by linarith [h.1, Int.fract_lt_one t]),
        Set.indicator_of_notMem (fun h ↦ by linarith [h.1, Int.fract_lt_one t]),
        Set.indicator_of_notMem (fun h ↦ by linarith [h.2, hge1]),
        Set.indicator_of_notMem (fun h ↦ hne_b3 (by linarith [h.2, hge1]))]
  · push Not at hu_le
    by_cases ha3_le : (a₃ : ℝ) ≤ (u : ℝ)
    · refine Or.inl (h_case_shifted (a₁ + 1 - u) (a₂ + 1 - u) (a₃ + 1 - u)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith) fun t hna hnb ↦ ?_)
      have h1_eq := rat_cast_eq_nat_div'
        (show (0 : ℝ) ≤ ((a₁ + 1 - u : ℚ) : ℝ) by push_cast; linarith)
      have h2_eq := rat_cast_eq_nat_div'
        (show (0 : ℝ) ≤ ((a₂ + 1 - u : ℚ) : ℝ) by push_cast; linarith)
      have h3_eq := rat_cast_eq_nat_div'
        (show (0 : ℝ) ≤ ((a₃ + 1 - u : ℚ) : ℝ) by push_cast; linarith)
      dsimp only [adjRatIntervalDiff]
      rw [← h1_eq, ← h2_eq, ← h3_eq, ← ha₁, ← ha₂, ← ha₃]; push_cast
      rcases fract_add_of_mem_Ico hu0 hu1 t with ⟨heq, hlt⟩ | ⟨heq, _⟩
      · have hne_a3 : Int.fract t + (u : ℝ) ≠ (a₃ : ℝ) := fun heq3 ↦
          hna (Or.inr (Or.inr (by rw [heq]; exact heq3)))
        rw [heq, Set.indicator_of_notMem (fun h ↦ by linarith [h.2, Int.fract_nonneg t]),
          Set.indicator_of_notMem (fun h ↦ hne_a3 (by linarith [h.2, Int.fract_nonneg t])),
          Set.indicator_of_notMem (fun h ↦ by linarith [h.1, hlt]),
          Set.indicator_of_notMem (fun h ↦ by linarith [h.1, hlt])]
      · rw [heq, show Int.fract t + (u : ℝ) - 1 = Int.fract t + ((u : ℝ) - 1) by ring]
        have hi1 := h_icc_shift ((u : ℝ) - 1) (a₁ : ℝ) (a₂ : ℝ) (Int.fract t)
        have hi2 := h_icc_shift ((u : ℝ) - 1) (a₂ : ℝ) (a₃ : ℝ) (Int.fract t)
        rw [show (a₁ : ℝ) - ((u : ℝ) - 1) = (a₁ : ℝ) + 1 - (u : ℝ) by ring,
          show (a₂ : ℝ) - ((u : ℝ) - 1) = (a₂ : ℝ) + 1 - (u : ℝ) by ring] at hi1
        rw [show (a₂ : ℝ) - ((u : ℝ) - 1) = (a₂ : ℝ) + 1 - (u : ℝ) by ring,
          show (a₃ : ℝ) - ((u : ℝ) - 1) = (a₃ : ℝ) + 1 - (u : ℝ) by ring] at hi2
        simp [Set.indicator_apply, hi1, hi2]
    · push Not at ha3_le
      right
      let f : ℝ → ℝ := adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃
      have hbrk_eq : ∀ {ν : ℕ} (x₀ : Fin ν → ℚ),
          shiftedRatBreaks x₀ q = shiftedRatBreaks x₀ u := fun x₀ ↦ by
        have hraw : (fun i ↦ Int.fract (x₀ i - q)) = fun i ↦ Int.fract (x₀ i - u) := by
          ext i; dsimp only [u]
          have hz : x₀ i - Int.fract q = (x₀ i - q) + ((⌊q⌋ : ℤ) : ℚ) * 1 := by
            rw [Int.fract]; ring
          rw [hz, (Int.fract_periodic (α := ℚ)).int_mul]
        simp only [shiftedRatBreaks_def, hraw]
      have hu1_gt : (r₁ : ℝ) / s₁ < (u : ℝ) := by rwa [← ha₁]
      have hu3_lt : (u : ℝ) < (r₃ : ℝ) / s₃ := by rwa [← ha₃]
      rcases lt_or_eq_of_le ha₃1 with ha3_lt1 | ha3_eq1
      · have h31_lt : (r₃ : ℝ) / s₃ < 1 := by rwa [← ha₃]
        obtain ⟨hf_decomp, hA0, hA1, hA2⟩ :=
          adjRatIntervalDiff_hasRatBreakDecomp h1_nn h₁₂ h₂₃ h31_lt
        let x₀ : Fin 3 → ℚ := ![a₁, a₂, a₃]
        have htot0 : totalBreakJump f x₀ = 0 := by
          rw [totalBreakJump_def, Fin.sum_univ_three, hA0, hA1, hA2]; ring
        have hmom_ne : tailJumpMoment (fun t ↦ f (t + (q : ℝ))) (shiftedRatBreaks x₀ q) ≠ 0 := by
          rw [hshift_q_eq_u, hbrk_eq x₀,
            tailJumpMoment_translate_rat hper hf_decomp.2.2.2.1 hu0 hu1, htot0,
            mul_zero, sub_zero, tailJumpMoment_eq_sum_breakJump_mul, Fin.sum_univ_three,
            Fin.sum_univ_three, hA0, hA1, hA2]
          simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Rat.cast_div, Rat.cast_natCast]
          by_cases hu2 : (u : ℝ) ≤ (r₂ : ℝ) / s₂
          · simp only [hu1_gt, not_lt.mpr hu2, not_lt.mpr (hu2.trans h₂₃.le), ↓reduceIte]; linarith
          · push Not at hu2
            simp only [hu1_gt, hu2, not_lt.mpr hu3_lt.le, ↓reduceIte]; linarith
        exact ⟨3, shiftedRatBreaks x₀ q, _, hf_decomp.translate_rat q, Or.inr hmom_ne⟩
      · have h31_eq : (r₃ : ℝ) / s₃ = 1 := by rwa [← ha₃]
        rcases eq_or_lt_of_le ha₁_nn with ha1_zero | ha1_pos
        · have hf_decomp := adjRatIntervalDiff_decomp_zero_one (by linarith) h₁₂ h₂₃ h31_eq
          exact ⟨2, shiftedRatBreaks ![0, a₂] q, _, hf_decomp.translate_rat q,
            (hf_decomp.translate_rat q).totalBreakJump_ne_zero_or_tailJumpMoment_ne_zero_of_le_two
              le_rfl⟩
        · have h1_pos : 0 < (r₁ : ℝ) / s₁ := by rwa [← ha₁]
          obtain ⟨hf_decomp, hA0, hA1, hA2⟩ :=
            adjRatIntervalDiff_decomp_pos_one h1_pos h₁₂ h₂₃ h31_eq
          let x₀ : Fin 3 → ℚ := ![0, a₁, a₂]
          have htot0 : totalBreakJump f x₀ = 0 := by
            rw [totalBreakJump_def, Fin.sum_univ_three, hA0, hA1, hA2]; ring
          have hmom_ne : tailJumpMoment (fun t ↦ f (t + (q : ℝ))) (shiftedRatBreaks x₀ q) ≠ 0 := by
            rw [hshift_q_eq_u, hbrk_eq x₀,
              tailJumpMoment_translate_rat hper hf_decomp.2.2.2.1 hu0 hu1, htot0,
              mul_zero, sub_zero, tailJumpMoment_eq_sum_breakJump_mul, Fin.sum_univ_three,
              Fin.sum_univ_three, hA0, hA1, hA2]
            simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              Rat.cast_zero, Rat.cast_div, Rat.cast_natCast]
            have h0_lt : (0 : ℝ) < (u : ℝ) := h1_pos.trans hu1_gt
            by_cases hu2 : (u : ℝ) ≤ (r₂ : ℝ) / s₂
            · simp only [h0_lt, hu1_gt, not_lt.mpr hu2, ↓reduceIte]; linarith
            · push Not at hu2
              simp only [h0_lt, hu1_gt, hu2, ↓reduceIte]; linarith
          exact ⟨3, shiftedRatBreaks x₀ q, _, hf_decomp.translate_rat q, Or.inr hmom_ne⟩

end RationalShifts

/-! ### 4. Upper-Density `1` Assembly (Proposition 3.4) and Remark -/

section Proposition34

private lemma ae_restrict_Ico_irrational_local :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), Irrational α := by
  refine ae_restrict_of_ae ?_; rw [ae_iff]
  have hset : {a : ℝ | ¬ Irrational a} = Set.range ((↑) : ℚ → ℝ) := by ext a; simp [Irrational]
  rw [hset]; exact (Set.countable_range _).measure_zero volume

private lemma birkhoffNegLeSet_eq_pos_neg_local (f : ℝ → ℝ) (α q : ℝ) (Φ : ℕ → ℝ) :
    birkhoffNegLeSet f α q Φ = birkhoffPosGeSet (fun t ↦ -f t) α q Φ := by
  ext N
  change (1 ≤ N ∧ periodicBirkhoffSum f α q N ≤ -Φ N) ↔
    (1 ≤ N ∧ Φ N ≤ periodicBirkhoffSum (fun t ↦ -f t) α q N)
  rw [periodicBirkhoffSum_neg_fun]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩

private lemma centered_indicator_Ico_eq_shiftedSawtooth_sub {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (t : ℝ) :
    (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract t) - (b - a) =
      shiftedSawtooth b t - shiftedSawtooth a t := by
  have ha1 : a < 1 := hab.trans_le hb
  set u : ℝ := Int.fract t
  have hu0 : 0 ≤ u := Int.fract_nonneg t
  have hu1 : u < 1 := Int.fract_lt_one t
  have hsa : shiftedSawtooth a t = u - 1 / 2 - a + (Set.Ico 0 a).indicator (1 : ℝ → ℝ) u :=
    fract_sub_eq_fract_sub_add_indicator ha ha1 t
  rcases lt_or_eq_of_le hb with hb_lt1 | rfl
  · have hsb : shiftedSawtooth b t = u - 1 / 2 - b + (Set.Ico 0 b).indicator (1 : ℝ → ℝ) u :=
      fract_sub_eq_fract_sub_add_indicator (ha.trans hab.le) hb_lt1 t
    have hdisj : Disjoint (Set.Ico 0 a) (Set.Ico a b) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
    have hun : Set.Ico 0 a ∪ Set.Ico a b = Set.Ico 0 b := Set.Ico_union_Ico_eq_Ico ha hab.le
    have hind : (Set.Ico 0 b).indicator (1 : ℝ → ℝ) u =
        (Set.Ico 0 a).indicator (1 : ℝ → ℝ) u + (Set.Ico a b).indicator (1 : ℝ → ℝ) u := by
      rw [← hun]
      exact congrFun (Set.indicator_union_of_disjoint hdisj (1 : ℝ → ℝ)) u
    linarith
  · have hsb : shiftedSawtooth 1 t = u - 1 / 2 := by
      rw [shiftedSawtooth_apply]; dsimp only [u]; rw [Int.fract_sub_one]
    have hind : (Set.Ico 0 a).indicator (1 : ℝ → ℝ) u +
        (Set.Ico a 1).indicator (1 : ℝ → ℝ) u = 1 := by
      by_cases hua : u < a
      · rw [Set.indicator_of_mem (s := Set.Ico 0 a) ⟨hu0, hua⟩,
          Set.indicator_of_notMem (s := Set.Ico a 1) (fun h ↦ not_lt_of_ge h.1 hua),
          Pi.one_apply, add_zero]
      · rw [Set.indicator_of_notMem (s := Set.Ico 0 a) (fun h ↦ hua h.2),
          Set.indicator_of_mem (s := Set.Ico a 1) ⟨not_lt.mp hua, hu1⟩,
          Pi.one_apply, zero_add]
    linarith

private lemma adjRatHalfOpenCentered_eq_sawtooth_sum {r₁ s₁ r₂ s₂ r₃ s₃ : ℕ}
    (h₁₂ : (r₁ : ℝ) / s₁ < (r₂ : ℝ) / s₂) (h₂₃ : (r₂ : ℝ) / s₂ < (r₃ : ℝ) / s₃)
    (h₃1 : (r₃ : ℝ) / s₃ ≤ 1) :
    adjRatHalfOpenCentered r₁ s₁ r₂ s₂ r₃ s₃ =
      fun t ↦ ∑ j : Fin 3, (![-1, 2, -1] j) *
        shiftedSawtooth (![(r₁ : ℚ) / s₁, (r₂ : ℚ) / s₂, (r₃ : ℚ) / s₃] j : ℝ) t := by
  ext t
  have h1_nn : 0 ≤ (r₁ : ℝ) / s₁ := by positivity
  dsimp only [adjRatHalfOpenCentered]
  rw [centered_indicator_Ico_eq_shiftedSawtooth_sub h1_nn h₁₂ (h₂₃.le.trans h₃1) t,
    centered_indicator_Ico_eq_shiftedSawtooth_sub (h1_nn.trans h₁₂.le) h₂₃ h₃1 t,
    Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Rat.cast_div, Rat.cast_natCast]
  ring

/-- **Upper natural density `1` for contiguous rational-interval differences**: for any contiguous
pair of rational intervals `[r₁/s₁, r₂/s₂]` and `[r₂/s₂, r₃/s₃]` in `[0, 1]` with
`1 ≤ s₁, s₂, s₃`, `Nat.Coprime rᵢ sᵢ`, and `0 ≤ r₁/s₁ < r₂/s₂ < r₃/s₃ ≤ 1`, and for any monotone
positive `ψ` with `∑ 1 / ψ(k + 1) = ∞`, for every rational shift `q : ℚ` and almost every
`α ∈ [0, 1)`, both `birkhoffPosGeSet` and `birkhoffNegLeSet` for
`adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃` have upper natural density `1`. -/
theorem ae_restrict_Ico_adjRatIntervalDiff_upperNaturalDensity_eq_one
    {r₁ s₁ r₂ s₂ r₃ s₃ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hs₃ : 1 ≤ s₃)
    (hcop₁ : Nat.Coprime r₁ s₁) (hcop₂ : Nat.Coprime r₂ s₂) (hcop₃ : Nat.Coprime r₃ s₃)
    (h₁₂ : (r₁ : ℝ) / s₁ < (r₂ : ℝ) / s₂) (h₂₃ : (r₂ : ℝ) / s₂ < (r₃ : ℝ) / s₃)
    (h₃1 : (r₃ : ℝ) / s₃ ≤ 1) (q : ℚ) {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ)
    (hψ_pos : ∀ x : ℝ, 0 < x → 0 < ψ x) (hψ_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1))) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      upperNaturalDensity
          (birkhoffPosGeSet (adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃) α (q : ℝ)
            (fun N ↦ ψ (Real.log N))) = 1 ∧
        upperNaturalDensity
          (birkhoffNegLeSet (adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃) α (q : ℝ)
            (fun N ↦ ψ (Real.log N))) = 1 := by
  let f : ℝ → ℝ := adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃
  rcases adjRatIntervalDiff_translate_rat hs₁ hs₂ hs₃ hcop₁ hcop₂ hcop₃ h₁₂ h₂₃ h₃1 q with
    ⟨r₁', s₁', r₂', s₂', r₃', s₃', hs₁', hs₂', hs₃', hcop₁', hcop₂', hcop₃',
      h₁₂', h₂₃', h₃1', heq⟩ |
    ⟨ν, x', h', hf_q, hne_q⟩
  · obtain ⟨c₀, hc₀_pos, α₁, β₁, γ₁, δ₁, α₂, β₂, γ₂, δ₂,
      hβ₁, hα₁, hδ₁, hγ₁, hβ₂, hα₂, hδ₂, hγ₂, hpos, hneg⟩ :=
      adjRatIntervalDiff_case_congr hs₁' hs₂' hs₃' hcop₁' hcop₂' hcop₃' h₁₂' h₂₃' h₃1'
    let x_pts : Fin 3 → ℚ := ![(r₁' : ℚ) / s₁', (r₂' : ℚ) / s₂', (r₃' : ℚ) / s₃']
    let w_pos : Fin 3 → ℝ := ![-1, 2, -1]
    let w_neg : Fin 3 → ℝ := fun j ↦ -w_pos j
    have hsaw_pos : adjRatHalfOpenCentered r₁' s₁' r₂' s₂' r₃' s₃' =
        fun t ↦ ∑ j : Fin 3, w_pos j * shiftedSawtooth (x_pts j : ℝ) t :=
      adjRatHalfOpenCentered_eq_sawtooth_sum h₁₂' h₂₃' h₃1'
    have hsaw_neg : (fun t ↦ -adjRatHalfOpenCentered r₁' s₁' r₂' s₂' r₃' s₃' t) =
        fun t ↦ ∑ j : Fin 3, w_neg j * shiftedSawtooth (x_pts j : ℝ) t := by
      ext t; rw [hsaw_pos]; dsimp only [w_neg]
      simp_rw [neg_mul]; rw [Finset.sum_neg_distrib]
    let c : ℝ := 1 / (2 * (s₁' : ℝ) * (s₂' : ℝ) * (s₃' : ℝ))
    have hc_lt1 : c < 1 := by
      have h1 : (1 : ℝ) ≤ (s₁' : ℝ) := by exact_mod_cast hs₁'
      have h2 : (1 : ℝ) ≤ (s₂' : ℝ) := by exact_mod_cast hs₂'
      have h3 : (1 : ℝ) ≤ (s₃' : ℝ) := by exact_mod_cast hs₃'
      have hprod := one_le_mul_of_one_le_of_one_le h1 (one_le_mul_of_one_le_of_one_le h2 h3)
      exact (div_lt_one (by positivity)).mpr (by linarith)
    have hc_div : ∀ x : ℝ, c * x = x / (2 * (s₁' : ℝ) * (s₂' : ℝ) * (s₃' : ℝ)) := fun x ↦ by
      dsimp only [c]; ring
    have hcent0 : ∀ {α : ℝ}, Irrational α → ∀ N : ℕ,
        periodicBirkhoffSum (adjRatIntervalDiff r₁' s₁' r₂' s₂' r₃' s₃') α 0 N =
          periodicBirkhoffSum (adjRatHalfOpenCentered r₁' s₁' r₂' s₂' r₃' s₃') α 0 N :=
      fun {α} hα N ↦ by
        have h0 := periodicBirkhoffSum_adjRatIntervalDiff_eq_centered hα h₁₂' h₂₃' h₃1' 0 N
        rwa [Rat.cast_zero] at h0
    have heq_pos : ∀ {α : ℝ}, Irrational α → ∀ N : ℕ,
        periodicBirkhoffSum f α (q : ℝ) N =
          periodicBirkhoffSum
            (fun t ↦ ∑ j : Fin 3, w_pos j * shiftedSawtooth (x_pts j : ℝ) t) α 0 N :=
      fun {α} hα N ↦ by rw [heq hα N, hcent0 hα N, hsaw_pos]
    have hpos_ae := ae_restrict_Ico_posGe_eq_one_of_sawtooth_block (q : ℝ) x_pts w_pos
      (ae_restrict_Ico_irrational_local.mono fun α hα ↦
        ⟨0, le_rfl, fun N ↦ by rw [heq_pos hα N, sub_self, abs_zero]⟩)
      (by positivity : 0 < c) hc_lt1 hc₀_pos le_rfl (by omega) hδ₁ hα₁ hγ₁
      (fun {α} hα {K b} hK hKm hqm hb ↦ by
        rw [← hsaw_pos, sub_zero, ← hcent0 hα _]
        exact hpos hα hK hKm hqm (by rwa [← hc_div]))
      hψ_mono hψ_pos hψ_div
    have hneg_ae := ae_restrict_Ico_posGe_eq_one_of_sawtooth_block (f := fun t ↦ -f t) (q : ℝ)
      x_pts w_neg
      (ae_restrict_Ico_irrational_local.mono fun α hα ↦
        ⟨0, le_rfl, fun N ↦ by
          rw [periodicBirkhoffSum_neg_fun, ← hsaw_neg, periodicBirkhoffSum_neg_fun,
            hsaw_pos, heq_pos hα N, sub_self, abs_zero]⟩)
      (by positivity : 0 < c) hc_lt1 hc₀_pos le_rfl (by omega) hδ₂ hα₂ hγ₂
      (fun {α} hα {K b} hK hKm hqm hb ↦ by
        rw [← hsaw_neg, periodicBirkhoffSum_neg_fun, sub_zero, ← hcent0 hα _]
        linarith [hneg hα hK hKm hqm (by rwa [← hc_div])])
      hψ_mono hψ_pos hψ_div
    filter_upwards [hpos_ae, hneg_ae] with α hp hn
    rw [birkhoffNegLeSet_eq_pos_neg_local]
    exact ⟨hp, hn⟩
  · have hper := adjRatIntervalDiff_periodic r₁ s₁ r₂ s₂ r₃ s₃
    filter_upwards [ae_restrict_Ico_ratDisc_upperNaturalDensity_eq_one_zero
      hf_q hne_q hψ_mono hψ_pos hψ_div] with α hα
    rwa [birkhoffPosGeSet_translate_rat hper, birkhoffNegLeSet_translate_rat hper]

/-- Specialization of `ae_restrict_Ico_adjRatIntervalDiff_upperNaturalDensity_eq_one` when
`ψ(K) / (K * log K) → ∞`. -/
theorem ae_restrict_Ico_adjRatIntervalDiff_upperNaturalDensity_eq_one_of_tendsto
    {r₁ s₁ r₂ s₂ r₃ s₃ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hs₃ : 1 ≤ s₃)
    (hcop₁ : Nat.Coprime r₁ s₁) (hcop₂ : Nat.Coprime r₂ s₂) (hcop₃ : Nat.Coprime r₃ s₃)
    (h₁₂ : (r₁ : ℝ) / s₁ < (r₂ : ℝ) / s₂) (h₂₃ : (r₂ : ℝ) / s₂ < (r₃ : ℝ) / s₃)
    (h₃1 : (r₃ : ℝ) / s₃ ≤ 1) (q : ℚ) {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ)
    (hψ_pos : ∀ x : ℝ, 0 < x → 0 < ψ x) (hψ_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1)))
    (_hψ_sup : Tendsto (fun K : ℕ ↦ ψ K / ((K : ℝ) * Real.log K)) atTop atTop) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      upperNaturalDensity
          (birkhoffPosGeSet (adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃) α (q : ℝ)
            (fun N ↦ ψ (Real.log N))) = 1 ∧
        upperNaturalDensity
          (birkhoffNegLeSet (adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃) α (q : ℝ)
            (fun N ↦ ψ (Real.log N))) = 1 :=
  ae_restrict_Ico_adjRatIntervalDiff_upperNaturalDensity_eq_one
    hs₁ hs₂ hs₃ hcop₁ hcop₂ hcop₃ h₁₂ h₂₃ h₃1 q hψ_mono hψ_pos hψ_div

/-- Specialization of `ae_restrict_Ico_adjRatIntervalDiff_upperNaturalDensity_eq_one` when `ψ` is
eventually dominated by a positive multiple of `iteratedLogBenchmark` (covering all standard
discrepancy scales, including `ψ(x) = x`). -/
theorem ae_restrict_Ico_adjRatIntervalDiff_upperNaturalDensity_eq_one_of_eventually_le
    {r₁ s₁ r₂ s₂ r₃ s₃ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hs₃ : 1 ≤ s₃)
    (hcop₁ : Nat.Coprime r₁ s₁) (hcop₂ : Nat.Coprime r₂ s₂) (hcop₃ : Nat.Coprime r₃ s₃)
    (h₁₂ : (r₁ : ℝ) / s₁ < (r₂ : ℝ) / s₂) (h₂₃ : (r₂ : ℝ) / s₂ < (r₃ : ℝ) / s₃)
    (h₃1 : (r₃ : ℝ) / s₃ ≤ 1) (q : ℚ) {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ)
    (hψ_pos : ∀ x : ℝ, 0 < x → 0 < ψ x) (hψ_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1)))
    (_hbound : ∃ C > 0, ∀ᶠ x : ℝ in atTop, ψ x ≤ C * iteratedLogBenchmark x) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      upperNaturalDensity
          (birkhoffPosGeSet (adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃) α (q : ℝ)
            (fun N ↦ ψ (Real.log N))) = 1 ∧
        upperNaturalDensity
          (birkhoffNegLeSet (adjRatIntervalDiff r₁ s₁ r₂ s₂ r₃ s₃) α (q : ℝ)
            (fun N ↦ ψ (Real.log N))) = 1 :=
  ae_restrict_Ico_adjRatIntervalDiff_upperNaturalDensity_eq_one
    hs₁ hs₂ hs₃ hcop₁ hcop₂ hcop₃ h₁₂ h₂₃ h₃1 q hψ_mono hψ_pos hψ_div

/-- **Benchmark `[1/4, 1/2] - [1/2, 3/4]` observable**: the contiguous rational-interval difference
`f(x) = 1_{[1/4, 1/2]}({x}) - 1_{[1/2, 3/4]}({x}) = adjRatIntervalDiff 1 4 1 2 3 4 x` satisfies
`HasRatBreakDecomp f ![1/4, 1/2, 3/4] 0` with `totalBreakJump = 0`, `meanJumpMoment = 0`, and
`tailJumpMoment = 0`, yet both exceedance sets have upper natural density `1` for every `q : ℚ`
and almost every `α ∈ [0, 1)`. -/
theorem quarter_half_threeQuarters_moments_and_density :
    let f : ℝ → ℝ := adjRatIntervalDiff 1 4 1 2 3 4
    let x : Fin 3 → ℚ := ![1 / 4, 1 / 2, 3 / 4]
    HasRatBreakDecomp f x (fun _ ↦ 0) ∧
      totalBreakJump f x = 0 ∧ meanJumpMoment f x = 0 ∧ tailJumpMoment f x = 0 ∧
      ∀ (q : ℚ) {ψ : ℝ → ℝ}, Monotone ψ → (∀ t : ℝ, 0 < t → 0 < ψ t) →
        ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1)) →
        ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
          upperNaturalDensity (birkhoffPosGeSet f α (q : ℝ) (fun N ↦ ψ (Real.log N))) = 1 ∧
            upperNaturalDensity (birkhoffNegLeSet f α (q : ℝ) (fun N ↦ ψ (Real.log N))) = 1 := by
  intro f x
  obtain ⟨hf_decomp, hA0, hA1, hA2⟩ := adjRatIntervalDiff_hasRatBreakDecomp
    (r₁ := 1) (s₁ := 4) (r₂ := 1) (s₂ := 2) (r₃ := 3) (s₃ := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx_eq :
      ![((1 : ℕ) : ℚ) / (4 : ℕ), ((1 : ℕ) : ℚ) / (2 : ℕ), ((3 : ℕ) : ℚ) / (4 : ℕ)] = x := by
    ext i; fin_cases i <;> norm_num [x]
  rw [hx_eq] at hf_decomp hA0 hA1 hA2
  have htot : totalBreakJump f x = 0 := by
    rw [totalBreakJump_def, Fin.sum_univ_three, hA0, hA1, hA2]; ring
  have htail : tailJumpMoment f x = 0 := by
    rw [tailJumpMoment_eq_sum_breakJump_mul, Fin.sum_univ_three, hA0, hA1, hA2]; norm_num [x]
  have hmean : meanJumpMoment f x = 0 := by
    have hc0 : cumBreakJump f x 0 = -1 := by
      rw [cumBreakJump_def, show Finset.univ.filter (· ≤ (0 : Fin 3)) = {0} by decide,
        Finset.sum_singleton, hA0]
    have hc1 : cumBreakJump f x 1 = 1 := by
      rw [cumBreakJump_def, show Finset.univ.filter (· ≤ (1 : Fin 3)) = {0, 1} by decide,
        Finset.sum_pair (by decide), hA0, hA1]; ring
    have hc2 : cumBreakJump f x 2 = 0 := by
      rw [cumBreakJump_def, show Finset.univ.filter (· ≤ (2 : Fin 3)) = Finset.univ by decide,
        Fin.sum_univ_three, hA0, hA1, hA2]; ring
    rw [meanJumpMoment_def, Fin.sum_univ_three, hc0, hc1, hc2]; norm_num [x]
  refine ⟨hf_decomp, htot, hmean, htail, fun q {ψ} hψ_mono hψ_pos hψ_div ↦ ?_⟩
  exact ae_restrict_Ico_adjRatIntervalDiff_upperNaturalDensity_eq_one
    (by omega : 1 ≤ 4) (by omega : 1 ≤ 2) (by omega : 1 ≤ 4) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) q hψ_mono hψ_pos hψ_div

end Proposition34

end Papers.arxiv_2303_15992
