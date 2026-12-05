module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivekanand Paligadu, Oliver Johnson,
   Matthew Aldridge, "Small Error Algorithms for Tropical Group Testing", arXiv:2309.07264 (v2),
   https://arxiv.org/abs/2309.07264v2 (arXiv:2309.07264v2), DOI:
   https://doi.org/10.1109/tit.2024.3445271. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07264.Thresholds

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tropical DD Converse (`arXiv:2309.07264v2`, Section 7.1 & Appendix B.1)

Formalization of the finite-sample and asymptotic converse bounds for Tropical DD under a
Bernoulli test design from Section 7.1 and Appendix B.1 of *Small Error Algorithms for Tropical
Group Testing* by Paligadu, Johnson, and Aldridge (`arXiv:2309.07264v2`,
`revised.tex`, lines 930–1056 and 1321–1396), verified under
standard Lean axioms.

## Main declarations

- **Paper-level bridges to `MultinomialOccupancy`**:
  `soleDefectiveProb_mul_le_one`, `soleDefectiveProb_le_prob`,
  `multinomialAllOccupiedProb_soleDefectiveProb_succ_le`,
  `multinomialAllOccupiedProb_soleDefectiveProb_antitone`,
  `multinomialAllOccupiedProb_soleDefectiveProb_mul_le_succ`,
  `multinomialAllOccupiedProb_soleDefectiveProb_le_exp_div`,
  `multinomialAllOccupiedProb_soleDefectiveProb_le_exp`.
- **Finite-sample exponential converse**:
  `one_sub_exp_div_le_exists_soleDefectiveTestCount_eq_zero`,
  `one_sub_exp_le_exists_soleDefectiveTestCount_eq_zero`,
  `one_sub_exp_div_le_decoderErrorProb_ddEstimate`,
  `one_sub_exp_le_decoderErrorProb_ddEstimate`.
- **Asymptotic converse**:
  `tendsto_soleDefectiveTestCount_eq_zero_of_le_ddTFin`, `tendsto_dd_decoderErrorProb_one`,
  `ddConverse_benchmark_witness`.

## Source correspondence

- `revised.tex` lines 1331–1395: `soleDefectiveProb_mul_le_one`,
  `multinomialAllOccupiedProb_soleDefectiveProb_succ_le`,
  `multinomialAllOccupiedProb_soleDefectiveProb_antitone`,
  `multinomialAllOccupiedProb_soleDefectiveProb_mul_le_succ`,
  `multinomialAllOccupiedProb_soleDefectiveProb_le_exp_div`,
  `multinomialAllOccupiedProb_soleDefectiveProb_le_exp`.
- `revised.tex` lines 970–1005:
  `one_sub_exp_le_exists_soleDefectiveTestCount_eq_zero`,
  `one_sub_exp_le_decoderErrorProb_ddEstimate`,
  `one_sub_exp_div_le_decoderErrorProb_ddEstimate`.
- `revised.tex` lines 938–942, 1013–1054:
  `tendsto_soleDefectiveTestCount_eq_zero_of_le_ddTFin`, `tendsto_dd_decoderErrorProb_one`.

## Formalization Notes

- **`revised.tex` line 1031**: Displays `P` in the numerator instead of `K`; the intended identity
  with `T ≤ (1 - δ) T_{r*}` cancels `K` against `p = ν / K`.
- **`revised.tex` line 1042**: Writes `\log(1 - q) ≥ -q / (1 + q)` instead of `-q / (1 - q)`;
  equation `\eqref{eq:Krbd}` uses the valid lower bound `-q / (1 - q)` for `0 ≤ q < 1`.
- **`revised.tex` line 1051**: Specializes `q_{r*, 1} = p \psi_{r*} / (1 - p)` to
  `\psi_{r*} / (K - 1)` as if `ν = 1`, whereas the converse holds for arbitrary fixed `ν > 0`.
-/

open MeasureTheory ProbabilityTheory Filter Real PaperLib
open scoped BigOperators Topology

namespace Papers.arxiv_2309_07264

@[expose] public section

/-! ### Paper-level bridges to `MultinomialOccupancy` -/

/-- Simplex admissibility for sole-defective probabilities: `K_r * q_{r,s} ≤ 1`. -/
theorem soleDefectiveProb_mul_le_one {d : ℕ} (K : Fin d → ℕ) (p : unitInterval) (r : Fin d) :
    (K r : ℝ) * soleDefectiveProb K (p : ℝ) r ≤ 1 :=
  (mul_soleDefectiveProb_le_levelOutcomeProb K p.2.1 p.2.2 r).trans
    (levelOutcomeProb_le_one K p.2.1 p.2.2 r)

/-- Upper bound `soleDefectiveProb K p r ≤ p` for `0 ≤ p ≤ 1`. -/
theorem soleDefectiveProb_le_prob {d : ℕ} (K : Fin d → ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (r : Fin d) : soleDefectiveProb K p r ≤ p := by
  rw [soleDefectiveProb_def]
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h1p1 : 1 - p ≤ 1 := sub_le_self 1 hp0
  have hprod : ∏ t ∈ Finset.Iio r, (1 - p) ^ K t ≤ 1 :=
    Finset.prod_le_one₀ (fun t _ ↦ pow_nonneg h1p0 (K t)) fun t _ ↦ pow_le_one₀ h1p0 h1p1
  have hpow : (1 - p) ^ (K r - 1) * p ≤ p := mul_le_of_le_one_left hp0 (pow_le_one₀ h1p0 h1p1)
  exact (mul_le_of_le_one_left (mul_nonneg (pow_nonneg h1p0 _) hp0) hprod).trans hpow

/-- Bin-step monotonicity of `multinomialAllOccupiedProb` at `soleDefectiveProb`. -/
theorem multinomialAllOccupiedProb_soleDefectiveProb_succ_le {d : ℕ} (K : Fin d → ℕ)
    (p : unitInterval) (r : Fin d) {k T : ℕ} (hk : k + 1 ≤ K r) :
    multinomialAllOccupiedProb (k + 1) (soleDefectiveProb K (p : ℝ) r) T ≤
      multinomialAllOccupiedProb k (soleDefectiveProb K (p : ℝ) r) T := by
  have hq0 := soleDefectiveProb_nonneg K p.2.1 p.2.2 r
  have hk_le : ((k + 1 : ℕ) : ℝ) * soleDefectiveProb K (p : ℝ) r ≤ 1 := by
    have hk_cast : ((k + 1 : ℕ) : ℝ) ≤ (K r : ℝ) := by exact_mod_cast hk
    exact (mul_le_mul_of_nonneg_right hk_cast hq0).trans (soleDefectiveProb_mul_le_one K p r)
  exact multinomialAllOccupiedProb_succ_le hq0 hk_le

/-- Antitonicity of `multinomialAllOccupiedProb` in bin count up to `K r`. -/
theorem multinomialAllOccupiedProb_soleDefectiveProb_antitone {d : ℕ} (K : Fin d → ℕ)
    (p : unitInterval) (r : Fin d) {k₁ k₂ T : ℕ} (h₁₂ : k₁ ≤ k₂) (h₂ : k₂ ≤ K r) :
    multinomialAllOccupiedProb k₂ (soleDefectiveProb K (p : ℝ) r) T ≤
      multinomialAllOccupiedProb k₁ (soleDefectiveProb K (p : ℝ) r) T := by
  have hq0 := soleDefectiveProb_nonneg K p.2.1 p.2.2 r
  have hk_le : (k₂ : ℝ) * soleDefectiveProb K (p : ℝ) r ≤ 1 := by
    have hk_cast : (k₂ : ℝ) ≤ (K r : ℝ) := by exact_mod_cast h₂
    exact (mul_le_mul_of_nonneg_right hk_cast hq0).trans (soleDefectiveProb_mul_le_one K p r)
  exact multinomialAllOccupiedProb_antitone_bins h₁₂ hq0 hk_le

/-- Multiplicative trial-step growth for `multinomialAllOccupiedProb` at `soleDefectiveProb`. -/
theorem multinomialAllOccupiedProb_soleDefectiveProb_mul_le_succ {d : ℕ} (K : Fin d → ℕ)
    (p : unitInterval) (r : Fin d) (T : ℕ) :
    multinomialAllOccupiedProb (K r) (soleDefectiveProb K (p : ℝ) r) T *
        (1 + (K r : ℝ) * soleDefectiveProb K (p : ℝ) r *
          (1 - soleDefectiveProb K (p : ℝ) r) ^ T) ≤
      multinomialAllOccupiedProb (K r) (soleDefectiveProb K (p : ℝ) r) (T + 1) :=
  multinomialAllOccupiedProb_mul_le_succ (soleDefectiveProb_nonneg K p.2.1 p.2.2 r)
    (soleDefectiveProb_le_one K p.2.1 p.2.2 r) (soleDefectiveProb_mul_le_one K p r)

/-- Sharp exponential upper bound with numerator power `T` on `multinomialAllOccupiedProb` at
`soleDefectiveProb`. -/
theorem multinomialAllOccupiedProb_soleDefectiveProb_le_exp_div {d : ℕ} (K : Fin d → ℕ)
    (p : unitInterval) (r : Fin d) (T : ℕ) :
    multinomialAllOccupiedProb (K r) (soleDefectiveProb K (p : ℝ) r) T ≤
      Real.exp (-((K r : ℝ) * (1 - soleDefectiveProb K (p : ℝ) r) ^ T /
        (1 + (K r : ℝ) * soleDefectiveProb K (p : ℝ) r *
          (1 - soleDefectiveProb K (p : ℝ) r) ^ T))) :=
  multinomialAllOccupiedProb_le_exp_div (soleDefectiveProb_nonneg K p.2.1 p.2.2 r)
    (soleDefectiveProb_le_one K p.2.1 p.2.2 r) (soleDefectiveProb_mul_le_one K p r)

/-- Exponential upper bound with numerator power `T + 1` on `multinomialAllOccupiedProb` at
`soleDefectiveProb`. -/
theorem multinomialAllOccupiedProb_soleDefectiveProb_le_exp {d : ℕ} (K : Fin d → ℕ)
    (p : unitInterval) (r : Fin d) (T : ℕ) :
    multinomialAllOccupiedProb (K r) (soleDefectiveProb K (p : ℝ) r) T ≤
      Real.exp (-((K r : ℝ) * (1 - soleDefectiveProb K (p : ℝ) r) ^ (T + 1) /
        (1 + (K r : ℝ) * soleDefectiveProb K (p : ℝ) r *
          (1 - soleDefectiveProb K (p : ℝ) r) ^ T))) :=
  multinomialAllOccupiedProb_le_exp (soleDefectiveProb_nonneg K p.2.1 p.2.2 r)
    (soleDefectiveProb_le_one K p.2.1 p.2.2 r) (soleDefectiveProb_mul_le_one K p r)

/-! ### Finite-sample exponential converse lower bounds -/

/-- Finite-sample lower bound (exponent `T`) on the probability that some level-`r` defective
item has zero sole-defective tests. -/
theorem one_sub_exp_div_le_exists_soleDefectiveTestCount_eq_zero {T N d : ℕ} [NeZero d]
    {K : Fin d → ℕ} {u₀ : Fin N → DefectivityLevel d} (hu₀ : u₀ ∈ defectiveVectors d N K)
    (p : unitInterval) (r : Fin d) :
    1 - Real.exp (-((K r : ℝ) * (1 - soleDefectiveProb K (p : ℝ) r) ^ T /
        (1 + (K r : ℝ) * soleDefectiveProb K (p : ℝ) r *
          (1 - soleDefectiveProb K (p : ℝ) r) ^ T))) ≤
      (bernoulliDesignMeasure T N p).real
        {x | ∃ i : Fin N,
          u₀ i = (r : DefectivityLevel d) ∧ soleDefectiveTestCount x u₀ i = 0} := by
  rw [bernoulliDesignMeasure_real_exists_soleDefectiveTestCount_eq_zero hu₀ p r]
  exact sub_le_sub_left (multinomialAllOccupiedProb_soleDefectiveProb_le_exp_div K p r T) 1

/-- Finite-sample lower bound (exponent `T + 1`) on the probability that some level-`r`
defective item has zero sole-defective tests. -/
theorem one_sub_exp_le_exists_soleDefectiveTestCount_eq_zero {T N d : ℕ} [NeZero d]
    {K : Fin d → ℕ} {u₀ : Fin N → DefectivityLevel d} (hu₀ : u₀ ∈ defectiveVectors d N K)
    (p : unitInterval) (r : Fin d) :
    1 - Real.exp (-((K r : ℝ) * (1 - soleDefectiveProb K (p : ℝ) r) ^ (T + 1) /
        (1 + (K r : ℝ) * soleDefectiveProb K (p : ℝ) r *
          (1 - soleDefectiveProb K (p : ℝ) r) ^ T))) ≤
      (bernoulliDesignMeasure T N p).real
        {x | ∃ i : Fin N,
          u₀ i = (r : DefectivityLevel d) ∧ soleDefectiveTestCount x u₀ i = 0} := by
  rw [bernoulliDesignMeasure_real_exists_soleDefectiveTestCount_eq_zero hu₀ p r]
  exact sub_le_sub_left (multinomialAllOccupiedProb_soleDefectiveProb_le_exp K p r T) 1

/-- Finite-sample exponential converse lower bound (exponent `T`) for Tropical DD error
probability. -/
theorem one_sub_exp_div_le_decoderErrorProb_ddEstimate {d T N : ℕ} [NeZero d] {K : Fin d → ℕ}
    (hK : ∑ r, K r ≤ N) (p : unitInterval) (r : Fin d) :
    1 - Real.exp (-((K r : ℝ) * (1 - soleDefectiveProb K (p : ℝ) r) ^ T /
        (1 + (K r : ℝ) * soleDefectiveProb K (p : ℝ) r *
          (1 - soleDefectiveProb K (p : ℝ) r) ^ T))) ≤
      decoderErrorProb (T := T) hK p ddEstimate :=
  (sub_le_sub_left (multinomialAllOccupiedProb_soleDefectiveProb_le_exp_div K p r T) 1).trans
    (le_decoderErrorProb_ddEstimate hK p r)

/-- Finite-sample exponential converse lower bound (exponent `T + 1`) for Tropical DD error
probability. -/
theorem one_sub_exp_le_decoderErrorProb_ddEstimate {d T N : ℕ} [NeZero d] {K : Fin d → ℕ}
    (hK : ∑ r, K r ≤ N) (p : unitInterval) (r : Fin d) :
    1 - Real.exp (-((K r : ℝ) * (1 - soleDefectiveProb K (p : ℝ) r) ^ (T + 1) /
        (1 + (K r : ℝ) * soleDefectiveProb K (p : ℝ) r *
          (1 - soleDefectiveProb K (p : ℝ) r) ^ T))) ≤
      decoderErrorProb (T := T) hK p ddEstimate :=
  (sub_le_sub_left (multinomialAllOccupiedProb_soleDefectiveProb_le_exp K p r T) 1).trans
    (le_decoderErrorProb_ddEstimate hK p r)

/-! ### Asymptotic converse bounds -/

private lemma soleDefectiveProb_div_one_sub_eq {d : ℕ} {K : Fin d → ℕ} {p : ℝ} {r : Fin d}
    (hr : 1 ≤ K r) (hp : p ≠ 1) (hq : soleDefectiveProb K p r ≠ 1)
    (hden : 1 - p * (1 + levelTailAvoidProb K p r) ≠ 0) :
    soleDefectiveProb K p r / (1 - soleDefectiveProb K p r) =
      p * levelTailAvoidProb K p r / (1 - p * (1 + levelTailAvoidProb K p r)) := by
  have hrel := one_sub_mul_soleDefectiveProb_eq p hr
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.symm
  have h1q : 1 - soleDefectiveProb K p r ≠ 0 := sub_ne_zero.mpr hq.symm
  have hprod :
      (1 - p) * (1 - soleDefectiveProb K p r) = 1 - p * (1 + levelTailAvoidProb K p r) := by
    linarith
  field_simp [h1q, hden]
  calc soleDefectiveProb K p r * (1 - p * (1 + levelTailAvoidProb K p r))
      = soleDefectiveProb K p r * ((1 - p) * (1 - soleDefectiveProb K p r)) := by rw [hprod]
    _ = ((1 - p) * soleDefectiveProb K p r) * (1 - soleDefectiveProb K p r) := by ring
    _ = (1 - soleDefectiveProb K p r) * p * levelTailAvoidProb K p r := by rw [hrel]; ring

private lemma one_sub_mul_div_one_add_mono {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ha0 : 0 ≤ a)
    (hab : a ≤ b) :
    (1 - q) * a / (1 + q * a) ≤ (1 - q) * b / (1 + q * b) := by
  have hda : 0 < 1 + q * a := by linarith [mul_nonneg hq0 ha0]
  have hdb : 0 < 1 + q * b := by linarith [mul_nonneg hq0 (ha0.trans hab)]
  rw [div_le_div_iff₀ hda hdb]
  have hdiff : (1 - q) * b * (1 + q * a) - (1 - q) * a * (1 + q * b) = (1 - q) * (b - a) := by
    ring
  linarith [mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hab)]

private lemma pow_ge_rpow_of_mul_div_le {Kr : ℕ} {T : ℕ} {q c : ℝ} (hKr : 1 ≤ Kr)
    (hq1 : q < 1) (hc : (T : ℝ) * (q / (1 - q)) ≤ (1 - c) * Real.log Kr) :
    (Kr : ℝ) ^ c ≤ (Kr : ℝ) * (1 - q) ^ T := by
  have hKr_pos : (0 : ℝ) < Kr := Nat.cast_pos.mpr hKr
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hlog_inv : Real.log ((1 - q)⁻¹) ≤ q / (1 - q) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1q_pos)
    have h2 : (1 - q)⁻¹ - 1 = q / (1 - q) := by field_simp [h1q_pos.ne']; ring
    rwa [h2] at h1
  have hlog_sub : -(q / (1 - q)) ≤ Real.log (1 - q) := by
    rw [← neg_neg (Real.log (1 - q)), ← Real.log_inv]; exact neg_le_neg hlog_inv
  have hpow_ge : Real.exp (-((1 - c) * Real.log Kr)) ≤ (1 - q) ^ T := by
    calc Real.exp (-((1 - c) * Real.log Kr))
        ≤ Real.exp (-((T : ℝ) * (q / (1 - q)))) := Real.exp_le_exp.mpr (neg_le_neg hc)
      _ = Real.exp ((T : ℝ) * -(q / (1 - q))) := by ring_nf
      _ ≤ Real.exp ((T : ℝ) * Real.log (1 - q)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog_sub (Nat.cast_nonneg T))
      _ = (Real.exp (Real.log (1 - q))) ^ T := by rw [Real.exp_nat_mul]
      _ = (1 - q) ^ T := by rw [Real.exp_log h1q_pos]
  calc (Kr : ℝ) ^ c
      = Real.exp (Real.log Kr * c) := Real.rpow_def_of_pos hKr_pos c
    _ = Real.exp (Real.log Kr + -((1 - c) * Real.log Kr)) := by congr 1; ring
    _ = Real.exp (Real.log Kr) * Real.exp (-((1 - c) * Real.log Kr)) := Real.exp_add _ _
    _ = (Kr : ℝ) * Real.exp (-((1 - c) * Real.log Kr)) := by rw [Real.exp_log hKr_pos]
    _ ≤ (Kr : ℝ) * (1 - q) ^ T := mul_le_mul_of_nonneg_left hpow_ge hKr_pos.le

/-- Core asymptotic converse bound on the zero-sole-defective event
`∃ i, u₀ n i = rStar n ∧ soleDefectiveTestCount x (u₀ n) i = 0`: whenever
`T n ≤ (1 - δ) * ddTFin (K n) ν` with `ν > 0` and `δ > 0`, `p n = ν / K n`, and `∑ r, K n r → ∞`,
this failure event probability tends to `1`. -/
theorem tendsto_soleDefectiveTestCount_eq_zero_of_le_ddTFin
    {d : ℕ} [NeZero d] {N T : ℕ → ℕ} {K : ℕ → Fin d → ℕ}
    {u₀ : ∀ n, Fin (N n) → DefectivityLevel d}
    (hu₀ : ∀ n, u₀ n ∈ defectiveVectors d (N n) (K n))
    {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop, (p n : ℝ) = ν / (∑ r, K n r : ℕ))
    (hK_lim : Tendsto (fun n ↦ ∑ r, K n r) atTop atTop)
    {rStar : ℕ → Fin d} (hrStar : ∀ n r, ddTLevel (K n) ν r ≤ ddTLevel (K n) ν (rStar n))
    (hT : ∀ᶠ n in atTop, (T n : ℝ) ≤ (1 - δ) * ddTFin (K n) ν) :
    Tendsto (fun n ↦ (bernoulliDesignMeasure (T n) (N n) (p n)).real
        {x | ∃ i : Fin (N n),
          u₀ n i = (rStar n : DefectivityLevel d) ∧ soleDefectiveTestCount x (u₀ n) i = 0})
      atTop (𝓝 1) := by
  have hKr_lim : Tendsto (fun n ↦ K n (rStar n)) atTop atTop :=
    tendsto_dd_max_level_atTop hν hK_lim hrStar
  have hKtot_r : Tendsto (fun n ↦ ((∑ r, K n r : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hK_lim
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · have hev_one : ∀ᶠ n in atTop, (bernoulliDesignMeasure (T n) (N n) (p n)).real
        {x | ∃ i : Fin (N n),
          u₀ n i = (rStar n : DefectivityLevel d) ∧
            soleDefectiveTestCount x (u₀ n) i = 0} = 1 := by
      filter_upwards [hT, hKtot_r.eventually_ge_atTop ν, hKr_lim.eventually_ge_atTop 1]
        with n hTn hνKn hKr1
      have hdd_nonneg : 0 ≤ ddTFin (K n) ν := ddTFin_nonneg (K n) hν.le hνKn
      have hTn0 : (T n : ℝ) ≤ 0 :=
        hTn.trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hδ1) hdd_nonneg)
      have hT_zero : T n = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hTn0)
      rw [bernoulliDesignMeasure_real_exists_soleDefectiveTestCount_eq_zero
          (hu₀ n) (p n) (rStar n),
        hT_zero, multinomialAllOccupiedProb_zero_right,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), sub_zero]
    exact tendsto_const_nhds.congr' (hev_one.mono fun _ h ↦ h.symm)
  · let Ktot : ℕ → ℕ := fun n ↦ ∑ r, K n r
    let q : ℕ → ℝ := fun n ↦ soleDefectiveProb (K n) (p n : ℝ) (rStar n)
    let a : ℕ → ℝ := fun n ↦ (K n (rStar n) : ℝ) ^ (δ / 2)
    let expArg : ℕ → ℝ := fun n ↦
      (K n (rStar n) : ℝ) * (1 - q n) ^ (T n + 1) /
        (1 + (K n (rStar n) : ℝ) * q n * (1 - q n) ^ (T n))
    let lowArg : ℕ → ℝ := fun n ↦ (1 - q n) * a n / (1 + q n * a n)
    have hp_lim : Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop hKtot_r).congr' (hp.mono fun _ h ↦ h.symm)
    have hq_lim : Tendsto q atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp_lim ?_ ?_
      · exact Eventually.of_forall fun n ↦ soleDefectiveProb_nonneg (K n) (p n).2.1 (p n).2.2 _
      · exact Eventually.of_forall fun n ↦ soleDefectiveProb_le_prob (K n) (p n).2.1 (p n).2.2 _
    have ha_lim : Tendsto a atTop atTop :=
      (tendsto_rpow_atTop (half_pos hδ)).comp (tendsto_natCast_atTop_atTop.comp hKr_lim)
    have hqa_lim : Tendsto (fun n ↦ q n * a n) atTop (𝓝 0) := by
      have hpow_lim : Tendsto (fun n ↦ ν * (Ktot n : ℝ) ^ (δ / 2 - 1)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n ↦ (Ktot n : ℝ) ^ (-(1 - δ / 2))) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by linarith)).comp hKtot_r
        simpa [show -(1 - δ / 2) = δ / 2 - 1 by ring] using (tendsto_const_nhds (x := ν)).mul h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_lim ?_ ?_
      · exact Eventually.of_forall fun n ↦ mul_nonneg
          (soleDefectiveProb_nonneg (K n) (p n).2.1 (p n).2.2 _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      · filter_upwards [hp, hK_lim.eventually_gt_atTop 0] with n hpn hKpos
        have hKpos_r : (0 : ℝ) < Ktot n := Nat.cast_pos.mpr hKpos
        have hq_le : q n ≤ ν / (Ktot n : ℝ) :=
          (soleDefectiveProb_le_prob (K n) (p n).2.1 (p n).2.2 _).trans_eq hpn
        have ha_le : a n ≤ (Ktot n : ℝ) ^ (δ / 2) := by
          refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (half_pos hδ).le
          exact_mod_cast
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (rStar n))
        calc q n * a n ≤ (ν / (Ktot n : ℝ)) * (Ktot n : ℝ) ^ (δ / 2) :=
            mul_le_mul hq_le ha_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
              (div_nonneg hν.le hKpos_r.le)
          _ = ν * ((Ktot n : ℝ) ^ (-1 : ℝ) * (Ktot n : ℝ) ^ (δ / 2)) := by
            rw [Real.rpow_neg_one, div_eq_mul_inv]; ring
          _ = ν * (Ktot n : ℝ) ^ (δ / 2 - 1) := by
            rw [← Real.rpow_add hKpos_r]; congr 2; ring
    have hlow_lim : Tendsto lowArg atTop atTop := by
      have hnum : Tendsto (fun n ↦ (1 - q n) * a n) atTop atTop :=
        Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 1)
          (by simpa using tendsto_const_nhds.sub hq_lim) ha_lim
      have hev_le : ∀ᶠ n in atTop, (1 - q n) * a n / 2 ≤ lowArg n := by
        filter_upwards [hqa_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hqan
        have hqa_nonneg : 0 ≤ q n * a n :=
          mul_nonneg (soleDefectiveProb_nonneg (K n) (p n).2.1 (p n).2.2 (rStar n))
            (Real.rpow_nonneg (Nat.cast_nonneg (K n (rStar n))) (δ / 2))
        have hden_pos : 0 < 1 + q n * a n := by linarith
        have hnum_nonneg : 0 ≤ (1 - q n) * a n :=
          mul_nonneg (sub_nonneg.mpr (soleDefectiveProb_le_one (K n) (p n).2.1 (p n).2.2 _))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        exact div_le_div_of_nonneg_left hnum_nonneg hden_pos (by linarith)
      exact tendsto_atTop_mono' atTop hev_le (hnum.atTop_div_const (by norm_num))
    have hev_le_arg : ∀ᶠ n in atTop, lowArg n ≤ expArg n := by
      filter_upwards [hp, hT, hK_lim.eventually_gt_atTop 0, hKtot_r.eventually_gt_atTop ν,
        hKr_lim.eventually_ge_atTop 1,
        hp_lim.eventually (Iic_mem_nhds (by linarith [half_pos hδ] : (0 : ℝ) < δ / 4))]
        with n hpn hTn hKpos hνKn hKr1 hpn_small
      have hKpos_r : (0 : ℝ) < Ktot n := Nat.cast_pos.mpr hKpos
      have hψ0 : 0 < ddPsi (K n) ν (rStar n) := ddPsi_pos (K n) hKpos hνKn (rStar n)
      have hψ1 : ddPsi (K n) ν (rStar n) ≤ 1 := ddPsi_le_one (K n) hν.le hνKn.le (rStar n)
      have hp_lt1 : (p n : ℝ) < 1 := by linarith
      have hq0 : 0 ≤ q n := soleDefectiveProb_nonneg (K n) (p n).2.1 (p n).2.2 _
      have hq_lt1 : q n < 1 :=
        (soleDefectiveProb_le_prob (K n) (p n).2.1 (p n).2.2 _).trans_lt hp_lt1
      have hden_pos : 0 < 1 - (p n : ℝ) * (1 + ddPsi (K n) ν (rStar n)) := by
        have h1 : (p n : ℝ) * (1 + ddPsi (K n) ν (rStar n)) ≤ (p n : ℝ) * 2 :=
          mul_le_mul_of_nonneg_left (by linarith) (p n).2.1
        linarith
      have hq_div : q n / (1 - q n) =
          (p n : ℝ) * ddPsi (K n) ν (rStar n) /
            (1 - (p n : ℝ) * (1 + ddPsi (K n) ν (rStar n))) := by
        dsimp only [q]
        rw [ddPsi_def, hpn]
        refine soleDefectiveProb_div_one_sub_eq hKr1 ?_ ?_ ?_
        · simpa [hpn] using hp_lt1.ne
        · simpa [q, hpn] using hq_lt1.ne
        · simpa [ddPsi_def, hpn] using hden_pos.ne'
      have hdd_eq : ddTFin (K n) ν = ddTLevel (K n) ν (rStar n) :=
        le_antisymm (Finset.sup'_le _ _ fun r _ ↦ hrStar n r)
          (ddTLevel_le_ddTFin (K n) ν (rStar n))
      have hT_le : (T n : ℝ) ≤ (1 - δ) * ddTLevel (K n) ν (rStar n) := hdd_eq ▸ hTn
      have hTψ : ddTLevel (K n) ν (rStar n) * ((p n : ℝ) * ddPsi (K n) ν (rStar n)) =
          Real.log (K n (rStar n)) := by
        rw [ddTLevel_def, hpn]
        field_simp [hν.ne', hψ0.ne', hKpos_r.ne']
      have hcoeff : (1 - δ) / (1 - (p n : ℝ) * (1 + ddPsi (K n) ν (rStar n))) ≤ 1 - δ / 2 := by
        rw [div_le_iff₀ hden_pos]
        have h2 : (1 - δ / 2) * ((p n : ℝ) * (1 + ddPsi (K n) ν (rStar n))) ≤
            1 * ((p n : ℝ) * 2) := by
          refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (by linarith) (p n).2.1)
            (mul_nonneg (p n).2.1 (by linarith [hψ0.le])) (by linarith)
        linarith
      have hc : (T n : ℝ) * (q n / (1 - q n)) ≤ (1 - δ / 2) * Real.log (K n (rStar n)) := by
        have hq_div_nonneg : 0 ≤ q n / (1 - q n) := div_nonneg hq0 (sub_nonneg.mpr hq_lt1.le)
        calc (T n : ℝ) * (q n / (1 - q n))
            ≤ (1 - δ) * ddTLevel (K n) ν (rStar n) * (q n / (1 - q n)) :=
              mul_le_mul_of_nonneg_right hT_le hq_div_nonneg
          _ = ((1 - δ) / (1 - (p n : ℝ) * (1 + ddPsi (K n) ν (rStar n)))) *
                (ddTLevel (K n) ν (rStar n) * ((p n : ℝ) * ddPsi (K n) ν (rStar n))) := by
              rw [hq_div]; ring
          _ = ((1 - δ) / (1 - (p n : ℝ) * (1 + ddPsi (K n) ν (rStar n)))) *
                Real.log (K n (rStar n)) := by rw [hTψ]
          _ ≤ (1 - δ / 2) * Real.log (K n (rStar n)) :=
              mul_le_mul_of_nonneg_right hcoeff (Real.log_natCast_nonneg _)
      have ha_le_u : a n ≤ (K n (rStar n) : ℝ) * (1 - q n) ^ (T n) :=
        pow_ge_rpow_of_mul_div_le hKr1 hq_lt1 hc
      have hmono := one_sub_mul_div_one_add_mono hq0 hq_lt1.le
        (Real.rpow_nonneg (Nat.cast_nonneg _) _) ha_le_u
      refine hmono.trans_eq ?_
      dsimp only [expArg]; rw [pow_succ]; ring
    have hexpArg_lim : Tendsto expArg atTop atTop := tendsto_atTop_mono' atTop hev_le_arg hlow_lim
    have hbd_lim : Tendsto (fun n ↦ 1 - Real.exp (-expArg n)) atTop (𝓝 1) := by
      have hexp0 : Tendsto (fun n ↦ Real.exp (-expArg n)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hexpArg_lim)
      simpa using tendsto_const_nhds.sub hexp0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbd_lim tendsto_const_nhds ?_ ?_
    · exact Eventually.of_forall fun n ↦
        one_sub_exp_le_exists_soleDefectiveTestCount_eq_zero (hu₀ n) (p n) (rStar n)
    · exact Eventually.of_forall fun _ ↦ measureReal_le_one

/-- **Tropical DD Converse**: for fixed `d ≥ 1`, `ν > 0`, and `δ > 0`, if `∑ r, K n r → ∞`,
`(p n : ℝ) = ν / ∑ r, K n r` eventually, and `T n ≤ (1 - δ) * ddTFin (K n) ν` eventually, then
the error probability of Tropical DD converges to `1`. -/
theorem tendsto_dd_decoderErrorProb_one {d : ℕ} [NeZero d] {N T : ℕ → ℕ} {K : ℕ → Fin d → ℕ}
    (hK : ∀ n, ∑ r, K n r ≤ N n) {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop, (p n : ℝ) = ν / (∑ r, K n r : ℕ))
    (hK_lim : Tendsto (fun n ↦ ∑ r, K n r) atTop atTop)
    (hT : ∀ᶠ n in atTop, (T n : ℝ) ≤ (1 - δ) * ddTFin (K n) ν) :
    Tendsto (fun n ↦ decoderErrorProb (T := T n) (hK n) (p n) ddEstimate) atTop (𝓝 1) := by
  let u₀ : ∀ n, Fin (N n) → DefectivityLevel d :=
    fun n ↦ Classical.choose (defectiveVectors_nonempty_iff.mpr (hK n))
  have hu₀ : ∀ n, u₀ n ∈ defectiveVectors d (N n) (K n) :=
    fun n ↦ Classical.choose_spec (defectiveVectors_nonempty_iff.mpr (hK n))
  let rStar : ℕ → Fin d := fun n ↦ Classical.choose (exists_ddTFin_eq_ddTLevel (K n) ν)
  have hrStar : ∀ n r, ddTLevel (K n) ν r ≤ ddTLevel (K n) ν (rStar n) := fun n r ↦ by
    rw [← Classical.choose_spec (exists_ddTFin_eq_ddTLevel (K n) ν)]
    exact ddTLevel_le_ddTFin (K n) ν r
  have hsole := tendsto_soleDefectiveTestCount_eq_zero_of_le_ddTFin hu₀ hν hδ hp hK_lim hrStar hT
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsole tendsto_const_nhds ?_ ?_
  · exact Eventually.of_forall fun n ↦ by
      rw [bernoulliDesignMeasure_real_exists_soleDefectiveTestCount_eq_zero
          (hu₀ n) (p n) (rStar n)]
      exact le_decoderErrorProb_ddEstimate (hK n) (p n) (rStar n)
  · exact Eventually.of_forall fun n ↦ by
      rw [decoderErrorProb_def]; exact measureReal_le_one

/-! ### Non-vacuity benchmark witness -/

/-- Concrete finite-sample non-vacuity witness on `d = 2`, `N = 5`, `K = ![1, 3]`, `T = 4`,
`p = 1 / 4`, `ν = 1`, `δ = 1 / 5`: all finite-sample converse hypotheses hold nontrivially,
with `0 < 1 - exp(...) ≤ P(∃ i, M_{1,i} = 0) ≤ P_err(DD) < 1`. -/
theorem ddConverse_benchmark_witness :
    let K : Fin 2 → ℕ := ![1, 3]
    let hK : ∑ r, K r ≤ 5 := by decide
    let p : unitInterval := ⟨1 / 4, by norm_num⟩
    let u₀ : Fin 5 → DefectivityLevel 2 :=
      ![(0 : DefectivityLevel 2), (1 : DefectivityLevel 2), (1 : DefectivityLevel 2),
        (1 : DefectivityLevel 2), ⊤]
    u₀ ∈ defectiveVectors 2 5 K ∧
      (p : ℝ) = (1 : ℝ) / (∑ r, K r : ℕ) ∧
      (4 : ℝ) ≤ (1 - (1 / 5 : ℝ)) * ddTFin K 1 ∧
      0 < 1 - Real.exp (-((K 1 : ℝ) * (1 - soleDefectiveProb K (p : ℝ) 1) ^ (4 + 1) /
        (1 + (K 1 : ℝ) * soleDefectiveProb K (p : ℝ) 1 *
          (1 - soleDefectiveProb K (p : ℝ) 1) ^ 4))) ∧
      1 - Real.exp (-((K 1 : ℝ) * (1 - soleDefectiveProb K (p : ℝ) 1) ^ (4 + 1) /
        (1 + (K 1 : ℝ) * soleDefectiveProb K (p : ℝ) 1 *
          (1 - soleDefectiveProb K (p : ℝ) 1) ^ 4))) ≤
        (bernoulliDesignMeasure 4 5 p).real
          {x | ∃ i : Fin 5,
            u₀ i = ((1 : Fin 2) : DefectivityLevel 2) ∧ soleDefectiveTestCount x u₀ i = 0} ∧
      (bernoulliDesignMeasure 4 5 p).real
        {x | ∃ i : Fin 5,
          u₀ i = ((1 : Fin 2) : DefectivityLevel 2) ∧ soleDefectiveTestCount x u₀ i = 0} ≤
        decoderErrorProb (T := 4) hK p ddEstimate ∧
      decoderErrorProb (T := 4) hK p ddEstimate < 1 := by
  intro K hK p u₀
  have hKsum : ∑ r, K r = 4 := by decide
  have hu₀_mem : u₀ ∈ defectiveVectors 2 5 K := by
    rw [mem_defectiveVectors]; intro r; fin_cases r <;> decide
  have hp_eq : (p : ℝ) = (1 : ℝ) / (∑ r, K r : ℕ) := by simp [p, hKsum]
  have hT_cond : (4 : ℝ) ≤ (1 - (1 / 5 : ℝ)) * ddTFin K 1 := by
    have hexp1 : Real.exp 1 < 3 := by
      have h1 := Real.add_one_le_exp (-1 / 6 : ℝ)
      have h2 : (5 / 6 : ℝ) ≤ (Real.exp (1 / 6 : ℝ))⁻¹ := by
        rw [← Real.exp_neg]; convert h1 using 1 <;> norm_num
      have hsix : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
        have hpos : 0 < Real.exp (1 / 6 : ℝ) := Real.exp_pos _
        rw [le_inv_comm₀ (by norm_num) hpos] at h2
        linarith
      have hpow : Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ 6 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hpow]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le hsix 6).trans_lt (by norm_num)
    have hlog3 : 1 < Real.log 3 := (lt_log_iff_exp_lt (by norm_num)).mpr hexp1
    have hpsi : ddPsi K 1 1 = 81 / 256 := by
      rw [ddPsi_eq_pow, hKsum, show ∑ t ∈ Finset.Iic (1 : Fin 2), K t = 4 by decide]
      norm_num
    have hlevel : 5 ≤ ddTLevel K 1 1 := by
      rw [ddTLevel_def, hKsum, show K 1 = 3 by decide, hpsi]
      nlinarith
    have hfin : 5 ≤ ddTFin K 1 := hlevel.trans (ddTLevel_le_ddTFin K 1 1)
    linarith
  have hbound_pos :
      0 < 1 - Real.exp (-((K 1 : ℝ) * (1 - soleDefectiveProb K (p : ℝ) 1) ^ (4 + 1) /
        (1 + (K 1 : ℝ) * soleDefectiveProb K (p : ℝ) 1 *
          (1 - soleDefectiveProb K (p : ℝ) 1) ^ 4))) := by
    have hq_nonneg : 0 ≤ soleDefectiveProb K (p : ℝ) 1 :=
      soleDefectiveProb_nonneg K p.2.1 p.2.2 1
    have hq_lt1 : soleDefectiveProb K (p : ℝ) 1 < 1 :=
      (soleDefectiveProb_le_prob K p.2.1 p.2.2 1).trans_lt (by simp [p]; norm_num)
    have h1q_pos : 0 < 1 - soleDefectiveProb K (p : ℝ) 1 := sub_pos.mpr hq_lt1
    have hnum_pos : 0 < (K 1 : ℝ) * (1 - soleDefectiveProb K (p : ℝ) 1) ^ (4 + 1) := by
      rw [show K 1 = 3 by decide]; exact mul_pos (by norm_num) (pow_pos h1q_pos _)
    have hden_pos : 0 < 1 + (K 1 : ℝ) * soleDefectiveProb K (p : ℝ) 1 *
        (1 - soleDefectiveProb K (p : ℝ) 1) ^ 4 := by
      have hterm : 0 ≤ (K 1 : ℝ) * soleDefectiveProb K (p : ℝ) 1 *
          (1 - soleDefectiveProb K (p : ℝ) 1) ^ 4 :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hq_nonneg) (pow_nonneg h1q_pos.le _)
      linarith
    have hexp_lt1 : Real.exp (-((K 1 : ℝ) * (1 - soleDefectiveProb K (p : ℝ) 1) ^ (4 + 1) /
        (1 + (K 1 : ℝ) * soleDefectiveProb K (p : ℝ) 1 *
          (1 - soleDefectiveProb K (p : ℝ) 1) ^ 4))) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hnum_pos hden_pos))
    linarith
  have hsole_le_err : (bernoulliDesignMeasure 4 5 p).real
      {x | ∃ i : Fin 5,
        u₀ i = ((1 : Fin 2) : DefectivityLevel 2) ∧ soleDefectiveTestCount x u₀ i = 0} ≤
      decoderErrorProb (T := 4) hK p ddEstimate := by
    rw [bernoulliDesignMeasure_real_exists_soleDefectiveTestCount_eq_zero hu₀_mem p 1]
    exact le_decoderErrorProb_ddEstimate hK p 1
  have herr_lt1 : decoderErrorProb (T := 4) hK p ddEstimate < 1 := by
    let x₀ : TestMatrix 4 5 :=
      ![![true, false, false, false, false],
        ![false, true, false, false, false],
        ![false, false, true, false, false],
        ![false, false, false, true, false]]
    have hdd : ddEstimate x₀ (testOutcome x₀ u₀) = u₀ := by
      ext i; fin_cases i <;> decide
    have hp_pos : 0 < (p : ℝ) := by simp [p]
    have h1p_pos : 0 < 1 - (p : ℝ) := by simp [p]; norm_num
    have hpt_pos : 0 < (jointTestMeasure 4 hK p).real {(u₀, x₀)} := by
      rw [measureReal_def, jointTestMeasure_def, ← Set.singleton_prod_singleton,
        Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
        combinatorialPriorMeasure_real_singleton_of_mem hK hu₀_mem,
        bernoulliDesignMeasure_real_singleton]
      refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.deficientMultinomial_pos_of_le hK))) ?_
      exact Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ by
        split_ifs <;> assumption
    have hsuc_pos : 0 < decoderSuccessProb (T := 4) hK p ddEstimate := by
      rw [decoderSuccessProb_def]
      exact hpt_pos.trans_le (measureReal_mono (Set.singleton_subset_iff.mpr hdd))
    have hsum := decoderSuccessProb_add_decoderErrorProb_eq_one (T := 4) hK p ddEstimate
    rw [eq_sub_of_add_eq' hsum]
    exact sub_lt_self 1 hsuc_pos
  exact ⟨hu₀_mem, hp_eq, hT_cond, hbound_pos,
    one_sub_exp_le_exists_soleDefectiveTestCount_eq_zero hu₀_mem p 1, hsole_le_err, herr_lt1⟩

end

end Papers.arxiv_2309_07264
