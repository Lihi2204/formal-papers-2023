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

public import Papers.arxiv_2303_15992.BorelCantelliQuant
public import Papers.arxiv_2303_15992.OstrowskiCounting
public import Papers.arxiv_2303_15992.SawtoothRemainderDet

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Truncated Continued-Fraction Moments and Kesten Second-Moment Bound

This module combines the residue-class Bernoulli-2 coefficients from `SawtoothRemainderDet` with
exponential Gauss–Kuzmin convergence (`Ergodicity`) and the Kesten–Szüsz congruence mixing theorem
(`KestenMixing`) to establish the second-moment bound for truncated sawtooth Ostrowski drifts:

- **Mutual density bounds (`restrict_Ico_gaussMeasure_real_bounds`)**: factor-`2` equivalence
  between `volume.restrict (Ico 0 1)` and `gaussMeasure`.
- **Truncated continued-fraction moments (`integral_sawtoothTruncDigit_sq_gaussMeasure_le`)**:
  second-moment control `∫ (sawtoothTruncDigit M x k)^2 dμ_G ≤ 2 M`.
- **Kesten second-moment bound (`exists_integral_sq_sum_sawtoothDriftTrunc_le`)**: for every
  `q : ℚ`, there exists `C_q > 0` such that for all `1 ≤ M` and all `m : ℕ`,
  `∫ x, (∑ ℓ < m, sawtoothDriftTrunc q M ℓ x)^2 dP ≤ C_q * (m + 1) * M`.

## Source correspondence

- `main.tex` (`arXiv:2303.15992`):
  - Kesten–Ostrowski `L²` drift ingredient replacing the super-`K log K` growth-reduction step at
    lines 857 and 1298 across Theorem 1, Corollary 2, Theorem 3(i), Theorem 7, and
    Proposition 3.4.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_15992

open Dynamics Filter Function GenContFract MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Truncated Continued-Fraction Moments and Kesten Second-Moment Bound -/

section KestenSecondMoment

lemma isProbabilityMeasure_restrict_Ico :
    IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  constructor; rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]

lemma gaussMeasure_real_inter_Ico_eq (S : Set ℝ) :
    gaussMeasure.real (S ∩ Set.Ico 0 1) = gaussMeasure.real S := by
  have hc0 : gaussMeasure (Set.Ico (0 : ℝ) 1)ᶜ = 0 :=
    measure_mono_null (fun x hx ↦ if hx1 : x = 1 then Or.inr hx1
      else Or.inl fun hcc ↦ hx ⟨hcc.1, lt_of_le_of_ne hcc.2 hx1⟩)
      (measure_union_null gaussMeasure_compl_Icc (gaussMeasure_singleton 1))
  have hsdiff0 : gaussMeasure (S \ Set.Ico 0 1) = 0 :=
    measure_mono_null (fun _ (hx : _ ∈ S \ Set.Ico 0 1) ↦ hx.2) hc0
  have hadd := measure_inter_add_sdiff S (μ := gaussMeasure)
    (measurableSet_Ico (a := (0 : ℝ)) (b := 1))
  rw [hsdiff0, add_zero] at hadd; simp [measureReal_def, hadd]

/-- Mutual factor-`2` density bounds between `volume.restrict (Ico 0 1)` and `gaussMeasure`. -/
lemma restrict_Ico_gaussMeasure_real_bounds {S : Set ℝ} (hS : MeasurableSet S) :
    (volume.restrict (Set.Ico (0 : ℝ) 1)).real S ≤ 2 * gaussMeasure.real S ∧
      gaussMeasure.real S ≤ 2 * (volume.restrict (Set.Ico (0 : ℝ) 1)).real S := by
  let T : Set ℝ := S ∩ Set.Ico 0 1
  have hT_meas : MeasurableSet T := hS.inter measurableSet_Ico
  have hT_sub : T ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx ↦ Ico_subset_Icc_self hx.2
  have hT_fin : volume T ≠ ⊤ := ((measure_mono hT_sub).trans_lt measure_Icc_lt_top).ne
  have hP_eq : (volume.restrict (Set.Ico (0 : ℝ) 1)).real S = volume.real T := by
    rw [measureReal_def, Measure.restrict_apply hS, measureReal_def]
  have hG_T : gaussMeasure.real T = ∫ y in T, genGaussDensity 1 y := by
    rw [gaussMeasure_def, genGaussMeasure_real_apply zero_lt_one hT_meas, inter_eq_left.mpr hT_sub]
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdens_lo : ∀ y ∈ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ genGaussDensity 1 y := fun y hy ↦ by
    rw [genGaussDensity_def, genGaussNormConst_one, le_div_iff₀ (by linarith [hy.1])]
    exact (by linarith [hy.2] : (1 / 2 : ℝ) * (1 + y) ≤ 1).trans
      ((one_le_inv₀ hlog_pos).mpr (Real.log_two_lt_d9.trans (by norm_num)).le)
  have hdens_hi : ∀ y ∈ Set.Icc (0 : ℝ) 1, genGaussDensity 1 y ≤ 2 := fun y hy ↦ by
    rw [genGaussDensity_def, genGaussNormConst_one, div_le_iff₀ (by linarith [hy.1])]
    have hinv_le : (Real.log 2)⁻¹ ≤ 2 :=
      (inv_le_iff_one_le_mul₀' hlog_pos).mpr (by linarith [Real.log_two_gt_d9])
    exact hinv_le.trans (by linarith [hy.1])
  have hm_lo := setIntegral_mono_on (integrableOn_const hT_fin)
    ((integrableOn_genGaussDensity_unit zero_lt_one).mono_set hT_sub) hT_meas
    fun y hy ↦ hdens_lo y (hT_sub hy)
  have hm_hi := setIntegral_mono_on
    ((integrableOn_genGaussDensity_unit zero_lt_one).mono_set hT_sub)
    (integrableOn_const hT_fin) hT_meas fun y hy ↦ hdens_hi y (hT_sub hy)
  rw [setIntegral_const, smul_eq_mul] at hm_lo hm_hi
  have hG_eq := (gaussMeasure_real_inter_Ico_eq S).symm; exact ⟨by linarith, by linarith⟩

/-- Truncated `k`-th continued-fraction digit `(cfDigit x k : ℝ)` capped at `M`. -/
noncomputable def sawtoothTruncDigit (M : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  if 1 ≤ cfDigit x k ∧ cfDigit x k ≤ M then (cfDigit x k : ℝ) else 0

lemma sawtoothTruncDigit_def (M : ℕ) (x : ℝ) (k : ℕ) :
    sawtoothTruncDigit M x k =
      if 1 ≤ cfDigit x k ∧ cfDigit x k ≤ M then (cfDigit x k : ℝ) else 0 := rfl

lemma sawtoothTruncDigit_nonneg (M : ℕ) (x : ℝ) (k : ℕ) : 0 ≤ sawtoothTruncDigit M x k := by
  dsimp only [sawtoothTruncDigit]; split_ifs <;> positivity

lemma sawtoothTruncDigit_le (M : ℕ) (x : ℝ) (k : ℕ) : sawtoothTruncDigit M x k ≤ (M : ℝ) := by
  dsimp only [sawtoothTruncDigit]
  split_ifs with h
  · exact Nat.cast_le.mpr h.2
  · exact Nat.cast_nonneg M

lemma measurableSet_cfDigit_eq_nat {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    MeasurableSet {y : ℝ | cfDigit y k = d} :=
  digitSigmaAlgebra_le k _
    ((measurableSet_singleton d).preimage (measurable_cfDigit_digitSigmaAlgebra hk le_rfl))

lemma sawtoothTruncDigit_eq_sum_indicator (M : ℕ) (x : ℝ) (k : ℕ) :
    sawtoothTruncDigit M x k =
      ∑ d ∈ Finset.Icc 1 M, ({y : ℝ | cfDigit y k = d}).indicator (fun _ ↦ (d : ℝ)) x := by
  dsimp only [sawtoothTruncDigit]
  split_ifs with h
  · symm; rw [Finset.sum_eq_single (cfDigit x k)]
    · exact indicator_of_mem rfl _
    · intro d _ hne; exact indicator_of_notMem (fun hd : cfDigit x k = d ↦ hne hd.symm) _
    · intro hnot; exact absurd (Finset.mem_Icc.mpr h) hnot
  · symm; refine Finset.sum_eq_zero fun d hd ↦ indicator_of_notMem ?_ _
    intro hmem; exact h (hmem ▸ Finset.mem_Icc.mp hd)

private lemma sawtoothTruncDigit_sq_eq_sum_indicator (M : ℕ) (x : ℝ) (k : ℕ) :
    (sawtoothTruncDigit M x k) ^ 2 =
      ∑ d ∈ Finset.Icc 1 M, ({y : ℝ | cfDigit y k = d}).indicator (fun _ ↦ (d : ℝ) ^ 2) x := by
  dsimp only [sawtoothTruncDigit]
  split_ifs with h
  · symm; rw [Finset.sum_eq_single (cfDigit x k)]
    · exact indicator_of_mem rfl _
    · intro d _ hne; exact indicator_of_notMem (fun hd : cfDigit x k = d ↦ hne hd.symm) _
    · intro hnot; exact absurd (Finset.mem_Icc.mpr h) hnot
  · rw [zero_pow two_ne_zero]; symm
    refine Finset.sum_eq_zero fun d hd ↦ indicator_of_notMem ?_ _
    intro hmem; exact h (hmem ▸ Finset.mem_Icc.mp hd)

private lemma cfDigit_eq_cfDigit_iterate_one' (x : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    cfDigit x k = cfDigit (gaussMap^[k - 1] x) 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk; simp

private lemma gaussMeasure_real_cfDigit_eq_log {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) :
    gaussMeasure.real {x : ℝ | cfDigit x k = d} =
      Real.log (1 + 1 / ((d : ℝ) * ((d : ℝ) + 2))) / Real.log 2 := by
  have hpre : {x : ℝ | cfDigit x k = d} = gaussMap^[k - 1] ⁻¹' {y : ℝ | cfDigit y 1 = d} := by
    ext x; simp only [mem_ofPred_eq, mem_preimage, cfDigit_eq_cfDigit_iterate_one' x hk]
  have hm1 := measurableSet_cfDigit_eq_nat (k := 1) le_rfl d
  rw [hpre, (measurePreserving_iterate_gaussMap (k - 1)).measureReal_preimage hm1.nullMeasurableSet,
    gaussMeasure_def, ← genGaussMeasure_real_inter_Icc, ← gaussMeasure_def]
  have hset : {y : ℝ | cfDigit y 1 = d} ∩ Icc 0 1 =
      {y : ℝ | y ∈ Icc 0 1 ∧ gaussDigit ((gaussMap : ℝ → ℝ)^[0] y) = (d : ℤ)} := by
    ext y; simp only [mem_inter_iff, mem_ofPred_eq, Function.iterate_zero_apply, cfDigit_succ]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨by rw [h2]; rfl, h1⟩⟩
  rw [hset, gaussMeasure_real_gaussDigit_iterate_eq 0 hd]

lemma gaussMeasure_real_cfDigit_le_two_div_sq {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) :
    gaussMeasure.real {x : ℝ | cfDigit x k = d} ≤ 2 / ((d : ℝ) * ((d : ℝ) + 2)) := by
  rw [gaussMeasure_real_cfDigit_eq_log hk hd]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlog_le : Real.log (1 + 1 / ((d : ℝ) * ((d : ℝ) + 2))) ≤
      1 / ((d : ℝ) * ((d : ℝ) + 2)) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
  calc Real.log (1 + 1 / ((d : ℝ) * ((d : ℝ) + 2))) / Real.log 2
      ≤ (1 / ((d : ℝ) * ((d : ℝ) + 2))) / Real.log 2 :=
        div_le_div_of_nonneg_right hlog_le hlog2_pos.le
    _ ≤ 2 * (1 / ((d : ℝ) * ((d : ℝ) + 2))) := by
        rw [div_le_iff₀ hlog2_pos]; nlinarith [show 0 ≤ 1 / ((d : ℝ) * ((d : ℝ) + 2)) by positivity]
    _ = 2 / ((d : ℝ) * ((d : ℝ) + 2)) := by ring

/-- Stationary truncated Gauss mean `∑_{d=1}^M d * gaussMeasure.real {cfDigit 1 = d}`. -/
private noncomputable def gaussTruncMean (M : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 M, (d : ℝ) * gaussMeasure.real {y : ℝ | cfDigit y 1 = d}

private lemma gaussTruncMean_nonneg (M : ℕ) : 0 ≤ gaussTruncMean M :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg

private lemma gaussTruncMean_le_log (M : ℕ) :
    gaussTruncMean M ≤ 2 * Real.log ((M : ℝ) + 1) := by
  dsimp only [gaussTruncMean]
  have hterm : ∀ d ∈ Finset.Icc 1 M,
      (d : ℝ) * gaussMeasure.real {y : ℝ | cfDigit y 1 = d} ≤
        2 * (Real.log ((d : ℝ) + 1) - Real.log (d : ℝ)) := fun d hd ↦ by
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    have hg := gaussMeasure_real_cfDigit_le_two_div_sq le_rfl hd1
    have hlog_ge : 1 / ((d : ℝ) + 1) ≤ Real.log ((d : ℝ) + 1) - Real.log (d : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < (d : ℝ) / ((d : ℝ) + 1) by positivity)
      rw [Real.log_div hd_pos.ne' (by positivity)] at h1
      have h2 : (d : ℝ) / ((d : ℝ) + 1) - 1 = -(1 / ((d : ℝ) + 1)) := by
        field_simp [(by positivity : (d : ℝ) + 1 ≠ 0)]; ring
      linarith
    calc (d : ℝ) * gaussMeasure.real {y : ℝ | cfDigit y 1 = d}
        ≤ (d : ℝ) * (2 / ((d : ℝ) * ((d : ℝ) + 2))) := mul_le_mul_of_nonneg_left hg hd_pos.le
      _ = 2 / ((d : ℝ) + 2) := by field_simp [hd_pos.ne']
      _ ≤ 2 * (1 / ((d : ℝ) + 1)) := by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      _ ≤ 2 * (Real.log ((d : ℝ) + 1) - Real.log (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_ge zero_le_two
  have hbij : ∑ d ∈ Finset.Icc 1 M, (2 * (Real.log ((d : ℝ) + 1) - Real.log (d : ℝ))) =
      ∑ j ∈ Finset.range M, 2 * (Real.log (((j + 1 : ℕ) : ℝ) + 1) - Real.log ((j + 1 : ℕ) : ℝ)) :=
    Finset.sum_bij (fun d _ ↦ d - 1)
      (fun d hd ↦ by rw [Finset.mem_Icc] at hd; rw [Finset.mem_range]; omega)
      (fun d₁ hd₁ d₂ hd₂ h ↦ by rw [Finset.mem_Icc] at hd₁ hd₂; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩,
        by omega⟩)
      (fun d hd ↦ by rw [Finset.mem_Icc] at hd; rw [Nat.sub_add_cancel hd.1])
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [hbij, ← Finset.mul_sum]
  have hcongr : ∑ j ∈ Finset.range M,
        (Real.log (((j + 1 : ℕ) : ℝ) + 1) - Real.log ((j + 1 : ℕ) : ℝ)) =
      ∑ j ∈ Finset.range M,
        (Real.log (((j + 1 + 1 : ℕ) : ℝ)) - Real.log (((j + 1 : ℕ) : ℝ))) :=
    Finset.sum_congr rfl fun j _ ↦ by push_cast; ring_nf
  rw [hcongr, Finset.sum_range_sub (fun j : ℕ ↦ Real.log (((j + 1 : ℕ) : ℝ))) M]
  simp [Nat.cast_add]

private lemma sq_gaussTruncMean_add_one_le {M : ℕ} (hM : 1 ≤ M) :
    (gaussTruncMean M + 1) ^ 2 ≤ 50 * (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hlog_sqrt : Real.log ((M : ℝ) + 1) ≤ 2 * Real.sqrt ((M : ℝ) + 1) := by
    have hs_pos : 0 < Real.sqrt ((M : ℝ) + 1) := Real.sqrt_pos.mpr hM1_pos
    have h1 := Real.log_sqrt hM1_pos.le
    have h2 := Real.log_le_sub_one_of_pos hs_pos
    linarith
  have hmean_le : gaussTruncMean M + 1 ≤ 5 * Real.sqrt ((M : ℝ) + 1) := by
    have h1 := gaussTruncMean_le_log M
    have hs1 : (1 : ℝ) ≤ Real.sqrt ((M : ℝ) + 1) := by
      rw [Real.le_sqrt (by norm_num) hM1_pos.le]; linarith
    linarith
  calc (gaussTruncMean M + 1) ^ 2
      ≤ (5 * Real.sqrt ((M : ℝ) + 1)) ^ 2 :=
        pow_le_pow_left₀ (by linarith [gaussTruncMean_nonneg M]) hmean_le 2
    _ = 25 * ((M : ℝ) + 1) := by rw [mul_pow, Real.sq_sqrt hM1_pos.le]; ring
    _ ≤ 50 * (M : ℝ) := by
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
        linarith

lemma integrable_sawtoothTruncDigit_sq (μ : Measure ℝ) [IsFiniteMeasure μ] (M : ℕ) {k : ℕ}
    (hk : 1 ≤ k) :
    Integrable (fun x : ℝ ↦ (sawtoothTruncDigit M x k) ^ 2) μ := by
  rw [funext fun x ↦ sawtoothTruncDigit_sq_eq_sum_indicator M x k]
  exact integrable_finsetSum (Finset.Icc 1 M) fun d _ ↦
    (integrable_const ((d : ℝ) ^ 2)).indicator (measurableSet_cfDigit_eq_nat hk d)

lemma integral_sawtoothTruncDigit_sq_gaussMeasure_le {M k : ℕ} (hk : 1 ≤ k) :
    ∫ x, (sawtoothTruncDigit M x k) ^ 2 ∂gaussMeasure ≤ 2 * (M : ℝ) := by
  rw [funext fun x ↦ sawtoothTruncDigit_sq_eq_sum_indicator M x k,
    integral_finsetSum (Finset.Icc 1 M) fun d _ ↦
      (integrable_const ((d : ℝ) ^ 2)).indicator (measurableSet_cfDigit_eq_nat hk d)]
  have hterm : ∀ d ∈ Finset.Icc 1 M,
      ∫ x, ({y : ℝ | cfDigit y k = d}).indicator (fun _ ↦ (d : ℝ) ^ 2) x ∂gaussMeasure ≤ 2 := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    rw [integral_indicator_const _ (measurableSet_cfDigit_eq_nat hk d), smul_eq_mul]
    calc gaussMeasure.real {y : ℝ | cfDigit y k = d} * (d : ℝ) ^ 2
        ≤ (2 / ((d : ℝ) * ((d : ℝ) + 2))) * (d : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (gaussMeasure_real_cfDigit_le_two_div_sq hk hd1) (sq_nonneg _)
      _ = 2 * ((d : ℝ) / ((d : ℝ) + 2)) := by field_simp [hd_pos.ne']
      _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith))
          zero_le_two
      _ = 2 := mul_one 2
  refine (Finset.sum_le_sum (g := fun _ ↦ (2 : ℝ)) hterm).trans ?_
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; linarith

private lemma integral_sawtoothTruncDigit_sq_P_le {M k : ℕ} (hk : 1 ≤ k) :
    ∫ x, (sawtoothTruncDigit M x k) ^ 2 ∂(volume.restrict (Set.Ico (0 : ℝ) 1)) ≤ 4 * (M : ℝ) := by
  let P := volume.restrict (Set.Ico (0 : ℝ) 1)
  rw [funext fun x ↦ sawtoothTruncDigit_sq_eq_sum_indicator M x k,
    integral_finsetSum (Finset.Icc 1 M) fun d _ ↦
      (integrable_const ((d : ℝ) ^ 2)).indicator (measurableSet_cfDigit_eq_nat hk d)]
  have hle : ∀ d ∈ Finset.Icc 1 M,
      ∫ x, ({y : ℝ | cfDigit y k = d}).indicator (fun _ ↦ (d : ℝ) ^ 2) x ∂P ≤
        2 * ∫ x, ({y : ℝ | cfDigit y k = d}).indicator (fun _ ↦ (d : ℝ) ^ 2) x ∂gaussMeasure := by
    intro d _
    have hm := measurableSet_cfDigit_eq_nat hk d
    rw [integral_indicator_const _ hm, integral_indicator_const _ hm, smul_eq_mul, smul_eq_mul]
    have hb := (restrict_Ico_gaussMeasure_real_bounds hm).1
    nlinarith [sq_nonneg (d : ℝ)]
  refine (Finset.sum_le_sum hle).trans ?_
  rw [← Finset.mul_sum, ← integral_finsetSum (Finset.Icc 1 M) fun d _ ↦
      (integrable_const ((d : ℝ) ^ 2)).indicator (measurableSet_cfDigit_eq_nat hk d),
    ← funext fun x ↦ sawtoothTruncDigit_sq_eq_sum_indicator M x k]
  linarith [integral_sawtoothTruncDigit_sq_gaussMeasure_le (M := M) hk]

/-- Exponential Gauss–Kuzmin convergence of `P.real {cfDigit (ℓ + 1) = d}` to
`gaussMeasure.real {cfDigit 1 = d}` at rate `(23 / 24) ^ ℓ`. -/
private lemma abs_P_cfDigit_sub_gaussMeasure_le (ℓ d : ℕ) :
    |(volume.restrict (Set.Ico (0 : ℝ) 1)).real {x : ℝ | cfDigit x (ℓ + 1) = d} -
      gaussMeasure.real {y : ℝ | cfDigit y 1 = d}| ≤
      (23 / 24 : ℝ) ^ ℓ * gaussMeasure.real {y : ℝ | cfDigit y 1 = d} := by
  let P := volume.restrict (Set.Ico (0 : ℝ) 1)
  let A : Set ℝ := {y : ℝ | cfDigit y 1 = d}
  have hA : MeasurableSet A := measurableSet_cfDigit_eq_nat (k := 1) le_rfl d
  let u : ℝ → ℝ := fun y ↦ Real.log 2 * (1 + y)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le1 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
  have hu_lip : LipschitzOnWith 1 u (Icc (0 : ℝ) 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x _ y _
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    dsimp only [u]
    rw [show Real.log 2 * (1 + x) - Real.log 2 * (1 + y) = Real.log 2 * (x - y) by ring,
      abs_mul, abs_of_pos hlog2_pos]
    exact mul_le_of_le_one_left (abs_nonneg _) hlog2_le1
  have hcor := abs_setIntegral_preimage_iterate_genGaussMap_measure_sub_le (N := 1) le_rfl ℓ hA
    hu_lip
  have hgm1 : genGaussMap ((1 : ℕ) : ℝ) = gaussMap := by
    ext x; rw [gaussMap_def, Nat.cast_one]
  rw [hgm1] at hcor
  simp only [Nat.cast_one, ← gaussMeasure_def, genKuzminRate_one, NNReal.coe_one, mul_one] at hcor
  have hu_dens : ∀ y ∈ Icc (0 : ℝ) 1, u y * genGaussDensity 1 y = 1 := fun y hy ↦ by
    dsimp only [u]; rw [genGaussDensity_def, genGaussNormConst_one]
    have h1y : (1 : ℝ) + y ≠ 0 := by linarith [hy.1]
    field_simp [hlog2_pos.ne', h1y]
  have hint_u : ∫ y, u y ∂gaussMeasure = 1 := by
    rw [gaussMeasure_def, integral_genGaussMeasure_real zero_lt_one,
      setIntegral_congr_fun measurableSet_Icc hu_dens, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le zero_le_one, sub_zero]
  have hpre_eq : {x : ℝ | cfDigit x (ℓ + 1) = d} = gaussMap^[ℓ] ⁻¹' A := by
    ext x; simp only [A, mem_ofPred_eq, mem_preimage,
      cfDigit_eq_cfDigit_iterate_one' x (by omega : 1 ≤ ℓ + 1), Nat.add_sub_cancel]
  have hm_pre : MeasurableSet (gaussMap^[ℓ] ⁻¹' A) := by
    rw [← hpre_eq]; exact measurableSet_cfDigit_eq_nat (Nat.succ_pos ℓ) d
  have hint_pre : ∫ y in gaussMap^[ℓ] ⁻¹' A, u y ∂gaussMeasure =
      P.real {x : ℝ | cfDigit x (ℓ + 1) = d} := by
    rw [gaussMeasure_def, setIntegral_genGaussMeasure_real zero_lt_one hm_pre]
    have hcongr : ∫ y in gaussMap^[ℓ] ⁻¹' A ∩ Icc 0 1, u y * genGaussDensity 1 y =
        ∫ _y in gaussMap^[ℓ] ⁻¹' A ∩ Icc 0 1, (1 : ℝ) :=
      setIntegral_congr_fun (hm_pre.inter measurableSet_Icc) fun y hy ↦ hu_dens y hy.2
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, ← hpre_eq]
    have hsdiff1 : volume (({x : ℝ | cfDigit x (ℓ + 1) = d} ∩ Icc 0 1) \
        ({x : ℝ | cfDigit x (ℓ + 1) = d} ∩ Ico 0 1)) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton (1 : ℝ))
      rcases hx with ⟨⟨_, hcc⟩, hnco⟩
      exact mem_singleton_iff.mpr (le_antisymm hcc.2 (not_lt.mp fun hlt ↦ hnco ⟨‹_›, hcc.1, hlt⟩))
    have hsub : {x : ℝ | cfDigit x (ℓ + 1) = d} ∩ Ico 0 1 ⊆
        {x : ℝ | cfDigit x (ℓ + 1) = d} ∩ Icc 0 1 :=
      inter_subset_inter_right _ Ico_subset_Icc_self
    have hvol_eq : volume ({x : ℝ | cfDigit x (ℓ + 1) = d} ∩ Icc 0 1) =
        volume ({x : ℝ | cfDigit x (ℓ + 1) = d} ∩ Ico 0 1) := by
      have hm_ico : MeasurableSet ({x : ℝ | cfDigit x (ℓ + 1) = d} ∩ Ico (0 : ℝ) 1) :=
        (measurableSet_cfDigit_eq_nat (k := ℓ + 1) (by omega) d).inter measurableSet_Ico
      have hadd := measure_inter_add_sdiff (μ := volume)
        ({x : ℝ | cfDigit x (ℓ + 1) = d} ∩ Icc (0 : ℝ) 1) hm_ico
      rw [inter_eq_right.mpr hsub, hsdiff1, add_zero] at hadd; exact hadd.symm
    rw [measureReal_def, hvol_eq, ← Measure.restrict_apply' measurableSet_Ico, ← measureReal_def]
  rwa [hint_u, mul_one, hint_pre] at hcor

private lemma abs_sum_P_cfDigit_sub_gaussTruncMean_le (M ℓ : ℕ) :
    |(∑ d ∈ Finset.Icc 1 M,
        (d : ℝ) * (volume.restrict (Set.Ico (0 : ℝ) 1)).real {x : ℝ | cfDigit x (ℓ + 1) = d}) -
      gaussTruncMean M| ≤ (23 / 24 : ℝ) ^ ℓ * gaussTruncMean M := by
  dsimp only [gaussTruncMean]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
  exact (mul_le_mul_of_nonneg_left (abs_P_cfDigit_sub_gaussMeasure_le ℓ d)
    (Nat.cast_nonneg d)).trans_eq (by ring)

private lemma sum_P_cfDigit_le_two_mul_gaussTruncMean (M ℓ : ℕ) :
    (∑ d ∈ Finset.Icc 1 M,
      (d : ℝ) * (volume.restrict (Set.Ico (0 : ℝ) 1)).real {x : ℝ | cfDigit x (ℓ + 1) = d}) ≤
      2 * gaussTruncMean M := by
  have h1 := (abs_le.mp (abs_sum_P_cfDigit_sub_gaussTruncMean_le M ℓ)).2
  have hpow : (23 / 24 : ℝ) ^ ℓ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hm := mul_le_mul_of_nonneg_right hpow (gaussTruncMean_nonneg M)
  linarith

/-- Residue-class Bernoulli-2 coefficient `(1 / 2) * perBernoulli2 ((u * 2 * q.num) / (2 * q.den))`
with modulus `v = 2 * q.den ≥ 2`. -/
noncomputable def bernoulliModCoeff (q : ℚ) (u : ℕ) : ℝ :=
  (1 / 2) * perBernoulli2 (((u : ℝ) * ((2 * q.num : ℤ) : ℝ)) / ((2 * q.den : ℕ) : ℝ))

lemma abs_bernoulliModCoeff_le (q : ℚ) (u : ℕ) : |bernoulliModCoeff q u| ≤ 1 / 12 := by
  dsimp only [bernoulliModCoeff]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith [abs_perBernoulli2_le (((u : ℝ) * ((2 * q.num : ℤ) : ℝ)) / ((2 * q.den : ℕ) : ℝ))]

lemma cfDenSeq_cfDigit_eq_convDen {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (k : ℕ) :
    cfDenSeq (cfDigit x) k = convDen x k := by
  rw [cfDenSeq_def, convDen_def]
  exact cfDen_congr fun j _ ↦ cfDigit_eq_cfPartQuotNat hx j

lemma bernoulliModCoeff_eq_half_perBernoulli2 {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (q : ℚ)
    (ℓ : ℕ) :
    bernoulliModCoeff q (cfDenSeq (cfDigit x) ℓ % (2 * q.den)) =
      (1 / 2) * perBernoulli2 ((convDen x ℓ : ℝ) * (q : ℝ)) := by
  rw [cfDenSeq_cfDigit_eq_convDen hx ℓ]
  set Q : ℕ := convDen x ℓ
  let v : ℕ := 2 * q.den
  have hv_pos : 0 < v := Nat.mul_pos two_pos q.pos
  have hvR : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv_pos.ne'
  have hqdenR : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hdiv : Q = v * (Q / v) + Q % v := (Nat.div_add_mod Q v).symm
  set qt : ℕ := Q / v
  set rm : ℕ := Q % v
  have harg : (Q : ℝ) * (q : ℝ) =
      ((rm : ℝ) * ((2 * q.num : ℤ) : ℝ)) / (v : ℝ) +
        (((2 * (qt : ℤ) * q.num : ℤ) : ℝ)) := by
    have hQR : (Q : ℝ) = (v : ℝ) * (qt : ℝ) + (rm : ℝ) := by
      exact_mod_cast hdiv
    rw [Rat.cast_def, hQR]
    dsimp only [v]
    push_cast
    field_simp
    ring
  dsimp only [bernoulliModCoeff]
  congr 1
  conv_rhs => rw [harg, perBernoulli2_add_int]

/-- Truncated Kesten–Bernoulli summand at level `ℓ` and digit cap `M`. -/
noncomputable def sawtoothDriftTrunc (q : ℚ) (M ℓ : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (ℓ + 1) * bernoulliModCoeff q (cfDenSeq (cfDigit x) ℓ % (2 * q.den)) *
    sawtoothTruncDigit M x (ℓ + 1)

lemma sawtoothDriftTrunc_def (q : ℚ) (M ℓ : ℕ) (x : ℝ) :
    sawtoothDriftTrunc q M ℓ x =
      (-1 : ℝ) ^ (ℓ + 1) * bernoulliModCoeff q (cfDenSeq (cfDigit x) ℓ % (2 * q.den)) *
        sawtoothTruncDigit M x (ℓ + 1) := rfl

lemma abs_sawtoothDriftTrunc_le (q : ℚ) (M ℓ : ℕ) (x : ℝ) :
    |sawtoothDriftTrunc q M ℓ x| ≤ sawtoothTruncDigit M x (ℓ + 1) := by
  dsimp only [sawtoothDriftTrunc]
  rw [abs_mul, abs_mul, abs_neg_one_pow, one_mul,
    abs_of_nonneg (sawtoothTruncDigit_nonneg M x (ℓ + 1))]
  have hc := abs_bernoulliModCoeff_le q (cfDenSeq (cfDigit x) ℓ % (2 * q.den))
  calc |bernoulliModCoeff q (cfDenSeq (cfDigit x) ℓ % (2 * q.den))| *
        sawtoothTruncDigit M x (ℓ + 1)
      ≤ 1 * sawtoothTruncDigit M x (ℓ + 1) :=
        mul_le_mul_of_nonneg_right (hc.trans (by norm_num)) (sawtoothTruncDigit_nonneg M x (ℓ + 1))
    _ = sawtoothTruncDigit M x (ℓ + 1) := one_mul _

lemma measurable_cfDenSeq_digit {m k : ℕ} (hkm : k ≤ m) :
    Measurable[digitSigmaAlgebra m] (fun x : ℝ ↦ cfDenSeq (cfDigit x) k) := by
  induction k using Nat.strong_induction_on with | ind k ih =>
    rcases k with _ | _ | r
    · simp only [cfDenSeq_zero]; exact measurable_const
    · simp only [zero_add, cfDenSeq_one]; exact measurable_cfDigit_digitSigmaAlgebra le_rfl hkm
    · rw [funext fun x ↦ cfDenSeq_add_two (cfDigit x) r]
      have hm1 := measurable_cfDigit_digitSigmaAlgebra (by omega : 1 ≤ r + 2) hkm
      exact (Measurable.of_discrete (f := fun p : ℕ × ℕ ↦ p.1 * p.2).comp
        (hm1.prodMk (ih (r + 1) (by omega) (by omega)))) |>.add (ih r (by omega) (by omega))

private lemma measurable_cfDigit_tail (K : ℕ) :
    Measurable[tailSigmaAlgebra K] (fun x : ℝ ↦ cfDigit x K) := by
  rw [show (fun x : ℝ ↦ cfDigit x K) = fun x ↦ cfDigit x (K + 0) by simp]
  exact Measurable.mono (measurable_iff_comap_le.mpr
    (le_iSup (fun m : ℕ ↦ MeasurableSpace.comap (fun x : ℝ ↦ cfDigit x (K + m)) inferInstance) 0))
    le_rfl le_rfl

lemma measurable_sawtoothTruncDigit_digit {m k : ℕ} (M : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    Measurable[digitSigmaAlgebra m] (fun x : ℝ ↦ sawtoothTruncDigit M x k) := by
  have heq : (fun x : ℝ ↦ sawtoothTruncDigit M x k) =
      (fun d : ℕ ↦ if 1 ≤ d ∧ d ≤ M then (d : ℝ) else 0) ∘ (fun x : ℝ ↦ cfDigit x k) := rfl
  rw [heq]
  exact Measurable.of_discrete.comp (measurable_cfDigit_digitSigmaAlgebra hk1 hkm)

lemma measurable_sawtoothDriftTrunc_digit (q : ℚ) (M : ℕ) {m ℓ : ℕ} (hℓ : ℓ + 1 ≤ m) :
    Measurable[digitSigmaAlgebra m] (fun x : ℝ ↦ sawtoothDriftTrunc q M ℓ x) := by
  let φ : ℕ × ℕ → ℝ := fun p ↦
    (-1 : ℝ) ^ (ℓ + 1) * bernoulliModCoeff q (p.1 % (2 * q.den)) *
      (if 1 ≤ p.2 ∧ p.2 ≤ M then (p.2 : ℝ) else 0)
  have heq : (fun x : ℝ ↦ sawtoothDriftTrunc q M ℓ x) =
      φ ∘ fun x : ℝ ↦ (cfDenSeq (cfDigit x) ℓ, cfDigit x (ℓ + 1)) := rfl
  rw [heq]
  exact Measurable.of_discrete.comp
    ((measurable_cfDenSeq_digit (by omega : ℓ ≤ m)).prodMk
      (measurable_cfDigit_digitSigmaAlgebra (by omega) hℓ))

private lemma restrict_Ico_real_apply (S : Set ℝ) :
    (volume.restrict (Set.Ico (0 : ℝ) 1)).real S = volume.real (S ∩ Set.Ico (0 : ℝ) 1) := by
  rw [measureReal_def, Measure.restrict_apply' measurableSet_Ico, measureReal_def]

private lemma sawtoothDriftTrunc_eq_sum_indicator_Ico (q : ℚ) (M ℓ : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    sawtoothDriftTrunc q M ℓ x =
      ∑ u ∈ Finset.range (2 * q.den), ∑ d ∈ Finset.Icc 1 M,
        ({y : ℝ | convDen y ℓ % (2 * q.den) = u ∧ cfDigit y (ℓ + 1) = d}).indicator
          (fun _ ↦ (-1 : ℝ) ^ (ℓ + 1) * bernoulliModCoeff q u * (d : ℝ)) x := by
  have hconv := cfDenSeq_cfDigit_eq_convDen hx ℓ
  have hv_pos : 0 < 2 * q.den := Nat.mul_pos two_pos q.pos
  set u₀ : ℕ := convDen x ℓ % (2 * q.den)
  have hu₀ : u₀ ∈ Finset.range (2 * q.den) := Finset.mem_range.mpr (Nat.mod_lt _ hv_pos)
  dsimp only [sawtoothDriftTrunc]
  rw [hconv, sawtoothTruncDigit_eq_sum_indicator, Finset.mul_sum]
  symm
  rw [Finset.sum_eq_single u₀]
  · refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hd : cfDigit x (ℓ + 1) = d
    · have hm1 : x ∈ {y : ℝ | convDen y ℓ % (2 * q.den) = u₀ ∧ cfDigit y (ℓ + 1) = d} :=
        ⟨rfl, hd⟩
      have hm2 : x ∈ {y : ℝ | cfDigit y (ℓ + 1) = d} := hd
      rw [indicator_of_mem hm1, indicator_of_mem hm2]
    · have hnm1 : x ∉ {y : ℝ | convDen y ℓ % (2 * q.den) = u₀ ∧ cfDigit y (ℓ + 1) = d} :=
        fun h ↦ hd h.2
      have hnm2 : x ∉ {y : ℝ | cfDigit y (ℓ + 1) = d} := hd
      rw [indicator_of_notMem hnm1, indicator_of_notMem hnm2, mul_zero]
  · intro u _ hne
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    have hnm : x ∉ {y : ℝ | convDen y ℓ % (2 * q.den) = u ∧ cfDigit y (ℓ + 1) = d} :=
      fun h ↦ hne h.1.symm
    exact indicator_of_notMem hnm _
  · intro hnot; exact absurd hu₀ hnot

private lemma measurableSet_convDen_mod_cfDigit_Ico (v ℓ u d : ℕ) :
    MeasurableSet ({y : ℝ | convDen y ℓ % v = u ∧ cfDigit y (ℓ + 1) = d} ∩ Set.Ico 0 1) := by
  have heq : {y : ℝ | convDen y ℓ % v = u ∧ cfDigit y (ℓ + 1) = d} ∩ Set.Ico 0 1 =
      ({y : ℝ | cfDenSeq (cfDigit y) ℓ % v = u} ∩ {y : ℝ | cfDigit y (ℓ + 1) = d}) ∩
        Set.Ico 0 1 := by
    ext y; simp only [mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun ⟨⟨h1, h2⟩, hy⟩ ↦ ⟨⟨?_, h2⟩, hy⟩, fun ⟨⟨h1, h2⟩, hy⟩ ↦ ⟨⟨?_, h2⟩, hy⟩⟩
    · rw [cfDenSeq_cfDigit_eq_convDen hy ℓ]; exact h1
    · rw [← cfDenSeq_cfDigit_eq_convDen hy ℓ]; exact h1
  rw [heq]
  have hm_den : MeasurableSet {y : ℝ | cfDenSeq (cfDigit y) ℓ % v = u} :=
    digitSigmaAlgebra_le ℓ _ ((MeasurableSet.of_discrete (s := {n : ℕ | n % v = u})).preimage
      (measurable_cfDenSeq_digit le_rfl))
  exact (hm_den.inter (measurableSet_cfDigit_eq_nat (Nat.succ_pos ℓ) d)).inter measurableSet_Ico

private lemma integrable_sawtoothDriftTrunc_P (q : ℚ) (M ℓ : ℕ) :
    Integrable (sawtoothDriftTrunc q M ℓ) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  have hm : Measurable (sawtoothDriftTrunc q M ℓ) :=
    (measurable_sawtoothDriftTrunc_digit q M (m := ℓ + 1) le_rfl).mono
      (digitSigmaAlgebra_le (ℓ + 1)) le_rfl
  refine Integrable.of_bound hm.aestronglyMeasurable (M : ℝ)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_sawtoothDriftTrunc_le q M ℓ x).trans (sawtoothTruncDigit_le M x (ℓ + 1))

private lemma integral_sawtoothDriftTrunc_P_eq (q : ℚ) (M ℓ : ℕ) :
    ∫ x, sawtoothDriftTrunc q M ℓ x ∂(volume.restrict (Set.Ico (0 : ℝ) 1)) =
      ∑ u ∈ Finset.range (2 * q.den), ∑ d ∈ Finset.Icc 1 M,
        ((-1 : ℝ) ^ (ℓ + 1) * bernoulliModCoeff q u * (d : ℝ)) *
          (volume.restrict (Set.Ico (0 : ℝ) 1)).real
            {y : ℝ | convDen y ℓ % (2 * q.den) = u ∧ cfDigit y (ℓ + 1) = d} := by
  let P := volume.restrict (Set.Ico (0 : ℝ) 1)
  let v : ℕ := 2 * q.den
  let g : ℕ → ℕ → ℝ → ℝ := fun u d x ↦
    ({y : ℝ | convDen y ℓ % v = u ∧ cfDigit y (ℓ + 1) = d} ∩ Set.Ico 0 1).indicator
      (fun _ ↦ (-1 : ℝ) ^ (ℓ + 1) * bernoulliModCoeff q u * (d : ℝ)) x
  have hae : sawtoothDriftTrunc q M ℓ =ᵐ[P]
      fun x ↦ ∑ u ∈ Finset.range v, ∑ d ∈ Finset.Icc 1 M, g u d x := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    rw [sawtoothDriftTrunc_eq_sum_indicator_Ico q M ℓ hx]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    dsimp only [g]
    by_cases hm : convDen x ℓ % v = u ∧ cfDigit x (ℓ + 1) = d
    · have hm1 : x ∈ {y : ℝ | convDen y ℓ % v = u ∧ cfDigit y (ℓ + 1) = d} := hm
      have hm2 : x ∈ {y : ℝ | convDen y ℓ % v = u ∧ cfDigit y (ℓ + 1) = d} ∩ Set.Ico 0 1 :=
        ⟨hm, hx⟩
      rw [indicator_of_mem hm1, indicator_of_mem hm2]
    · have hnm1 : x ∉ {y : ℝ | convDen y ℓ % v = u ∧ cfDigit y (ℓ + 1) = d} := hm
      have hnm2 : x ∉ {y : ℝ | convDen y ℓ % v = u ∧ cfDigit y (ℓ + 1) = d} ∩ Set.Ico 0 1 :=
        fun h ↦ hm h.1
      rw [indicator_of_notMem hnm1, indicator_of_notMem hnm2]
  rw [integral_congr_ae hae, integral_finsetSum (Finset.range v) fun u _ ↦
    integrable_finsetSum (Finset.Icc 1 M) fun d _ ↦
      (integrable_const _).indicator (measurableSet_convDen_mod_cfDigit_Ico v ℓ u d)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [integral_finsetSum (Finset.Icc 1 M) fun d _ ↦
    (integrable_const _).indicator (measurableSet_convDen_mod_cfDigit_Ico v ℓ u d)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [integral_indicator_const _ (measurableSet_convDen_mod_cfDigit_Ico v ℓ u d), smul_eq_mul,
    mul_comm]
  congr 1
  dsimp only [P, v]
  rw [restrict_Ico_real_apply, restrict_Ico_real_apply, inter_assoc, inter_self]

/-- Multiplicative marginal Kesten mixing (retaining `P.real E` on the RHS!) obtained by summing
`exists_abs_measureReal_convDen_pair_mod_sub_le` over the `≤ v` fibers above `u % v`. -/
private lemma exists_abs_measureReal_convDen_mod_mul_sub_le {v : ℕ} (hv : 2 ≤ v) :
    ∃ C > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (m p : ℕ), 1 ≤ m + p →
        ∀ ⦃F E : Set ℝ⦄, MeasurableSet[digitSigmaAlgebra m] F →
          MeasurableSet[tailSigmaAlgebra (m + p + 1)] E →
          ∀ u < v,
            |(volume.restrict (Set.Ico (0 : ℝ) 1)).real
                (F ∩ {x : ℝ | convDen x (m + p) % v = u} ∩ E) -
              ((admissibleModFiberCard v u : ℝ) / (admissibleModPairCard v : ℝ)) *
                (volume.restrict (Set.Ico (0 : ℝ) 1)).real F *
                (volume.restrict (Set.Ico (0 : ℝ) 1)).real E| ≤
              (v : ℝ) * C * θ ^ p *
                (volume.restrict (Set.Ico (0 : ℝ) 1)).real F *
                (volume.restrict (Set.Ico (0 : ℝ) 1)).real E := by
  obtain ⟨C, hC, θ, hθ, hpair⟩ := exists_abs_measureReal_convDen_pair_mod_sub_le hv
  refine ⟨C, hC, θ, hθ, fun m p hmp F E hF hE u hu ↦ ?_⟩
  let P := volume.restrict (Set.Ico (0 : ℝ) 1)
  let u' : Fin v := ⟨u, hu⟩
  let S : Finset {g : Fin v × Fin v // g ∈ admissibleModPairs v} :=
    Finset.univ.filter fun g ↦ g.1.2 = u'
  have hS_card : (S.card : ℝ) = admissibleModFiberCard v u := by
    have h1 : S.card = ((admissibleModPairs v).filter fun g ↦ g.2 = u').card := by
      dsimp only [S]
      rw [Finset.card_filter, Finset.card_filter]
      exact Finset.sum_attach (admissibleModPairs v) (fun g ↦ if g.2 = u' then 1 else 0)
    rw [h1, card_filter_snd_admissibleModPairs u']
  have hS_le : (S.card : ℝ) ≤ (v : ℝ) := by
    rw [hS_card]; exact_mod_cast admissibleModFiberCard_le v u
  let A_g : {g : Fin v × Fin v // g ∈ admissibleModPairs v} → Set ℝ := fun g ↦
    (F ∩ {x : ℝ | convDen x (m + p - 1) % v = g.1.1.val ∧
      convDen x (m + p) % v = g.1.2.val} ∩ E) ∩ Set.Ico 0 1
  have hA_meas : ∀ g, MeasurableSet (A_g g) := fun g ↦ by
    have heq : A_g g = ((F ∩ ({x : ℝ | cfDenSeq (cfDigit x) (m + p - 1) % v = g.1.1.val} ∩
        {x : ℝ | cfDenSeq (cfDigit x) (m + p) % v = g.1.2.val})) ∩ E) ∩ Set.Ico 0 1 := by
      ext x; simp only [A_g, mem_inter_iff, mem_ofPred_eq]
      refine ⟨fun ⟨⟨⟨hxF, h1, h2⟩, hxE⟩, hx01⟩ ↦ ⟨⟨⟨hxF, ?_, ?_⟩, hxE⟩, hx01⟩,
        fun ⟨⟨⟨hxF, h1, h2⟩, hxE⟩, hx01⟩ ↦ ⟨⟨⟨hxF, ?_, ?_⟩, hxE⟩, hx01⟩⟩
      · rw [cfDenSeq_cfDigit_eq_convDen hx01]; exact h1
      · rw [cfDenSeq_cfDigit_eq_convDen hx01]; exact h2
      · rw [← cfDenSeq_cfDigit_eq_convDen hx01]; exact h1
      · rw [← cfDenSeq_cfDigit_eq_convDen hx01]; exact h2
    rw [heq]
    have hm1 : MeasurableSet {x : ℝ | cfDenSeq (cfDigit x) (m + p - 1) % v = g.1.1.val} :=
      digitSigmaAlgebra_le (m + p - 1) _ ((MeasurableSet.of_discrete
        (s := {n : ℕ | n % v = g.1.1.val})).preimage (measurable_cfDenSeq_digit le_rfl))
    have hm2 : MeasurableSet {x : ℝ | cfDenSeq (cfDigit x) (m + p) % v = g.1.2.val} :=
      digitSigmaAlgebra_le (m + p) _ ((MeasurableSet.of_discrete
        (s := {n : ℕ | n % v = g.1.2.val})).preimage (measurable_cfDenSeq_digit le_rfl))
    exact (((digitSigmaAlgebra_le m _ hF).inter (hm1.inter hm2)).inter
      (tailSigmaAlgebra_le (m + p + 1) _ hE)).inter measurableSet_Ico
  have hA_fin : ∀ g ∈ S, volume (A_g g) ≠ ⊤ := fun g _ ↦
    ((measure_mono inter_subset_right).trans_lt measure_Ico_lt_top).ne
  have hdisj : Set.PairwiseDisjoint (S : Set {g : Fin v × Fin v // g ∈ admissibleModPairs v}) A_g :=
    fun g₁ _ g₂ _ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne <| Subtype.ext <| Prod.ext
      (Fin.ext (hx₁.1.1.2.1.symm.trans hx₂.1.1.2.1))
      (Fin.ext (hx₁.1.1.2.2.symm.trans hx₂.1.1.2.2))
  have hunion : (F ∩ {x : ℝ | convDen x (m + p) % v = u} ∩ E) ∩ Set.Ico 0 1 = ⋃ g ∈ S, A_g g := by
    ext x; simp only [A_g, S, mem_inter_iff, mem_ofPred_eq, mem_iUnion, exists_prop,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟨hxF, hxu⟩, hxE⟩, hx01⟩
      have hmem : (⟨convDen x (m + p - 1) % v, Nat.mod_lt _ (by omega)⟩,
          ⟨convDen x (m + p) % v, Nat.mod_lt _ (by omega)⟩) ∈ admissibleModPairs v :=
        convDenModPair_mem_admissibleModPairs hv x hmp
      exact ⟨⟨_, hmem⟩, Fin.ext hxu, ⟨⟨hxF, rfl, rfl⟩, hxE⟩, hx01⟩
    · rintro ⟨g, hg2, ⟨⟨hxF, _, hx2⟩, hxE⟩, hx01⟩
      exact ⟨⟨⟨hxF, hx2.trans ( congrArg Fin.val hg2 )⟩, hxE⟩, hx01⟩
  have hsum_P : P.real (F ∩ {x : ℝ | convDen x (m + p) % v = u} ∩ E) =
      ∑ g ∈ S, P.real (F ∩ {x : ℝ | convDen x (m + p - 1) % v = g.1.1.val ∧
        convDen x (m + p) % v = g.1.2.val} ∩ E) := by
    dsimp only [P]
    rw [restrict_Ico_real_apply, hunion,
      measureReal_biUnion_finset hdisj (fun g _ ↦ hA_meas g) hA_fin]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    dsimp only [A_g]
    rw [restrict_Ico_real_apply]
  have hsplit : P.real (F ∩ {x : ℝ | convDen x (m + p) % v = u} ∩ E) -
      ((admissibleModFiberCard v u : ℝ) / (admissibleModPairCard v : ℝ)) * P.real F * P.real E =
      ∑ g ∈ S, (P.real (F ∩ {x : ℝ | convDen x (m + p - 1) % v = g.1.1.val ∧
          convDen x (m + p) % v = g.1.2.val} ∩ E) -
        (1 / (admissibleModPairCard v : ℝ)) * P.real F * P.real E) := by
    rw [hsum_P, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hS_card]; ring
  change |P.real (F ∩ {x : ℝ | convDen x (m + p) % v = u} ∩ E) -
      ((admissibleModFiberCard v u : ℝ) / (admissibleModPairCard v : ℝ)) * P.real F * P.real E| ≤
    (v : ℝ) * C * θ ^ p * P.real F * P.real E
  rw [hsplit]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun _ ↦ C * θ ^ p * P.real F * P.real E) fun g _ ↦
      hpair m p hmp hF hE g).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hnn : 0 ≤ C * θ ^ p * P.real F * P.real E :=
    mul_nonneg (mul_nonneg (mul_nonneg hC.le (pow_nonneg hθ.1.le p)) measureReal_nonneg)
      measureReal_nonneg
  calc (S.card : ℝ) * (C * θ ^ p * P.real F * P.real E)
      ≤ (v : ℝ) * (C * θ ^ p * P.real F * P.real E) := mul_le_mul_of_nonneg_right hS_le hnn
    _ = (v : ℝ) * C * θ ^ p * P.real F * P.real E := by ring

private lemma sum_P_convDen_mod_cfDigit_eq (v ℓ d : ℕ) (hv : 1 ≤ v) :
    (∑ u ∈ Finset.range v,
      (volume.restrict (Set.Ico (0 : ℝ) 1)).real
        {y : ℝ | convDen y ℓ % v = u ∧ cfDigit y (ℓ + 1) = d}) =
      (volume.restrict (Set.Ico (0 : ℝ) 1)).real {y : ℝ | cfDigit y (ℓ + 1) = d} := by
  let A : ℕ → Set ℝ := fun u ↦
    {y : ℝ | convDen y ℓ % v = u ∧ cfDigit y (ℓ + 1) = d} ∩ Set.Ico 0 1
  have hdisj : Set.PairwiseDisjoint (Finset.range v : Set ℕ) A :=
    fun u₁ _ u₂ _ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne (hx₁.1.1.symm.trans hx₂.1.1)
  have hfin : ∀ u ∈ Finset.range v, volume (A u) ≠ ⊤ := fun u _ ↦
    ((measure_mono inter_subset_right).trans_lt measure_Ico_lt_top).ne
  have hunion : ⋃ u ∈ Finset.range v, A u = {y : ℝ | cfDigit y (ℓ + 1) = d} ∩ Set.Ico 0 1 := by
    ext x; simp only [A, mem_iUnion, Finset.mem_range, exists_prop, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨_, _, ⟨_, h2⟩, hx⟩ ↦ ⟨h2, hx⟩,
      fun ⟨h2, hx⟩ ↦ ⟨convDen x ℓ % v, Nat.mod_lt _ hv, ⟨rfl, h2⟩, hx⟩⟩
  have h1 : ∀ u, (volume.restrict (Set.Ico (0 : ℝ) 1)).real
      {y : ℝ | convDen y ℓ % v = u ∧ cfDigit y (ℓ + 1) = d} = volume.real (A u) := fun u ↦
    restrict_Ico_real_apply _
  simp_rw [h1]
  rw [← measureReal_biUnion_finset hdisj
    (fun u _ ↦ measurableSet_convDen_mod_cfDigit_Ico v ℓ u d) hfin, hunion,
    ← restrict_Ico_real_apply]

/-- **Kesten second-moment bound for `sawtoothDriftTrunc`**: for every `q : ℚ`, there exists
`C_q > 0` such that for all `1 ≤ M` and all `m : ℕ`,
`∫ x, (∑ ℓ < m, sawtoothDriftTrunc q M ℓ x)^2 dP ≤ C_q * (m + 1) * M`. -/
theorem exists_integral_sq_sum_sawtoothDriftTrunc_le (q : ℚ) :
    ∃ C_q > 0, ∀ {M : ℕ}, 1 ≤ M → ∀ m : ℕ,
      ∫ x, (∑ ℓ ∈ Finset.range m, sawtoothDriftTrunc q M ℓ x) ^ 2
        ∂(volume.restrict (Set.Ico (0 : ℝ) 1)) ≤ C_q * ((m + 1 : ℕ) : ℝ) * (M : ℝ) := by
  let P := volume.restrict (Set.Ico (0 : ℝ) 1)
  have : IsProbabilityMeasure P := isProbabilityMeasure_restrict_Ico
  let v : ℕ := 2 * q.den
  have hv2 : 2 ≤ v := by have := q.pos; dsimp only [v]; omega
  obtain ⟨C_K, hC_K, θ, hθ, hmix⟩ := exists_abs_measureReal_convDen_mod_mul_sub_le hv2
  have hgeom : ∀ {r : ℝ}, 0 ≤ r → r < 1 → ∀ n : ℕ,
      ∑ k ∈ Finset.range n, r ^ k ≤ 1 / (1 - r) := by
    intro r hr0 hr1 n
    have h1mr : 0 < 1 - r := sub_pos.mpr hr1
    have htel : (1 - r) * ∑ k ∈ Finset.range n, r ^ k = 1 - r ^ n := by
      induction n with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
    rw [le_div_iff₀ h1mr, mul_comm, htel]
    linarith [pow_nonneg hr0 n]
  let c_bar : ℝ := ∑ u ∈ Finset.range v,
    bernoulliModCoeff q u * ((admissibleModFiberCard v u : ℝ) / (admissibleModPairCard v : ℝ))
  have hc_bar_abs : |c_bar| ≤ (v : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun u _ ↦ ?_).trans ?_)
    · rw [abs_mul, abs_of_nonneg
        (a := (admissibleModFiberCard v u : ℝ) / (admissibleModPairCard v : ℝ))
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      have h1 := (abs_bernoulliModCoeff_le q u).trans (by norm_num : (1 / 12 : ℝ) ≤ 1)
      have h2 : (admissibleModFiberCard v u : ℝ) / (admissibleModPairCard v : ℝ) ≤ 1 := by
        have hk_pos : (0 : ℝ) < admissibleModPairCard v :=
          Nat.cast_pos.mpr (admissibleModPairCard_pos hv2)
        have hle_nat := (admissibleModFiberCard_le v u).trans (lt_admissibleModPairCard hv2).le
        exact (div_le_one hk_pos).mpr (Nat.cast_le.mpr hle_nat)
      calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            zero_le_one
        _ = 1 := one_mul 1
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  set ρ : ℝ := max θ (23 / 24 : ℝ)
  have hρ_pos : 0 < ρ := lt_max_of_lt_left hθ.1
  have hρ_lt1 : ρ < 1 := max_lt hθ.2 (by norm_num)
  have h1mρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
  have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr hθ.2
  let C_m1 : ℝ := (v : ℝ) ^ 2 * C_K * 2 + (v : ℝ)
  have hCm1_nn : 0 ≤ C_m1 := by dsimp only [C_m1]; positivity
  let C_mean : ℝ := 3 + (v : ℝ) + C_m1 / (1 - ρ)
  let C_cov : ℝ := 8 * (v : ℝ) ^ 2 * C_K
  let C_q : ℝ := 50 * C_mean ^ 2 + 612 + 100 * C_cov / (1 - θ) + 1
  refine ⟨C_q, by positivity, fun {M} hM m ↦ ?_⟩
  let Y : ℕ → ℝ → ℝ := sawtoothDriftTrunc q M
  have hY_int : ∀ ℓ, Integrable (Y ℓ) P := fun ℓ ↦ integrable_sawtoothDriftTrunc_P q M ℓ
  have hY_prod_int : ∀ ℓ₁ ℓ₂, Integrable (fun x ↦ Y ℓ₁ x * Y ℓ₂ x) P := fun ℓ₁ ℓ₂ ↦ by
    have hm1 : Measurable (Y ℓ₁) :=
      (measurable_sawtoothDriftTrunc_digit q M (m := ℓ₁ + 1) le_rfl).mono
        (digitSigmaAlgebra_le (ℓ₁ + 1)) le_rfl
    have hm2 : Measurable (Y ℓ₂) :=
      (measurable_sawtoothDriftTrunc_digit q M (m := ℓ₂ + 1) le_rfl).mono
        (digitSigmaAlgebra_le (ℓ₂ + 1)) le_rfl
    refine Integrable.of_bound (hm1.mul hm2).aestronglyMeasurable ((M : ℝ) ^ 2)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul ((abs_sawtoothDriftTrunc_le q M ℓ₁ x).trans (sawtoothTruncDigit_le M x _))
      ((abs_sawtoothDriftTrunc_le q M ℓ₂ x).trans (sawtoothTruncDigit_le M x _))
      (abs_nonneg _) (Nat.cast_nonneg M)
  have hmean_abs : ∀ ℓ : ℕ, |∫ x, Y ℓ x ∂P| ≤ 2 * gaussTruncMean M := fun ℓ ↦ by
    rw [integral_sawtoothDriftTrunc_P_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun u ↦ ∑ d ∈ Finset.Icc 1 M, (d : ℝ) *
        P.real {y : ℝ | convDen y ℓ % v = u ∧ cfDigit y (ℓ + 1) = d}) fun u _ ↦ ?_).trans ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
      rw [abs_mul, abs_mul, abs_mul, abs_neg_one_pow, one_mul,
        abs_of_nonneg (a := (d : ℝ)) (Nat.cast_nonneg d),
        abs_of_nonneg (a := P.real _) measureReal_nonneg]
      have hc := (abs_bernoulliModCoeff_le q u).trans (by norm_num : (1 / 12 : ℝ) ≤ 1)
      calc _ ≤ 1 * (d : ℝ) * P.real {y : ℝ | convDen y ℓ % v = u ∧ cfDigit y (ℓ + 1) = d} :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg d))
              measureReal_nonneg
        _ = _ := by ring
    · rw [Finset.sum_comm]
      have h1 : (∑ x ∈ Finset.Icc 1 M, ∑ y ∈ Finset.range v, (x : ℝ) *
          P.real {z : ℝ | convDen z ℓ % v = y ∧ cfDigit z (ℓ + 1) = x}) =
          ∑ d ∈ Finset.Icc 1 M, (d : ℝ) * P.real {z : ℝ | cfDigit z (ℓ + 1) = d} :=
        Finset.sum_congr rfl fun d _ ↦ by
          rw [← Finset.mul_sum, sum_P_convDen_mod_cfDigit_eq v ℓ d (by omega)]
      rw [h1]
      exact sum_P_cfDigit_le_two_mul_gaussTruncMean M ℓ
  -- Step A: Marginal mean bound `|∫ ∑_{ℓ < m} Y ℓ dP| ≤ C_mean * (gaussTruncMean M + 1)`
  have hmean_pos : ∀ ℓ : ℕ, 1 ≤ ℓ →
      |(∫ x, Y ℓ x ∂P) - (-1 : ℝ) ^ (ℓ + 1) * c_bar * gaussTruncMean M| ≤
        C_m1 * ρ ^ ℓ * gaussTruncMean M := fun ℓ hℓ1 ↦ by
    rw [integral_sawtoothDriftTrunc_P_eq]
    let P_dig : ℝ := ∑ d ∈ Finset.Icc 1 M, (d : ℝ) * P.real {y : ℝ | cfDigit y (ℓ + 1) = d}
    have hstep1 : |(∑ u ∈ Finset.range v, ∑ d ∈ Finset.Icc 1 M,
          ((-1 : ℝ) ^ (ℓ + 1) * bernoulliModCoeff q u * (d : ℝ)) *
            P.real {y : ℝ | convDen y ℓ % v = u ∧ cfDigit y (ℓ + 1) = d}) -
        (-1 : ℝ) ^ (ℓ + 1) * c_bar * P_dig| ≤
        (v : ℝ) ^ 2 * C_K * θ ^ ℓ * (2 * gaussTruncMean M) := by
      have hrew : (-1 : ℝ) ^ (ℓ + 1) * c_bar * P_dig =
          ∑ u ∈ Finset.range v, ∑ d ∈ Finset.Icc 1 M,
            ((-1 : ℝ) ^ (ℓ + 1) * bernoulliModCoeff q u * (d : ℝ)) *
              (((admissibleModFiberCard v u : ℝ) / (admissibleModPairCard v : ℝ)) *
                P.real {y : ℝ | cfDigit y (ℓ + 1) = d}) := by
        dsimp only [c_bar, P_dig]
        rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ by ring
      rw [hrew, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
        (g := fun _ ↦ (v : ℝ) * C_K * θ ^ ℓ * P_dig) fun u hu ↦ ?_).trans ?_)
      · rw [← Finset.sum_sub_distrib]
        have hu_lt : u < v := Finset.mem_range.mp hu
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum (s := Finset.Icc 1 M)
            (g := fun (d : ℕ) ↦ (d : ℝ) * ((v : ℝ) * C_K * θ ^ ℓ *
              P.real {y : ℝ | cfDigit y (ℓ + 1) = d})) fun d _ ↦ ?_).trans ?_
        · rw [← mul_sub, abs_mul, abs_mul, abs_mul, abs_neg_one_pow, one_mul,
            abs_of_nonneg (a := (d : ℝ)) (Nat.cast_nonneg d)]
          have hEd : MeasurableSet[tailSigmaAlgebra (0 + ℓ + 1)]
              {y : ℝ | cfDigit y (ℓ + 1) = d} := by
            rw [zero_add]; exact (measurableSet_singleton d).preimage
              (measurable_cfDigit_tail (ℓ + 1))
          have hm := hmix 0 ℓ (by omega) (@MeasurableSet.univ ℝ (digitSigmaAlgebra 0)) hEd u hu_lt
          have hset : (univ : Set ℝ) ∩ {x : ℝ | convDen x (0 + ℓ) % v = u} ∩
              {y : ℝ | cfDigit y (ℓ + 1) = d} =
              {y : ℝ | convDen y ℓ % v = u ∧ cfDigit y (ℓ + 1) = d} := by
            ext y; simp [zero_add, and_comm]
          change |P.real ((univ : Set ℝ) ∩ {x : ℝ | convDen x (0 + ℓ) % v = u} ∩
                {y : ℝ | cfDigit y (ℓ + 1) = d}) -
              ((admissibleModFiberCard v u : ℝ) / (admissibleModPairCard v : ℝ)) *
                P.real univ * P.real {y : ℝ | cfDigit y (ℓ + 1) = d}| ≤
            (v : ℝ) * C_K * θ ^ ℓ * P.real univ * P.real {y : ℝ | cfDigit y (ℓ + 1) = d} at hm
          rw [hset] at hm
          simp only [probReal_univ, mul_one] at hm
          have hc := (abs_bernoulliModCoeff_le q u).trans (by norm_num : (1 / 12 : ℝ) ≤ 1)
          have hθ_nn : 0 ≤ (v : ℝ) * C_K * θ ^ ℓ * P.real {y : ℝ | cfDigit y (ℓ + 1) = d} :=
            mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg v) hC_K.le)
              (pow_nonneg hθ.1.le ℓ)) measureReal_nonneg
          calc _ ≤ 1 * (d : ℝ) * ((v : ℝ) * C_K * θ ^ ℓ *
                P.real {y : ℝ | cfDigit y (ℓ + 1) = d}) :=
                mul_le_mul_of_nonneg_left hm (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg d))
                  |>.trans (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg d)) hθ_nn)
            _ = _ := by ring
        · dsimp only [P_dig]
          rw [Finset.mul_sum]
          exact le_of_eq (Finset.sum_congr rfl fun d _ ↦ by ring)
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hP_le : P_dig ≤ 2 * gaussTruncMean M :=
          sum_P_cfDigit_le_two_mul_gaussTruncMean M ℓ
        have hvCK_nn : 0 ≤ (v : ℝ) * C_K * θ ^ ℓ :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg v) hC_K.le) (pow_nonneg hθ.1.le ℓ)
        calc (v : ℝ) * ((v : ℝ) * C_K * θ ^ ℓ * P_dig)
            ≤ (v : ℝ) * ((v : ℝ) * C_K * θ ^ ℓ * (2 * gaussTruncMean M)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP_le hvCK_nn)
                (Nat.cast_nonneg v)
          _ = (v : ℝ) ^ 2 * C_K * θ ^ ℓ * (2 * gaussTruncMean M) := by ring
    have hstep2 : |(-1 : ℝ) ^ (ℓ + 1) * c_bar * P_dig -
        (-1 : ℝ) ^ (ℓ + 1) * c_bar * gaussTruncMean M| ≤
        (v : ℝ) * (23 / 24 : ℝ) ^ ℓ * gaussTruncMean M := by
      rw [← mul_sub, abs_mul, abs_mul, abs_neg_one_pow, one_mul]
      calc |c_bar| * |P_dig - gaussTruncMean M|
          ≤ (v : ℝ) * ((23 / 24 : ℝ) ^ ℓ * gaussTruncMean M) :=
            mul_le_mul hc_bar_abs (abs_sum_P_cfDigit_sub_gaussTruncMean_le M ℓ)
              (abs_nonneg _) (Nat.cast_nonneg v)
        _ = (v : ℝ) * (23 / 24 : ℝ) ^ ℓ * gaussTruncMean M := by ring
    have hθ_ρ : θ ^ ℓ ≤ ρ ^ ℓ := pow_le_pow_left₀ hθ.1.le (le_max_left _ _) ℓ
    have h23_ρ : (23 / 24 : ℝ) ^ ℓ ≤ ρ ^ ℓ := pow_le_pow_left₀ (by norm_num) (le_max_right _ _) ℓ
    have htri := abs_sub_le
      (∑ u ∈ Finset.range v, ∑ d ∈ Finset.Icc 1 M,
        ((-1 : ℝ) ^ (ℓ + 1) * bernoulliModCoeff q u * (d : ℝ)) *
          P.real {y : ℝ | convDen y ℓ % v = u ∧ cfDigit y (ℓ + 1) = d})
      ((-1 : ℝ) ^ (ℓ + 1) * c_bar * P_dig)
      ((-1 : ℝ) ^ (ℓ + 1) * c_bar * gaussTruncMean M)
    have hm1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_ρ
      (show 0 ≤ (v : ℝ) ^ 2 * C_K by positivity)) (mul_nonneg zero_le_two (gaussTruncMean_nonneg M))
    have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h23_ρ (Nat.cast_nonneg v))
      (gaussTruncMean_nonneg M)
    dsimp only [C_m1]; nlinarith [gaussTruncMean_nonneg M]
  have hmean_sum : |∫ x, (∑ ℓ ∈ Finset.range m, Y ℓ x) ∂P| ≤
      C_mean * (gaussTruncMean M + 1) := by
    rw [integral_finsetSum (Finset.range m) fun ℓ _ ↦ hY_int ℓ]
    rcases eq_or_ne m 0 with rfl | hm_ne
    · simp only [Finset.range_zero, Finset.sum_empty, abs_zero]
      exact mul_nonneg (by positivity) (by linarith [gaussTruncMean_nonneg M])
    · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm_ne
      have hsplit_0 : ∑ ℓ ∈ Finset.range m, ∫ x, Y ℓ x ∂P =
          (∫ x, Y 0 x ∂P) + ∑ ℓ ∈ Finset.Ico 1 m, ∫ x, Y ℓ x ∂P := by
        have hset : Finset.range m = insert 0 (Finset.Ico 1 m) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hset, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
      rw [hsplit_0]
      have halt_val : ∀ n : ℕ, 1 ≤ n →
          ∑ ℓ ∈ Finset.Ico 1 n, (-1 : ℝ) ^ (ℓ + 1) = if Even n then 1 else 0 := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          rw [Finset.sum_Ico_succ_top hk, ih]
          rcases Nat.even_or_odd k with hev | hodd
          · have hnot : ¬ Even (k + 1) := Nat.not_even_iff_odd.mpr (hev.add_one)
            simp [hev, hnot, (hev.add_one).neg_one_pow]
          · have hev1 : Even (k + 1) := hodd.add_one
            have hnot : ¬ Even k := Nat.not_even_iff_odd.mpr hodd
            simp [hnot, hev1, hev1.neg_one_pow]
      have halt_abs : |∑ ℓ ∈ Finset.Ico 1 m, (-1 : ℝ) ^ (ℓ + 1) * c_bar * gaussTruncMean M| ≤
          (v : ℝ) * gaussTruncMean M := by
        have hfac : ∑ ℓ ∈ Finset.Ico 1 m, (-1 : ℝ) ^ (ℓ + 1) * c_bar * gaussTruncMean M =
            (∑ ℓ ∈ Finset.Ico 1 m, (-1 : ℝ) ^ (ℓ + 1)) * (c_bar * gaussTruncMean M) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
        rw [hfac, abs_mul, abs_mul, halt_val m hm_pos,
          abs_of_nonneg (gaussTruncMean_nonneg M)]
        have h01 : |if Even m then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
        calc _ ≤ 1 * ((v : ℝ) * gaussTruncMean M) :=
              mul_le_mul h01 (mul_le_mul_of_nonneg_right hc_bar_abs (gaussTruncMean_nonneg M))
                (mul_nonneg (abs_nonneg _) (gaussTruncMean_nonneg M)) zero_le_one
          _ = (v : ℝ) * gaussTruncMean M := one_mul _
      have herr_sum : |(∑ ℓ ∈ Finset.Ico 1 m, ∫ x, Y ℓ x ∂P) -
          ∑ ℓ ∈ Finset.Ico 1 m, (-1 : ℝ) ^ (ℓ + 1) * c_bar * gaussTruncMean M| ≤
          (C_m1 / (1 - ρ)) * gaussTruncMean M := by
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
          (g := fun ℓ ↦ C_m1 * ρ ^ ℓ * gaussTruncMean M) fun ℓ hℓ ↦
            hmean_pos ℓ (Finset.mem_Ico.mp hℓ).1).trans ?_)
        have hsub_r : Finset.Ico 1 m ⊆ Finset.range m := fun ℓ hℓ ↦
          Finset.mem_range.mpr (Finset.mem_Ico.mp hℓ).2
        calc ∑ ℓ ∈ Finset.Ico 1 m, C_m1 * ρ ^ ℓ * gaussTruncMean M
            ≤ ∑ ℓ ∈ Finset.range m, C_m1 * ρ ^ ℓ * gaussTruncMean M :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_r fun ℓ _ _ ↦
                mul_nonneg (mul_nonneg hCm1_nn (pow_nonneg hρ_pos.le ℓ))
                  (gaussTruncMean_nonneg M)
          _ = C_m1 * gaussTruncMean M * ∑ ℓ ∈ Finset.range m, ρ ^ ℓ := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
          _ ≤ C_m1 * gaussTruncMean M * (1 / (1 - ρ)) :=
              mul_le_mul_of_nonneg_left (hgeom hρ_pos.le hρ_lt1 m)
                (mul_nonneg hCm1_nn (gaussTruncMean_nonneg M))
          _ = (C_m1 / (1 - ρ)) * gaussTruncMean M := by ring
      have htri1 := abs_add_le (∫ x, Y 0 x ∂P) (∑ ℓ ∈ Finset.Ico 1 m, ∫ x, Y ℓ x ∂P)
      have htri2 := abs_sub_le (∑ ℓ ∈ Finset.Ico 1 m, ∫ x, Y ℓ x ∂P)
        (∑ ℓ ∈ Finset.Ico 1 m, (-1 : ℝ) ^ (ℓ + 1) * c_bar * gaussTruncMean M) 0
      rw [sub_zero, sub_zero] at htri2
      have h0 := hmean_abs 0
      dsimp only [C_mean]
      nlinarith [gaussTruncMean_nonneg M, show 0 ≤ C_m1 / (1 - ρ) by positivity]
  -- Step B: Separated covariance bound for `ℓ₁ + 2 ≤ ℓ₂`
  have hcov_sep : ∀ ℓ₁ ℓ₂ : ℕ, ℓ₁ + 2 ≤ ℓ₂ →
      |(∫ x, Y ℓ₁ x * Y ℓ₂ x ∂P) - (∫ x, Y ℓ₁ x ∂P) * (∫ x, Y ℓ₂ x ∂P)| ≤
        C_cov * θ ^ (ℓ₂ - ℓ₁ - 1) * (gaussTruncMean M) ^ 2 := fun ℓ₁ ℓ₂ hsep ↦ by
    set p : ℕ := ℓ₂ - ℓ₁ - 1
    have hp1 : 1 ≤ p := by dsimp only [p]; omega
    have hℓ₂_eq : (ℓ₁ + 1) + p = ℓ₂ := by dsimp only [p]; omega
    -- Joint indicator expansion on `Ico 0 1`
    let g_pair : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ := fun u₁ d₁ u₂ d₂ x ↦
      ({y : ℝ | (convDen y ℓ₁ % v = u₁ ∧ cfDigit y (ℓ₁ + 1) = d₁) ∧
          (convDen y ℓ₂ % v = u₂ ∧ cfDigit y (ℓ₂ + 1) = d₂)} ∩ Set.Ico 0 1).indicator
        (fun _ ↦ ((-1 : ℝ) ^ (ℓ₁ + 1) * bernoulliModCoeff q u₁ * (d₁ : ℝ)) *
          ((-1 : ℝ) ^ (ℓ₂ + 1) * bernoulliModCoeff q u₂ * (d₂ : ℝ))) x
    have hm_pair : ∀ u₁ d₁ u₂ d₂, MeasurableSet
        ({y : ℝ | (convDen y ℓ₁ % v = u₁ ∧ cfDigit y (ℓ₁ + 1) = d₁) ∧
            (convDen y ℓ₂ % v = u₂ ∧ cfDigit y (ℓ₂ + 1) = d₂)} ∩ Set.Ico 0 1) :=
      fun u₁ d₁ u₂ d₂ ↦ by
        have heq : {y : ℝ | (convDen y ℓ₁ % v = u₁ ∧ cfDigit y (ℓ₁ + 1) = d₁) ∧
              (convDen y ℓ₂ % v = u₂ ∧ cfDigit y (ℓ₂ + 1) = d₂)} ∩ Set.Ico 0 1 =
            ({y : ℝ | convDen y ℓ₁ % v = u₁ ∧ cfDigit y (ℓ₁ + 1) = d₁} ∩ Set.Ico 0 1) ∩
              ({y : ℝ | convDen y ℓ₂ % v = u₂ ∧ cfDigit y (ℓ₂ + 1) = d₂} ∩ Set.Ico 0 1) := by
          ext y; simp only [mem_inter_iff, mem_ofPred_eq]; tauto
        rw [heq]
        exact (measurableSet_convDen_mod_cfDigit_Ico v ℓ₁ u₁ d₁).inter
          (measurableSet_convDen_mod_cfDigit_Ico v ℓ₂ u₂ d₂)
    have hae_prod : (fun x ↦ Y ℓ₁ x * Y ℓ₂ x) =ᵐ[P] fun x ↦
        ∑ u₁ ∈ Finset.range v, ∑ d₁ ∈ Finset.Icc 1 M,
          ∑ u₂ ∈ Finset.range v, ∑ d₂ ∈ Finset.Icc 1 M, g_pair u₁ d₁ u₂ d₂ x := by
      filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      dsimp only [Y]
      rw [sawtoothDriftTrunc_eq_sum_indicator_Ico q M ℓ₁ hx,
        sawtoothDriftTrunc_eq_sum_indicator_Ico q M ℓ₂ hx, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
      dsimp only [g_pair]
      by_cases h1 : convDen x ℓ₁ % v = u₁ ∧ cfDigit x (ℓ₁ + 1) = d₁
      · have hm1 : x ∈ {y : ℝ | convDen y ℓ₁ % v = u₁ ∧ cfDigit y (ℓ₁ + 1) = d₁} := h1
        by_cases h2 : convDen x ℓ₂ % v = u₂ ∧ cfDigit x (ℓ₂ + 1) = d₂
        · have hm2 : x ∈ {y : ℝ | convDen y ℓ₂ % v = u₂ ∧ cfDigit y (ℓ₂ + 1) = d₂} := h2
          have hmp : x ∈ {y : ℝ | (convDen y ℓ₁ % v = u₁ ∧ cfDigit y (ℓ₁ + 1) = d₁) ∧
            (convDen y ℓ₂ % v = u₂ ∧ cfDigit y (ℓ₂ + 1) = d₂)} ∩ Set.Ico 0 1 := ⟨⟨h1, h2⟩, hx⟩
          rw [indicator_of_mem hm1, indicator_of_mem hm2, indicator_of_mem hmp]
        · have hnm2 : x ∉ {y : ℝ | convDen y ℓ₂ % v = u₂ ∧ cfDigit y (ℓ₂ + 1) = d₂} := h2
          have hnmp : x ∉ {y : ℝ | (convDen y ℓ₁ % v = u₁ ∧ cfDigit y (ℓ₁ + 1) = d₁) ∧
            (convDen y ℓ₂ % v = u₂ ∧ cfDigit y (ℓ₂ + 1) = d₂)} ∩ Set.Ico 0 1 :=
            fun h ↦ h2 h.1.2
          rw [indicator_of_notMem hnm2, mul_zero, indicator_of_notMem hnmp]
      · have hnm1 : x ∉ {y : ℝ | convDen y ℓ₁ % v = u₁ ∧ cfDigit y (ℓ₁ + 1) = d₁} := h1
        have hnmp : x ∉ {y : ℝ | (convDen y ℓ₁ % v = u₁ ∧ cfDigit y (ℓ₁ + 1) = d₁) ∧
          (convDen y ℓ₂ % v = u₂ ∧ cfDigit y (ℓ₂ + 1) = d₂)} ∩ Set.Ico 0 1 :=
          fun h ↦ h1 h.1.1
        rw [indicator_of_notMem hnm1, zero_mul, indicator_of_notMem hnmp]
    have hint_prod : ∫ x, Y ℓ₁ x * Y ℓ₂ x ∂P =
        ∑ u₁ ∈ Finset.range v, ∑ d₁ ∈ Finset.Icc 1 M,
          ∑ u₂ ∈ Finset.range v, ∑ d₂ ∈ Finset.Icc 1 M,
            ((-1 : ℝ) ^ (ℓ₁ + 1) * bernoulliModCoeff q u₁ * (d₁ : ℝ)) *
              ((-1 : ℝ) ^ (ℓ₂ + 1) * bernoulliModCoeff q u₂ * (d₂ : ℝ)) *
              P.real {y : ℝ | (convDen y ℓ₁ % v = u₁ ∧ cfDigit y (ℓ₁ + 1) = d₁) ∧
                (convDen y ℓ₂ % v = u₂ ∧ cfDigit y (ℓ₂ + 1) = d₂)} := by
      rw [integral_congr_ae hae_prod, integral_finsetSum (Finset.range v) fun u₁ _ ↦
        integrable_finsetSum (Finset.Icc 1 M) fun d₁ _ ↦
          integrable_finsetSum (Finset.range v) fun u₂ _ ↦
            integrable_finsetSum (Finset.Icc 1 M) fun d₂ _ ↦
              (integrable_const _).indicator (hm_pair u₁ d₁ u₂ d₂)]
      refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
      rw [integral_finsetSum (Finset.Icc 1 M) fun d₁ _ ↦
        integrable_finsetSum (Finset.range v) fun u₂ _ ↦
          integrable_finsetSum (Finset.Icc 1 M) fun d₂ _ ↦
            (integrable_const _).indicator (hm_pair u₁ d₁ u₂ d₂)]
      refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
      rw [integral_finsetSum (Finset.range v) fun u₂ _ ↦
        integrable_finsetSum (Finset.Icc 1 M) fun d₂ _ ↦
          (integrable_const _).indicator (hm_pair u₁ d₁ u₂ d₂)]
      refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
      rw [integral_finsetSum (Finset.Icc 1 M) fun d₂ _ ↦
        (integrable_const _).indicator (hm_pair u₁ d₁ u₂ d₂)]
      refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
      rw [integral_indicator_const _ (hm_pair u₁ d₁ u₂ d₂), smul_eq_mul, mul_comm]
      congr 1
      dsimp only [P]
      rw [restrict_Ico_real_apply, restrict_Ico_real_apply, inter_assoc, inter_self]
    have hint_mul : (∫ x, Y ℓ₁ x ∂P) * (∫ x, Y ℓ₂ x ∂P) =
        ∑ u₁ ∈ Finset.range v, ∑ d₁ ∈ Finset.Icc 1 M,
          ∑ u₂ ∈ Finset.range v, ∑ d₂ ∈ Finset.Icc 1 M,
            ((-1 : ℝ) ^ (ℓ₁ + 1) * bernoulliModCoeff q u₁ * (d₁ : ℝ)) *
              ((-1 : ℝ) ^ (ℓ₂ + 1) * bernoulliModCoeff q u₂ * (d₂ : ℝ)) *
              (P.real {y : ℝ | convDen y ℓ₁ % v = u₁ ∧ cfDigit y (ℓ₁ + 1) = d₁} *
                P.real {y : ℝ | convDen y ℓ₂ % v = u₂ ∧ cfDigit y (ℓ₂ + 1) = d₂}) := by
      rw [integral_sawtoothDriftTrunc_P_eq q M ℓ₁, integral_sawtoothDriftTrunc_P_eq q M ℓ₂,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ ↦ by ring
    rw [hint_prod, hint_mul, ← Finset.sum_sub_distrib]
    let P_dig1 : ℝ := ∑ d₁ ∈ Finset.Icc 1 M, (d₁ : ℝ) * P.real {y : ℝ | cfDigit y (ℓ₁ + 1) = d₁}
    let P_dig2 : ℝ := ∑ d₂ ∈ Finset.Icc 1 M, (d₂ : ℝ) * P.real {y : ℝ | cfDigit y (ℓ₂ + 1) = d₂}
    have hcell : ∀ u₁ ∈ Finset.range v, ∀ d₁ ∈ Finset.Icc 1 M,
        ∀ u₂ ∈ Finset.range v, ∀ d₂ ∈ Finset.Icc 1 M,
          |P.real {y : ℝ | (convDen y ℓ₁ % v = u₁ ∧ cfDigit y (ℓ₁ + 1) = d₁) ∧
                (convDen y ℓ₂ % v = u₂ ∧ cfDigit y (ℓ₂ + 1) = d₂)} -
              P.real {y : ℝ | convDen y ℓ₁ % v = u₁ ∧ cfDigit y (ℓ₁ + 1) = d₁} *
                P.real {y : ℝ | convDen y ℓ₂ % v = u₂ ∧ cfDigit y (ℓ₂ + 1) = d₂}| ≤
            2 * (v : ℝ) * C_K * θ ^ p *
              P.real {y : ℝ | convDen y ℓ₁ % v = u₁ ∧ cfDigit y (ℓ₁ + 1) = d₁} *
              P.real {y : ℝ | cfDigit y (ℓ₂ + 1) = d₂} := by
      intro u₁ _ d₁ _ u₂ hu₂ d₂ _
      have hu₂_lt : u₂ < v := Finset.mem_range.mp hu₂
      let F₁ : Set ℝ := {y : ℝ | cfDenSeq (cfDigit y) ℓ₁ % v = u₁} ∩
        {y : ℝ | cfDigit y (ℓ₁ + 1) = d₁}
      let E₂ : Set ℝ := {y : ℝ | cfDigit y (ℓ₂ + 1) = d₂}
      have hF₁ : MeasurableSet[digitSigmaAlgebra (ℓ₁ + 1)] F₁ :=
        @MeasurableSet.inter ℝ (digitSigmaAlgebra (ℓ₁ + 1)) _ _
          ((MeasurableSet.of_discrete (s := {n : ℕ | n % v = u₁})).preimage
            (measurable_cfDenSeq_digit (Nat.le_succ ℓ₁)))
          ((measurableSet_singleton d₁).preimage
            (measurable_cfDigit_digitSigmaAlgebra (Nat.succ_pos ℓ₁) le_rfl))
      have hE₂_j : MeasurableSet[tailSigmaAlgebra ((ℓ₁ + 1) + p + 1)] E₂ := by
        rw [hℓ₂_eq]
        exact (measurableSet_singleton d₂).preimage (measurable_cfDigit_tail (ℓ₂ + 1))
      have hE₂_m : MeasurableSet[tailSigmaAlgebra (0 + ℓ₂ + 1)] E₂ := by
        rw [zero_add]
        exact (measurableSet_singleton d₂).preimage (measurable_cfDigit_tail (ℓ₂ + 1))
      have hm_j := hmix (ℓ₁ + 1) p (by omega) hF₁ hE₂_j u₂ hu₂_lt
      have hm_m := hmix 0 ℓ₂ (by omega) (@MeasurableSet.univ ℝ (digitSigmaAlgebra 0))
        hE₂_m u₂ hu₂_lt
      have hPF₁_eq : P.real F₁ =
          P.real {y : ℝ | convDen y ℓ₁ % v = u₁ ∧ cfDigit y (ℓ₁ + 1) = d₁} := by
        have hI : F₁ ∩ Set.Ico 0 1 =
            {y : ℝ | convDen y ℓ₁ % v = u₁ ∧ cfDigit y (ℓ₁ + 1) = d₁} ∩ Set.Ico 0 1 := by
          ext y; simp only [F₁, mem_inter_iff, mem_ofPred_eq]
          refine ⟨fun ⟨⟨h1, h2⟩, hy⟩ ↦ ⟨⟨?_, h2⟩, hy⟩, fun ⟨⟨h1, h2⟩, hy⟩ ↦ ⟨⟨?_, h2⟩, hy⟩⟩
          · rw [← cfDenSeq_cfDigit_eq_convDen hy ℓ₁]; exact h1
          · rw [cfDenSeq_cfDigit_eq_convDen hy ℓ₁]; exact h1
        dsimp only [P]; rw [restrict_Ico_real_apply, hI, ← restrict_Ico_real_apply]
      have hPj_eq : P.real (F₁ ∩ {x : ℝ | convDen x ((ℓ₁ + 1) + p) % v = u₂} ∩ E₂) =
          P.real {y : ℝ | (convDen y ℓ₁ % v = u₁ ∧ cfDigit y (ℓ₁ + 1) = d₁) ∧
            (convDen y ℓ₂ % v = u₂ ∧ cfDigit y (ℓ₂ + 1) = d₂)} := by
        rw [hℓ₂_eq]
        have hI : (F₁ ∩ {x : ℝ | convDen x ℓ₂ % v = u₂} ∩ E₂) ∩ Set.Ico 0 1 =
            {y : ℝ | (convDen y ℓ₁ % v = u₁ ∧ cfDigit y (ℓ₁ + 1) = d₁) ∧
              (convDen y ℓ₂ % v = u₂ ∧ cfDigit y (ℓ₂ + 1) = d₂)} ∩ Set.Ico 0 1 := by
          ext y; simp only [F₁, E₂, mem_inter_iff, mem_ofPred_eq]
          refine ⟨fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hy⟩ ↦ ⟨⟨⟨?_, h2⟩, h3, h4⟩, hy⟩,
            fun ⟨⟨⟨h1, h2⟩, h3, h4⟩, hy⟩ ↦ ⟨⟨⟨⟨?_, h2⟩, h3⟩, h4⟩, hy⟩⟩
          · rw [← cfDenSeq_cfDigit_eq_convDen hy ℓ₁]; exact h1
          · rw [cfDenSeq_cfDigit_eq_convDen hy ℓ₁]; exact h1
        dsimp only [P]; rw [restrict_Ico_real_apply, hI, ← restrict_Ico_real_apply]
      have hPm_eq : P.real ((univ : Set ℝ) ∩ {x : ℝ | convDen x (0 + ℓ₂) % v = u₂} ∩ E₂) =
          P.real {y : ℝ | convDen y ℓ₂ % v = u₂ ∧ cfDigit y (ℓ₂ + 1) = d₂} := by
        congr 1; ext y; simp [E₂, zero_add]
      change |P.real (F₁ ∩ {x : ℝ | convDen x ((ℓ₁ + 1) + p) % v = u₂} ∩ E₂) -
          ((admissibleModFiberCard v u₂ : ℝ) / (admissibleModPairCard v : ℝ)) *
            P.real F₁ * P.real E₂| ≤
        (v : ℝ) * C_K * θ ^ p * P.real F₁ * P.real E₂ at hm_j
      change |P.real ((univ : Set ℝ) ∩ {x : ℝ | convDen x (0 + ℓ₂) % v = u₂} ∩ E₂) -
          ((admissibleModFiberCard v u₂ : ℝ) / (admissibleModPairCard v : ℝ)) *
            P.real univ * P.real E₂| ≤
        (v : ℝ) * C_K * θ ^ ℓ₂ * P.real univ * P.real E₂ at hm_m
      rw [hPj_eq, hPF₁_eq] at hm_j
      rw [hPm_eq] at hm_m
      simp only [probReal_univ, mul_one] at hm_m
      have hθ_le : θ ^ ℓ₂ ≤ θ ^ p :=
        pow_le_pow_of_le_one hθ.1.le hθ.2.le (by dsimp only [p]; omega)
      have hm_m2 : P.real {y : ℝ | convDen y ℓ₁ % v = u₁ ∧ cfDigit y (ℓ₁ + 1) = d₁} *
            |P.real {y : ℝ | convDen y ℓ₂ % v = u₂ ∧ cfDigit y (ℓ₂ + 1) = d₂} -
              ((admissibleModFiberCard v u₂ : ℝ) / (admissibleModPairCard v : ℝ)) * P.real E₂| ≤
          (v : ℝ) * C_K * θ ^ p *
            P.real {y : ℝ | convDen y ℓ₁ % v = u₁ ∧ cfDigit y (ℓ₁ + 1) = d₁} * P.real E₂ := by
        have h1 := mul_le_mul_of_nonneg_left hm_m
          (measureReal_nonneg (μ := P)
            (s := {y : ℝ | convDen y ℓ₁ % v = u₁ ∧ cfDigit y (ℓ₁ + 1) = d₁}))
        have h2 : (v : ℝ) * C_K * θ ^ ℓ₂ * P.real E₂ ≤ (v : ℝ) * C_K * θ ^ p * P.real E₂ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hθ_le (by positivity)) measureReal_nonneg
        calc _ ≤ P.real {y : ℝ | convDen y ℓ₁ % v = u₁ ∧ cfDigit y (ℓ₁ + 1) = d₁} *
                ((v : ℝ) * C_K * θ ^ p * P.real E₂) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 measureReal_nonneg)
          _ = _ := by ring
      have htri := abs_sub_le
        (P.real {y : ℝ | (convDen y ℓ₁ % v = u₁ ∧ cfDigit y (ℓ₁ + 1) = d₁) ∧
          (convDen y ℓ₂ % v = u₂ ∧ cfDigit y (ℓ₂ + 1) = d₂)})
        (((admissibleModFiberCard v u₂ : ℝ) / (admissibleModPairCard v : ℝ)) *
          P.real {y : ℝ | convDen y ℓ₁ % v = u₁ ∧ cfDigit y (ℓ₁ + 1) = d₁} * P.real E₂)
        (P.real {y : ℝ | convDen y ℓ₁ % v = u₁ ∧ cfDigit y (ℓ₁ + 1) = d₁} *
          P.real {y : ℝ | convDen y ℓ₂ % v = u₂ ∧ cfDigit y (ℓ₂ + 1) = d₂})
      have heq_sub : |((admissibleModFiberCard v u₂ : ℝ) / (admissibleModPairCard v : ℝ)) *
            P.real {y : ℝ | convDen y ℓ₁ % v = u₁ ∧ cfDigit y (ℓ₁ + 1) = d₁} * P.real E₂ -
          P.real {y : ℝ | convDen y ℓ₁ % v = u₁ ∧ cfDigit y (ℓ₁ + 1) = d₁} *
            P.real {y : ℝ | convDen y ℓ₂ % v = u₂ ∧ cfDigit y (ℓ₂ + 1) = d₂}| =
          P.real {y : ℝ | convDen y ℓ₁ % v = u₁ ∧ cfDigit y (ℓ₁ + 1) = d₁} *
            |P.real {y : ℝ | convDen y ℓ₂ % v = u₂ ∧ cfDigit y (ℓ₂ + 1) = d₂} -
              ((admissibleModFiberCard v u₂ : ℝ) / (admissibleModPairCard v : ℝ)) * P.real E₂| := by
        set p₁ : ℝ := P.real {y : ℝ | convDen y ℓ₁ % v = u₁ ∧ cfDigit y (ℓ₁ + 1) = d₁}
        set p₂ : ℝ := P.real {y : ℝ | convDen y ℓ₂ % v = u₂ ∧ cfDigit y (ℓ₂ + 1) = d₂}
        set r₂ : ℝ := ((admissibleModFiberCard v u₂ : ℝ) / (admissibleModPairCard v : ℝ)) *
          P.real E₂
        have hp₁ : 0 ≤ p₁ := measureReal_nonneg
        rw [show ((admissibleModFiberCard v u₂ : ℝ) / (admissibleModPairCard v : ℝ)) * p₁ *
            P.real E₂ - p₁ * p₂ = p₁ * -(p₂ - r₂) by dsimp only [r₂]; ring,
          abs_mul, abs_neg, abs_of_nonneg (a := p₁) hp₁]
      dsimp only [E₂] at hm_j hm_m2 htri heq_sub
      linarith
    -- Sum `hcell` over `u₁, d₁, u₂, d₂`
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun u₁ ↦ ∑ d₁ ∈ Finset.Icc 1 M,
        (d₁ : ℝ) * P.real {y : ℝ | convDen y ℓ₁ % v = u₁ ∧ cfDigit y (ℓ₁ + 1) = d₁} *
          (2 * (v : ℝ) ^ 2 * C_K * θ ^ p * P_dig2)) fun u₁ hu₁ ↦ ?_).trans ?_)
    · simp_rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₁ hd₁ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (s := Finset.range v) (g := fun _ ↦ (d₁ : ℝ) *
          P.real {y : ℝ | convDen y ℓ₁ % v = u₁ ∧ cfDigit y (ℓ₁ + 1) = d₁} *
            (2 * (v : ℝ) * C_K * θ ^ p * P_dig2)) fun u₂ hu₂ ↦ ?_).trans ?_
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum (s := Finset.Icc 1 M)
            (g := fun (d₂ : ℕ) ↦ (d₁ : ℝ) * (d₂ : ℝ) * (2 * (v : ℝ) * C_K * θ ^ p *
              P.real {y : ℝ | convDen y ℓ₁ % v = u₁ ∧ cfDigit y (ℓ₁ + 1) = d₁} *
              P.real {y : ℝ | cfDigit y (ℓ₂ + 1) = d₂})) fun d₂ hd₂ ↦ ?_).trans ?_
        · rw [← mul_sub, abs_mul]
          have hc1 : |((-1 : ℝ) ^ (ℓ₁ + 1) * bernoulliModCoeff q u₁ * (d₁ : ℝ)) *
              ((-1 : ℝ) ^ (ℓ₂ + 1) * bernoulliModCoeff q u₂ * (d₂ : ℝ))| ≤
              (d₁ : ℝ) * (d₂ : ℝ) := by
            rw [abs_mul, abs_mul, abs_mul, abs_neg_one_pow, one_mul,
              abs_of_nonneg (a := (d₁ : ℝ)) (Nat.cast_nonneg d₁),
              abs_mul, abs_mul, abs_neg_one_pow, one_mul,
              abs_of_nonneg (a := (d₂ : ℝ)) (Nat.cast_nonneg d₂)]
            have hb1 := (abs_bernoulliModCoeff_le q u₁).trans (by norm_num : (1 / 12 : ℝ) ≤ 1)
            have hb2 := (abs_bernoulliModCoeff_le q u₂).trans (by norm_num : (1 / 12 : ℝ) ≤ 1)
            calc _ ≤ (1 * (d₁ : ℝ)) * (1 * (d₂ : ℝ)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hb1 (Nat.cast_nonneg d₁))
                    (mul_le_mul_of_nonneg_right hb2 (Nat.cast_nonneg d₂))
                    (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg d₂))
                    (mul_nonneg zero_le_one (Nat.cast_nonneg d₁))
              _ = (d₁ : ℝ) * (d₂ : ℝ) := by ring
          exact mul_le_mul hc1 (hcell u₁ hu₁ d₁ hd₁ u₂ hu₂ d₂ hd₂) (abs_nonneg _)
            (mul_nonneg (Nat.cast_nonneg d₁) (Nat.cast_nonneg d₂))
        · dsimp only [P_dig2]
          rw [Finset.mul_sum, Finset.mul_sum]
          exact le_of_eq (Finset.sum_congr rfl fun d₂ _ ↦ by ring)
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring_nf; exact le_rfl
    · rw [Finset.sum_comm]
      have hsum_u₁ : (∑ d₁ ∈ Finset.Icc 1 M, ∑ u₁ ∈ Finset.range v,
          (d₁ : ℝ) * P.real {y : ℝ | convDen y ℓ₁ % v = u₁ ∧ cfDigit y (ℓ₁ + 1) = d₁} *
            (2 * (v : ℝ) ^ 2 * C_K * θ ^ p * P_dig2)) =
          P_dig1 * (2 * (v : ℝ) ^ 2 * C_K * θ ^ p * P_dig2) := by
        dsimp only [P_dig1]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum, sum_P_convDen_mod_cfDigit_eq v ℓ₁ d₁ (by omega)]
      rw [hsum_u₁]
      have hP1 : P_dig1 ≤ 2 * gaussTruncMean M := sum_P_cfDigit_le_two_mul_gaussTruncMean M ℓ₁
      have hP2 : P_dig2 ≤ 2 * gaussTruncMean M := sum_P_cfDigit_le_two_mul_gaussTruncMean M ℓ₂
      have hP2_nn : 0 ≤ P_dig2 := Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
      have hcoef_nn : 0 ≤ 2 * (v : ℝ) ^ 2 * C_K * θ ^ p :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) hC_K.le)
          (pow_nonneg hθ.1.le p)
      calc P_dig1 * (2 * (v : ℝ) ^ 2 * C_K * θ ^ p * P_dig2)
          ≤ (2 * gaussTruncMean M) *
              (2 * (v : ℝ) ^ 2 * C_K * θ ^ p * (2 * gaussTruncMean M)) :=
            mul_le_mul hP1 (mul_le_mul_of_nonneg_left hP2 hcoef_nn)
              (mul_nonneg hcoef_nn hP2_nn)
              (mul_nonneg zero_le_two (gaussTruncMean_nonneg M))
        _ = C_cov * θ ^ p * (gaussTruncMean M) ^ 2 := by dsimp only [C_cov]; ring
  -- Step C: Assemble second moment from mean^2 + near-diagonal + separated off-diagonal
  have hvar_decomp : ∫ x, (∑ ℓ ∈ Finset.range m, Y ℓ x) ^ 2 ∂P =
      (∫ x, (∑ ℓ ∈ Finset.range m, Y ℓ x) ∂P) ^ 2 +
        ∑ ℓ₁ ∈ Finset.range m, ∑ ℓ₂ ∈ Finset.range m,
          ((∫ x, Y ℓ₁ x * Y ℓ₂ x ∂P) - (∫ x, Y ℓ₁ x ∂P) * (∫ x, Y ℓ₂ x ∂P)) := by
    have hsq_pt : (fun x ↦ (∑ ℓ ∈ Finset.range m, Y ℓ x) ^ 2) = fun x ↦
        ∑ ℓ₁ ∈ Finset.range m, ∑ ℓ₂ ∈ Finset.range m, Y ℓ₁ x * Y ℓ₂ x :=
      funext fun x ↦ by rw [sq, Finset.sum_mul_sum]
    rw [hsq_pt, integral_finsetSum (Finset.range m) fun ℓ₁ _ ↦
      integrable_finsetSum (Finset.range m) fun ℓ₂ _ ↦ hY_prod_int ℓ₁ ℓ₂]
    have h1 : ∀ ℓ₁ ∈ Finset.range m, ∫ x, (∑ ℓ₂ ∈ Finset.range m, Y ℓ₁ x * Y ℓ₂ x) ∂P =
        ∑ ℓ₂ ∈ Finset.range m, ∫ x, Y ℓ₁ x * Y ℓ₂ x ∂P := fun ℓ₁ _ ↦
      integral_finsetSum (Finset.range m) fun ℓ₂ _ ↦ hY_prod_int ℓ₁ ℓ₂
    rw [Finset.sum_congr rfl h1, integral_finsetSum (Finset.range m) fun ℓ _ ↦ hY_int ℓ,
      sq, Finset.sum_mul_sum]
    simp_rw [Finset.sum_sub_distrib]
    ring
  have hpair_upper : ∀ ℓ₁ ∈ Finset.range m, ∀ ℓ₂ ∈ Finset.range m,
      (∫ x, Y ℓ₁ x * Y ℓ₂ x ∂P) - (∫ x, Y ℓ₁ x ∂P) * (∫ x, Y ℓ₂ x ∂P) ≤
        (if ℓ₂ ≤ ℓ₁ + 1 ∧ ℓ₁ ≤ ℓ₂ + 1
          then 4 * (M : ℝ) + 4 * (gaussTruncMean M) ^ 2 else 0) +
        (if ℓ₁ + 2 ≤ ℓ₂ then C_cov * θ ^ (ℓ₂ - ℓ₁ - 1) * (gaussTruncMean M) ^ 2 else 0) +
        (if ℓ₂ + 2 ≤ ℓ₁ then C_cov * θ ^ (ℓ₁ - ℓ₂ - 1) * (gaussTruncMean M) ^ 2 else 0) := by
    intro ℓ₁ _ ℓ₂ _
    by_cases hnear : ℓ₂ ≤ ℓ₁ + 1 ∧ ℓ₁ ≤ ℓ₂ + 1
    · have hn1 : ¬ (ℓ₁ + 2 ≤ ℓ₂) := by omega
      have hn2 : ¬ (ℓ₂ + 2 ≤ ℓ₁) := by omega
      rw [ite_eq_left hnear, ite_eq_right hn1, ite_eq_right hn2, add_zero, add_zero]
      have hprod_le : ∫ x, Y ℓ₁ x * Y ℓ₂ x ∂P ≤ 4 * (M : ℝ) := by
        have hpt : ∀ x, Y ℓ₁ x * Y ℓ₂ x ≤
            (1 / 2) * ((sawtoothTruncDigit M x (ℓ₁ + 1)) ^ 2 +
              (sawtoothTruncDigit M x (ℓ₂ + 1)) ^ 2) := fun x ↦ by
          have hb1 := abs_sawtoothDriftTrunc_le q M ℓ₁ x
          have hb2 := abs_sawtoothDriftTrunc_le q M ℓ₂ x
          have hmul : Y ℓ₁ x * Y ℓ₂ x ≤
              sawtoothTruncDigit M x (ℓ₁ + 1) * sawtoothTruncDigit M x (ℓ₂ + 1) :=
            (le_abs_self _).trans ((abs_mul _ _).trans_le
              (mul_le_mul hb1 hb2 (abs_nonneg _) (sawtoothTruncDigit_nonneg M x (ℓ₁ + 1))))
          nlinarith [sq_nonneg (sawtoothTruncDigit M x (ℓ₁ + 1) -
            sawtoothTruncDigit M x (ℓ₂ + 1))]
        have hint_rhs : Integrable (fun x ↦ (1 / 2 : ℝ) *
            ((sawtoothTruncDigit M x (ℓ₁ + 1)) ^ 2 + (sawtoothTruncDigit M x (ℓ₂ + 1)) ^ 2)) P :=
          ((integrable_sawtoothTruncDigit_sq P M (Nat.succ_pos ℓ₁)).add
            (integrable_sawtoothTruncDigit_sq P M (Nat.succ_pos ℓ₂))).const_mul (1 / 2)
        calc ∫ x, Y ℓ₁ x * Y ℓ₂ x ∂P
            ≤ ∫ x, (1 / 2 : ℝ) * ((sawtoothTruncDigit M x (ℓ₁ + 1)) ^ 2 +
                (sawtoothTruncDigit M x (ℓ₂ + 1)) ^ 2) ∂P :=
              integral_mono (hY_prod_int ℓ₁ ℓ₂) hint_rhs hpt
          _ = (1 / 2) * ((∫ x, (sawtoothTruncDigit M x (ℓ₁ + 1)) ^ 2 ∂P) +
                ∫ x, (sawtoothTruncDigit M x (ℓ₂ + 1)) ^ 2 ∂P) := by
              rw [integral_const_mul,
                integral_add (integrable_sawtoothTruncDigit_sq P M (Nat.succ_pos ℓ₁))
                  (integrable_sawtoothTruncDigit_sq P M (Nat.succ_pos ℓ₂))]
          _ ≤ (1 / 2) * (4 * (M : ℝ) + 4 * (M : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (add_le_add (integral_sawtoothTruncDigit_sq_P_le (Nat.succ_pos ℓ₁))
                  (integral_sawtoothTruncDigit_sq_P_le (Nat.succ_pos ℓ₂)))
                (by norm_num)
          _ = 4 * (M : ℝ) := by ring
      have hm_prod : -((∫ x, Y ℓ₁ x ∂P) * (∫ x, Y ℓ₂ x ∂P)) ≤ 4 * (gaussTruncMean M) ^ 2 := by
        have h1 := hmean_abs ℓ₁
        have h2 := hmean_abs ℓ₂
        have habs : |(∫ x, Y ℓ₁ x ∂P) * (∫ x, Y ℓ₂ x ∂P)| ≤ 4 * (gaussTruncMean M) ^ 2 := by
          rw [abs_mul]
          calc |∫ x, Y ℓ₁ x ∂P| * |∫ x, Y ℓ₂ x ∂P|
              ≤ (2 * gaussTruncMean M) * (2 * gaussTruncMean M) :=
                mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg zero_le_two (gaussTruncMean_nonneg M))
            _ = 4 * (gaussTruncMean M) ^ 2 := by ring
        exact (neg_le_abs ((∫ x, Y ℓ₁ x ∂P) * (∫ x, Y ℓ₂ x ∂P))).trans habs
      linarith
    · by_cases h12 : ℓ₁ + 2 ≤ ℓ₂
      · have hn2 : ¬ (ℓ₂ + 2 ≤ ℓ₁) := by omega
        rw [ite_eq_right hnear, ite_eq_left h12, ite_eq_right hn2, zero_add, add_zero]
        exact (le_abs_self _).trans (hcov_sep ℓ₁ ℓ₂ h12)
      · have h21 : ℓ₂ + 2 ≤ ℓ₁ := by omega
        rw [ite_eq_right hnear, ite_eq_right h12, ite_eq_left h21, zero_add, zero_add]
        have hcomm : (∫ x, Y ℓ₁ x * Y ℓ₂ x ∂P) - (∫ x, Y ℓ₁ x ∂P) * (∫ x, Y ℓ₂ x ∂P) =
            (∫ x, Y ℓ₂ x * Y ℓ₁ x ∂P) - (∫ x, Y ℓ₂ x ∂P) * (∫ x, Y ℓ₁ x ∂P) := by
          rw [show (fun x ↦ Y ℓ₁ x * Y ℓ₂ x) = fun x ↦ Y ℓ₂ x * Y ℓ₁ x by ext x; ring]
          ring
        rw [hcomm]
        exact (le_abs_self _).trans (hcov_sep ℓ₂ ℓ₁ h21)
  -- Sum `hpair_upper` over `(ℓ₁, ℓ₂) ∈ range m × range m`
  have hsum_near : ∑ ℓ₁ ∈ Finset.range m, ∑ ℓ₂ ∈ Finset.range m,
        (if ℓ₂ ≤ ℓ₁ + 1 ∧ ℓ₁ ≤ ℓ₂ + 1 then 4 * (M : ℝ) + 4 * (gaussTruncMean M) ^ 2 else 0) ≤
      (m : ℝ) * (12 * (M : ℝ) + 12 * (gaussTruncMean M) ^ 2) := by
    refine (Finset.sum_le_sum (g := fun _ ↦ 12 * (M : ℝ) + 12 * (gaussTruncMean M) ^ 2)
      fun ℓ₁ _ ↦ ?_).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    rw [← Finset.sum_filter]
    let T : Finset ℕ := {ℓ₁ - 1, ℓ₁, ℓ₁ + 1}
    have hsub : ((Finset.range m).filter fun ℓ₂ ↦ ℓ₂ ≤ ℓ₁ + 1 ∧ ℓ₁ ≤ ℓ₂ + 1) ⊆ T := by
      intro ℓ₂ hℓ₂
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hℓ₂
      dsimp only [T]; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hT_card : T.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (by simp)) 1)
    have hcR : ((((Finset.range m).filter
        fun ℓ₂ ↦ ℓ₂ ≤ ℓ₁ + 1 ∧ ℓ₁ ≤ ℓ₂ + 1).card : ℕ) : ℝ) ≤ 3 := by
      exact_mod_cast (Finset.card_le_card hsub).trans hT_card
    rw [Finset.sum_const, nsmul_eq_mul]
    calc _ ≤ 3 * (4 * (M : ℝ) + 4 * (gaussTruncMean M) ^ 2) :=
          mul_le_mul_of_nonneg_right hcR (by positivity)
      _ = 12 * (M : ℝ) + 12 * (gaussTruncMean M) ^ 2 := by ring
  have hsum_sep1 : ∑ ℓ₁ ∈ Finset.range m, ∑ ℓ₂ ∈ Finset.range m,
        (if ℓ₁ + 2 ≤ ℓ₂ then C_cov * θ ^ (ℓ₂ - ℓ₁ - 1) * (gaussTruncMean M) ^ 2 else 0) ≤
      (m : ℝ) * ((C_cov / (1 - θ)) * (gaussTruncMean M) ^ 2) := by
    refine (Finset.sum_le_sum (g := fun _ ↦ (C_cov / (1 - θ)) * (gaussTruncMean M) ^ 2)
      fun ℓ₁ _ ↦ ?_).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    rw [← Finset.sum_filter]
    have hinj : ∑ ℓ₂ ∈ (Finset.range m).filter (fun ℓ₂ ↦ ℓ₁ + 2 ≤ ℓ₂),
          C_cov * θ ^ (ℓ₂ - ℓ₁ - 1) * (gaussTruncMean M) ^ 2 ≤
        ∑ k ∈ Finset.range m, C_cov * θ ^ k * (gaussTruncMean M) ^ 2 := by
      let emb : ℕ ↪ ℕ := ⟨fun k ↦ k + ℓ₁ + 1, fun a b h ↦ by dsimp at h; omega⟩
      have hsub : (Finset.range m).filter (fun ℓ₂ ↦ ℓ₁ + 2 ≤ ℓ₂) ⊆ (Finset.range m).map emb := by
        intro ℓ₂ hℓ₂
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hℓ₂
        rw [Finset.mem_range] at h1
        refine Finset.mem_map.mpr ⟨ℓ₂ - ℓ₁ - 1, Finset.mem_range.mpr (by omega), ?_⟩
        change (ℓ₂ - ℓ₁ - 1) + ℓ₁ + 1 = ℓ₂
        omega
      have hCcov_nn : 0 ≤ C_cov := by dsimp only [C_cov]; positivity
      calc _ ≤ ∑ ℓ₂ ∈ (Finset.range m).map emb,
                C_cov * θ ^ (ℓ₂ - ℓ₁ - 1) * (gaussTruncMean M) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
                mul_nonneg (mul_nonneg hCcov_nn (pow_nonneg hθ.1.le _)) (sq_nonneg _)
        _ = ∑ k ∈ Finset.range m, C_cov * θ ^ k * (gaussTruncMean M) ^ 2 := by
            rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hemb : emb k = k + ℓ₁ + 1 := rfl
            rw [hemb, show k + ℓ₁ + 1 - ℓ₁ - 1 = k by omega]
    have hCcov_nn : 0 ≤ C_cov := by dsimp only [C_cov]; positivity
    calc _ ≤ ∑ k ∈ Finset.range m, C_cov * θ ^ k * (gaussTruncMean M) ^ 2 := hinj
      _ = C_cov * (gaussTruncMean M) ^ 2 * ∑ k ∈ Finset.range m, θ ^ k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ C_cov * (gaussTruncMean M) ^ 2 * (1 / (1 - θ)) :=
          mul_le_mul_of_nonneg_left (hgeom hθ.1.le hθ.2 m)
            (mul_nonneg hCcov_nn (sq_nonneg _))
      _ = (C_cov / (1 - θ)) * (gaussTruncMean M) ^ 2 := by ring
  have hsum_sep2 : ∑ ℓ₁ ∈ Finset.range m, ∑ ℓ₂ ∈ Finset.range m,
        (if ℓ₂ + 2 ≤ ℓ₁ then C_cov * θ ^ (ℓ₁ - ℓ₂ - 1) * (gaussTruncMean M) ^ 2 else 0) ≤
      (m : ℝ) * ((C_cov / (1 - θ)) * (gaussTruncMean M) ^ 2) := by
    rw [Finset.sum_comm]; exact hsum_sep1
  have hcov_total : ∑ ℓ₁ ∈ Finset.range m, ∑ ℓ₂ ∈ Finset.range m,
        ((∫ x, Y ℓ₁ x * Y ℓ₂ x ∂P) - (∫ x, Y ℓ₁ x ∂P) * (∫ x, Y ℓ₂ x ∂P)) ≤
      (m : ℝ) * (12 * (M : ℝ) + 12 * (gaussTruncMean M) ^ 2 +
        2 * (C_cov / (1 - θ)) * (gaussTruncMean M) ^ 2) := by
    have h1 := Finset.sum_le_sum fun ℓ₁ (hℓ₁ : ℓ₁ ∈ Finset.range m) ↦
      Finset.sum_le_sum fun ℓ₂ (hℓ₂ : ℓ₂ ∈ Finset.range m) ↦ hpair_upper ℓ₁ hℓ₁ ℓ₂ hℓ₂
    simp only [Finset.sum_add_distrib] at h1
    linarith [hsum_near, hsum_sep1, hsum_sep2]
  have hmean_sq : (∫ x, (∑ ℓ ∈ Finset.range m, Y ℓ x) ∂P) ^ 2 ≤
      C_mean ^ 2 * (50 * (M : ℝ)) := by
    calc (∫ x, (∑ ℓ ∈ Finset.range m, Y ℓ x) ∂P) ^ 2
        = |∫ x, (∑ ℓ ∈ Finset.range m, Y ℓ x) ∂P| ^ 2 := (sq_abs _).symm
      _ ≤ (C_mean * (gaussTruncMean M + 1)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hmean_sum 2
      _ = C_mean ^ 2 * (gaussTruncMean M + 1) ^ 2 := by ring
      _ ≤ C_mean ^ 2 * (50 * (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (sq_gaussTruncMean_add_one_le hM) (sq_nonneg _)
  have hgm_sq : (gaussTruncMean M) ^ 2 ≤ 50 * (M : ℝ) := by
    calc (gaussTruncMean M) ^ 2
        ≤ (gaussTruncMean M + 1) ^ 2 :=
          pow_le_pow_left₀ (gaussTruncMean_nonneg M) (by linarith) 2
      _ ≤ 50 * (M : ℝ) := sq_gaussTruncMean_add_one_le hM
  have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hm1_ge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  rw [hvar_decomp]
  have hCcov_nn' : 0 ≤ C_cov / (1 - θ) :=
    div_nonneg (by dsimp only [C_cov]; positivity) h1mθ_pos.le
  have hcov_M : (m : ℝ) * (12 * (M : ℝ) + 12 * (gaussTruncMean M) ^ 2 +
        2 * (C_cov / (1 - θ)) * (gaussTruncMean M) ^ 2) ≤
      ((m + 1 : ℕ) : ℝ) * ((612 + 100 * (C_cov / (1 - θ))) * (M : ℝ)) := by
    have hinner : 12 * (M : ℝ) + 12 * (gaussTruncMean M) ^ 2 +
          2 * (C_cov / (1 - θ)) * (gaussTruncMean M) ^ 2 ≤
        (612 + 100 * (C_cov / (1 - θ))) * (M : ℝ) := by
      have hmul_c := mul_le_mul_of_nonneg_left hgm_sq (mul_nonneg zero_le_two hCcov_nn')
      have hrew : 2 * (C_cov / (1 - θ)) * (50 * (M : ℝ)) =
          (100 * (C_cov / (1 - θ))) * (M : ℝ) := by ring
      linarith
    exact (mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg m)).trans
      (mul_le_mul_of_nonneg_right hm_le (mul_nonneg (by linarith) hM_nn))
  have hmean_M : C_mean ^ 2 * (50 * (M : ℝ)) ≤
      ((m + 1 : ℕ) : ℝ) * (50 * C_mean ^ 2 * (M : ℝ)) := by
    calc C_mean ^ 2 * (50 * (M : ℝ))
        = 1 * (50 * C_mean ^ 2 * (M : ℝ)) := by ring
      _ ≤ ((m + 1 : ℕ) : ℝ) * (50 * C_mean ^ 2 * (M : ℝ)) :=
          mul_le_mul_of_nonneg_right hm1_ge1
            (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hM_nn)
  calc (∫ x, (∑ ℓ ∈ Finset.range m, Y ℓ x) ∂P) ^ 2 +
        ∑ ℓ₁ ∈ Finset.range m, ∑ ℓ₂ ∈ Finset.range m,
          ((∫ x, Y ℓ₁ x * Y ℓ₂ x ∂P) - (∫ x, Y ℓ₁ x ∂P) * (∫ x, Y ℓ₂ x ∂P))
      ≤ ((m + 1 : ℕ) : ℝ) * (50 * C_mean ^ 2 * (M : ℝ)) +
          ((m + 1 : ℕ) : ℝ) * ((612 + 100 * (C_cov / (1 - θ))) * (M : ℝ)) :=
        add_le_add (hmean_sq.trans hmean_M) (hcov_total.trans hcov_M)
    _ = (50 * C_mean ^ 2 + 612 + 100 * C_cov / (1 - θ)) * ((m + 1 : ℕ) : ℝ) * (M : ℝ) := by ring
    _ ≤ C_q * ((m + 1 : ℕ) : ℝ) * (M : ℝ) := by
        dsimp only [C_q]
        have h1 : 50 * C_mean ^ 2 + 612 + 100 * C_cov / (1 - θ) ≤
            50 * C_mean ^ 2 + 612 + 100 * C_cov / (1 - θ) + 1 := by linarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)) hM_nn

end KestenSecondMoment

end Papers.arxiv_2303_15992
