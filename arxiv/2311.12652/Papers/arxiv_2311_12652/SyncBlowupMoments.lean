module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Khanduri, Chengyin Li, Rafi Ibn
   Sultan, Yao Qiang, Joerg Kliewer, Dongxiao Zhu, "FedDRO: Federated Compositional Optimization
   for Distributionally Robust Learning", arXiv:2311.12652 (v1),
   https://arxiv.org/abs/2311.12652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2311_12652.SyncBlowupModel
import Mathlib.MeasureTheory.Integral.Prod


/-!
# Moment Bounds and Tracking-Error Accumulation for the Sync-Blowup Model

Establishes second- and fourth-moment tracking-error upper bounds and the tracking-error
energy lower bound on `(FedDROHistSpace, fedDROHistMeasure)` for the two-client Rademacher
model (`syncBlowup*` in `SyncBlowupModel`).
-/

public section

open MeasureTheory
open scoped BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2311_12652

local notation:max "ℝ^" n:max => EuclideanSpace ℝ (Fin n)
attribute [local instance] instMeasurableSpaceFedDROHistSpace
  isProbabilityMeasure_fedDROBatchHMeasure isProbabilityMeasure_fedDROBatchGMeasure
  isProbabilityMeasure_fedDROStepMeasure isProbabilityMeasure_fedDROHistMeasure
  isProbabilityMeasure_rademacherMeasure isProbabilityMeasure_uniformFinMeasure

private lemma isProb_sbMuH (k : Fin 2) : IsProbabilityMeasure (sbMuH k) := by
  rw [sbMuH_def]; infer_instance

private lemma isProb_sbMuG (k : Fin 2) : IsProbabilityMeasure (sbMuG k) := by
  rw [sbMuG_def]; infer_instance

attribute [local instance] isProb_sbMuH isProb_sbMuG

section SyncBlowupMoments

private instance instFiniteHistSyncBlowup : ∀ t : ℕ, Finite (FedDROHistSpace 2 1 1 Unit Bool t)
  | 0 => inferInstanceAs (Finite PUnit)
  | t + 1 => by have := instFiniteHistSyncBlowup t; exact inferInstance

private instance instMeasurableSingletonHistSyncBlowup :
    ∀ t : ℕ, MeasurableSingletonClass (FedDROHistSpace 2 1 1 Unit Bool t)
  | 0 => inferInstance
  | t + 1 => @Prod.instMeasurableSingletonClass _ _ _ _
      (instMeasurableSingletonHistSyncBlowup t) inferInstance

local notation:max "sbHist_" t:max => fedDROHistMeasure 1 1 sbMuH sbMuG t

/-! ## Section 1: Moment Bounds and Tracking-Error Accumulation -/

private lemma integral_bg2_lin_cube_zero (c₀ c₁ : ℝ) :
    (∫ ζ : FedDROBatchGSpace 2 1 Bool, (c₀ * radSign (ζ 0 0) + c₁ * radSign (ζ 1 0)) ^ 3
      ∂fedDROBatchGMeasure 1 (fun _ : Fin 2 ↦ rademacherMeasure)) = 0 := by
  have hid : (fun ζ : FedDROBatchGSpace 2 1 Bool ↦
      (c₀ * radSign (ζ 0 0) + c₁ * radSign (ζ 1 0)) ^ 3) =
      fun ζ ↦ (c₀ ^ 3 + 3 * c₀ * c₁ ^ 2) * radSign (ζ 0 0) +
        (c₁ ^ 3 + 3 * c₀ ^ 2 * c₁) * radSign (ζ 1 0) := by
    ext ζ
    have h0 := radSign_sq (ζ 0 0); have h1 := radSign_sq (ζ 1 0)
    calc (c₀ * radSign (ζ 0 0) + c₁ * radSign (ζ 1 0)) ^ 3
        = c₀ ^ 3 * (radSign (ζ 0 0) ^ 2 * radSign (ζ 0 0)) +
            3 * c₀ ^ 2 * c₁ * (radSign (ζ 0 0) ^ 2 * radSign (ζ 1 0)) +
            3 * c₀ * c₁ ^ 2 * (radSign (ζ 0 0) * radSign (ζ 1 0) ^ 2) +
            c₁ ^ 3 * (radSign (ζ 1 0) ^ 2 * radSign (ζ 1 0)) := by ring
      _ = (c₀ ^ 3 + 3 * c₀ * c₁ ^ 2) * radSign (ζ 0 0) +
            (c₁ ^ 3 + 3 * c₀ ^ 2 * c₁) * radSign (ζ 1 0) := by rw [h0, h1]; ring
  rw [hid]; exact integral_bg2_lin_zero _ _

private lemma sbErr_sq_succ_eq (I t : ℕ) :
    (∫ ω' : FedDROHistSpace 2 1 1 Unit Bool (t + 1), (sbErr I (t + 1) ω') ^ 2
      ∂sbHist_ (t + 1)) =
      (1 - 1 / (2 * (I : ℝ) ^ 2)) ^ 2 *
        (∫ ω : FedDROHistSpace 2 1 1 Unit Bool t, (sbErr I t ω) ^ 2 ∂sbHist_ t) +
      ∫ p : FedDROHistSpace 2 1 1 Unit Bool t ×
          (FedDROBatchHSpace 2 1 Unit × FedDROBatchGSpace 2 1 Bool),
        (sbNoiseCoeff I t p.1 p.2 0) ^ 2 + (sbNoiseCoeff I t p.1 p.2 1) ^ 2
        ∂((sbHist_ t).prod ((fedDROBatchHMeasure 1 sbMuH).prod (fedDROBatchGMeasure 1 sbMuG))) := by
  let μBG := fedDROBatchGMeasure 1 (fun _ : Fin 2 ↦ rademacherMeasure)
  let η₀ : ℝ := 1 / (2 * (I : ℝ) ^ 2)
  rw [sbMuH_def, sbMuG_def, integral_hist_succ_split]
  have hinner : ∀ p : FedDROHistSpace 2 1 1 Unit Bool t ×
      (FedDROBatchHSpace 2 1 Unit × FedDROBatchGSpace 2 1 Bool),
      (∫ ζ : FedDROBatchGSpace 2 1 Bool, (sbErr I (t + 1) (p.1, (p.2, ζ))) ^ 2 ∂μBG) =
        (1 - η₀) ^ 2 * (sbErr I t p.1) ^ 2 +
          ((sbNoiseCoeff I t p.1 p.2 0) ^ 2 + (sbNoiseCoeff I t p.1 p.2 1) ^ 2) := fun p ↦ by
    let A := (1 - η₀) * sbErr I t p.1
    let c₀ := sbNoiseCoeff I t p.1 p.2 0
    let c₁ := sbNoiseCoeff I t p.1 p.2 1
    have hpt : (fun ζ : FedDROBatchGSpace 2 1 Bool ↦ (sbErr I (t + 1) (p.1, (p.2, ζ))) ^ 2) =
        fun ζ ↦ A ^ 2 + (2 * A * c₀ * radSign (ζ 0 0) + 2 * A * c₁ * radSign (ζ 1 0)) +
          (c₀ * radSign (ζ 0 0) + c₁ * radSign (ζ 1 0)) ^ 2 := by
      ext ζ; rw [sbErr_succ_eq]; dsimp [A, c₀, c₁, η₀]; ring
    rw [hpt, integral_add Integrable.of_finite Integrable.of_finite,
      integral_add (integrable_const _) Integrable.of_finite,
      integral_const, probReal_univ, one_smul, integral_bg2_lin_zero, add_zero,
      integral_bg2_lin_sq]
    dsimp [A, c₀, c₁]; ring
  dsimp only [μBG] at hinner
  simp_rw [hinner]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_const_mul, integral_fun_fst (fun ω ↦ (sbErr I t ω) ^ 2), probReal_univ, one_smul]

private lemma sbErr_fourth_succ_le (I t : ℕ) :
    (∫ ω' : FedDROHistSpace 2 1 1 Unit Bool (t + 1), (sbErr I (t + 1) ω') ^ 4
      ∂sbHist_ (t + 1)) ≤
      (1 - 1 / (2 * (I : ℝ) ^ 2)) ^ 4 *
        (∫ ω : FedDROHistSpace 2 1 1 Unit Bool t, (sbErr I t ω) ^ 4 ∂sbHist_ t) +
      ∫ p : FedDROHistSpace 2 1 1 Unit Bool t ×
          (FedDROBatchHSpace 2 1 Unit × FedDROBatchGSpace 2 1 Bool),
        6 * (1 - 1 / (2 * (I : ℝ) ^ 2)) ^ 2 * (sbErr I t p.1) ^ 2 *
          ((sbNoiseCoeff I t p.1 p.2 0) ^ 2 + (sbNoiseCoeff I t p.1 p.2 1) ^ 2) +
        (|sbNoiseCoeff I t p.1 p.2 0| + |sbNoiseCoeff I t p.1 p.2 1|) ^ 4
        ∂((sbHist_ t).prod ((fedDROBatchHMeasure 1 sbMuH).prod (fedDROBatchGMeasure 1 sbMuG))) := by
  let μBG := fedDROBatchGMeasure 1 (fun _ : Fin 2 ↦ rademacherMeasure)
  let η₀ : ℝ := 1 / (2 * (I : ℝ) ^ 2)
  rw [sbMuH_def, sbMuG_def, integral_hist_succ_split]
  have hinner : ∀ p : FedDROHistSpace 2 1 1 Unit Bool t ×
      (FedDROBatchHSpace 2 1 Unit × FedDROBatchGSpace 2 1 Bool),
      (∫ ζ : FedDROBatchGSpace 2 1 Bool, (sbErr I (t + 1) (p.1, (p.2, ζ))) ^ 4 ∂μBG) ≤
        (1 - η₀) ^ 4 * (sbErr I t p.1) ^ 4 +
          (6 * (1 - η₀) ^ 2 * (sbErr I t p.1) ^ 2 *
            ((sbNoiseCoeff I t p.1 p.2 0) ^ 2 + (sbNoiseCoeff I t p.1 p.2 1) ^ 2) +
          (|sbNoiseCoeff I t p.1 p.2 0| + |sbNoiseCoeff I t p.1 p.2 1|) ^ 4) := fun p ↦ by
    let A := (1 - η₀) * sbErr I t p.1
    let c₀ := sbNoiseCoeff I t p.1 p.2 0
    let c₁ := sbNoiseCoeff I t p.1 p.2 1
    let D : FedDROBatchGSpace 2 1 Bool → ℝ := fun ζ ↦
      c₀ * radSign (ζ 0 0) + c₁ * radSign (ζ 1 0)
    have hpt : (fun ζ : FedDROBatchGSpace 2 1 Bool ↦ (sbErr I (t + 1) (p.1, (p.2, ζ))) ^ 4) =
        fun ζ ↦ A ^ 4 + (4 * A ^ 3 * c₀ * radSign (ζ 0 0) + 4 * A ^ 3 * c₁ * radSign (ζ 1 0)) +
          6 * A ^ 2 * D ζ ^ 2 + 4 * A * D ζ ^ 3 + D ζ ^ 4 := by
      ext ζ; rw [sbErr_succ_eq]; dsimp [A, c₀, c₁, D, η₀]; ring
    rw [hpt, integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite,
      integral_add (integrable_const _) Integrable.of_finite,
      integral_const, probReal_univ, one_smul, integral_bg2_lin_zero, add_zero,
      integral_const_mul, integral_bg2_lin_sq, integral_const_mul, integral_bg2_lin_cube_zero,
      mul_zero, add_zero]
    have hD4 : (∫ ζ : FedDROBatchGSpace 2 1 Bool, D ζ ^ 4 ∂μBG) ≤ (|c₀| + |c₁|) ^ 4 := by
      refine (integral_mono_of_nonneg (ae_of_all _ fun ζ ↦ by positivity) (integrable_const _)
        (ae_of_all _ fun ζ ↦ ?_)).trans_eq (by rw [integral_const, probReal_univ, one_smul])
      have hD_abs : |D ζ| ≤ |c₀| + |c₁| := by
        calc |D ζ| ≤ |c₀ * radSign (ζ 0 0)| + |c₁ * radSign (ζ 1 0)| := abs_add_le _ _
          _ = |c₀| + |c₁| := by rw [abs_mul, abs_radSign, mul_one, abs_mul, abs_radSign, mul_one]
      calc D ζ ^ 4 = |D ζ| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
        _ ≤ (|c₀| + |c₁|) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hD_abs 4
    have hA_eq : A ^ 4 + 6 * A ^ 2 * (c₀ ^ 2 + c₁ ^ 2) =
        (1 - η₀) ^ 4 * (sbErr I t p.1) ^ 4 +
          6 * (1 - η₀) ^ 2 * (sbErr I t p.1) ^ 2 * (c₀ ^ 2 + c₁ ^ 2) := by
      dsimp [A]; ring
    linarith
  refine (integral_mono_ae Integrable.of_finite Integrable.of_finite
    (ae_of_all _ hinner)).trans_eq ?_
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_fun_fst (fun ω ↦ (sbErr I t ω) ^ 4), probReal_univ, one_smul]

private lemma one_sub_pow_le_one_sub_half_mul {x : ℝ} (hx0 : 0 ≤ x) :
    ∀ n : ℕ, (n : ℝ) * x ≤ 1 → (1 - x) ^ n ≤ 1 - (n : ℝ) * x / 2
  | 0, _ => by simp
  | n + 1, hnx => by
      have hnx' : (n : ℝ) * x ≤ 1 := by
        have : (n : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
        nlinarith
      have h1x : 0 ≤ 1 - x := by
        have hle1 : x ≤ (n + 1 : ℕ) * x := by
          have : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
          nlinarith
        linarith
      have ih := one_sub_pow_le_one_sub_half_mul hx0 n hnx'
      calc (1 - x) ^ (n + 1) = (1 - x) ^ n * (1 - x) := pow_succ _ _
        _ ≤ (1 - (n : ℝ) * x / 2) * (1 - x) := mul_le_mul_of_nonneg_right ih h1x
        _ = 1 - ((n + 1 : ℕ) : ℝ) * x / 2 - x * (1 - (n : ℝ) * x) / 2 := by
            push_cast; ring
        _ ≤ 1 - ((n + 1 : ℕ) : ℝ) * x / 2 := by
            have : 0 ≤ x * (1 - (n : ℝ) * x) / 2 := by nlinarith
            linarith

/-- Bernoulli inequality $1 - n x \le (1 - x)^n$ for $x \in [0, 1]$. -/
theorem one_sub_mul_le_one_sub_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * x ≤ (1 - x) ^ n
  | 0 => by simp
  | n + 1 => by
      have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
      have ih := one_sub_mul_le_one_sub_pow hx0 hx1 n
      calc 1 - ((n + 1 : ℕ) : ℝ) * x ≤ 1 - ((n + 1 : ℕ) : ℝ) * x + (n : ℝ) * x ^ 2 := by
            linarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)]
        _ = (1 - (n : ℝ) * x) * (1 - x) := by push_cast; ring
        _ ≤ (1 - x) ^ n * (1 - x) := mul_le_mul_of_nonneg_right ih h1x
        _ = (1 - x) ^ (n + 1) := (pow_succ _ _).symm

private lemma sbErr_sq_step_le {I : ℕ} (hI : 2 ≤ I) (t : ℕ) :
    (∫ ω' : FedDROHistSpace 2 1 1 Unit Bool (t + 1), (sbErr I (t + 1) ω') ^ 2
      ∂sbHist_ (t + 1)) ≤
      (1 - 1 / (2 * (I : ℝ) ^ 2)) *
        (∫ ω : FedDROHistSpace 2 1 1 Unit Bool t, (sbErr I t ω) ^ 2 ∂sbHist_ t) +
      (if (t + 1) % I = 0 then 1 / (I : ℝ) ^ 2 else 1 / (I : ℝ) ^ 4) := by
  have hIpos : 0 < I := lt_of_lt_of_le (by decide) hI
  have hIreal : (0 : ℝ) < I := Nat.cast_pos.mpr hIpos
  have hI1 : (1 : ℝ) ≤ I := by exact_mod_cast le_trans (by decide) hI
  let η₀ : ℝ := 1 / (2 * (I : ℝ) ^ 2)
  have h1m_nn : 0 ≤ 1 - η₀ := by
    dsimp [η₀]; rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
  have h1m_le : 1 - η₀ ≤ 1 := by dsimp [η₀]; linarith [show 0 ≤ η₀ by positivity]
  have hsq_le : (1 - η₀) ^ 2 ≤ 1 - η₀ := by nlinarith
  have hInt_nn : 0 ≤ ∫ ω : FedDROHistSpace 2 1 1 Unit Bool t, (sbErr I t ω) ^ 2 ∂sbHist_ t :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hnoise_bd : ∀ p : FedDROHistSpace 2 1 1 Unit Bool t ×
      (FedDROBatchHSpace 2 1 Unit × FedDROBatchGSpace 2 1 Bool),
      (sbNoiseCoeff I t p.1 p.2 0) ^ 2 + (sbNoiseCoeff I t p.1 p.2 1) ^ 2 ≤
        if (t + 1) % I = 0 then 1 / (I : ℝ) ^ 2 else 1 / (I : ℝ) ^ 4 := fun p ↦ by
    have h0 := abs_sbNoiseCoeff_le hI t p.1 p.2 0
    have h1 := abs_sbNoiseCoeff_le hI t p.1 p.2 1
    split_ifs with hsync
    · simp only [hsync, ↓reduceIte] at h0 h1
      have hs0 : (sbNoiseCoeff I t p.1 p.2 0) ^ 2 ≤ (9 / (16 * (I : ℝ))) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
      have hs1 : (sbNoiseCoeff I t p.1 p.2 1) ^ 2 ≤ (9 / (16 * (I : ℝ))) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      calc (sbNoiseCoeff I t p.1 p.2 0) ^ 2 + (sbNoiseCoeff I t p.1 p.2 1) ^ 2
          ≤ (9 / (16 * (I : ℝ))) ^ 2 + (9 / (16 * (I : ℝ))) ^ 2 := add_le_add hs0 hs1
        _ = (81 / 128 : ℝ) / (I : ℝ) ^ 2 := by ring
        _ ≤ 1 / (I : ℝ) ^ 2 := by gcongr; norm_num
    · simp only [hsync, ↓reduceIte] at h0 h1
      have hs0 : (sbNoiseCoeff I t p.1 p.2 0) ^ 2 ≤ (9 / (16 * (I : ℝ) ^ 2)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
      have hs1 : (sbNoiseCoeff I t p.1 p.2 1) ^ 2 ≤ (9 / (16 * (I : ℝ) ^ 2)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      calc (sbNoiseCoeff I t p.1 p.2 0) ^ 2 + (sbNoiseCoeff I t p.1 p.2 1) ^ 2
          ≤ (9 / (16 * (I : ℝ) ^ 2)) ^ 2 + (9 / (16 * (I : ℝ) ^ 2)) ^ 2 := add_le_add hs0 hs1
        _ = (81 / 128 : ℝ) / (I : ℝ) ^ 4 := by ring
        _ ≤ 1 / (I : ℝ) ^ 4 := by gcongr; norm_num
  have hnoise_int : (∫ p : FedDROHistSpace 2 1 1 Unit Bool t ×
      (FedDROBatchHSpace 2 1 Unit × FedDROBatchGSpace 2 1 Bool),
      (sbNoiseCoeff I t p.1 p.2 0) ^ 2 + (sbNoiseCoeff I t p.1 p.2 1) ^ 2
      ∂((sbHist_ t).prod ((fedDROBatchHMeasure 1 sbMuH).prod (fedDROBatchGMeasure 1 sbMuG)))) ≤
      if (t + 1) % I = 0 then 1 / (I : ℝ) ^ 2 else 1 / (I : ℝ) ^ 4 := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity) (integrable_const _)
      (ae_of_all _ hnoise_bd)).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  have heq := sbErr_sq_succ_eq I t
  have hmul : (1 - η₀) ^ 2 * (∫ ω, (sbErr I t ω) ^ 2 ∂sbHist_ t) ≤
      (1 - η₀) * (∫ ω, (sbErr I t ω) ^ 2 ∂sbHist_ t) :=
    mul_le_mul_of_nonneg_right hsq_le hInt_nn
  dsimp [η₀] at hmul; linarith

private lemma sbErr_sq_block_le {I : ℕ} (hI : 2 ≤ I) (s : ℕ) :
    (∫ ω : FedDROHistSpace 2 1 1 Unit Bool (s * I), (sbErr I (s * I) ω) ^ 2
      ∂sbHist_ (s * I)) ≤ 8 / (I : ℝ) := by
  have hIpos : 0 < I := lt_of_lt_of_le (by decide) hI
  have hIreal : (0 : ℝ) < I := Nat.cast_pos.mpr hIpos
  have hI1 : (1 : ℝ) ≤ I := by exact_mod_cast le_trans (by decide) hI
  let η₀ : ℝ := 1 / (2 * (I : ℝ) ^ 2)
  have hη_nn : 0 ≤ η₀ := by positivity
  have h1m_nn : 0 ≤ 1 - η₀ := by
    dsimp [η₀]; rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
  have h1m_le : 1 - η₀ ≤ 1 := by linarith
  induction s with
  | zero =>
    have hz : ∀ k : ℕ, k = 0 →
        (∫ ω : FedDROHistSpace 2 1 1 Unit Bool k, (sbErr I k ω) ^ 2 ∂sbHist_ k) ≤ 8 / (I : ℝ) := by
      rintro _ rfl
      simp only [fedDROHistMeasure_zero, sbErr_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, integral_zero]
      positivity
    exact hz (0 * I) (Nat.zero_mul I)
  | succ s ih =>
    have hind : ∀ r : ℕ, r < I →
        (∫ ω : FedDROHistSpace 2 1 1 Unit Bool (s * I + r), (sbErr I (s * I + r) ω) ^ 2
          ∂sbHist_ (s * I + r)) ≤
          (1 - η₀) ^ r * (∫ ω : FedDROHistSpace 2 1 1 Unit Bool (s * I), (sbErr I (s * I) ω) ^ 2
            ∂sbHist_ (s * I)) + (r : ℝ) / (I : ℝ) ^ 4 := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ihr =>
        have hr_lt : r < I := Nat.lt_of_succ_lt hr
        have hstep := sbErr_sq_step_le hI (s * I + r)
        have hnsync : (s * I + r + 1) % I ≠ 0 := by
          rw [add_assoc, show s * I + (r + 1) = I * s + (r + 1) by ring, Nat.mul_add_mod,
            Nat.mod_eq_of_lt hr]
          omega
        simp only [hnsync, ↓reduceIte] at hstep
        have h1 := ihr hr_lt
        have h2 : (1 - η₀) * (∫ ω, (sbErr I (s * I + r) ω) ^ 2 ∂sbHist_ (s * I + r)) ≤
            (1 - η₀) * ((1 - η₀) ^ r * (∫ ω, (sbErr I (s * I) ω) ^ 2 ∂sbHist_ (s * I)) +
              (r : ℝ) / (I : ℝ) ^ 4) := mul_le_mul_of_nonneg_left h1 h1m_nn
        have h3 : (1 - η₀) * ((r : ℝ) / (I : ℝ) ^ 4) ≤ (r : ℝ) / (I : ℝ) ^ 4 :=
          mul_le_of_le_one_left (by positivity) h1m_le
        calc (∫ ω, (sbErr I (s * I + (r + 1)) ω) ^ 2 ∂sbHist_ (s * I + (r + 1)))
            ≤ (1 - η₀) * (∫ ω, (sbErr I (s * I + r) ω) ^ 2 ∂sbHist_ (s * I + r)) +
                1 / (I : ℝ) ^ 4 := hstep
          _ ≤ (1 - η₀) ^ (r + 1) * (∫ ω, (sbErr I (s * I) ω) ^ 2 ∂sbHist_ (s * I)) +
                (1 - η₀) * ((r : ℝ) / (I : ℝ) ^ 4) + 1 / (I : ℝ) ^ 4 := by
              rw [pow_succ' (1 - η₀) r]; linarith
          _ ≤ (1 - η₀) ^ (r + 1) * (∫ ω, (sbErr I (s * I) ω) ^ 2 ∂sbHist_ (s * I)) +
                ((r + 1 : ℕ) : ℝ) / (I : ℝ) ^ 4 := by
              push_cast; rw [add_div]; linarith
    have hlast := sbErr_sq_step_le hI (s * I + (I - 1))
    have hidx : s * I + (I - 1) + 1 = (s + 1) * I := by
      have : 1 ≤ I := hIpos
      calc s * I + (I - 1) + 1 = s * I + I := by omega
        _ = (s + 1) * I := by ring
    have hsync : (s * I + (I - 1) + 1) % I = 0 := by
      rw [hidx]; exact Nat.mul_mod_left (s + 1) I
    simp only [hsync, ↓reduceIte] at hlast
    rw [hidx] at hlast
    have hprev := hind (I - 1) (Nat.pred_lt hIpos.ne')
    have h1m_pow : (1 - η₀) ^ I ≤ 1 - 1 / (4 * (I : ℝ)) := by
      have hIη : (I : ℝ) * η₀ ≤ 1 := by
        dsimp [η₀]
        rw [show (I : ℝ) * (1 / (2 * (I : ℝ) ^ 2)) = 1 / (2 * (I : ℝ)) by
            field_simp [hIreal.ne'], div_le_one (by positivity)]
        linarith
      refine (one_sub_pow_le_one_sub_half_mul hη_nn I hIη).trans_eq ?_
      dsimp [η₀]; field_simp [hIreal.ne']; ring
    have hpow_I : (1 - η₀) * (1 - η₀) ^ (I - 1) = (1 - η₀) ^ I := by
      rw [← pow_succ', Nat.sub_add_cancel hIpos]
    have hInt_nn : 0 ≤ ∫ ω, (sbErr I (s * I) ω) ^ 2 ∂sbHist_ (s * I) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hA : (1 - η₀) ^ I * (∫ ω, (sbErr I (s * I) ω) ^ 2 ∂sbHist_ (s * I)) ≤
        (1 - 1 / (4 * (I : ℝ))) * (8 / (I : ℝ)) :=
      mul_le_mul h1m_pow ih hInt_nn (by
        have : 1 / (4 * (I : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith)
    have hB : (1 - η₀) * (((I - 1 : ℕ) : ℝ) / (I : ℝ) ^ 4) ≤ 1 / (I : ℝ) ^ 3 := by
      calc (1 - η₀) * (((I - 1 : ℕ) : ℝ) / (I : ℝ) ^ 4)
          ≤ 1 * (((I - 1 : ℕ) : ℝ) / (I : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_right h1m_le (by positivity)
        _ ≤ (I : ℝ) / (I : ℝ) ^ 4 := by
            rw [one_mul]; gcongr; exact_mod_cast Nat.sub_le I 1
        _ = 1 / (I : ℝ) ^ 3 := by field_simp [hIreal.ne']
    have hC : 1 / (I : ℝ) ^ 3 ≤ 1 / (I : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by norm_num)
    calc (∫ ω, (sbErr I ((s + 1) * I) ω) ^ 2 ∂sbHist_ ((s + 1) * I))
        ≤ (1 - η₀) * (∫ ω, (sbErr I (s * I + (I - 1)) ω) ^ 2 ∂sbHist_ (s * I + (I - 1))) +
            1 / (I : ℝ) ^ 2 := hlast
      _ ≤ (1 - η₀) * ((1 - η₀) ^ (I - 1) *
              (∫ ω, (sbErr I (s * I) ω) ^ 2 ∂sbHist_ (s * I)) +
            ((I - 1 : ℕ) : ℝ) / (I : ℝ) ^ 4) + 1 / (I : ℝ) ^ 2 := by
          linarith [mul_le_mul_of_nonneg_left hprev h1m_nn]
      _ = (1 - η₀) ^ I * (∫ ω, (sbErr I (s * I) ω) ^ 2 ∂sbHist_ (s * I)) +
            (1 - η₀) * (((I - 1 : ℕ) : ℝ) / (I : ℝ) ^ 4) + 1 / (I : ℝ) ^ 2 := by
          rw [mul_add, ← mul_assoc, hpow_I]
      _ ≤ (1 - 1 / (4 * (I : ℝ))) * (8 / (I : ℝ)) + 1 / (I : ℝ) ^ 3 + 1 / (I : ℝ) ^ 2 := by
          linarith
      _ = 8 / (I : ℝ) - (1 / (I : ℝ) ^ 2 - 1 / (I : ℝ) ^ 3) := by
          field_simp [hIreal.ne']; ring
      _ ≤ 8 / (I : ℝ) := by linarith

private lemma sbErr_sq_le_nine_div {I : ℕ} (hI : 2 ≤ I) (t : ℕ) :
    (∫ ω : FedDROHistSpace 2 1 1 Unit Bool t, (sbErr I t ω) ^ 2 ∂sbHist_ t) ≤ 9 / (I : ℝ) := by
  have hIpos : 0 < I := lt_of_lt_of_le (by decide) hI
  have hIreal : (0 : ℝ) < I := Nat.cast_pos.mpr hIpos
  have hI1 : (1 : ℝ) ≤ I := by exact_mod_cast le_trans (by decide) hI
  let η₀ : ℝ := 1 / (2 * (I : ℝ) ^ 2)
  have h1m_nn : 0 ≤ 1 - η₀ := by
    dsimp [η₀]; rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
  have h1m_le : 1 - η₀ ≤ 1 := by dsimp [η₀]; linarith [show 0 ≤ η₀ by positivity]
  let s := t / I
  let r := t % I
  have hdecomp : t = s * I + r := by rw [mul_comm, Nat.div_add_mod]
  have hr_lt : r < I := Nat.mod_lt t hIpos
  have hind : ∀ k ≤ r,
      (∫ ω : FedDROHistSpace 2 1 1 Unit Bool (s * I + k), (sbErr I (s * I + k) ω) ^ 2
        ∂sbHist_ (s * I + k)) ≤ 8 / (I : ℝ) + (k : ℝ) / (I : ℝ) ^ 4 := by
    intro k hk
    induction k with
    | zero => simpa using sbErr_sq_block_le hI s
    | succ k ihk =>
      have hk_lt : k + 1 < I := lt_of_le_of_lt hk hr_lt
      have hstep := sbErr_sq_step_le hI (s * I + k)
      have hnsync : (s * I + k + 1) % I ≠ 0 := by
        rw [add_assoc, show s * I + (k + 1) = I * s + (k + 1) by ring, Nat.mul_add_mod,
          Nat.mod_eq_of_lt hk_lt]
        omega
      simp only [hnsync, ↓reduceIte] at hstep
      have hprev := ihk (Nat.le_of_succ_le hk)
      have h1 : (1 - η₀) * (∫ ω, (sbErr I (s * I + k) ω) ^ 2 ∂sbHist_ (s * I + k)) ≤
          1 * (8 / (I : ℝ) + (k : ℝ) / (I : ℝ) ^ 4) :=
        mul_le_mul h1m_le hprev (integral_nonneg fun _ ↦ sq_nonneg _) zero_le_one
      have hstep' : (∫ ω', (sbErr I (s * I + (k + 1)) ω') ^ 2 ∂sbHist_ (s * I + (k + 1))) ≤
          (1 - η₀) * (∫ ω, (sbErr I (s * I + k) ω) ^ 2 ∂sbHist_ (s * I + k)) + 1 / (I : ℝ) ^ 4 :=
        hstep
      rw [Nat.cast_add, Nat.cast_one, add_div]
      linarith
  have hr_bd : ((r : ℝ) / (I : ℝ) ^ 4) ≤ 1 / (I : ℝ) := by
    have hr1 : (r : ℝ) ≤ I := by exact_mod_cast hr_lt.le
    calc (r : ℝ) / (I : ℝ) ^ 4 ≤ (I : ℝ) / (I : ℝ) ^ 4 := by gcongr
      _ = 1 / (I : ℝ) ^ 3 := by field_simp [hIreal.ne']
      _ ≤ 1 / (I : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hIreal]
          simpa using mul_le_mul_of_nonneg_left (le_self_pow₀ hI1 (by decide)) zero_le_one
  have h9 : 8 / (I : ℝ) + 1 / (I : ℝ) = 9 / (I : ℝ) := by ring
  have hfin := hind r le_rfl
  have hmain : (∫ ω : FedDROHistSpace 2 1 1 Unit Bool (s * I + r), (sbErr I (s * I + r) ω) ^ 2
      ∂sbHist_ (s * I + r)) ≤ 9 / (I : ℝ) := by linarith
  have hfin_eq : ∀ u, u = s * I + r →
      (∫ ω : FedDROHistSpace 2 1 1 Unit Bool u, (sbErr I u ω) ^ 2 ∂sbHist_ u) ≤ 9 / (I : ℝ) := by
    rintro _ rfl; exact hmain
  exact hfin_eq t hdecomp

private lemma card_sync_range_mul (I q : ℕ) (hI : 0 < I) :
    ((Finset.range (q * I)).filter fun t ↦ (t + 1) % I = 0).card = q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Finset.range ((q + 1) * I) =
        Finset.range (q * I) ∪ Finset.Ico (q * I) ((q + 1) * I) := by
      ext t; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      have : q * I ≤ (q + 1) * I := Nat.mul_le_mul_right I (Nat.le_succ q)
      omega
    have hdisj : Disjoint (Finset.range (q * I)) (Finset.Ico (q * I) ((q + 1) * I)) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2; simp only [Finset.mem_range, Finset.mem_Ico] at ht1 ht2; omega
    have hIco : (Finset.Ico (q * I) ((q + 1) * I)).filter (fun t ↦ (t + 1) % I = 0) =
        {q * I + I - 1} := by
      ext t; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨ht1, ht2⟩, hmod⟩
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
        have hk1 : k * I = t + 1 := by linarith
        have hlo : q * I < k * I := by omega
        have hhi : k * I ≤ (q + 1) * I := by omega
        have hk_eq : k = q + 1 := by nlinarith
        rw [hk_eq, Nat.succ_mul] at hk1; omega
      · rintro rfl
        have h1 : 1 ≤ I := hI
        refine ⟨⟨by omega, by rw [Nat.succ_mul]; omega⟩, ?_⟩
        rw [show q * I + I - 1 + 1 = (q + 1) * I by rw [Nat.succ_mul]; omega]
        exact Nat.mul_mod_left (q + 1) I
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ih, hIco, Finset.card_singleton]

/-- Fourth-moment average tracking-error upper bound over $T + M = 8 I^4 + I^2$ steps. -/
theorem sbErr_avg_fourth_ext_le {I : ℕ} (hI : 2 ≤ I) :
    let T : ℕ := 8 * I ^ 4
    let M : ℕ := I ^ 2
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range (T + M),
        ∫ ω : FedDROHistSpace 2 1 1 Unit Bool t, (sbErr I t ω) ^ 4 ∂sbHist_ t ≤
      256 / (I : ℝ) ^ 2 := by
  intro T M
  have hIpos : 0 < I := lt_of_lt_of_le (by decide) hI
  have hIreal : (0 : ℝ) < I := Nat.cast_pos.mpr hIpos
  have hI1 : (1 : ℝ) ≤ I := by exact_mod_cast le_trans (by decide) hI
  have hTpos : 0 < T := by positivity
  have hTreal : (0 : ℝ) < T := Nat.cast_pos.mpr hTpos
  let η₀ : ℝ := 1 / (2 * (I : ℝ) ^ 2)
  have hη_pos : 0 < η₀ := by positivity
  have h1m_nn : 0 ≤ 1 - η₀ := by
    dsimp [η₀]; rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
  have h1m_le : 1 - η₀ ≤ 1 := by linarith
  have hstep : ∀ t : ℕ,
      η₀ * (∫ ω, (sbErr I t ω) ^ 4 ∂sbHist_ t) ≤
        (∫ ω, (sbErr I t ω) ^ 4 ∂sbHist_ t) -
          (∫ ω', (sbErr I (t + 1) ω') ^ 4 ∂sbHist_ (t + 1)) +
        (if (t + 1) % I = 0 then 56 / (I : ℝ) ^ 3 else 56 / (I : ℝ) ^ 5) := fun t ↦ by
    have h4 := sbErr_fourth_succ_le I t
    have h4pow : (1 - η₀) ^ 4 ≤ 1 - η₀ := by
      calc (1 - η₀) ^ 4 ≤ (1 - η₀) ^ 1 := pow_le_pow_of_le_one h1m_nn h1m_le (by decide)
        _ = 1 - η₀ := pow_one _
    have hInt4_nn : 0 ≤ ∫ ω, (sbErr I t ω) ^ 4 ∂sbHist_ t :=
      integral_nonneg fun _ ↦ by positivity
    have hpow_mul : (1 - η₀) ^ 4 * (∫ ω, (sbErr I t ω) ^ 4 ∂sbHist_ t) ≤
        (1 - η₀) * (∫ ω, (sbErr I t ω) ^ 4 ∂sbHist_ t) :=
      mul_le_mul_of_nonneg_right h4pow hInt4_nn
    have hnoise_bd : (∫ p : FedDROHistSpace 2 1 1 Unit Bool t ×
        (FedDROBatchHSpace 2 1 Unit × FedDROBatchGSpace 2 1 Bool),
        6 * (1 - η₀) ^ 2 * (sbErr I t p.1) ^ 2 *
          ((sbNoiseCoeff I t p.1 p.2 0) ^ 2 + (sbNoiseCoeff I t p.1 p.2 1) ^ 2) +
        (|sbNoiseCoeff I t p.1 p.2 0| + |sbNoiseCoeff I t p.1 p.2 1|) ^ 4
        ∂((sbHist_ t).prod ((fedDROBatchHMeasure 1 sbMuH).prod (fedDROBatchGMeasure 1 sbMuG)))) ≤
        if (t + 1) % I = 0 then 56 / (I : ℝ) ^ 3 else 56 / (I : ℝ) ^ 5 := by
      have hsq_bd := sbErr_sq_le_nine_div hI t
      have h1m2 : (1 - η₀) ^ 2 ≤ 1 := by nlinarith
      have hpt : ∀ p : FedDROHistSpace 2 1 1 Unit Bool t ×
          (FedDROBatchHSpace 2 1 Unit × FedDROBatchGSpace 2 1 Bool),
          6 * (1 - η₀) ^ 2 * (sbErr I t p.1) ^ 2 *
            ((sbNoiseCoeff I t p.1 p.2 0) ^ 2 + (sbNoiseCoeff I t p.1 p.2 1) ^ 2) +
          (|sbNoiseCoeff I t p.1 p.2 0| + |sbNoiseCoeff I t p.1 p.2 1|) ^ 4 ≤
            6 * (sbErr I t p.1) ^ 2 *
              (if (t + 1) % I = 0 then 1 / (I : ℝ) ^ 2 else 1 / (I : ℝ) ^ 4) +
              (if (t + 1) % I = 0 then 2 / (I : ℝ) ^ 4 else 2 / (I : ℝ) ^ 8) := fun p ↦ by
        have h0 := abs_sbNoiseCoeff_le hI t p.1 p.2 0
        have h1 := abs_sbNoiseCoeff_le hI t p.1 p.2 1
        have he_nn : 0 ≤ (sbErr I t p.1) ^ 2 := sq_nonneg _
        split_ifs with hsync
        · simp only [hsync, ↓reduceIte] at h0 h1
          have hcsq : (sbNoiseCoeff I t p.1 p.2 0) ^ 2 + (sbNoiseCoeff I t p.1 p.2 1) ^ 2 ≤
              1 / (I : ℝ) ^ 2 := by
            have ha : (sbNoiseCoeff I t p.1 p.2 0) ^ 2 ≤ (9 / (16 * (I : ℝ))) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
            have hb : (sbNoiseCoeff I t p.1 p.2 1) ^ 2 ≤ (9 / (16 * (I : ℝ))) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
            calc (sbNoiseCoeff I t p.1 p.2 0) ^ 2 + (sbNoiseCoeff I t p.1 p.2 1) ^ 2
                ≤ (9 / (16 * (I : ℝ))) ^ 2 + (9 / (16 * (I : ℝ))) ^ 2 := add_le_add ha hb
              _ = (81 / 128 : ℝ) / (I : ℝ) ^ 2 := by ring
              _ ≤ 1 / (I : ℝ) ^ 2 := by gcongr; norm_num
          have hc4 : (|sbNoiseCoeff I t p.1 p.2 0| + |sbNoiseCoeff I t p.1 p.2 1|) ^ 4 ≤
              2 / (I : ℝ) ^ 4 := by
            calc (|sbNoiseCoeff I t p.1 p.2 0| + |sbNoiseCoeff I t p.1 p.2 1|) ^ 4
                ≤ (9 / (16 * (I : ℝ)) + 9 / (16 * (I : ℝ))) ^ 4 :=
                  pow_le_pow_left₀ (by positivity) (add_le_add h0 h1) 4
              _ = (6561 / 4096 : ℝ) / (I : ℝ) ^ 4 := by ring
              _ ≤ 2 / (I : ℝ) ^ 4 := by gcongr; norm_num
          have hmul1 : 6 * (1 - η₀) ^ 2 * (sbErr I t p.1) ^ 2 *
              ((sbNoiseCoeff I t p.1 p.2 0) ^ 2 + (sbNoiseCoeff I t p.1 p.2 1) ^ 2) ≤
              6 * 1 * (sbErr I t p.1) ^ 2 * (1 / (I : ℝ) ^ 2) := by
            gcongr
          linarith
        · simp only [hsync, ↓reduceIte] at h0 h1
          have hcsq : (sbNoiseCoeff I t p.1 p.2 0) ^ 2 + (sbNoiseCoeff I t p.1 p.2 1) ^ 2 ≤
              1 / (I : ℝ) ^ 4 := by
            have ha : (sbNoiseCoeff I t p.1 p.2 0) ^ 2 ≤ (9 / (16 * (I : ℝ) ^ 2)) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
            have hb : (sbNoiseCoeff I t p.1 p.2 1) ^ 2 ≤ (9 / (16 * (I : ℝ) ^ 2)) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
            calc (sbNoiseCoeff I t p.1 p.2 0) ^ 2 + (sbNoiseCoeff I t p.1 p.2 1) ^ 2
                ≤ (9 / (16 * (I : ℝ) ^ 2)) ^ 2 + (9 / (16 * (I : ℝ) ^ 2)) ^ 2 := add_le_add ha hb
              _ = (81 / 128 : ℝ) / (I : ℝ) ^ 4 := by ring
              _ ≤ 1 / (I : ℝ) ^ 4 := by gcongr; norm_num
          have hc4 : (|sbNoiseCoeff I t p.1 p.2 0| + |sbNoiseCoeff I t p.1 p.2 1|) ^ 4 ≤
              2 / (I : ℝ) ^ 8 := by
            calc (|sbNoiseCoeff I t p.1 p.2 0| + |sbNoiseCoeff I t p.1 p.2 1|) ^ 4
                ≤ (9 / (16 * (I : ℝ) ^ 2) + 9 / (16 * (I : ℝ) ^ 2)) ^ 4 :=
                  pow_le_pow_left₀ (by positivity) (add_le_add h0 h1) 4
              _ = (6561 / 4096 : ℝ) / (I : ℝ) ^ 8 := by ring
              _ ≤ 2 / (I : ℝ) ^ 8 := by gcongr; norm_num
          have hmul1 : 6 * (1 - η₀) ^ 2 * (sbErr I t p.1) ^ 2 *
              ((sbNoiseCoeff I t p.1 p.2 0) ^ 2 + (sbNoiseCoeff I t p.1 p.2 1) ^ 2) ≤
              6 * 1 * (sbErr I t p.1) ^ 2 * (1 / (I : ℝ) ^ 4) := by
            gcongr
          linarith
      refine (integral_mono_ae Integrable.of_finite Integrable.of_finite
        (ae_of_all _ hpt)).trans ?_
      rw [integral_add Integrable.of_finite (integrable_const _),
        integral_const, probReal_univ, one_smul,
        show (fun p : FedDROHistSpace 2 1 1 Unit Bool t ×
            (FedDROBatchHSpace 2 1 Unit × FedDROBatchGSpace 2 1 Bool) ↦
            6 * (sbErr I t p.1) ^ 2 *
              (if (t + 1) % I = 0 then 1 / (I : ℝ) ^ 2 else 1 / (I : ℝ) ^ 4)) =
          fun p ↦ (6 * (if (t + 1) % I = 0 then 1 / (I : ℝ) ^ 2 else 1 / (I : ℝ) ^ 4)) *
            (sbErr I t p.1) ^ 2 from funext fun p ↦ by ring,
        integral_const_mul, integral_fun_fst (fun ω ↦ (sbErr I t ω) ^ 2), probReal_univ, one_smul]
      split_ifs with hsync
      · have h1 : 6 * (1 / (I : ℝ) ^ 2) * (∫ ω, (sbErr I t ω) ^ 2 ∂sbHist_ t) ≤
            6 * (1 / (I : ℝ) ^ 2) * (9 / (I : ℝ)) := by gcongr
        have h54 : 6 * (1 / (I : ℝ) ^ 2) * (9 / (I : ℝ)) = 54 / (I : ℝ) ^ 3 := by ring
        have h56 : (54 : ℝ) / (I : ℝ) ^ 3 + 2 / (I : ℝ) ^ 3 = 56 / (I : ℝ) ^ 3 := by ring
        have h2 : 2 / (I : ℝ) ^ 4 ≤ 2 / (I : ℝ) ^ 3 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hI1 (by decide)) (by norm_num)
        linarith
      · have h1 : 6 * (1 / (I : ℝ) ^ 4) * (∫ ω, (sbErr I t ω) ^ 2 ∂sbHist_ t) ≤
            6 * (1 / (I : ℝ) ^ 4) * (9 / (I : ℝ)) := by gcongr
        have h54 : 6 * (1 / (I : ℝ) ^ 4) * (9 / (I : ℝ)) = 54 / (I : ℝ) ^ 5 := by ring
        have h56 : (54 : ℝ) / (I : ℝ) ^ 5 + 2 / (I : ℝ) ^ 5 = 56 / (I : ℝ) ^ 5 := by ring
        have h2 : 2 / (I : ℝ) ^ 8 ≤ 2 / (I : ℝ) ^ 5 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hI1 (by decide)) (by norm_num)
        linarith
    dsimp [η₀] at h4pow hpow_mul hnoise_bd
    linarith
  let N := T + M
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range N) ↦ hstep t
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub'
      (fun t ↦ ∫ ω, (sbErr I t ω) ^ 4 ∂sbHist_ t) N] at hsum
  have h0_eq : (∫ ω : FedDROHistSpace 2 1 1 Unit Bool 0, (sbErr I 0 ω) ^ 4 ∂sbHist_ 0) = 0 := by
    simp
  have hN_nn : 0 ≤ ∫ ω : FedDROHistSpace 2 1 1 Unit Bool N, (sbErr I N ω) ^ 4 ∂sbHist_ N :=
    integral_nonneg fun _ ↦ by positivity
  have hsum_ite : (∑ t ∈ Finset.range N,
      if (t + 1) % I = 0 then (56 : ℝ) / (I : ℝ) ^ 3 else 56 / (I : ℝ) ^ 5) ≤
      1008 := by
    have hpt_ite : ∀ t : ℕ,
        (if (t + 1) % I = 0 then (56 : ℝ) / (I : ℝ) ^ 3 else 56 / (I : ℝ) ^ 5) ≤
          (if (t + 1) % I = 0 then (56 : ℝ) / (I : ℝ) ^ 3 else 0) + 56 / (I : ℝ) ^ 5 := fun t ↦ by
      have hnn : (0 : ℝ) ≤ 56 / (I : ℝ) ^ 5 := by positivity
      split_ifs <;> linarith
    refine (Finset.sum_le_sum fun t _ ↦ hpt_ite t).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite]
    simp only [Finset.sum_const, Finset.card_range, smul_zero, add_zero, nsmul_eq_mul]
    have hN_mul : N = (8 * I ^ 3 + I) * I := by dsimp [N, T, M]; ring
    have hcard : ((Finset.range N).filter fun t ↦ (t + 1) % I = 0).card = 8 * I ^ 3 + I := by
      rw [hN_mul]; exact card_sync_range_mul I (8 * I ^ 3 + I) hIpos
    rw [hcard]
    have hI_le3 : (I : ℝ) ≤ (I : ℝ) ^ 3 := le_self_pow₀ hI1 (by decide)
    have hI2_le4 : (I : ℝ) ^ 2 ≤ (I : ℝ) ^ 4 := by
      have := pow_le_pow_right₀ hI1 (m := 2) (n := 4) (by decide); simpa using this
    have h1 : ((8 * I ^ 3 + I : ℕ) : ℝ) * (56 / (I : ℝ) ^ 3) ≤ 504 := by
      push_cast
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith
    have h2 : (N : ℝ) * (56 / (I : ℝ) ^ 5) ≤ 504 := by
      have hNI : (N : ℝ) = 8 * (I : ℝ) ^ 4 + (I : ℝ) ^ 2 := by dsimp [N, T, M]; push_cast; ring
      rw [hNI, mul_div_assoc', div_le_iff₀ (by positivity)]
      have hI4_le5 : (I : ℝ) ^ 4 ≤ (I : ℝ) ^ 5 := by
        have := pow_le_pow_right₀ hI1 (m := 4) (n := 5) (by decide); simpa using this
      nlinarith
    linarith
  have hη_sum : η₀ * ∑ t ∈ Finset.range N, ∫ ω, (sbErr I t ω) ^ 4 ∂sbHist_ t ≤ 1008 := by
    linarith
  have hdiv : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range N, ∫ ω, (sbErr I t ω) ^ 4 ∂sbHist_ t ≤
      (1008 : ℝ) / ((T : ℝ) * η₀) := by
    rw [le_div_iff₀ (mul_pos hTreal hη_pos)]
    calc ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range N, ∫ ω, (sbErr I t ω) ^ 4 ∂sbHist_ t) *
            ((T : ℝ) * η₀)
        = η₀ * ∑ t ∈ Finset.range N, ∫ ω, (sbErr I t ω) ^ 4 ∂sbHist_ t := by
            field_simp [hTreal.ne']
      _ ≤ 1008 := hη_sum
  refine hdiv.trans ?_
  have hEq : (1008 : ℝ) / ((T : ℝ) * η₀) = 252 / (I : ℝ) ^ 2 := by
    dsimp [T, η₀]; push_cast; field_simp [hIreal.ne']; ring
  rw [hEq]; gcongr; norm_num

/-- Tracking-error energy lower bound $\mathrm{avgESq} \ge (4096 I)^{-1}$ when gradient is small. -/
theorem sbErr_avg_sq_lb {I : ℕ} (hI : 100 ≤ I) :
    let T : ℕ := 8 * I ^ 4
    let avgGrad := (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω,
      ‖gradient (fedCompositeObj syncBlowupH syncBlowupF syncBlowupG)
        (fedDROBarX (b_h := 1) (b_g := 1) syncBlowupF syncBlowupGradHStoch syncBlowupGStoch
          syncBlowupAdjJacGStoch (fun _ ↦ 1 / (2 * (I : ℝ) ^ 2))
          (fun _ ↦ 1 / (2 * (I : ℝ) ^ 2)) I 0 0 t ω)‖ ^ 2
      ∂sbHist_ t
    let avgESq := (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, (sbErr I t ω) ^ 2 ∂sbHist_ t
    avgGrad ≤ 1 / (2048 * (I : ℝ)) → 1 / (4096 * (I : ℝ)) ≤ avgESq := by
  intro T avgGrad avgESq hGrad
  have hI20 : 20 ≤ I := le_trans (by decide) hI
  have hI2 : 2 ≤ I := le_trans (by decide) hI
  have hIpos : 0 < I := lt_of_lt_of_le (by decide) hI
  have hIreal : (0 : ℝ) < I := Nat.cast_pos.mpr hIpos
  have hI100 : (100 : ℝ) ≤ I := by exact_mod_cast hI
  have hTpos : 0 < T := by positivity
  have hTreal : (0 : ℝ) < T := Nat.cast_pos.mpr hTpos
  let η₀ : ℝ := 1 / (2 * (I : ℝ) ^ 2)
  have hstep : ∀ t : ℕ,
      (∫ ω, (sbErr I t ω) ^ 2 ∂sbHist_ t) -
        (∫ ω', (sbErr I (t + 1) ω') ^ 2 ∂sbHist_ (t + 1)) +
      (∫ p : FedDROHistSpace 2 1 1 Unit Bool t ×
          (FedDROBatchHSpace 2 1 Unit × FedDROBatchGSpace 2 1 Bool),
        (sbNoiseCoeff I t p.1 p.2 0) ^ 2 + (sbNoiseCoeff I t p.1 p.2 1) ^ 2
        ∂((sbHist_ t).prod ((fedDROBatchHMeasure 1 sbMuH).prod (fedDROBatchGMeasure 1 sbMuG)))) ≤
      2 * η₀ * (∫ ω, (sbErr I t ω) ^ 2 ∂sbHist_ t) := fun t ↦ by
    have heq := sbErr_sq_succ_eq I t
    have h1m2 : 1 - 2 * η₀ ≤ (1 - η₀) ^ 2 := by nlinarith [sq_nonneg η₀]
    have hInt_nn : 0 ≤ ∫ ω, (sbErr I t ω) ^ 2 ∂sbHist_ t := integral_nonneg fun _ ↦ sq_nonneg _
    have hmul : (1 - 2 * η₀) * (∫ ω, (sbErr I t ω) ^ 2 ∂sbHist_ t) ≤
        (1 - η₀) ^ 2 * (∫ ω, (sbErr I t ω) ^ 2 ∂sbHist_ t) :=
      mul_le_mul_of_nonneg_right h1m2 hInt_nn
    dsimp [η₀] at heq hmul ⊢; linarith
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hstep t
  rw [Finset.sum_add_distrib, Finset.sum_range_sub'
      (fun t ↦ ∫ ω, (sbErr I t ω) ^ 2 ∂sbHist_ t) T, ← Finset.mul_sum] at hsum
  have h0_eq : (∫ ω : FedDROHistSpace 2 1 1 Unit Bool 0, (sbErr I 0 ω) ^ 2 ∂sbHist_ 0) = 0 := by
    simp
  have hT_bd : (∫ ω : FedDROHistSpace 2 1 1 Unit Bool T, (sbErr I T ω) ^ 2 ∂sbHist_ T) ≤
      8 / (I : ℝ) := by
    have hT_mul : T = (8 * I ^ 3) * I := by dsimp [T]; ring
    have hT_aux : ∀ k, k = (8 * I ^ 3) * I →
        (∫ ω : FedDROHistSpace 2 1 1 Unit Bool k, (sbErr I k ω) ^ 2 ∂sbHist_ k) ≤ 8 / (I : ℝ) := by
      rintro _ rfl; exact sbErr_sq_block_le hI2 (8 * I ^ 3)
    exact hT_aux T hT_mul
  have hnoise_pt : ∀ t : ℕ, (t + 1) % I = 0 →
      (1 / (2048 * (I : ℝ) ^ 2)) * (1 - 256 *
        (∫ ω, ‖gradient (fedCompositeObj syncBlowupH syncBlowupF syncBlowupG)
          (fedDROBarX (b_h := 1) (b_g := 1) syncBlowupF syncBlowupGradHStoch syncBlowupGStoch
            syncBlowupAdjJacGStoch (fun _ ↦ η₀) (fun _ ↦ η₀) I 0 0 t ω)‖ ^ 2 ∂sbHist_ t)) ≤
      ∫ p : FedDROHistSpace 2 1 1 Unit Bool t ×
          (FedDROBatchHSpace 2 1 Unit × FedDROBatchGSpace 2 1 Bool),
        (sbNoiseCoeff I t p.1 p.2 0) ^ 2 + (sbNoiseCoeff I t p.1 p.2 1) ^ 2
        ∂((sbHist_ t).prod ((fedDROBatchHMeasure 1 sbMuH).prod (fedDROBatchGMeasure 1 sbMuG))) := by
    intro t hsync
    have hpt : ∀ p : FedDROHistSpace 2 1 1 Unit Bool t ×
        (FedDROBatchHSpace 2 1 Unit × FedDROBatchGSpace 2 1 Bool),
        (1 / (2048 * (I : ℝ) ^ 2)) * (1 - 256 * ((1 / 8 : ℝ) * clamp1 (sbBarX I t p.1)) ^ 2) ≤
          (sbNoiseCoeff I t p.1 p.2 0) ^ 2 + (sbNoiseCoeff I t p.1 p.2 1) ^ 2 := fun p ↦ by
      by_cases hbx : |sbBarX I t p.1| < 1 / 2
      · have hc0 := sbNoiseCoeff_lb_at_sync hI20 t hsync p.1 p.2 hbx 0
        have hc1 := sbNoiseCoeff_lb_at_sync hI20 t hsync p.1 p.2 hbx 1
        have hs0 : 1 / (4096 * (I : ℝ) ^ 2) ≤ (sbNoiseCoeff I t p.1 p.2 0) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hc0 2
          rw [sq_abs] at this; linarith [show (1 / (64 * (I : ℝ))) ^ 2 = 1 / (4096 * (I : ℝ) ^ 2)
            by ring]
        have hs1 : 1 / (4096 * (I : ℝ) ^ 2) ≤ (sbNoiseCoeff I t p.1 p.2 1) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hc1 2
          rw [sq_abs] at this; linarith [show (1 / (64 * (I : ℝ))) ^ 2 = 1 / (4096 * (I : ℝ) ^ 2)
            by ring]
        have hpos_rhs : (1 / (2048 * (I : ℝ) ^ 2)) *
            (1 - 256 * ((1 / 8 : ℝ) * clamp1 (sbBarX I t p.1)) ^ 2) ≤ 1 / (2048 * (I : ℝ) ^ 2) := by
          refine mul_le_of_le_one_right (by positivity) ?_
          linarith [sq_nonneg ((1 / 8 : ℝ) * clamp1 (sbBarX I t p.1))]
        have h2048 : (1 : ℝ) / (2048 * (I : ℝ) ^ 2) =
            1 / (4096 * (I : ℝ) ^ 2) + 1 / (4096 * (I : ℝ) ^ 2) := by ring
        linarith
      · rw [not_lt] at hbx
        have hclamp : 1 / 2 ≤ |clamp1 (sbBarX I t p.1)| := by
          rw [clamp1_eq_ite]
          split_ifs <;> first | exact hbx | norm_num
        have hsq : 1 / 4 ≤ clamp1 (sbBarX I t p.1) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hclamp 2
          rw [sq_abs] at this; linarith
        have hnonpos : 1 - 256 * ((1 / 8 : ℝ) * clamp1 (sbBarX I t p.1)) ^ 2 ≤ 0 := by linarith
        have hle0 : (1 / (2048 * (I : ℝ) ^ 2)) *
            (1 - 256 * ((1 / 8 : ℝ) * clamp1 (sbBarX I t p.1)) ^ 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hnonpos
        exact hle0.trans (by positivity)
    refine le_trans ?_ (integral_mono_ae Integrable.of_finite Integrable.of_finite
      (ae_of_all _ hpt))
    rw [integral_const_mul, integral_sub (integrable_const _) Integrable.of_finite,
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_fun_fst (fun ω ↦ ((1 / 8 : ℝ) * clamp1 (sbBarX I t ω)) ^ 2),
      probReal_univ, one_smul]
    dsimp only [η₀]; simp_rw [sbGradPhi_norm_sq]; rfl
  have hnoise_sum : (1 / (2048 * (I : ℝ) ^ 2)) *
      (8 * (I : ℝ) ^ 3 - 256 * ∑ t ∈ Finset.range T,
        ∫ ω, ‖gradient (fedCompositeObj syncBlowupH syncBlowupF syncBlowupG)
          (fedDROBarX (b_h := 1) (b_g := 1) syncBlowupF syncBlowupGradHStoch syncBlowupGStoch
            syncBlowupAdjJacGStoch (fun _ ↦ η₀) (fun _ ↦ η₀) I 0 0 t ω)‖ ^ 2 ∂sbHist_ t) ≤
      ∑ t ∈ Finset.range T, ∫ p : FedDROHistSpace 2 1 1 Unit Bool t ×
          (FedDROBatchHSpace 2 1 Unit × FedDROBatchGSpace 2 1 Bool),
        (sbNoiseCoeff I t p.1 p.2 0) ^ 2 + (sbNoiseCoeff I t p.1 p.2 1) ^ 2
        ∂((sbHist_ t).prod ((fedDROBatchHMeasure 1 sbMuH).prod (fedDROBatchGMeasure 1 sbMuG))) := by
    let S_sync := (Finset.range T).filter fun t ↦ (t + 1) % I = 0
    have hT_mul : T = (8 * I ^ 3) * I := by dsimp [T]; ring
    have hcard : S_sync.card = 8 * I ^ 3 := by
      dsimp [S_sync]; rw [hT_mul]; exact card_sync_range_mul I (8 * I ^ 3) hIpos
    have hsync_le : (∑ t ∈ S_sync, (1 / (2048 * (I : ℝ) ^ 2)) * (1 - 256 *
        ∫ ω, ‖gradient (fedCompositeObj syncBlowupH syncBlowupF syncBlowupG)
          (fedDROBarX (b_h := 1) (b_g := 1) syncBlowupF syncBlowupGradHStoch syncBlowupGStoch
            syncBlowupAdjJacGStoch (fun _ ↦ η₀) (fun _ ↦ η₀) I 0 0 t ω)‖ ^ 2 ∂sbHist_ t)) ≤
        ∑ t ∈ Finset.range T, ∫ p : FedDROHistSpace 2 1 1 Unit Bool t ×
            (FedDROBatchHSpace 2 1 Unit × FedDROBatchGSpace 2 1 Bool),
          (sbNoiseCoeff I t p.1 p.2 0) ^ 2 + (sbNoiseCoeff I t p.1 p.2 1) ^ 2
          ∂((sbHist_ t).prod
            ((fedDROBatchHMeasure 1 sbMuH).prod (fedDROBatchGMeasure 1 sbMuG))) := by
      refine le_trans (Finset.sum_le_sum fun t ht ↦ hnoise_pt t (Finset.mem_filter.mp ht).2)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
          integral_nonneg fun _ ↦ by positivity)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul,
      mul_one, ← Finset.mul_sum] at hsync_le
    have hsub : ∑ t ∈ S_sync, ∫ ω, ‖gradient (fedCompositeObj syncBlowupH syncBlowupF syncBlowupG)
        (fedDROBarX (b_h := 1) (b_g := 1) syncBlowupF syncBlowupGradHStoch syncBlowupGStoch
          syncBlowupAdjJacGStoch (fun _ ↦ η₀) (fun _ ↦ η₀) I 0 0 t ω)‖ ^ 2 ∂sbHist_ t ≤
        ∑ t ∈ Finset.range T, ∫ ω, ‖gradient (fedCompositeObj syncBlowupH syncBlowupF syncBlowupG)
          (fedDROBarX (b_h := 1) (b_g := 1) syncBlowupF syncBlowupGradHStoch syncBlowupGStoch
            syncBlowupAdjJacGStoch (fun _ ↦ η₀) (fun _ ↦ η₀) I 0 0 t ω)‖ ^ 2 ∂sbHist_ t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
        integral_nonneg fun _ ↦ sq_nonneg _
    have hcast : ((8 * I ^ 3 : ℕ) : ℝ) = 8 * (I : ℝ) ^ 3 := by push_cast; ring
    rw [hcast] at hsync_le
    have hlin : (1 / (2048 * (I : ℝ) ^ 2)) * (8 * (I : ℝ) ^ 3 - 256 *
        ∑ t ∈ Finset.range T, ∫ ω, ‖gradient (fedCompositeObj syncBlowupH syncBlowupF syncBlowupG)
          (fedDROBarX (b_h := 1) (b_g := 1) syncBlowupF syncBlowupGradHStoch syncBlowupGStoch
            syncBlowupAdjJacGStoch (fun _ ↦ η₀) (fun _ ↦ η₀) I 0 0 t ω)‖ ^ 2 ∂sbHist_ t) ≤
        (1 / (2048 * (I : ℝ) ^ 2)) * (8 * (I : ℝ) ^ 3 - 256 *
          ∑ t ∈ S_sync, ∫ ω, ‖gradient (fedCompositeObj syncBlowupH syncBlowupF syncBlowupG)
            (fedDROBarX (b_h := 1) (b_g := 1) syncBlowupF syncBlowupGradHStoch syncBlowupGStoch
              syncBlowupAdjJacGStoch (fun _ ↦ η₀) (fun _ ↦ η₀) I 0 0 t ω)‖ ^ 2 ∂sbHist_ t) := by
      gcongr
    exact hlin.trans hsync_le
  have havgGrad_sum : ∑ t ∈ Finset.range T,
      ∫ ω, ‖gradient (fedCompositeObj syncBlowupH syncBlowupF syncBlowupG)
        (fedDROBarX (b_h := 1) (b_g := 1) syncBlowupF syncBlowupGradHStoch syncBlowupGStoch
          syncBlowupAdjJacGStoch (fun _ ↦ η₀) (fun _ ↦ η₀) I 0 0 t ω)‖ ^ 2 ∂sbHist_ t =
      (T : ℝ) * avgGrad := by
    dsimp [avgGrad, η₀]; field_simp [hTreal.ne']
  have h2η_sum : 2 * η₀ * ∑ t ∈ Finset.range T, ∫ ω, (sbErr I t ω) ^ 2 ∂sbHist_ t =
      (T : ℝ) / (I : ℝ) ^ 2 * avgESq := by
    dsimp [avgESq, η₀]; field_simp [hTreal.ne', hIreal.ne']
  dsimp [η₀] at h2η_sum hnoise_sum
  have hcomb : (1 / (2048 * (I : ℝ) ^ 2)) * (8 * (I : ℝ) ^ 3 - 256 * ((T : ℝ) * avgGrad)) -
      8 / (I : ℝ) ≤ (T : ℝ) / (I : ℝ) ^ 2 * avgESq := by
    rw [← havgGrad_sum, ← h2η_sum]; linarith
  have hdiv : avgESq ≥ 1 / (2048 * (I : ℝ)) - 1 / (I : ℝ) ^ 3 - (1 / 8 : ℝ) * avgGrad := by
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ (I : ℝ) ^ 2 / (T : ℝ))
    have hid1 : (I : ℝ) ^ 2 / (T : ℝ) * ((T : ℝ) / (I : ℝ) ^ 2 * avgESq) = avgESq := by
      field_simp [hTreal.ne', hIreal.ne']
    have hid2 : (I : ℝ) ^ 2 / (T : ℝ) * ((1 / (2048 * (I : ℝ) ^ 2)) *
        (8 * (I : ℝ) ^ 3 - 256 * ((T : ℝ) * avgGrad)) - 8 / (I : ℝ)) =
        1 / (2048 * (I : ℝ)) - 1 / (I : ℝ) ^ 3 - (1 / 8 : ℝ) * avgGrad := by
      dsimp [T]; push_cast; field_simp [hIreal.ne']; ring
    linarith
  have hI3_le : 1 / (I : ℝ) ^ 3 ≤ 1 / (8192 * (I : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hfrac : (1 : ℝ) / (4096 * (I : ℝ)) ≤
      1 / (2048 * (I : ℝ)) - 1 / (8192 * (I : ℝ)) - (1 / 8 : ℝ) * (1 / (2048 * (I : ℝ))) := by
    rw [show (1 : ℝ) / (2048 * (I : ℝ)) - 1 / (8192 * (I : ℝ)) -
          (1 / 8 : ℝ) * (1 / (2048 * (I : ℝ))) = 5 / (16384 * (I : ℝ)) by ring,
      show (1 : ℝ) / (4096 * (I : ℝ)) = 4 / (16384 * (I : ℝ)) by ring]
    gcongr; norm_num
  linarith


end SyncBlowupMoments

end Papers.arxiv_2311_12652
