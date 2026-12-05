module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhanshu Shekhar, Aaditya Ramdas, "On the
   near-optimality of betting confidence sets for bounded means", arXiv:2310.01547,
   https://arxiv.org/abs/2310.01547. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01547.NonasympCIUpper

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.Probability.Concentration.Hoeffding
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Deterministic Non-Asymptotic Betting CI Upper Bound (arXiv:2310.01547, §4.2, App. C.2)

Continuation of `Papers.arxiv_2310_01547.NonasympCIUpper`, proving:
- Local empirical information-projection concentration (`lemma:klinf-concentration`):
  `lemma_klinf_concentration_plus` and `lemma_klinf_concentration_minus`.
- Large-`n` conditions (`appendix:n-large-enough`): `BettingCILargeN`,
  `eventually_bettingCILargeN`, `exists_forall_bettingCILargeN`.
- Deterministic betting CI width envelope (`prop:betting-ci-width` Part 2,
  `eq:ci-deterministic-upper-bound`): `bDet`, `prop_betting_ci_width_deterministic`,
  `prop_betting_ci_width_deterministic_eventually`.
-/

public section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Finset Set

namespace Papers.arxiv_2310_01547

/-! ### 4. Concentration of Empirical Information Projection (`lemma:klinf-concentration`) -/

section KlinfConcentration

/-- Concentration deviation `d(n, α, β) = 6 √(2 log(3n^2/α) log(4/β)) / (n σ^2)`
(`lemma:klinf-concentration`, `newMain.tex:1139`). -/
noncomputable def klinfConcDev (n : ℕ) (α β σSq : ℝ) : ℝ :=
  6 * Real.sqrt (2 * Real.log (3 * (n : ℝ) ^ 2 / α) * Real.log (4 / β)) / (n * σSq)

lemma klinfConcDev_def (n : ℕ) (α β σSq : ℝ) :
    klinfConcDev n α β σSq =
      6 * Real.sqrt (2 * Real.log (3 * (n : ℝ) ^ 2 / α) * Real.log (4 / β)) / (n * σSq) := by rfl

lemma klinfConcDev_nonneg (n : ℕ) (α β : ℝ) {σSq : ℝ} (hσ : 0 ≤ σSq) :
    0 ≤ klinfConcDev n α β σSq := by
  rw [klinfConcDev_def]; positivity

private lemma klinf_concentration_algebra {n : ℕ} (hn : 2 ≤ n) {α β δ σSq Δ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 10)) (hσ : 0 < σSq) (hΔ : |Δ| ≤ coarseBandRadius n α)
    (habsorb : 32 * Real.sqrt 2 * Real.log (3 * (n : ℝ) ^ 2 / α) ≤
      3 * σSq ^ 2 * Real.sqrt ((n : ℝ) * Real.log (4 / β)))
    {lam : ℝ} (hlam : |lam| ≤ δ) (hlam_bd : |lam| ≤ |Δ| * (1 + δ) ^ 2 / (σSq + Δ ^ 2)) :
    |lam| * Real.sqrt (Real.log (4 / β) / (2 * n)) +
        lam ^ 2 / 2 * Real.sqrt (Real.log (4 / β) / (2 * n)) +
        2 * |lam| ^ 3 / (3 * (1 - δ)) ≤ klinfConcDev n α β σSq := by
  have hn_pos : (0 : ℝ) < n := by positivity
  set L₁ := Real.log (3 * (n : ℝ) ^ 2 / α)
  set L₂ := Real.log (4 / β)
  have hL₁ : 0 < L₁ := log_three_mul_sq_div_pos hn hα
  have hL₂ : 0 < L₂ := Real.log_pos (by rw [one_lt_div hβ.1]; linarith [hβ.2])
  have h1δ_le : (1 + δ) ^ 2 ≤ (121 : ℝ) / 100 := by nlinarith [hδ.1, hδ.2]
  have hlam_σ : |lam| ≤ (121 / 100 : ℝ) * coarseBandRadius n α / σSq := by
    calc |lam| ≤ |Δ| * (1 + δ) ^ 2 / (σSq + Δ ^ 2) := hlam_bd
      _ ≤ |Δ| * (1 + δ) ^ 2 / σSq :=
        div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg Δ) (sq_nonneg _)) hσ
          (le_add_of_nonneg_right (sq_nonneg Δ))
      _ ≤ coarseBandRadius n α * (121 / 100 : ℝ) / σSq :=
        div_le_div_of_nonneg_right
          (mul_le_mul hΔ h1δ_le (sq_nonneg _) (coarseBandRadius_nonneg n α)) hσ.le
      _ = (121 / 100 : ℝ) * coarseBandRadius n α / σSq := by ring
  have hprod_rt : Real.sqrt (2 * L₁ / n) * Real.sqrt (L₂ / (2 * n)) =
      Real.sqrt (L₁ * L₂) / n := by
    rw [← Real.sqrt_mul (by positivity),
      show (2 * L₁ / n) * (L₂ / (2 * n)) = (L₁ * L₂) / (n : ℝ) ^ 2 by field_simp [hn_pos.ne'],
      Real.sqrt_div (mul_nonneg hL₁.le hL₂.le), Real.sqrt_sq hn_pos.le]
  have hterm1 : |lam| * Real.sqrt (L₂ / (2 * n)) ≤
      (121 / 50 : ℝ) * Real.sqrt (L₁ * L₂) / (n * σSq) := by
    calc |lam| * Real.sqrt (L₂ / (2 * n))
        ≤ ((121 / 100 : ℝ) * coarseBandRadius n α / σSq) * Real.sqrt (L₂ / (2 * n)) :=
          mul_le_mul_of_nonneg_right hlam_σ (Real.sqrt_nonneg _)
      _ = (121 / 50 : ℝ) * (Real.sqrt (2 * L₁ / n) * Real.sqrt (L₂ / (2 * n))) / σSq := by
          rw [coarseBandRadius_def]; ring
      _ = (121 / 50 : ℝ) * Real.sqrt (L₁ * L₂) / (n * σSq) := by rw [hprod_rt]; ring
  have hterm2 : lam ^ 2 / 2 * Real.sqrt (L₂ / (2 * n)) ≤
      (121 / 1000 : ℝ) * Real.sqrt (L₁ * L₂) / (n * σSq) := by
    have hlam2 : lam ^ 2 / 2 * Real.sqrt (L₂ / (2 * n)) ≤
        (1 / 20 : ℝ) * (|lam| * Real.sqrt (L₂ / (2 * n))) := by
      have heq : lam ^ 2 / 2 * Real.sqrt (L₂ / (2 * n)) =
          (|lam| / 2) * (|lam| * Real.sqrt (L₂ / (2 * n))) := by rw [← sq_abs lam]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (by linarith [hlam, hδ.2])
        (mul_nonneg (abs_nonneg lam) (Real.sqrt_nonneg _))
    calc lam ^ 2 / 2 * Real.sqrt (L₂ / (2 * n))
        ≤ (1 / 20 : ℝ) * ((121 / 50 : ℝ) * Real.sqrt (L₁ * L₂) / (n * σSq)) :=
          hlam2.trans (mul_le_mul_of_nonneg_left hterm1 (by norm_num))
      _ = (121 / 1000 : ℝ) * Real.sqrt (L₁ * L₂) / (n * σSq) := by ring
  have hterm3 : 2 * |lam| ^ 3 / (3 * (1 - δ)) ≤ 4 * Real.sqrt (L₁ * L₂) / (n * σSq) := by
    have h1δ_pos : 0 < 1 - δ := by linarith [hδ.2]
    have hcoeff : 2 / (3 * (1 - δ)) * (121 / 100 : ℝ) ^ 3 ≤ 8 / 3 := by
      have h1 : 2 / (3 * (1 - δ)) ≤ 20 / 27 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [hδ.2]
      calc 2 / (3 * (1 - δ)) * (121 / 100 : ℝ) ^ 3
          ≤ (20 / 27 : ℝ) * (121 / 100 : ℝ) ^ 3 := mul_le_mul_of_nonneg_right h1 (by norm_num)
        _ ≤ 8 / 3 := by norm_num
    have hcube : coarseBandRadius n α ^ 3 =
        16 * Real.sqrt 2 * L₁ * Real.sqrt L₁ / (n * Real.sqrt n) := by
      rw [coarseBandRadius_def, mul_pow, show (2 : ℝ) ^ 3 = 8 by norm_num,
        Real.sqrt_div (by positivity), div_pow, Real.sqrt_mul (by norm_num), mul_pow,
        pow_three (Real.sqrt 2), Real.mul_self_sqrt (by norm_num),
        pow_three (Real.sqrt L₁), Real.mul_self_sqrt hL₁.le,
        pow_three (Real.sqrt n), Real.mul_self_sqrt hn_pos.le]
      ring
    have hlam3 : |lam| ^ 3 ≤ (121 / 100 : ℝ) ^ 3 * coarseBandRadius n α ^ 3 / σSq ^ 3 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg lam) hlam_σ 3; rwa [div_pow, mul_pow] at h1
    have hbound_mid : 2 * |lam| ^ 3 / (3 * (1 - δ)) ≤
        128 * Real.sqrt 2 * L₁ * Real.sqrt L₁ / (3 * (n * Real.sqrt n) * σSq ^ 3) := by
      calc 2 * |lam| ^ 3 / (3 * (1 - δ)) = (2 / (3 * (1 - δ))) * |lam| ^ 3 := by ring
        _ ≤ (2 / (3 * (1 - δ))) * ((121 / 100 : ℝ) ^ 3 * coarseBandRadius n α ^ 3 / σSq ^ 3) :=
            mul_le_mul_of_nonneg_left hlam3 (by positivity)
        _ = (2 / (3 * (1 - δ)) * (121 / 100 : ℝ) ^ 3) * (coarseBandRadius n α ^ 3 / σSq ^ 3) := by
            ring
        _ ≤ (8 / 3 : ℝ) * (coarseBandRadius n α ^ 3 / σSq ^ 3) :=
            mul_le_mul_of_nonneg_right hcoeff
              (div_nonneg (pow_nonneg (coarseBandRadius_nonneg n α) 3) (pow_nonneg hσ.le 3))
        _ = 128 * Real.sqrt 2 * L₁ * Real.sqrt L₁ / (3 * (n * Real.sqrt n) * σSq ^ 3) := by
            rw [hcube]; ring
    refine hbound_mid.trans ?_
    rw [div_le_div_iff₀ (by positivity : 0 < 3 * (n * Real.sqrt n) * σSq ^ 3) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right habsorb (show 0 ≤ 4 * Real.sqrt L₁ * (n : ℝ) * σSq by
      positivity)
    have hmul_lhs : 32 * Real.sqrt 2 * L₁ * (4 * Real.sqrt L₁ * (n : ℝ) * σSq) =
        128 * Real.sqrt 2 * L₁ * Real.sqrt L₁ * ((n : ℝ) * σSq) := by ring
    have hmul_rhs : 3 * σSq ^ 2 * (Real.sqrt n * Real.sqrt L₂) *
          (4 * Real.sqrt L₁ * (n : ℝ) * σSq) =
        4 * (Real.sqrt L₁ * Real.sqrt L₂) * (3 * ((n : ℝ) * Real.sqrt n) * σSq ^ 3) := by ring
    rw [Real.sqrt_mul hn_pos.le L₂] at hmul
    rw [Real.sqrt_mul hL₁.le L₂, ← hmul_lhs, ← hmul_rhs]
    exact hmul
  have hconst : (121 / 50 + 121 / 1000 + 4 : ℝ) ≤ 6 * Real.sqrt 2 := by
    have hs : (8 : ℝ) < 6 * Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
      calc Real.sqrt (8 ^ 2) < Real.sqrt (6 ^ 2 * 2) :=
          Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 6 * Real.sqrt 2 := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    linarith
  calc |lam| * Real.sqrt (L₂ / (2 * n)) + lam ^ 2 / 2 * Real.sqrt (L₂ / (2 * n)) +
        2 * |lam| ^ 3 / (3 * (1 - δ))
      ≤ (121 / 50 + 121 / 1000 + 4 : ℝ) * Real.sqrt (L₁ * L₂) / (n * σSq) := by
        have h123 : (121 / 50 : ℝ) * Real.sqrt (L₁ * L₂) / (n * σSq) +
            (121 / 1000 : ℝ) * Real.sqrt (L₁ * L₂) / (n * σSq) +
            4 * Real.sqrt (L₁ * L₂) / (n * σSq) =
            (121 / 50 + 121 / 1000 + 4 : ℝ) * Real.sqrt (L₁ * L₂) / (n * σSq) := by ring
        linarith [hterm1, hterm2, hterm3]
    _ ≤ (6 * Real.sqrt 2) * Real.sqrt (L₁ * L₂) / (n * σSq) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg _))
          (by positivity)
    _ = klinfConcDev n α β σSq := by
        rw [klinfConcDev_def, mul_assoc (6 : ℝ), ← Real.sqrt_mul (by norm_num),
          ← mul_assoc (2 : ℝ) L₁ L₂]

private lemma log_one_add_mul_sub_bounds {x m lam δ : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hlam : |lam| ≤ δ) (hδ : δ < 1) :
    |Real.log (1 + lam * (x - m)) - (lam * (x - m) - lam ^ 2 / 2 * (x - m) ^ 2)| ≤
      |lam| ^ 3 / (3 * (1 - δ)) := by
  have hxm := abs_sub_le_one_Icc hx hm
  have hprod : |lam * (x - m)| ≤ δ := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg lam) hxm).trans hlam
  have hcub := abs_log_one_add_sub_quadratic_le hprod hδ
  have hpow : |lam * (x - m)| ^ 3 / (3 * (1 - δ)) ≤ |lam| ^ 3 / (3 * (1 - δ)) := by
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    rw [abs_mul, mul_pow]
    exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg lam) 3) (pow_le_one₀ (abs_nonneg _) hxm)
  rw [show (lam * (x - m)) ^ 2 / 2 = lam ^ 2 / 2 * (x - m) ^ 2 by ring] at hcub
  exact hcub.trans hpow

/-- **Lemma 7** (`lemma:klinf-concentration`, right-sided): high-probability lower concentration
bound for `hatKLPlus P X m n` around `klInfPlusUnit P m` for `m ∈ [μ, μ + b_n] ∩ [0, 1)`. -/
theorem lemma_klinf_concentration_plus {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {PΩ : Measure Ω} [IsProbabilityMeasure PΩ] {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) (hvar : 0 < Var[id; P])
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X PΩ)
    (hident : ∀ k, IdentDistrib (X k) id PΩ P) {n : ℕ} (hn : 2 ≤ n)
    {α β δ m : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 10))
    (hm_band : m ∈ Set.Icc (∫ x, x ∂P) (∫ x, x ∂P + coarseBandRadius n α)) (hm_lt1 : m < 1)
    (hlam : |optBetPlus P m| ≤ δ)
    (habsorb : 32 * Real.sqrt 2 * Real.log (3 * (n : ℝ) ^ 2 / α) ≤
      3 * Var[id; P] ^ 2 * Real.sqrt ((n : ℝ) * Real.log (4 / β))) :
    1 - β ≤ PΩ.real {ω | klInfPlusUnit P m - klinfConcDev n α β Var[id; P] ≤
      hatKLPlus P X m n ω} := by
  have hμ := integral_mem_Icc hP
  have hn_pos : 0 < n := by omega
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  rcases eq_or_lt_of_le hm_band.1 with rfl | hμm
  · have hkl0 : klInfPlusUnit P (∫ x, x ∂P) = 0 := klInfPlusUnit_eq_zero_of_le_integral hP le_rfl
    have hhat0 : ∀ ω, hatKLPlus P X (∫ x, x ∂P) n ω = 0 := fun ω ↦ by
      rw [hatKLPlus_def, optBetPlus_eq_zero_of_le_integral P le_rfl]; simp
    have huniv : {ω | klInfPlusUnit P (∫ x, x ∂P) - klinfConcDev n α β Var[id; P] ≤
        hatKLPlus P X (∫ x, x ∂P) n ω} = Set.univ := by
      ext ω; simp [hkl0, hhat0 ω, klinfConcDev_nonneg n α β (variance_nonneg id P)]
    rw [huniv, probReal_univ]; linarith [hβ.1]
  · have hm01 : m ∈ Set.Icc (0 : ℝ) 1 := ⟨hμ.1.trans hμm.le, hm_lt1.le⟩
    let lam := optBetPlus P m
    have hδ_Ioo : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ.1, hδ.2.trans_lt (by norm_num)⟩
    have hsmall := lemma_small_lambda_star_plus hP hδ_Ioo ⟨hμm, hm_lt1⟩ hlam
    have hΔ_bd : |∫ x, x ∂P - m| ≤ coarseBandRadius n α := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hμm)]; linarith [hm_band.2]
    have hd_le := klinf_concentration_algebra hn hα hβ hδ hvar hΔ_bd habsorb hlam
      (hlam_bd := hsmall.2)
    have hrem_pop : klInfPlusUnit P m ≤ lam * (∫ x, x ∂P - m) -
        lam ^ 2 / 2 * (Var[id; P] + (∫ x, x ∂P - m) ^ 2) + |lam| ^ 3 / (3 * (1 - δ)) := by
      rw [← dualPayoffObj_optBetPlus_eq_klInfPlusUnit hP hm_lt1, dualPayoffObj_def]
      have hx : Integrable (fun x : ℝ ↦ x) P := integrable_id_Icc hP
      have h1 : Integrable (fun x ↦ lam * (x - m)) P := (hx.sub (integrable_const m)).const_mul _
      have h2 : Integrable (fun x ↦ lam ^ 2 / 2 * (x - m) ^ 2) P :=
        ((memLp_id_two_Icc hP).sub (memLp_const m)).integrable_sq.const_mul _
      have hsub_int : Integrable (fun x ↦ lam * (x - m) - lam ^ 2 / 2 * (x - m) ^ 2) P :=
        h1.sub h2
      have hub_int : Integrable
          (fun x ↦ lam * (x - m) - lam ^ 2 / 2 * (x - m) ^ 2 + |lam| ^ 3 / (3 * (1 - δ))) P :=
        hsub_int.add (integrable_const _)
      have hle := integral_mono_ae (integrable_log_one_add_optBetPlus hP hm_lt1) hub_int
        (hP.mono fun x hx' ↦ by
          have hb := (abs_le.mp (log_one_add_mul_sub_bounds hx' hm01 hlam hδ_Ioo.2)).2
          change Real.log (1 + optBetPlus P m * (x - m)) ≤
            lam * (x - m) - lam ^ 2 / 2 * (x - m) ^ 2 + |lam| ^ 3 / (3 * (1 - δ))
          dsimp only [lam]; linarith)
      have hsq := InformationTheory.integral_sub_sq_eq_variance_add_sq (memLp_id_two_Icc hP) m
      rw [integral_add hsub_int (integrable_const (|lam| ^ 3 / (3 * (1 - δ)))),
        integral_sub h1 h2, integral_const_mul, integral_const_mul,
        integral_sub hx (integrable_const m), integral_const, integral_const, probReal_univ,
        smul_eq_mul, smul_eq_mul, one_mul, one_mul,
        show ∫ x, (x - m) ^ 2 ∂P = Var[id; P] + (∫ x, x ∂P - m) ^ 2 by simpa [id] using hsq]
        at hle
      exact hle
    have hrem_emp : ∀ ω, (∀ t < n, X t ω ∈ Set.Icc (0 : ℝ) 1) →
        lam * (sampleMeanPrefix X n ω - m) -
          lam ^ 2 / 2 * ((∑ t ∈ Finset.range n, (X t ω - m) ^ 2) / n) -
          |lam| ^ 3 / (3 * (1 - δ)) ≤ hatKLPlus P X m n ω := fun ω hω ↦ by
      rw [hatKLPlus_def]
      have hsum : ∑ t ∈ Finset.range n, (lam * (X t ω - m) - lam ^ 2 / 2 * (X t ω - m) ^ 2 -
            |lam| ^ 3 / (3 * (1 - δ))) ≤
          ∑ t ∈ Finset.range n, Real.log (1 + optBetPlus P m * (X t ω - m)) :=
        Finset.sum_le_sum fun t ht ↦ by
          have h := (abs_le.mp (log_one_add_mul_sub_bounds (hω t (Finset.mem_range.mp ht)) hm01
            hlam hδ_Ioo.2)).1
          dsimp only [lam]; linarith
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      have hdiv := div_le_div_of_nonneg_right hsum hn_real_pos.le
      have hmean_eq : (∑ t ∈ Finset.range n, (X t ω - m)) / n = sampleMeanPrefix X n ω - m := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_div,
          mul_div_cancel_left₀ _ hn_real_pos.ne', ← sampleMeanPrefix_apply X n ω]
      rwa [sub_div, sub_div, mul_div_assoc, hmean_eq, mul_div_assoc,
        mul_div_cancel_left₀ _ hn_real_pos.ne'] at hdiv
    let t₁ : ℝ := Real.sqrt (Real.log (4 / β) / (2 * n))
    have ht₁_nn : 0 ≤ t₁ := Real.sqrt_nonneg _
    have hX01 : ∀ k, ∀ᵐ ω ∂PΩ, X k ω ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
      ae_mem_Icc_of_identDistrib hP (hident k)
    have hmean_X : ∀ k, ∫ ω, X k ω ∂PΩ = ∫ x, x ∂P := fun k ↦ by
      simpa using (hident k).integral_eq
    have hhoeff1 := hoeffding_unit_empiricalMean_le hX hindep hX01 hn_pos hmean_X ht₁_nn (t := t₁)
    let Z₂ : ℕ → Ω → ℝ := fun k ω ↦ (X k ω - m) ^ 2
    have hZ₂_meas : ∀ k, Measurable (Z₂ k) := fun k ↦ ((hX k).sub_const m).pow_const 2
    have hZ₂_indep : iIndepFun Z₂ PΩ :=
      hindep.comp (fun _ x ↦ (x - m) ^ 2) (fun _ ↦ (measurable_id.sub_const m).pow_const 2)
    have hZ₂_01 : ∀ k, ∀ᵐ ω ∂PΩ, Z₂ k ω ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
      (hX01 k).mono fun ω hω ↦ ⟨sq_nonneg _, by
        have hxm := abs_sub_le_one_Icc hω hm01
        rw [show Z₂ k ω = (X k ω - m) ^ 2 from rfl, ← sq_abs]; nlinarith [abs_nonneg (X k ω - m)]⟩
    have hZ₂_mean : ∀ k, ∫ ω, Z₂ k ω ∂PΩ = Var[id; P] + (∫ x, x ∂P - m) ^ 2 := fun k ↦ by
      have hid := (hident k).comp ((measurable_id.sub_const m).pow_const 2)
      have hsq := InformationTheory.integral_sub_sq_eq_variance_add_sq (memLp_id_two_Icc hP) m
      simpa [Z₂, Function.comp_def, id] using hid.integral_eq.trans hsq
    have hhoeff2 := hoeffding_unit_empiricalMean_le hZ₂_meas hZ₂_indep hZ₂_01 hn_pos hZ₂_mean
      ht₁_nn (t := t₁)
    have hexp_eq : 2 * Real.exp (-2 * (n : ℝ) * t₁ ^ 2) = β / 2 := by
      have hL₂_nn : 0 ≤ Real.log (4 / β) :=
        Real.log_nonneg (by rw [one_le_div hβ.1]; linarith [hβ.2])
      have hsq : t₁ ^ 2 = Real.log (4 / β) / (2 * n) :=
        Real.sq_sqrt (div_nonneg hL₂_nn (by positivity))
      rw [hsq, show -2 * (n : ℝ) * (Real.log (4 / β) / (2 * n)) = -Real.log (4 / β) by
          field_simp [hn_real_pos.ne'],
        Real.exp_neg, Real.exp_log (div_pos (by norm_num) hβ.1)]
      field_simp [hβ.1.ne']; ring
    let E_good : Set Ω := {ω | (∀ k < n, X k ω ∈ Set.Icc (0 : ℝ) 1) ∧
      |(∑ k ∈ Finset.range n, X k ω) / n - ∫ x, x ∂P| ≤ t₁ ∧
      |(∑ k ∈ Finset.range n, Z₂ k ω) / n - (Var[id; P] + (∫ x, x ∂P - m) ^ 2)| ≤ t₁}
    have hE_meas : MeasurableSet E_good := by
      have heq : E_good = (⋂ k ∈ Finset.range n, {ω | X k ω ∈ Set.Icc (0 : ℝ) 1}) ∩
          ({ω | |(∑ k ∈ Finset.range n, X k ω) / n - ∫ x, x ∂P| ≤ t₁} ∩
            {ω | |(∑ k ∈ Finset.range n, Z₂ k ω) / n -
              (Var[id; P] + (∫ x, x ∂P - m) ^ 2)| ≤ t₁}) := by
        ext ω; simp [E_good, Finset.mem_range]
      rw [heq]
      refine MeasurableSet.inter
        (Finset.measurableSet_biInter _ fun k _ ↦ (hX k) measurableSet_Icc)
        (MeasurableSet.inter
          (measurableSet_le (continuous_abs.measurable.comp
            (((Finset.measurable_sum _ fun i _ ↦ hX i).div_const _).sub_const _))
            measurable_const)
          (measurableSet_le (continuous_abs.measurable.comp
            (((Finset.measurable_sum _ fun i _ ↦ hZ₂_meas i).div_const _).sub_const _))
            measurable_const))
    have hcompl_le : PΩ.real E_goodᶜ ≤ β := by
      let B₁ : Set Ω := {ω | t₁ ≤ |(∑ k ∈ Finset.range n, X k ω) / n - ∫ x, x ∂P|}
      let B₂ : Set Ω := {ω | t₁ ≤ |(∑ k ∈ Finset.range n, Z₂ k ω) / n -
        (Var[id; P] + (∫ x, x ∂P - m) ^ 2)|}
      have hsub : E_goodᶜ ⊆ {ω | ¬ ∀ k < n, X k ω ∈ Set.Icc (0 : ℝ) 1} ∪ (B₁ ∪ B₂) := by
        intro ω hω
        by_cases hall : ∀ k < n, X k ω ∈ Set.Icc (0 : ℝ) 1
        · right
          by_cases h1 : |(∑ k ∈ Finset.range n, X k ω) / n - ∫ x, x ∂P| ≤ t₁
          · right; exact le_of_lt (lt_of_not_ge fun h2 ↦ hω ⟨hall, h1, h2⟩)
          · left; exact le_of_lt (lt_of_not_ge h1)
        · exact Or.inl hall
      calc PΩ.real E_goodᶜ
          ≤ PΩ.real ({ω | ¬ ∀ k < n, X k ω ∈ Set.Icc (0 : ℝ) 1} ∪ (B₁ ∪ B₂)) :=
            measureReal_mono hsub (measure_ne_top PΩ _)
        _ ≤ PΩ.real {ω | ¬ ∀ k < n, X k ω ∈ Set.Icc (0 : ℝ) 1} + (PΩ.real B₁ + PΩ.real B₂) :=
            (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))
        _ ≤ 0 + (β / 2 + β / 2) := by
            rw [measureReal_not_forall_Icc_eq_zero hX01 n]
            linarith [hhoeff1.trans_eq hexp_eq, hhoeff2.trans_eq hexp_eq]
        _ = β := by ring
    have hE_prob : 1 - β ≤ PΩ.real E_good := by
      have hc := probReal_compl_eq_one_sub (μ := PΩ) hE_meas; linarith
    refine hE_prob.trans (measureReal_mono (fun ω ⟨hall, h1, h2⟩ ↦ ?_) (measure_ne_top PΩ _))
    rw [← sampleMeanPrefix_apply X n ω] at h1
    have hp := hrem_pop
    have he := hrem_emp ω hall
    have hlin1 : lam * (∫ x, x ∂P - m) - lam * (sampleMeanPrefix X n ω - m) ≤
        |lam| * |sampleMeanPrefix X n ω - ∫ x, x ∂P| := by
      rw [show lam * (∫ x, x ∂P - m) - lam * (sampleMeanPrefix X n ω - m) =
          (-lam) * (sampleMeanPrefix X n ω - ∫ x, x ∂P) by ring]
      exact (le_abs_self _).trans_eq (by rw [abs_mul, abs_neg])
    have hlin2 : lam ^ 2 / 2 * ((∑ t ∈ Finset.range n, Z₂ t ω) / n) -
          lam ^ 2 / 2 * (Var[id; P] + (∫ x, x ∂P - m) ^ 2) ≤
        lam ^ 2 / 2 * |(∑ t ∈ Finset.range n, Z₂ t ω) / n -
          (Var[id; P] + (∫ x, x ∂P - m) ^ 2)| := by
      rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    have hdiff : klInfPlusUnit P m - hatKLPlus P X m n ω ≤
        |lam| * |sampleMeanPrefix X n ω - ∫ x, x ∂P| +
        lam ^ 2 / 2 * |(∑ t ∈ Finset.range n, Z₂ t ω) / n -
          (Var[id; P] + (∫ x, x ∂P - m) ^ 2)| + 2 * |lam| ^ 3 / (3 * (1 - δ)) := by
      dsimp [Z₂] at *
      linarith [show 2 * |lam| ^ 3 / (3 * (1 - δ)) =
        |lam| ^ 3 / (3 * (1 - δ)) + |lam| ^ 3 / (3 * (1 - δ)) by ring]
    have htot := hdiff.trans ((add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
      (mul_le_mul_of_nonneg_left h2 (by positivity))) le_rfl).trans hd_le)
    change klInfPlusUnit P m - klinfConcDev n α β Var[id; P] ≤ hatKLPlus P X m n ω
    linarith

/-- **Lemma 7** (`lemma:klinf-concentration`, left-sided): high-probability lower concentration
bound for `hatKLMinus P X m n` around `klInfMinusUnit P m` for `m ∈ [μ - b_n, μ] ∩ (0, 1]`. -/
theorem lemma_klinf_concentration_minus {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {PΩ : Measure Ω} [IsProbabilityMeasure PΩ] {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) (hvar : 0 < Var[id; P])
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X PΩ)
    (hident : ∀ k, IdentDistrib (X k) id PΩ P) {n : ℕ} (hn : 2 ≤ n)
    {α β δ m : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 10))
    (hm_band : m ∈ Set.Icc (∫ x, x ∂P - coarseBandRadius n α) (∫ x, x ∂P)) (hm_pos : 0 < m)
    (hlam : |optBetMinus P m| ≤ δ)
    (habsorb : 32 * Real.sqrt 2 * Real.log (3 * (n : ℝ) ^ 2 / α) ≤
      3 * Var[id; P] ^ 2 * Real.sqrt ((n : ℝ) * Real.log (4 / β))) :
    1 - β ≤ PΩ.real {ω | klInfMinusUnit P m - klinfConcDev n α β Var[id; P] ≤
      hatKLMinus P X m n ω} := by
  let P' := P.map (fun t : ℝ ↦ 1 - t)
  have _ : IsProbabilityMeasure P' := isProb_map_one_sub P
  have hvar' : 0 < Var[id; P'] := (variance_map_one_sub hP).symm ▸ hvar
  have hμ' : ∫ x, x ∂P' = 1 - ∫ x, x ∂P := integral_map_one_sub hP
  have hconc := lemma_klinf_concentration_plus (P := P') (ae_Icc_map_one_sub hP) hvar'
    (X := fun k ω ↦ 1 - X k ω) (fun k ↦ measurable_const.sub (hX k))
    (hindep.comp (fun _ x ↦ 1 - x) (fun _ ↦ measurable_one_sub))
    (fun k ↦ identDistrib_one_sub (hident k)) hn hα hβ hδ (m := 1 - m)
    (by rw [hμ']; exact ⟨by linarith [hm_band.2], by linarith [hm_band.1]⟩) (by linarith)
    (by simpa [P', optBetMinus_def, abs_neg] using hlam) (by rwa [variance_map_one_sub hP])
  rw [variance_map_one_sub hP] at hconc
  convert hconc using 4 with ω
  rw [klInfMinusUnit_eq_klInfPlusUnit_map_one_sub, hatKLMinus_eq_hatKLPlus_one_sub]

end KlinfConcentration

/-! ### 5. Large-`n` Conditions and Deterministic CI Upper Bound (`prop:betting-ci-width`) -/

section DeterministicUpperBound

/-- Deterministic KL threshold `b(n, α) = log(3n^2/α)/n + 9 log(3n^2/α)/(n σ^2)`
(`eq:ci-deterministic-upper-bound`, `newMain.tex:378`). -/
noncomputable def bDet (n : ℕ) (α σSq : ℝ) : ℝ :=
  Real.log (3 * (n : ℝ) ^ 2 / α) / n + 9 * Real.log (3 * (n : ℝ) ^ 2 / α) / (n * σSq)

lemma bDet_def (n : ℕ) (α σSq : ℝ) :
    bDet n α σSq =
      Real.log (3 * (n : ℝ) ^ 2 / α) / n + 9 * Real.log (3 * (n : ℝ) ^ 2 / α) / (n * σSq) := by
  rfl

lemma bDet_pos {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {σSq : ℝ} (hσ : 0 < σSq) : 0 < bDet n α σSq := by
  have hlog := log_three_mul_sq_div_pos hn hα
  rw [bDet_def]; positivity

/-- Explicit sample-size threshold predicate matching `appendix:n-large-enough`
(`newMain.tex:1326–1340`) for the deterministic betting CI width upper bound. -/
def BettingCILargeN (P : Measure ℝ) (α : ℝ) (n : ℕ) : Prop :=
  let μ := ∫ x, x ∂P
  let b_n := coarseBandRadius n α
  let L₁ := Real.log (3 * (n : ℝ) ^ 2 / α)
  let L₂ := Real.log (3 * (n : ℝ) ^ 2 / (2 * α))
  2 ≤ n ∧ 0 < μ - b_n ∧ μ + b_n < 1 ∧
    (∀ m ∈ Set.Icc μ (μ + b_n), |optBetPlus P m| ≤ 1 / 10) ∧
    (∀ m ∈ Set.Icc (μ - b_n) μ, |optBetMinus P m| ≤ 1 / 10) ∧
    Real.sqrt (L₁ * L₂) ≤ (n : ℝ) * Var[id; P] ∧
    32 * Real.sqrt 2 * L₁ ≤ 3 * Var[id; P] ^ 2 * Real.sqrt ((n : ℝ) * L₂) ∧
    4 * b_n * (n : ℝ) ^ 2 + 2 ≤ (n : ℝ) ^ 2 / 8

lemma bettingCILargeN_iff (P : Measure ℝ) (α : ℝ) (n : ℕ) :
    BettingCILargeN P α n ↔
      let μ := ∫ x, x ∂P
      let b_n := coarseBandRadius n α
      let L₁ := Real.log (3 * (n : ℝ) ^ 2 / α)
      let L₂ := Real.log (3 * (n : ℝ) ^ 2 / (2 * α))
      2 ≤ n ∧ 0 < μ - b_n ∧ μ + b_n < 1 ∧
        (∀ m ∈ Set.Icc μ (μ + b_n), |optBetPlus P m| ≤ 1 / 10) ∧
        (∀ m ∈ Set.Icc (μ - b_n) μ, |optBetMinus P m| ≤ 1 / 10) ∧
        Real.sqrt (L₁ * L₂) ≤ (n : ℝ) * Var[id; P] ∧
        32 * Real.sqrt 2 * L₁ ≤ 3 * Var[id; P] ^ 2 * Real.sqrt ((n : ℝ) * L₂) ∧
        4 * b_n * (n : ℝ) ^ 2 + 2 ≤ (n : ℝ) ^ 2 / 8 := by
  exact Iff.rfl

private lemma tendsto_log_three_mul_sq_div_rpow {α p : ℝ} (hα : 0 < α) (hp : 0 < p) :
    Tendsto (fun n : ℕ ↦ Real.log (3 * (n : ℝ) ^ 2 / α) / (n : ℝ) ^ p) atTop (𝓝 0) := by
  have hlog_x : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p) atTop atTop :=
    (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
  have hln : Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ) ^ p) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ (1 / p) * (Real.log ((n : ℝ) ^ p) / (n : ℝ) ^ p))
        atTop (𝓝 (1 / p * 0)) :=
      (tendsto_const_nhds (x := (1 / p : ℝ))).mul (hlog_x.comp hrpow)
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [Real.log_rpow hn_pos p]
    field_simp [hp.ne']
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hrpow
  have hsum : Tendsto (fun n : ℕ ↦
      Real.log (3 / α) * (1 / (n : ℝ) ^ p) + 2 * (Real.log n / (n : ℝ) ^ p)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hinv).add (tendsto_const_nhds.mul hln)
  refine hsum.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  dsimp only
  rw [← log_three_mul_sq_div_eq hn hα]
  ring

private lemma tendsto_coarseBandRadius_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ coarseBandRadius n α) atTop (𝓝 0) := by
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (3 * (n : ℝ) ^ 2 / α) / n) atTop (𝓝 0) := by
    simpa using tendsto_log_three_mul_sq_div_rpow hα zero_lt_one
  have hrt := Real.continuous_sqrt.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := (2 : ℝ))).mul hlog_div)
  rw [mul_zero, Real.sqrt_zero] at hrt
  have hfin := (tendsto_const_nhds (x := (2 : ℝ))).mul hrt
  rw [mul_zero] at hfin
  exact hfin.congr fun n ↦ by
    dsimp only [Function.comp_def]
    rw [coarseBandRadius_def, mul_div_assoc']

/-- Non-vacuity of `BettingCILargeN`: for any `[0, 1]`-supported `P` with positive variance and
any `α ∈ (0, 1)`, `BettingCILargeN P α n` holds for all sufficiently large `n`. -/
theorem eventually_bettingCILargeN {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) (hvar : 0 < Var[id; P])
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ n in Filter.atTop, BettingCILargeN P α n := by
  obtain ⟨ε₁, hε₁, _, hbd1⟩ :=
    exists_pos_forall_abs_optBetPlus_le hP hvar (by norm_num : (0 : ℝ) < 1 / 10)
  obtain ⟨ε₂, hε₂, _, hbd2⟩ :=
    exists_pos_forall_abs_optBetMinus_le hP hvar (by norm_num : (0 : ℝ) < 1 / 10)
  have hb_tend := tendsto_coarseBandRadius_atTop hα.1
  have hlog_n : Tendsto (fun n : ℕ ↦ Real.log (3 * (n : ℝ) ^ 2 / α) / n) atTop (𝓝 0) := by
    simpa using tendsto_log_three_mul_sq_div_rpow hα.1 zero_lt_one
  have hlog_rt : Tendsto (fun n : ℕ ↦ Real.log (3 * (n : ℝ) ^ 2 / α) / Real.sqrt n)
      atTop (𝓝 0) := by
    simpa [Real.sqrt_eq_rpow] using
      tendsto_log_three_mul_sq_div_rpow hα.1 (by norm_num : (0 : ℝ) < 1 / 2)
  have h3 : ∀ᶠ n : ℕ in atTop,
      Real.sqrt (Real.log (3 * (n : ℝ) ^ 2 / α) * Real.log (3 * (n : ℝ) ^ 2 / (2 * α))) ≤
        (n : ℝ) * Var[id; P] := by
    filter_upwards [eventually_ge_atTop 2, hlog_n.eventually (eventually_le_nhds hvar)] with
      n hn hle
    have hn_pos : (0 : ℝ) < n := by positivity
    have hL1 := log_three_mul_sq_div_pos hn hα
    have hL2_le : Real.log (3 * (n : ℝ) ^ 2 / (2 * α)) ≤ Real.log (3 * (n : ℝ) ^ 2 / α) :=
      Real.log_le_log (div_pos (by positivity) (mul_pos two_pos hα.1))
        (div_le_div_of_nonneg_left (by positivity) hα.1 (by linarith [hα.1]))
    have hsq : Real.sqrt (Real.log (3 * (n : ℝ) ^ 2 / α) *
        Real.log (3 * (n : ℝ) ^ 2 / (2 * α))) ≤ Real.log (3 * (n : ℝ) ^ 2 / α) := by
      calc Real.sqrt (Real.log (3 * (n : ℝ) ^ 2 / α) * Real.log (3 * (n : ℝ) ^ 2 / (2 * α)))
          ≤ Real.sqrt (Real.log (3 * (n : ℝ) ^ 2 / α) * Real.log (3 * (n : ℝ) ^ 2 / α)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hL2_le hL1.le)
        _ = Real.log (3 * (n : ℝ) ^ 2 / α) := Real.sqrt_mul_self hL1.le
    exact hsq.trans ((div_le_iff₀' hn_pos).mp hle)
  have h4 : ∀ᶠ n : ℕ in atTop,
      32 * Real.sqrt 2 * Real.log (3 * (n : ℝ) ^ 2 / α) ≤
        3 * Var[id; P] ^ 2 * Real.sqrt ((n : ℝ) * Real.log (3 * (n : ℝ) ^ 2 / (2 * α))) := by
    have hsmall_rt := hlog_rt.eventually (eventually_le_nhds
      (show 0 < 3 * Var[id; P] ^ 2 / (32 * Real.sqrt 2) by positivity))
    filter_upwards [eventually_ge_atTop 2, hsmall_rt] with n hn hrt
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hL2 : 1 ≤ Real.log (3 * (n : ℝ) ^ 2 / (2 * α)) := by
      refine (Real.le_log_iff_exp_le (div_pos (by positivity) (mul_pos two_pos hα.1))).mpr ?_
      rw [le_div_iff₀ (mul_pos two_pos hα.1)]
      nlinarith [hα.1, hα.2, hn2, Real.exp_one_lt_three]
    have hrt_n : Real.sqrt n ≤ Real.sqrt ((n : ℝ) * Real.log (3 * (n : ℝ) ^ 2 / (2 * α))) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_right hn_pos.le hL2)
    have h1 : 32 * Real.sqrt 2 * Real.log (3 * (n : ℝ) ^ 2 / α) ≤
        3 * Var[id; P] ^ 2 * Real.sqrt n := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hn_pos), div_mul_eq_mul_div,
        le_div_iff₀ (by positivity)] at hrt
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hrt_n (by positivity))
  have h5 : ∀ᶠ n : ℕ in atTop, 4 * coarseBandRadius n α * (n : ℝ) ^ 2 + 2 ≤ (n : ℝ) ^ 2 / 8 := by
    have hinv2 : Tendsto (fun n : ℕ ↦ 2 / (n : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    have hsum : Tendsto (fun n : ℕ ↦ 4 * coarseBandRadius n α + 2 / (n : ℝ) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hb_tend).add hinv2
    filter_upwards [eventually_ge_atTop 1,
      hsum.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with n hn hle
    have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hle hn2_pos.le
    rw [add_mul, div_mul_cancel₀ _ hn2_pos.ne'] at hmul; linarith
  filter_upwards [eventually_ge_atTop 2, hb_tend.eventually (eventually_le_nhds (lt_min hε₁ hε₂)),
    h3, h4, h5] with n hn hb h3' h4' h5'
  rw [bettingCILargeN_iff]
  refine ⟨hn, by linarith [hb.trans (min_le_right ε₁ ε₂)],
    by linarith [hb.trans (min_le_left ε₁ ε₂)],
    fun m hm ↦ hbd1 m ⟨hm.1, hm.2.trans (by linarith [hb.trans (min_le_left ε₁ ε₂)])⟩,
    fun m hm ↦ hbd2 m ⟨by linarith [hm.1, hb.trans (min_le_right ε₁ ε₂)], hm.2⟩,
    h3', h4', h5'⟩

/-- Existential form of `eventually_bettingCILargeN`: for every `[0, 1]`-supported `P` with
`0 < Var[id; P]` and `α ∈ (0, 1)`, there exists `N₀` such that `BettingCILargeN P α n` holds for
all `n ≥ N₀`. -/
theorem exists_forall_bettingCILargeN {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) (hvar : 0 < Var[id; P])
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, BettingCILargeN P α n :=
  eventually_atTop.mp (eventually_bettingCILargeN hP hvar hα)

private lemma klinfConcDev_grid_le {n : ℕ} (hn : 2 ≤ n) {α σSq : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hσ : 0 < σSq) :
    klinfConcDev n α (8 * α / (3 * (n : ℝ) ^ 2)) σSq ≤
      9 * Real.log (3 * (n : ℝ) ^ 2 / α) / (n * σSq) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_pos := log_three_mul_sq_div_pos hn hα
  have heq : 4 / (8 * α / (3 * (n : ℝ) ^ 2)) = 3 * (n : ℝ) ^ 2 / (2 * α) := by
    field_simp [hα.1.ne']; ring
  have hpos_div : 0 < 4 / (8 * α / (3 * (n : ℝ) ^ 2)) := by
    rw [heq]; exact div_pos (by positivity) (mul_pos two_pos hα.1)
  have hlog2 : Real.log (4 / (8 * α / (3 * (n : ℝ) ^ 2))) ≤ Real.log (3 * (n : ℝ) ^ 2 / α) := by
    refine Real.log_le_log hpos_div ?_
    rw [heq]; exact div_le_div_of_nonneg_left (by positivity) hα.1 (by linarith [hα.1])
  have hrt : Real.sqrt (2 * Real.log (3 * (n : ℝ) ^ 2 / α) *
        Real.log (4 / (8 * α / (3 * (n : ℝ) ^ 2)))) ≤
      Real.sqrt 2 * Real.log (3 * (n : ℝ) ^ 2 / α) := by
    calc Real.sqrt (2 * Real.log (3 * (n : ℝ) ^ 2 / α) *
          Real.log (4 / (8 * α / (3 * (n : ℝ) ^ 2))))
        ≤ Real.sqrt (2 * (Real.log (3 * (n : ℝ) ^ 2 / α) *
            Real.log (3 * (n : ℝ) ^ 2 / α))) := by
          rw [mul_assoc]
          exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlog2 hlog_pos.le) (by norm_num))
      _ = Real.sqrt 2 * Real.log (3 * (n : ℝ) ^ 2 / α) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul_self hlog_pos.le]
  have hconst : (6 : ℝ) * Real.sqrt 2 ≤ 9 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9)]
    calc 6 * Real.sqrt 2 = Real.sqrt (6 ^ 2 * 2) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt (9 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
  rw [klinfConcDev_def]
  refine div_le_div_of_nonneg_right ?_ (mul_pos hn_pos hσ).le
  calc 6 * Real.sqrt (2 * Real.log (3 * (n : ℝ) ^ 2 / α) *
          Real.log (4 / (8 * α / (3 * (n : ℝ) ^ 2))))
      ≤ 6 * (Real.sqrt 2 * Real.log (3 * (n : ℝ) ^ 2 / α)) :=
        mul_le_mul_of_nonneg_left hrt (by norm_num)
    _ = (6 * Real.sqrt 2) * Real.log (3 * (n : ℝ) ^ 2 / α) := by ring
    _ ≤ 9 * Real.log (3 * (n : ℝ) ^ 2 / α) :=
        mul_le_mul_of_nonneg_right hconst hlog_pos.le

private lemma grid_point_avg_log_lt {Ω : Type*} {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 2 ≤ n)
    {α m g lam_g : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hm : m ∈ Set.Ioo (0 : ℝ) 1) {ω : Ω}
    (hX : ∀ t < n, X t ω ∈ Set.Icc (0 : ℝ) 1) (hmix_lt : mixtureWealth X m n ω < 3 / α)
    (hlam_mem : lam_g ∈ Set.Icc (-(1 - m)⁻¹) m⁻¹)
    (hfac_pos : ∀ t < n, 0 < 1 + lam_g * (X t ω - g))
    (hfac_le : ∀ t < n, 1 + lam_g * (X t ω - g) ≤ 1 + lam_g * (X t ω - m)) :
    (∑ t ∈ Finset.range n, Real.log (1 + lam_g * (X t ω - g))) / n <
      Real.log (3 * (n : ℝ) ^ 2 / α) / n := by
  have hn_pos : 0 < n := by omega
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hsum_le : ∑ t ∈ Finset.range n, Real.log (1 + lam_g * (X t ω - g)) ≤
      sSup ((fun l : ℝ ↦ Real.log (∏ t ∈ Finset.range n, (1 + l * (X t ω - m)))) ''
        Set.Icc (-(1 - m)⁻¹) m⁻¹) := by
    have hlog_le := Finset.sum_le_sum fun t ht ↦
      Real.log_le_log (hfac_pos t (Finset.mem_range.mp ht)) (hfac_le t (Finset.mem_range.mp ht))
    exact hlog_le.trans (sum_log_one_add_le_sSup_log_prod X hm n ω hX hlam_mem
      fun t ht ↦ (hfac_pos t ht).trans_le (hfac_le t ht))
  have hreg := (bettingRegret_mixtureBet_le_log_succ X hm n hX).trans (log_succ_le_two_mul_log hn)
  rw [bettingRegret_def, bettingWealth_mixtureBet_eq X hm hX] at hreg
  have hlog_lt := Real.log_lt_log (mixtureWealth_pos X hm hX) hmix_lt
  rw [div_lt_div_iff_of_pos_right hn_real_pos]
  linarith [log_three_mul_sq_div_eq hn_pos hα.1]

/-- **Theorem 2 Part 2** (`prop:betting-ci-width`, `eq:ci-deterministic-upper-bound`,
`newMain.tex:377–378, 1150–1197`): under `BettingCILargeN P α n`, with probability at least
`1 - α`, the level-`(1 - α/3)` mixture betting CI has width bounded deterministically by
`2 * max (klInfPlusUnitInv P b - μ) (μ - klInfMinusUnitInv P b) + 2 / n^2` where
`b = bDet n α Var[id; P]`. -/
theorem prop_betting_ci_width_deterministic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {PΩ : Measure Ω} [IsProbabilityMeasure PΩ] {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) (hvar : 0 < Var[id; P])
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X PΩ)
    (hident : ∀ k, IdentDistrib (X k) id PΩ P) {n : ℕ} {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hlarge : BettingCILargeN P α n) :
    let μ := ∫ x, x ∂P
    let b := bDet n α Var[id; P]
    1 - α ≤ PΩ.real {ω | ciWidth (bettingCIExt (mixtureWealthExt X) (α / 3) n ω) ≤
      2 * max (klInfPlusUnitInv P b - μ) (μ - klInfMinusUnitInv P b) + 2 / (n : ℝ) ^ 2} := by
  intro μ b
  have hμ := integral_mem_Icc hP
  rw [bettingCILargeN_iff] at hlarge
  rcases hlarge with ⟨hn, hμ_lo, hμ_hi, hlam_p, hlam_m, _, habsorb_raw, hgrid⟩
  have hn_pos : 0 < n := by omega
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hbn_nn : 0 ≤ coarseBandRadius n α := coarseBandRadius_nonneg n α
  let β : ℝ := 8 * α / (3 * (n : ℝ) ^ 2)
  have hβ : β ∈ Set.Ioo (0 : ℝ) 1 := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨div_pos (mul_pos (by norm_num) hα.1) (by positivity), ?_⟩
    rw [div_lt_one (by positivity)]; nlinarith [hα.2]
  have habsorb : 32 * Real.sqrt 2 * Real.log (3 * (n : ℝ) ^ 2 / α) ≤
      3 * Var[id; P] ^ 2 * Real.sqrt ((n : ℝ) * Real.log (4 / β)) := by
    simpa [β, show 4 / (8 * α / (3 * (n : ℝ) ^ 2)) = 3 * (n : ℝ) ^ 2 / (2 * α) by
      field_simp [hα.1.ne']; ring] using habsorb_raw
  let K : ℕ := Nat.floor (coarseBandRadius n α * (n : ℝ) ^ 2) + 1
  let gp : ℕ → ℝ := fun i ↦ μ + (i : ℝ) / (n : ℝ) ^ 2
  let gm : ℕ → ℝ := fun i ↦ μ - (i : ℝ) / (n : ℝ) ^ 2
  let d : ℝ := klinfConcDev n α β Var[id; P]
  have hd_grid : d ≤ 9 * Real.log (3 * (n : ℝ) ^ 2 / α) / (n * Var[id; P]) :=
    klinfConcDev_grid_le hn hα hvar
  let G_p : ℕ → Set Ω := fun i ↦ {ω | klInfPlusUnit P (gp i) - d ≤ hatKLPlus P X (gp i) n ω}
  let G_m : ℕ → Set Ω := fun i ↦ {ω | klInfMinusUnit P (gm i) - d ≤ hatKLMinus P X (gm i) n ω}
  have hstep_le : ∀ i ∈ Finset.range K, (i : ℝ) / (n : ℝ) ^ 2 ≤ coarseBandRadius n α := fun i hi ↦
    (div_le_iff₀ (by positivity)).mpr
      ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).trans
        (Nat.floor_le (by positivity)))
  have hGp_meas : ∀ i, MeasurableSet (G_p i) := fun i ↦
    measurableSet_le measurable_const (measurable_hatKLPlus P hX (gp i) n)
  have hGm_meas : ∀ i, MeasurableSet (G_m i) := fun i ↦
    measurableSet_le measurable_const (measurable_hatKLMinus P hX (gm i) n)
  have hGp_compl : ∀ i ∈ Finset.range K, PΩ.real (G_p i)ᶜ ≤ β := fun i hi ↦ by
    have hi_div := hstep_le i hi
    have hgp_band : gp i ∈ Set.Icc μ (μ + coarseBandRadius n α) :=
      ⟨le_add_of_nonneg_right (by positivity), by dsimp [gp]; linarith⟩
    have hconc := lemma_klinf_concentration_plus hP hvar hX hindep hident hn hα hβ
      ⟨by norm_num, le_rfl⟩ hgp_band (hgp_band.2.trans_lt hμ_hi) (hlam_p (gp i) hgp_band) habsorb
    linarith [probReal_compl_eq_one_sub (μ := PΩ) (hGp_meas i)]
  have hGm_compl : ∀ i ∈ Finset.range K, PΩ.real (G_m i)ᶜ ≤ β := fun i hi ↦ by
    have hi_div := hstep_le i hi
    have hgm_band : gm i ∈ Set.Icc (μ - coarseBandRadius n α) μ :=
      ⟨by dsimp [gm]; linarith, sub_le_self μ (by positivity)⟩
    have hconc := lemma_klinf_concentration_minus hP hvar hX hindep hident hn hα hβ
      ⟨by norm_num, le_rfl⟩ hgm_band (hμ_lo.trans_le hgm_band.1) (hlam_m (gm i) hgm_band) habsorb
    linarith [probReal_compl_eq_one_sub (μ := PΩ) (hGm_meas i)]
  have h2K_le : (2 * K : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
    have hK_le : (K : ℝ) ≤ coarseBandRadius n α * (n : ℝ) ^ 2 + 1 := by
      dsimp [K]; push_cast
      linarith [Nat.floor_le (by positivity : 0 ≤ coarseBandRadius n α * (n : ℝ) ^ 2)]
    have hassoc : 4 * coarseBandRadius n α * (n : ℝ) ^ 2 =
        4 * (coarseBandRadius n α * (n : ℝ) ^ 2) := by ring
    have hnn : 0 ≤ coarseBandRadius n α * (n : ℝ) ^ 2 := by positivity
    linarith
  let E₂ : Set Ω := (⋂ i ∈ Finset.range K, G_p i) ∩ (⋂ i ∈ Finset.range K, G_m i)
  have hE₂_meas : MeasurableSet E₂ := MeasurableSet.inter
    (Finset.measurableSet_biInter _ fun i _ ↦ hGp_meas i)
    (Finset.measurableSet_biInter _ fun i _ ↦ hGm_meas i)
  have hE₂_compl : PΩ.real E₂ᶜ ≤ 2 * α / 3 := by
    rw [show E₂ᶜ = (⋃ i ∈ Finset.range K, (G_p i)ᶜ) ∪ (⋃ i ∈ Finset.range K, (G_m i)ᶜ) by
      simp [E₂, Set.compl_iInter]]
    have hU₁ : PΩ.real (⋃ i ∈ Finset.range K, (G_p i)ᶜ) ≤ (K : ℝ) * β :=
      (measureReal_biUnion_finset_le (μ := PΩ) (Finset.range K) (fun i ↦ (G_p i)ᶜ)).trans
        ((Finset.sum_le_sum hGp_compl).trans_eq (by simp [Finset.card_range, nsmul_eq_mul]))
    have hU₂ : PΩ.real (⋃ i ∈ Finset.range K, (G_m i)ᶜ) ≤ (K : ℝ) * β :=
      (measureReal_biUnion_finset_le (μ := PΩ) (Finset.range K) (fun i ↦ (G_m i)ᶜ)).trans
        ((Finset.sum_le_sum hGm_compl).trans_eq (by simp [Finset.card_range, nsmul_eq_mul]))
    calc PΩ.real ((⋃ i ∈ Finset.range K, (G_p i)ᶜ) ∪ (⋃ i ∈ Finset.range K, (G_m i)ᶜ))
        ≤ (K : ℝ) * β + (K : ℝ) * β := (measureReal_union_le _ _).trans (add_le_add hU₁ hU₂)
      _ = (2 * K : ℝ) * β := by ring
      _ ≤ ((n : ℝ) ^ 2 / 4) * β := mul_le_mul_of_nonneg_right h2K_le hβ.1.le
      _ = 2 * α / 3 := by dsimp [β]; field_simp [hn_real_pos.ne']; ring
  let E₁ := coarseGoodEvent X μ α n
  have hX01 : ∀ k, ∀ᵐ ω ∂PΩ, X k ω ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
    ae_mem_Icc_of_identDistrib hP (hident k)
  have hmean_X : ∀ k, ∫ ω, X k ω ∂PΩ = μ := fun k ↦ by simpa using (hident k).integral_eq
  have hE₁_compl := measureReal_compl_coarseGoodEvent hX hindep hX01 hmean_X hn hα
  have hE_prob : 1 - α ≤ PΩ.real (E₁ ∩ E₂) := by
    have hc := probReal_compl_eq_one_sub (μ := PΩ)
      ((measurableSet_coarseGoodEvent hX μ α n).inter hE₂_meas)
    have hcu : PΩ.real (E₁ ∩ E₂)ᶜ ≤ α := by
      rw [Set.compl_inter]; exact (measureReal_union_le E₁ᶜ E₂ᶜ).trans (by linarith)
    linarith
  refine hE_prob.trans (measureReal_mono (fun ω ⟨hω₁, hω₂⟩ ↦ ?_) (measure_ne_top PΩ _))
  rw [mem_coarseGoodEvent_iff] at hω₁
  have hLU := klInfMinusUnitInv_le_klInfPlusUnitInv hP (bDet_pos hn hα hvar)
  have hE₂p : ∀ i < K, klInfPlusUnit P (gp i) - d ≤ hatKLPlus P X (gp i) n ω := fun i hi ↦
    Set.mem_iInter₂.mp hω₂.1 i (Finset.mem_range.mpr hi)
  have hE₂m : ∀ i < K, klInfMinusUnit P (gm i) - d ≤ hatKLMinus P X (gm i) n ω := fun i hi ↦
    Set.mem_iInter₂.mp hω₂.2 i (Finset.mem_range.mpr hi)
  have hsub : bettingCIExt (mixtureWealthExt X) (α / 3) n ω ⊆
      Set.Icc (klInfMinusUnitInv P b - 1 / (n : ℝ) ^ 2)
        (klInfPlusUnitInv P b + 1 / (n : ℝ) ^ 2) := by
    intro m hm
    have hm_band : |m - μ| ≤ coarseBandRadius n α := by
      calc |m - μ| ≤ |m - sampleMeanPrefix X n ω| + |sampleMeanPrefix X n ω - μ| := by
            simpa using abs_add_le (m - sampleMeanPrefix X n ω) (sampleMeanPrefix X n ω - μ)
        _ ≤ _ := add_le_add (lemma_coarse_betting_CI X hn hα hω₁.1 hm) hω₁.2
        _ ≤ coarseBandRadius n α := coarse_band_plus_hoeffding_le hn hα
    have hm_lo : μ - coarseBandRadius n α ≤ m := by linarith [(abs_sub_le_iff.mp hm_band).2]
    have hm_hi : m ≤ μ + coarseBandRadius n α := by linarith [(abs_sub_le_iff.mp hm_band).1]
    have hm_Ioo : m ∈ Set.Ioo (0 : ℝ) 1 := ⟨hμ_lo.trans_le hm_lo, hm_hi.trans_lt hμ_hi⟩
    rw [mem_bettingCIExt_iff, mixtureWealthExt_of_mem_Ioo X hm_Ioo n ω, div_div_eq_mul_div,
      one_mul, ENNReal.ofReal_lt_ofReal_iff (div_pos (by norm_num) hα.1)] at hm
    refine ⟨?_, ?_⟩
    · rcases le_or_gt m μ with hm_le | hm_gt
      · let i : ℕ := Nat.floor ((μ - m) * (n : ℝ) ^ 2)
        have hi_K : i < K := Nat.lt_succ_iff.mpr (Nat.floor_mono
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
        have hgm_ge : m ≤ gm i := by
          dsimp [gm]; have := (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)).mpr
            (Nat.floor_le (mul_nonneg (sub_nonneg.mpr hm_le) (by positivity))); linarith
        have hgm_lt : gm i < m + 1 / (n : ℝ) ^ 2 := by
          dsimp [gm]
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)).mpr
            (Nat.lt_floor_add_one ((μ - m) * (n : ℝ) ^ 2))
          linarith [add_div (i : ℝ) 1 ((n : ℝ) ^ 2)]
        have hgm_band : gm i ∈ Set.Icc (μ - coarseBandRadius n α) μ :=
          ⟨hm_lo.trans hgm_ge, sub_le_self μ (by positivity)⟩
        have hgm_pos : 0 < gm i := hμ_lo.trans_le hgm_band.1
        have hlam_bd := hlam_m (gm i) hgm_band
        have hlam_nn : 0 ≤ optBetMinus P (gm i) := optBetMinus_nonneg P hgm_pos
        have hlam_mem : optBetMinus P (gm i) ∈ Set.Icc (-(1 - m)⁻¹) m⁻¹ := by
          have hm1 : 1 < m⁻¹ := (one_lt_inv₀ hm_Ioo.1).mpr hm_Ioo.2
          exact ⟨(neg_nonpos.mpr (inv_nonneg.mpr (sub_pos.mpr hm_Ioo.2).le)).trans hlam_nn,
            by linarith [(abs_le.mp hlam_bd).2]⟩
        have hfac_pos : ∀ t < n, 0 < 1 + optBetMinus P (gm i) * (X t ω - gm i) := fun t ht ↦ by
          have hxm := abs_sub_le_one_Icc (hω₁.1 t ht) ⟨hgm_pos.le, hgm_band.2.trans hμ.2⟩
          have hprod : |optBetMinus P (gm i) * (X t ω - gm i)| ≤ 1 / 10 := by
            rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hxm).trans hlam_bd
          linarith [(abs_le.mp hprod).1]
        have hhat_lt := grid_point_avg_log_lt hn hα hm_Ioo hω₁.1 hm.2 hlam_mem hfac_pos
          (fun _ _ ↦ by nlinarith [hlam_nn, hgm_ge])
        have hkl_lt : klInfMinusUnit P (gm i) < b := by
          dsimp only [b]; rw [bDet_def]
          linarith [hd_grid, hE₂m i hi_K, hatKLMinus_def P X (gm i) n ω]
        have hinv := klInfMinusUnitInv_le_of_lt hP ⟨hgm_pos, hgm_band.2.trans hμ.2⟩ hkl_lt
        linarith
      · exact (sub_le_self _ (by positivity)).trans (hLU.1.trans hm_gt.le)
    · rcases le_or_gt μ m with hm_ge | hm_lt
      · let i : ℕ := Nat.floor ((m - μ) * (n : ℝ) ^ 2)
        have hi_K : i < K := Nat.lt_succ_iff.mpr (Nat.floor_mono
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
        have hgp_le : gp i ≤ m := by
          dsimp [gp]; have := (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)).mpr
            (Nat.floor_le (mul_nonneg (sub_nonneg.mpr hm_ge) (by positivity))); linarith
        have hgp_gt : m < gp i + 1 / (n : ℝ) ^ 2 := by
          dsimp [gp]
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)).mpr
            (Nat.lt_floor_add_one ((m - μ) * (n : ℝ) ^ 2))
          linarith [add_div (i : ℝ) 1 ((n : ℝ) ^ 2)]
        have hgp_band : gp i ∈ Set.Icc μ (μ + coarseBandRadius n α) :=
          ⟨le_add_of_nonneg_right (by positivity), hgp_le.trans hm_hi⟩
        have hgp_lt1 : gp i < 1 := hgp_band.2.trans_lt hμ_hi
        have hlam_bd := hlam_p (gp i) hgp_band
        have hlam_np : optBetPlus P (gp i) ≤ 0 := optBetPlus_nonpos P hgp_lt1
        have hlam_mem : optBetPlus P (gp i) ∈ Set.Icc (-(1 - m)⁻¹) m⁻¹ := by
          have h1m : 1 < (1 - m)⁻¹ :=
            (one_lt_inv₀ (sub_pos.mpr hm_Ioo.2)).mpr (by linarith [hm_Ioo.1])
          exact ⟨by linarith [(abs_le.mp hlam_bd).1], hlam_np.trans (inv_pos.mpr hm_Ioo.1).le⟩
        have hfac_pos : ∀ t < n, 0 < 1 + optBetPlus P (gp i) * (X t ω - gp i) := fun t ht ↦ by
          have hxm := abs_sub_le_one_Icc (hω₁.1 t ht) ⟨hμ.1.trans hgp_band.1, hgp_lt1.le⟩
          have hprod : |optBetPlus P (gp i) * (X t ω - gp i)| ≤ 1 / 10 := by
            rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hxm).trans hlam_bd
          linarith [(abs_le.mp hprod).1]
        have hhat_lt := grid_point_avg_log_lt hn hα hm_Ioo hω₁.1 hm.2 hlam_mem hfac_pos
          (fun _ _ ↦ by nlinarith [hlam_np, hgp_le])
        have hkl_lt : klInfPlusUnit P (gp i) < b := by
          dsimp only [b]; rw [bDet_def]
          linarith [hd_grid, hE₂p i hi_K, hatKLPlus_def P X (gp i) n ω]
        have hinv := le_klInfPlusUnitInv_of_lt hP ⟨hμ.1.trans hgp_band.1, hgp_lt1⟩ hkl_lt
        linarith
      · exact hm_lt.le.trans (hLU.2.trans (le_add_of_nonneg_right (by positivity)))
  have hle_int : klInfMinusUnitInv P b - 1 / (n : ℝ) ^ 2 ≤
      klInfPlusUnitInv P b + 1 / (n : ℝ) ^ 2 := by
    have hnn : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
    linarith [hLU.1, hLU.2]
  calc ciWidth (bettingCIExt (mixtureWealthExt X) (α / 3) n ω)
      ≤ (klInfPlusUnitInv P b + 1 / (n : ℝ) ^ 2) - (klInfMinusUnitInv P b - 1 / (n : ℝ) ^ 2) :=
        ciWidth_le_sub hle_int hsub
    _ = (klInfPlusUnitInv P b - μ) + (μ - klInfMinusUnitInv P b) + 2 / (n : ℝ) ^ 2 := by ring
    _ ≤ 2 * max (klInfPlusUnitInv P b - μ) (μ - klInfMinusUnitInv P b) + 2 / (n : ℝ) ^ 2 := by
        linarith [le_max_left (klInfPlusUnitInv P b - μ) (μ - klInfMinusUnitInv P b),
          le_max_right (klInfPlusUnitInv P b - μ) (μ - klInfMinusUnitInv P b)]

/-- Asymptotic-regime corollary of `prop_betting_ci_width_deterministic`: the deterministic KL
envelope holds with probability at least `1 - α` for all sufficiently large `n`. -/
theorem prop_betting_ci_width_deterministic_eventually {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {PΩ : Measure Ω} [IsProbabilityMeasure PΩ] {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) (hvar : 0 < Var[id; P])
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X PΩ)
    (hident : ∀ k, IdentDistrib (X k) id PΩ P) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let μ := ∫ x, x ∂P
    ∀ᶠ n in Filter.atTop,
      1 - α ≤ PΩ.real {ω | ciWidth (bettingCIExt (mixtureWealthExt X) (α / 3) n ω) ≤
        2 * max (klInfPlusUnitInv P (bDet n α Var[id; P]) - μ)
          (μ - klInfMinusUnitInv P (bDet n α Var[id; P])) + 2 / (n : ℝ) ^ 2} := by
  filter_upwards [eventually_bettingCILargeN hP hvar hα] with n hlarge
  exact prop_betting_ci_width_deterministic hP hvar hX hindep hident hα hlarge

end DeterministicUpperBound

end Papers.arxiv_2310_01547
