module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Puchkin, Nikita Zhivotovskiy,
   "Exploring Local Norms in Exp-concave Statistical Learning", arXiv:2302.10726 (v2),
   https://arxiv.org/abs/2302.10726v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10726.Defs
public import Papers.arxiv_2302_10726.DudleyLocal

import PaperLib.Probability.EmpiricalProcess.BousquetMGF
import PaperLib.Probability.EmpiricalProcess.Chaining
import Papers.arxiv_2302_10726.Properties

/-!
# Localized Chaining and Exponential Moment Bounds on Local Seminorm Balls

This module formalizes the Bousquet--Talagrand logarithmic moment-generating function
inequalities on local seminorm balls $\mathcal{W}[0, r]$ for Puchkin and Zhivotovskiy (2023),
*Exploring Local Norms in Exp-concave Statistical Learning* (`arXiv:2302.10726v2`, COLT 2023),
building on and re-exporting `Papers.arxiv_2302_10726.DudleyLocal`, proved completely under
standard Lean axioms:

* Samplewise deterministic logarithmic moment-generating function bounds on $\mathcal{W}[0, r]$:
  the division-free quadratic bound `log_integral_exp_localRademacherSup_le_quad` (`0 ≤ B`,
  `0 ≤ lam`), the quotient display `log_integral_exp_localRademacherSup_le` (`0 < B`, `0 ≤ lam`),
  and the sub-Gaussian-plus-quadratic regime bounds
  `log_integral_exp_localRademacherSup_le_of_mul_le` (`B * lam ≤ n`) and
  `log_integral_exp_localRademacherSup_le_of_le_div` (`lam ≤ n / B`).
* Almost sure essential-supremum envelope control under `HasLocalNormCondition`
  (`localEssSupBound_nonneg`, `localEssSupBound_le_four_mul_sq_div`,
  `ae_forall_mem_localBall_abs_sub_le_localEssSupBound`) via separability of $\mathbb{R}^d$ and
  radial convexity contraction inside $\mathcal{W}[0, r]$.
* The main probabilistic Lemma `lem:local_chaining` (`ae_log_integral_exp_localRademacherSup_le`,
  `ae_log_integral_exp_localRademacherSup_le_quad`,
  `ae_log_integral_exp_localRademacherSup_le_of_mul_le`,
  `ae_log_integral_exp_localRademacherSup_le_of_le_div`) holding almost surely over
  $S \sim P^{\otimes n}$ with $B = \sup_{w \in \mathcal{W}[0, r]} \mathrm{ess\,sup}_{z \sim P}
  |f(w, z) - f(w^*, z)|$.

## Main declarations

* `Papers.arxiv_2302_10726.log_integral_exp_localRademacherSup_le_quad`,
  `Papers.arxiv_2302_10726.log_integral_exp_localRademacherSup_le`,
  `Papers.arxiv_2302_10726.log_integral_exp_localRademacherSup_le_of_mul_le`,
  `Papers.arxiv_2302_10726.log_integral_exp_localRademacherSup_le_of_le_div`: samplewise
  logarithmic MGF bounds on `localRademacherSup`.
* `Papers.arxiv_2302_10726.localEssSupBound_le_four_mul_sq_div`,
  `Papers.arxiv_2302_10726.ae_forall_mem_localBall_abs_sub_le_localEssSupBound`: upper bound and
  uniform samplewise realization of `localEssSupBound` on `localBall W (H S) wStar 0 r`.
* `Papers.arxiv_2302_10726.ae_log_integral_exp_localRademacherSup_le_quad`,
  `Papers.arxiv_2302_10726.ae_log_integral_exp_localRademacherSup_le`,
  `Papers.arxiv_2302_10726.ae_log_integral_exp_localRademacherSup_le_of_mul_le`,
  `Papers.arxiv_2302_10726.ae_log_integral_exp_localRademacherSup_le_of_le_div`: Lemma
  `lem:local_chaining` under `HasLocalNormCondition`.

## Source correspondence

* `main.tex`:
  -  (lines 338–356):
    `log_integral_exp_localRademacherSup_le_quad`,
    `log_integral_exp_localRademacherSup_le`,
    `log_integral_exp_localRademacherSup_le_of_mul_le`,
    `log_integral_exp_localRademacherSup_le_of_le_div`,
    `ae_log_integral_exp_localRademacherSup_le_quad`,
    `ae_log_integral_exp_localRademacherSup_le`,
    `ae_log_integral_exp_localRademacherSup_le_of_mul_le`,
    `ae_log_integral_exp_localRademacherSup_le_of_le_div`.
  - , ,
    (lines 535–584): `localEssSupBound_le_four_mul_sq_div`,
    `ae_forall_mem_localBall_abs_sub_le_localEssSupBound`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal MatrixOrder NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2302_10726

/-! ### 1. Samplewise Local Chaining Logarithmic MGF Bounds -/

section SamplewiseLocalChaining

variable {d n : ℕ} {𝒵 : Type*}

private lemma integral_pi_rademacherMeasure_eq_expect_fin {n : ℕ} (Φ : (Fin n → ℝ) → ℝ) :
    ∫ ω, Φ ω ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) =
      𝔼 ε : Fin n → ℤˣ, Φ (fun i ↦ ((ε i : ℤ) : ℝ)) := by
  have h := ProbabilityTheory.integral_pi_rademacherMeasure_eq_expect (κ := Fin n) Φ
  dsimp only at h
  convert h

/-- **Samplewise division-free quadratic logarithmic MGF bound (`lem:local_chaining`)**:
valid for all `0 ≤ B` (including `B = 0`) and all `0 ≤ lam` whenever
`|f w (S i) - f wStar (S i)| ≤ B` on `w ∈ localBall W H wStar 0 r`. -/
theorem log_integral_exp_localRademacherSup_le_quad
    {W : Set (EuclideanSpace ℝ (Fin d))} {H : Matrix (Fin d) (Fin d) ℝ}
    {wStar : EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {S : Fin n → 𝒵} {L r B lam : ℝ} (hn : 1 ≤ n) (hH : H.PosSemidef) (hL : 0 < L)
    (hr : 0 ≤ r) (hB : 0 ≤ B) (hlam : 0 ≤ lam) (hwStar : wStar ∈ W)
    (hlip : ∀ u ∈ W, ∀ v ∈ W,
      ProbabilityTheory.empiricalExpectation S (fun z ↦ (f u z - f v z) ^ 2) ≤
        L ^ 2 * psdSeminormSq H (u - v))
    (hbound : ∀ w ∈ localBall W H wStar 0 r, ∀ i : Fin n, |f w (S i) - f wStar (S i)| ≤ B) :
    Real.log (∫ ε, Real.exp (lam * localRademacherSup f (localBall W H wStar 0 r) wStar S ε)
        ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)) ≤
      64 * lam * L * r * Real.sqrt ((d : ℝ) / n) +
        (lam ^ 2 * Real.exp (B * lam / n) / (2 * n)) *
          (128 * B * L * r * Real.sqrt ((d : ℝ) / n) + L ^ 2 * r ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let μ_rad : Measure (Fin n → ℝ) :=
    Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure
  let target : ℝ := 64 * lam * L * r * Real.sqrt ((d : ℝ) / n) +
    (lam ^ 2 * Real.exp (B * lam / n) / (2 * n)) *
      (128 * B * L * r * Real.sqrt ((d : ℝ) / n) + L ^ 2 * r ^ 2)
  change Real.log (∫ ε, Real.exp (lam * localRademacherSup f (localBall W H wStar 0 r) wStar S ε)
      ∂μ_rad) ≤ target
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · have htarget_nn : 0 ≤ target := by dsimp [target]; positivity
    simp only [zero_mul, Real.exp_zero, integral_const, probReal_univ, one_smul, Real.log_one]
    linarith
  let η : ℝ := δ / lam
  have hη_pos : 0 < η := div_pos hδ hlam_pos
  obtain ⟨F, hwStarF, hF_sub, hF_approx⟩ :=
    exists_finset_approx_localRademacherSup hH hL.le hr hwStar hlip hη_pos
  let Z_sum : (Fin n → ℝ) → ℝ := fun ε ↦
    F.sup' ⟨wStar, hwStarF⟩ (fun w ↦ ∑ i : Fin n, ε i * (f w (S i) - f wStar (S i)))
  have hZ_avg : ∀ ε : Fin n → ℝ,
      F.sup' ⟨wStar, hwStarF⟩ (fun w ↦
        rademacherMultiplierAvg S ε (fun z ↦ f w z - f wStar z)) =
      (n : ℝ)⁻¹ * Z_sum ε := fun ε ↦ by
    simp only [Z_sum, rademacherMultiplierAvg_apply]
    exact (Finset.mul₀_sup' (inv_nonneg.mpr hn_pos.le) _ F ⟨wStar, hwStarF⟩).symm
  have hbous := ProbabilityTheory.log_integral_exp_finset_sup'_rademacher_le_bousquet_quad
    F ⟨wStar, hwStarF⟩ (a := fun w i ↦ f w (S i) - f wStar (S i)) hB (div_nonneg hlam hn_pos.le)
    (fun w hwF i ↦ hbound w (hF_sub hwF) i)
  dsimp only at hbous
  have hexp_eq : ∀ ε : Fin n → ℝ, (lam / n) * Z_sum ε =
      lam * F.sup' ⟨wStar, hwStarF⟩ (fun w ↦
        rademacherMultiplierAvg S ε (fun z ↦ f w z - f wStar z)) := fun ε ↦ by
    rw [hZ_avg ε, div_eq_mul_inv, mul_assoc]
  have hEZ_le : (∫ ε, Z_sum ε ∂μ_rad) ≤ (n : ℝ) * (64 * L * r * Real.sqrt ((d : ℝ) / n)) := by
    have hbr := integral_pi_rademacherMeasure_eq_expect_fin Z_sum
    have hZ_eq_n : ∀ u : Fin n → ℤˣ, Z_sum (fun i ↦ ((u i : ℤ) : ℝ)) =
        (n : ℝ) * F.sup' ⟨wStar, hwStarF⟩ (fun w ↦
          rademacherMultiplierAvg S (fun i ↦ ((u i : ℤ) : ℝ)) (fun z ↦ f w z - f wStar z)) :=
      fun u ↦ by rw [hZ_avg, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    rw [hbr]
    simp_rw [hZ_eq_n, ← Finset.mul_expect]
    exact mul_le_mul_of_nonneg_left
      (expect_finset_sup'_rademacherMultiplierAvg_le hn hH hL hr hlip hwStarF hF_sub) hn_pos.le
  have hσ_le : F.sup' ⟨wStar, hwStarF⟩ (fun w ↦ ∑ i : Fin n, (f w (S i) - f wStar (S i)) ^ 2) ≤
      (n : ℝ) * L ^ 2 * r ^ 2 := by
    refine Finset.sup'_le _ _ fun w hwF ↦ ?_
    obtain ⟨hwW, _, hw_le⟩ := mem_localBall_iff.mp (hF_sub hwF)
    have hemp := hlip w hwW wStar hwStar
    rw [ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin,
      inv_mul_le_iff₀ hn_pos, ← psdSeminorm_sq hH] at hemp
    have hpow : psdSeminorm H (w - wStar) ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ (psdSeminorm_nonneg H _) hw_le 2
    have hpow_mul : (n : ℝ) * (L ^ 2 * psdSeminorm H (w - wStar) ^ 2) ≤
        (n : ℝ) * L ^ 2 * r ^ 2 :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (sq_nonneg L))
        (Nat.cast_nonneg n)).trans_eq (by ring)
    exact hemp.trans hpow_mul
  have hF_log_le : Real.log (∫ ε, Real.exp ((lam / n) * Z_sum ε) ∂μ_rad) ≤ target := by
    refine hbous.trans ?_
    have hexp_arg : B * (lam / n) = B * lam / n := (mul_div_assoc B lam n).symm
    rw [hexp_arg]
    have h1 : (lam / n) * (∫ ε, Z_sum ε ∂μ_rad) ≤
        64 * lam * L * r * Real.sqrt ((d : ℝ) / n) := by
      refine (mul_le_mul_of_nonneg_left hEZ_le (div_nonneg hlam hn_pos.le)).trans_eq ?_
      field_simp [hn_pos.ne']
    have h2 : ((lam / n) ^ 2 * Real.exp (B * lam / n) / 2) *
        (2 * B * (∫ ε, Z_sum ε ∂μ_rad) +
          F.sup' ⟨wStar, hwStarF⟩ (fun w ↦ ∑ i : Fin n, (f w (S i) - f wStar (S i)) ^ 2)) ≤
        (lam ^ 2 * Real.exp (B * lam / n) / (2 * n)) *
          (128 * B * L * r * Real.sqrt ((d : ℝ) / n) + L ^ 2 * r ^ 2) := by
      have hinner : 2 * B * (∫ ε, Z_sum ε ∂μ_rad) +
          F.sup' ⟨wStar, hwStarF⟩ (fun w ↦ ∑ i : Fin n, (f w (S i) - f wStar (S i)) ^ 2) ≤
          (n : ℝ) * (128 * B * L * r * Real.sqrt ((d : ℝ) / n) + L ^ 2 * r ^ 2) := by
        have h2B : 2 * B * (∫ ε, Z_sum ε ∂μ_rad) ≤
            (n : ℝ) * (128 * B * L * r * Real.sqrt ((d : ℝ) / n)) :=
          (mul_le_mul_of_nonneg_left hEZ_le (by positivity)).trans_eq (by ring)
        linarith
      refine (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq ?_
      field_simp [hn_pos.ne']
    dsimp [target]
    linarith
  have hbr_full := integral_pi_rademacherMeasure_eq_expect_fin
    (fun ε ↦ Real.exp (lam * localRademacherSup f (localBall W H wStar 0 r) wStar S ε))
  have hbr_F := integral_pi_rademacherMeasure_eq_expect_fin
    (fun ε ↦ Real.exp ((lam / n) * Z_sum ε))
  have hfull_pos : 0 < ∫ ε,
      Real.exp (lam * localRademacherSup f (localBall W H wStar 0 r) wStar S ε) ∂μ_rad := by
    rw [hbr_full, Fintype.expect_eq_sum_div_card]
    have hcard_pos : (0 : ℝ) < Fintype.card (Fin n → ℤˣ) := Nat.cast_pos.mpr Fintype.card_pos
    exact div_pos (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty) hcard_pos
  have hF_pos : 0 < ∫ ε, Real.exp ((lam / n) * Z_sum ε) ∂μ_rad := by
    rw [hbr_F, Fintype.expect_eq_sum_div_card]
    have hcard_pos : (0 : ℝ) < Fintype.card (Fin n → ℤˣ) := Nat.cast_pos.mpr Fintype.card_pos
    exact div_pos (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty) hcard_pos
  have hmgf_le : (∫ ε,
      Real.exp (lam * localRademacherSup f (localBall W H wStar 0 r) wStar S ε) ∂μ_rad) ≤
      Real.exp δ * ∫ ε, Real.exp ((lam / n) * Z_sum ε) ∂μ_rad := by
    rw [hbr_full, hbr_F, Finset.mul_expect]
    refine Finset.expect_le_expect fun u _ ↦ ?_
    rw [← Real.exp_add, hexp_eq]
    refine Real.exp_le_exp.mpr ?_
    have hle := sub_le_iff_le_add.mp (hF_approx u).1
    have hm := mul_le_mul_of_nonneg_left hle hlam_pos.le
    have hlam_η : lam * η = δ := mul_div_cancel₀ δ hlam_pos.ne'
    linarith
  have hlog_step := (Real.log_le_log hfull_pos hmgf_le).trans_eq
    (Real.log_mul (Real.exp_ne_zero δ) hF_pos.ne')
  rw [Real.log_exp] at hlog_step
  linarith

/-- **Samplewise quotient-form logarithmic MGF bound (`lem:local_chaining` first display)**:
exact paper display for `0 < B` and `0 ≤ lam`. -/
theorem log_integral_exp_localRademacherSup_le
    {W : Set (EuclideanSpace ℝ (Fin d))} {H : Matrix (Fin d) (Fin d) ℝ}
    {wStar : EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {S : Fin n → 𝒵} {L r B lam : ℝ} (hn : 1 ≤ n) (hH : H.PosSemidef) (hL : 0 < L)
    (hr : 0 ≤ r) (hB : 0 < B) (hlam : 0 ≤ lam) (hwStar : wStar ∈ W)
    (hlip : ∀ u ∈ W, ∀ v ∈ W,
      ProbabilityTheory.empiricalExpectation S (fun z ↦ (f u z - f v z) ^ 2) ≤
        L ^ 2 * psdSeminormSq H (u - v))
    (hbound : ∀ w ∈ localBall W H wStar 0 r, ∀ i : Fin n, |f w (S i) - f wStar (S i)| ≤ B) :
    Real.log (∫ ε, Real.exp (lam * localRademacherSup f (localBall W H wStar 0 r) wStar S ε)
        ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)) ≤
      64 * lam * L * r * Real.sqrt ((d : ℝ) / n) +
        (B ^ 2 * lam ^ 2 * Real.exp (B * lam / n) / (2 * n)) *
          ((128 * L * r / B) * Real.sqrt ((d : ℝ) / n) + L ^ 2 * r ^ 2 / B ^ 2) := by
  refine (log_integral_exp_localRademacherSup_le_quad hn hH hL hr hB.le hlam hwStar
    hlip hbound).trans_eq ?_
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hB_ne : B ≠ 0 := hB.ne'
  field_simp [hn_ne, hB_ne]

/-- **Samplewise logarithmic MGF bound under `B * lam ≤ n`** (`lem:local_chaining` second
display): division-free version valid for all `0 ≤ B`, `0 ≤ lam`, and `B * lam ≤ n`. -/
theorem log_integral_exp_localRademacherSup_le_of_mul_le
    {W : Set (EuclideanSpace ℝ (Fin d))} {H : Matrix (Fin d) (Fin d) ℝ}
    {wStar : EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {S : Fin n → 𝒵} {L r B lam : ℝ} (hn : 1 ≤ n) (hH : H.PosSemidef) (hL : 0 < L)
    (hr : 0 ≤ r) (hB : 0 ≤ B) (hlam : 0 ≤ lam) (hBlam : B * lam ≤ n) (hwStar : wStar ∈ W)
    (hlip : ∀ u ∈ W, ∀ v ∈ W,
      ProbabilityTheory.empiricalExpectation S (fun z ↦ (f u z - f v z) ^ 2) ≤
        L ^ 2 * psdSeminormSq H (u - v))
    (hbound : ∀ w ∈ localBall W H wStar 0 r, ∀ i : Fin n, |f w (S i) - f wStar (S i)| ≤ B) :
    Real.log (∫ ε, Real.exp (lam * localRademacherSup f (localBall W H wStar 0 r) wStar S ε)
        ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)) ≤
      64 * (1 + Real.exp 1) * lam * L * r * Real.sqrt ((d : ℝ) / n) +
        Real.exp 1 * lam ^ 2 * L ^ 2 * r ^ 2 / (2 * n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hexp_le : Real.exp (B * lam / n) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr ((div_le_one hn_pos).mpr hBlam)
  have hquad :=
    log_integral_exp_localRademacherSup_le_quad hn hH hL hr hB hlam hwStar hlip hbound
  have h1 : (lam ^ 2 * Real.exp (B * lam / n) / (2 * n)) *
      (128 * B * L * r * Real.sqrt ((d : ℝ) / n) + L ^ 2 * r ^ 2) ≤
      (lam ^ 2 * Real.exp 1 / (2 * n)) *
        (128 * B * L * r * Real.sqrt ((d : ℝ) / n) + L ^ 2 * r ^ 2) := by
    gcongr
  have h2 : (lam ^ 2 * Real.exp 1 / (2 * n)) * (128 * B * L * r * Real.sqrt ((d : ℝ) / n)) ≤
      64 * Real.exp 1 * lam * L * r * Real.sqrt ((d : ℝ) / n) := by
    have hBlam_div : B * lam / n ≤ 1 := (div_le_one hn_pos).mpr hBlam
    have hrew : (lam ^ 2 * Real.exp 1 / (2 * n)) *
        (128 * B * L * r * Real.sqrt ((d : ℝ) / n)) =
        (B * lam / n) * (64 * Real.exp 1 * lam * L * r * Real.sqrt ((d : ℝ) / n)) := by
      field_simp [hn_pos.ne']
      ring
    rw [hrew]
    exact mul_le_of_le_one_left (by positivity) hBlam_div
  calc
    Real.log (∫ ε, Real.exp (lam * localRademacherSup f (localBall W H wStar 0 r) wStar S ε)
        ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure))
      ≤ 64 * lam * L * r * Real.sqrt ((d : ℝ) / n) +
          (lam ^ 2 * Real.exp (B * lam / n) / (2 * n)) *
            (128 * B * L * r * Real.sqrt ((d : ℝ) / n) + L ^ 2 * r ^ 2) := hquad
    _ ≤ 64 * lam * L * r * Real.sqrt ((d : ℝ) / n) +
          (lam ^ 2 * Real.exp 1 / (2 * n)) *
            (128 * B * L * r * Real.sqrt ((d : ℝ) / n) + L ^ 2 * r ^ 2) :=
        add_le_add_right h1 _
    _ ≤ 64 * lam * L * r * Real.sqrt ((d : ℝ) / n) +
          (64 * Real.exp 1 * lam * L * r * Real.sqrt ((d : ℝ) / n) +
            Real.exp 1 * lam ^ 2 * L ^ 2 * r ^ 2 / (2 * n)) := by
        rw [mul_add]
        have htail : (lam ^ 2 * Real.exp 1 / (2 * n)) * (L ^ 2 * r ^ 2) =
            Real.exp 1 * lam ^ 2 * L ^ 2 * r ^ 2 / (2 * n) := by ring
        linarith
    _ = 64 * (1 + Real.exp 1) * lam * L * r * Real.sqrt ((d : ℝ) / n) +
          Real.exp 1 * lam ^ 2 * L ^ 2 * r ^ 2 / (2 * n) := by ring

/-- **Samplewise logarithmic MGF bound under `lam ≤ n / B`** (`0 < B`, `0 ≤ lam`). -/
theorem log_integral_exp_localRademacherSup_le_of_le_div
    {W : Set (EuclideanSpace ℝ (Fin d))} {H : Matrix (Fin d) (Fin d) ℝ}
    {wStar : EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {S : Fin n → 𝒵} {L r B lam : ℝ} (hn : 1 ≤ n) (hH : H.PosSemidef) (hL : 0 < L)
    (hr : 0 ≤ r) (hB : 0 < B) (hlam : 0 ≤ lam) (hlam_le : lam ≤ n / B) (hwStar : wStar ∈ W)
    (hlip : ∀ u ∈ W, ∀ v ∈ W,
      ProbabilityTheory.empiricalExpectation S (fun z ↦ (f u z - f v z) ^ 2) ≤
        L ^ 2 * psdSeminormSq H (u - v))
    (hbound : ∀ w ∈ localBall W H wStar 0 r, ∀ i : Fin n, |f w (S i) - f wStar (S i)| ≤ B) :
    Real.log (∫ ε, Real.exp (lam * localRademacherSup f (localBall W H wStar 0 r) wStar S ε)
        ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)) ≤
      64 * (1 + Real.exp 1) * lam * L * r * Real.sqrt ((d : ℝ) / n) +
        Real.exp 1 * lam ^ 2 * L ^ 2 * r ^ 2 / (2 * n) :=
  log_integral_exp_localRademacherSup_le_of_mul_le hn hH hL hr hB.le hlam
    (by rw [mul_comm]; exact (le_div_iff₀ hB).mp hlam_le) hwStar hlip hbound

end SamplewiseLocalChaining

/-! ### 2. Essential-Supremum Envelope Properties and Probabilistic Lemma `lem:local_chaining` -/

section ProbabilisticLocalChaining

variable {d n : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- Nonnegativity of `localEssSupBound P f A wStar`. -/
theorem localEssSupBound_nonneg (P : Measure 𝒵) (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (wStar : EuclideanSpace ℝ (Fin d)) :
    0 ≤ localEssSupBound P f A wStar := by
  rw [localEssSupBound_def]
  exact Real.sSup_nonneg (by rintro _ ⟨w, _, rfl⟩; exact ENNReal.toReal_nonneg)

/-- Under `HasLocalNormCondition`, `localEssSupBound P f A wStar ≤ 4 * L ^ 2 / σ` for every subset
`A ⊆ W` and `wStar ∈ W`. -/
theorem localEssSupBound_le_four_mul_sq_div {P : Measure 𝒵}
    {W A : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ} {σ L : ℝ}
    (h : HasLocalNormCondition P W f H σ L) (hA : A ⊆ W)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ W) :
    localEssSupBound P f A wStar ≤ 4 * L ^ 2 / σ := by
  obtain ⟨_, _, _, _, hσ, hL, _, _, _, _, _, _⟩ := hasLocalNormCondition_iff.mp h
  have hM : 0 ≤ 4 * L ^ 2 / σ := by positivity
  rw [localEssSupBound_def]
  rcases A.eq_empty_or_nonempty with rfl | hA_ne
  · simp [hM]
  · refine csSup_le (hA_ne.image _) ?_
    rintro _ ⟨w, hwA, rfl⟩
    have hae := ae_abs_sub_le_four_mul_sq_div h hwStar (hA hwA)
    have hess : essSup (fun z ↦ ENNReal.ofReal |f w z - f wStar z|) P ≤
        ENNReal.ofReal (4 * L ^ 2 / σ) :=
      essSup_le_of_ae_le _ (hae.mono fun z hz ↦ ENNReal.ofReal_le_ofReal hz)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hess).trans_eq (ENNReal.toReal_ofReal hM)

/-- Under `HasLocalNormCondition`, almost surely over $S \sim P^{\otimes n}$, every point
`w ∈ localBall W (H S) wStar 0 r` and every coordinate `i : Fin n` satisfies
`|f w (S i) - f wStar (S i)| ≤ localEssSupBound P f (localBall W (H S) wStar 0 r) wStar`. -/
theorem ae_forall_mem_localBall_abs_sub_le_localEssSupBound {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ} {σ L : ℝ}
    (h : HasLocalNormCondition P W f H σ L)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ W) {r : ℝ} (hr : 0 ≤ r) :
    ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ P),
      ∀ w ∈ localBall W (H S) wStar 0 r, ∀ i : Fin n,
        |f w (S i) - f wStar (S i)| ≤
          localEssSupBound P f (localBall W (H S) wStar 0 r) wStar := by
  obtain ⟨hP, _, _, hW_conv, hσ, hL, _, _, _, _, hH_psd, hae⟩ := hasLocalNormCondition_iff.mp h
  have : IsProbabilityMeasure P := hP
  obtain ⟨W₀, hW₀_count, hW₀_sub, hW₀_dense⟩ := TopologicalSpace.exists_countable_dense_subset W
  let e : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u ↦ (essSup (fun z ↦ ENNReal.ofReal |f u z - f wStar z|) P).toReal
  have he_bdd : ∀ u ∈ W,
      essSup (fun z ↦ ENNReal.ofReal |f u z - f wStar z|) P ≠ ⊤ := fun u hu ↦ by
    have hae_u := ae_abs_sub_le_four_mul_sq_div h hwStar hu
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (essSup_le_of_ae_le _ (hae_u.mono fun z hz ↦ ENNReal.ofReal_le_ofReal hz))
  have hae_W₀ : ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ P),
      ∀ u ∈ W₀, ∀ i : Fin n, |f u (S i) - f wStar (S i)| ≤ e u := by
    rw [eventually_countable_ball hW₀_count]
    intro u hu₀
    rw [eventually_all]
    intro i
    have hae_z : ∀ᵐ z ∂P, |f u z - f wStar z| ≤ e u := by
      filter_upwards [ae_le_essSup (f := fun z ↦ ENNReal.ofReal |f u z - f wStar z|)] with z hz
      exact (ENNReal.toReal_ofReal (abs_nonneg _)).symm.trans_le
        (ENNReal.toReal_mono (he_bdd u (hW₀_sub hu₀)) hz)
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) i).quasiMeasurePreserving
      |>.tendsto_ae hae_z
  filter_upwards [hae, hae_W₀] with S hS hSW₀ w hw i
  have hB_bdd : BddAbove (e '' localBall W (H S) wStar 0 r) := by
    refine ⟨4 * L ^ 2 / σ, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hae_u := ae_abs_sub_le_four_mul_sq_div h hwStar (mem_localBall_iff.mp hu).1
    have hess : essSup (fun z ↦ ENNReal.ofReal |f u z - f wStar z|) P ≤
        ENNReal.ofReal (4 * L ^ 2 / σ) :=
      essSup_le_of_ae_le _ (hae_u.mono fun z hz ↦ ENNReal.ofReal_le_ofReal hz)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hess).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  rcases hr.eq_or_lt with rfl | hr_pos
  · obtain ⟨hwW, h0, hle0⟩ := mem_localBall_iff.mp hw
    have hsemi0 : psdSeminorm (H S) (w - wStar) = 0 := le_antisymm hle0 h0
    have hsq0 : psdSeminormSq (H S) (w - wStar) = 0 := by
      rw [← psdSeminorm_sq (hH_psd S), hsemi0, sq, zero_mul]
    have hemp0 : ProbabilityTheory.empiricalExpectation S (fun z ↦ (f w z - f wStar z) ^ 2) ≤ 0 :=
      (hS.2 w hwW wStar hwStar).trans_eq (by rw [hsq0, mul_zero])
    have hpt_sq := (sq_sub_le_card_mul_empiricalExpectation_sq f S w wStar i).trans
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hemp0)
    have hdiff0 : f w (S i) - f wStar (S i) = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hpt_sq (sq_nonneg _))
    rw [hdiff0, abs_zero]
    exact localEssSupBound_nonneg P f _ wStar
  · have hcont_g : ContinuousOn (fun x ↦ |f x (S i) - f wStar (S i)|) W :=
      continuous_abs.comp_continuousOn
        ((continuousOn_loss_of_empiricalExpectation_sq_le (hH_psd S) hL.le hS.2 i).sub
          continuousOn_const)
    let B : ℝ := localEssSupBound P f (localBall W (H S) wStar 0 r) wStar
    have hseg_le : ∀ θ : ℝ, 0 ≤ θ → θ < 1 →
        |f (θ • w + (1 - θ) • wStar) (S i) - f wStar (S i)| ≤ B := fun θ hθ0 hθ1 ↦ by
      let wθ : EuclideanSpace ℝ (Fin d) := θ • w + (1 - θ) • wStar
      have hwW : w ∈ W := (mem_localBall_iff.mp hw).1
      have hwθ_mem : wθ ∈ W := hW_conv hwW hwStar hθ0 (sub_nonneg.mpr hθ1.le) (by ring)
      have hwθ_sub : wθ - wStar = θ • (w - wStar) := by
        ext j; simp [wθ]; ring
      have hwθ_lt : psdSeminorm (H S) (wθ - wStar) < r := by
        rw [hwθ_sub, psdSeminorm_apply, psdSeminormSq_smul, Real.sqrt_mul (sq_nonneg θ),
          Real.sqrt_sq hθ0, ← psdSeminorm_apply]
        have hw_le : psdSeminorm (H S) (w - wStar) ≤ r := (mem_localBall_iff.mp hw).2.2
        calc
          θ * psdSeminorm (H S) (w - wStar) ≤ θ * r := mul_le_mul_of_nonneg_left hw_le hθ0
          _ < 1 * r := mul_lt_mul_of_pos_right hθ1 hr_pos
          _ = r := one_mul r
      let U : Set (EuclideanSpace ℝ (Fin d)) := {x | psdSeminorm (H S) (x - wStar) < r}
      have hU_open : IsOpen U := isOpen_lt
        ((continuous_psdSeminorm (hH_psd S)).comp (continuous_id.sub continuous_const))
        continuous_const
      have hwθ_U : wθ ∈ U := hwθ_lt
      have : (𝓝[W₀] wθ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hW₀_dense hwθ_mem)
      have hwithin : ContinuousWithinAt (fun x ↦ |f x (S i) - f wStar (S i)|) W₀ wθ :=
        (hcont_g wθ hwθ_mem).mono hW₀_sub
      have hev : ∀ᶠ x in 𝓝[W₀] wθ, |f x (S i) - f wStar (S i)| ≤ B := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (hU_open.mem_nhds hwθ_U)] with x hx₀ hxU
        have hx_ball : x ∈ localBall W (H S) wStar 0 r :=
          ⟨hW₀_sub hx₀, psdSeminorm_nonneg (H S) _, le_of_lt hxU⟩
        exact (hSW₀ x hx₀ i).trans (le_csSup hB_bdd ⟨x, hx_ball, rfl⟩)
      exact le_of_tendsto hwithin.tendsto hev
    let γ_seg : ℝ → EuclideanSpace ℝ (Fin d) := fun θ ↦ θ • w + (1 - θ) • wStar
    have hγ_cont : Continuous γ_seg := by
      dsimp [γ_seg]; fun_prop
    have hγ_maps : MapsTo γ_seg (Ioo (0 : ℝ) 1) W := fun θ hθ ↦
      hW_conv (mem_localBall_iff.mp hw).1 hwStar hθ.1.le (sub_nonneg.mpr hθ.2.le) (by ring)
    have hγ1 : γ_seg 1 = w := by simp [γ_seg]
    have htend_θ : Tendsto γ_seg (𝓝[<] (1 : ℝ)) (𝓝[W] w) := by
      rw [← hγ1]
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ_seg
        hγ_cont.continuousWithinAt
        (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with θ hθ using hγ_maps hθ)
    have htend_val : Tendsto (fun θ ↦ |f (γ_seg θ) (S i) - f wStar (S i)|)
        (𝓝[<] (1 : ℝ)) (𝓝 |f w (S i) - f wStar (S i)|) :=
      (hcont_g w (mem_localBall_iff.mp hw).1).tendsto.comp htend_θ
    exact le_of_tendsto htend_val
      (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with θ hθ using hseg_le θ hθ.1.le hθ.2)

/-- **Probabilistic Lemma `lem:local_chaining` (division-free quadratic form)**:
under `HasLocalNormCondition P W f H σ L` and `wStar ∈ W`, for every `r ≥ 0` and `lam ≥ 0`,
almost surely over $S \sim P^{\otimes n}$, the local Rademacher logarithmic MGF satisfies the
quadratic bound with `B = localEssSupBound P f (localBall W (H S) wStar 0 r) wStar` (valid even if
`B = 0`). -/
theorem ae_log_integral_exp_localRademacherSup_le_quad {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ} {σ L r lam : ℝ}
    (h : HasLocalNormCondition P W f H σ L)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ W) (hr : 0 ≤ r) (hlam : 0 ≤ lam) :
    ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ P),
      let B := localEssSupBound P f (localBall W (H S) wStar 0 r) wStar
      Real.log (∫ ε, Real.exp (lam * localRademacherSup f (localBall W (H S) wStar 0 r) wStar S ε)
          ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)) ≤
        64 * lam * L * r * Real.sqrt ((d : ℝ) / n) +
          (lam ^ 2 * Real.exp (B * lam / n) / (2 * n)) *
            (128 * B * L * r * Real.sqrt ((d : ℝ) / n) + L ^ 2 * r ^ 2) := by
  obtain ⟨hP, hn, _, _, _, hL, _, _, _, _, hH_psd, hae⟩ := hasLocalNormCondition_iff.mp h
  have : IsProbabilityMeasure P := hP
  filter_upwards [hae, ae_forall_mem_localBall_abs_sub_le_localEssSupBound h hwStar hr]
    with S hS hSB
  exact log_integral_exp_localRademacherSup_le_quad hn (hH_psd S) hL hr
    (localEssSupBound_nonneg P f _ wStar) hlam hwStar hS.2 hSB

/-- **Probabilistic Lemma `lem:local_chaining` (first display, quotient form)**:
under `HasLocalNormCondition P W f H σ L` and `wStar ∈ W`, for every `r ≥ 0` and `lam ≥ 0`,
almost surely over $S \sim P^{\otimes n}$, whenever
`0 < localEssSupBound P f (localBall W (H S) wStar 0 r) wStar`, the exact quotient display of
Lemma `lem:local_chaining` holds. -/
theorem ae_log_integral_exp_localRademacherSup_le {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ} {σ L r lam : ℝ}
    (h : HasLocalNormCondition P W f H σ L)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ W) (hr : 0 ≤ r) (hlam : 0 ≤ lam) :
    ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ P),
      let B := localEssSupBound P f (localBall W (H S) wStar 0 r) wStar
      0 < B →
        Real.log (∫ ε,
            Real.exp (lam * localRademacherSup f (localBall W (H S) wStar 0 r) wStar S ε)
            ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)) ≤
          64 * lam * L * r * Real.sqrt ((d : ℝ) / n) +
            (B ^ 2 * lam ^ 2 * Real.exp (B * lam / n) / (2 * n)) *
              ((128 * L * r / B) * Real.sqrt ((d : ℝ) / n) + L ^ 2 * r ^ 2 / B ^ 2) := by
  obtain ⟨hP, hn, _, _, _, hL, _, _, _, _, hH_psd, hae⟩ := hasLocalNormCondition_iff.mp h
  have : IsProbabilityMeasure P := hP
  filter_upwards [hae, ae_forall_mem_localBall_abs_sub_le_localEssSupBound h hwStar hr]
    with S hS hSB
  dsimp only
  intro hB_pos
  exact log_integral_exp_localRademacherSup_le hn (hH_psd S) hL hr hB_pos hlam hwStar hS.2 hSB

/-- **Probabilistic Lemma `lem:local_chaining` (second display, division-free `B * lam ≤ n`
form)**: under `HasLocalNormCondition P W f H σ L` and `wStar ∈ W`, for every `r ≥ 0` and
`lam ≥ 0`, almost surely over $S \sim P^{\otimes n}$, if
`localEssSupBound P f (localBall W (H S) wStar 0 r) wStar * lam ≤ n`, then
`log E_ε exp(lam * sup_{w ∈ W[0, r]} P_n ε (f(w, Z) - f(wStar, Z))) ≤
64 * (1 + exp 1) * lam * L * r * √(d / n) + exp 1 * lam ^ 2 * L ^ 2 * r ^ 2 / (2 * n)`. -/
theorem ae_log_integral_exp_localRademacherSup_le_of_mul_le {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ} {σ L r lam : ℝ}
    (h : HasLocalNormCondition P W f H σ L)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ W) (hr : 0 ≤ r) (hlam : 0 ≤ lam) :
    ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ P),
      localEssSupBound P f (localBall W (H S) wStar 0 r) wStar * lam ≤ n →
        Real.log (∫ ε,
            Real.exp (lam * localRademacherSup f (localBall W (H S) wStar 0 r) wStar S ε)
            ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)) ≤
          64 * (1 + Real.exp 1) * lam * L * r * Real.sqrt ((d : ℝ) / n) +
            Real.exp 1 * lam ^ 2 * L ^ 2 * r ^ 2 / (2 * n) := by
  obtain ⟨hP, hn, _, _, _, hL, _, _, _, _, hH_psd, hae⟩ := hasLocalNormCondition_iff.mp h
  have : IsProbabilityMeasure P := hP
  filter_upwards [hae, ae_forall_mem_localBall_abs_sub_le_localEssSupBound h hwStar hr]
    with S hS hSB hBlam
  exact log_integral_exp_localRademacherSup_le_of_mul_le hn (hH_psd S) hL hr
    (localEssSupBound_nonneg P f _ wStar) hlam hBlam hwStar hS.2 hSB

/-- **Probabilistic Lemma `lem:local_chaining` (second display, `lam ≤ n / B` form)**:
almost surely over $S \sim P^{\otimes n}$, whenever `0 < B` and `lam ≤ n / B` for
`B = localEssSupBound P f (localBall W (H S) wStar 0 r) wStar`, the simplified bound holds. -/
theorem ae_log_integral_exp_localRademacherSup_le_of_le_div {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ} {σ L r lam : ℝ}
    (h : HasLocalNormCondition P W f H σ L)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ W) (hr : 0 ≤ r) (hlam : 0 ≤ lam) :
    ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ P),
      let B := localEssSupBound P f (localBall W (H S) wStar 0 r) wStar
      0 < B → lam ≤ n / B →
        Real.log (∫ ε,
            Real.exp (lam * localRademacherSup f (localBall W (H S) wStar 0 r) wStar S ε)
            ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)) ≤
          64 * (1 + Real.exp 1) * lam * L * r * Real.sqrt ((d : ℝ) / n) +
            Real.exp 1 * lam ^ 2 * L ^ 2 * r ^ 2 / (2 * n) := by
  filter_upwards [ae_log_integral_exp_localRademacherSup_le_of_mul_le h hwStar hr hlam]
    with S hS
  dsimp only
  intro hB hlam_le
  exact hS (by rw [mul_comm]; exact (le_div_iff₀ hB).mp hlam_le)

end ProbabilisticLocalChaining

end Papers.arxiv_2302_10726

end
