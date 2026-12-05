module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Muttenthaler, Robert A. Vandermeulen,
   Qiuyi Zhang, Thomas Unterthiner, Klaus-Robert Müller, "Set Learning for Accurate and
   Calibrated Models", arXiv:2307.02245 (v1), https://arxiv.org/abs/2307.02245v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02245.ToySetting

/-!
# Toy Low-Entropy Region Minimizer Theorem (Theorem 1)

Formalizes Section 4 and Appendix D Theorem 1 of Muttenthaler et al., *Set Learning for Accurate
and Calibrated Models* (`arXiv:2307.02245v1`):

1. Existence of global minimizers `f_ε` of `okoExpectedHardRisk (toyOkoSamplePMF ε ...)` for every
   `ε ∈ (0, 1)`.
2. Quantitative coercivity and asymptotic convergence of single-example softmax predictions
   `softmax(f_ε(0)) → ![1/2, 1/2]`, `softmax(f_ε(1)) → ![2/3, 1/3]`, and
   `softmax(f_ε(2)) → ![1/3, 2/3]` as `ε → 0⁺`.

## Main declarations

- `Papers.arxiv_2307_02245.exists_isMinOn_okoExpectedHardRisk_toy`: existence of `f_ε` for
  `ε ∈ (0, 1)`.
- `Papers.arxiv_2307_02245.tendsto_softmax_of_isMinOn_okoExpectedHardRisk_toy`: asymptotic limits
  as `ε → 0⁺`.

## Source correspondence

- Section 4, Theorem 1, and
  Appendix D of `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Finset

namespace Papers.arxiv_2307_02245

section CoercivityAndBounds

private lemma log_four_le_phi0_add_phi1 (t : ℝ) :
    Real.log 4 ≤ phi0 t + phi1 t := by
  rw [phi0_def, phi1_def]
  have hexp : 4 * Real.exp t ≤ (1 + Real.exp t) ^ 2 := by
    nlinarith [sq_nonneg (Real.exp t - 1)]
  have hlog := Real.log_le_log (by positivity) hexp
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero t), Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog
  linarith

private lemma phi0_add_phi1_sub_log_four (t : ℝ) :
    phi0 t + phi1 t - Real.log 4 =
      Real.log (1 + (Real.exp t - 1) ^ 2 / (4 * Real.exp t)) := by
  rw [phi0_def, phi1_def]
  have hp : 0 < Real.exp t := Real.exp_pos t
  have h1 : 1 + (Real.exp t - 1) ^ 2 / (4 * Real.exp t) =
      (1 + Real.exp t) ^ 2 / (4 * Real.exp t) := by
    field_simp [hp.ne']
    ring
  rw [h1, Real.log_div (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by norm_num) hp.ne', Real.log_exp]
  ring

private lemma gQ2_ge_log_27_div_4 (t : ℝ) :
    Real.log (27 / 4) ≤ gQ2 t := by
  rw [gQ2_eq]
  have hp : 0 < Real.exp t := Real.exp_pos t
  have hpoly : (1 + Real.exp t) ^ 3 - (27 / 4) * Real.exp t =
      (Real.exp t - 1 / 2) ^ 2 * (Real.exp t + 4) := by ring
  have hge : (27 / 4 : ℝ) * Real.exp t ≤ (1 + Real.exp t) ^ 3 := by
    nlinarith [sq_nonneg (Real.exp t - 1 / 2)]
  have hlog := Real.log_le_log (by positivity) hge
  rw [Real.log_mul (by norm_num) hp.ne', Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog
  linarith

private lemma gQ2_sub_log_27_div_4_ge (t : ℝ) :
    Real.log (1 + 4 * (Real.exp t - 1 / 2) ^ 2 / 27) ≤ gQ2 t - Real.log (27 / 4) := by
  rw [gQ2_eq]
  have hp : 0 < Real.exp t := Real.exp_pos t
  have hpoly : (1 + Real.exp t) ^ 3 / ((27 / 4) * Real.exp t) =
      1 + 4 * (Real.exp t - 1 / 2) ^ 2 * (Real.exp t + 4) / (27 * Real.exp t) := by
    field_simp [hp.ne']
    ring
  have hle : 1 + 4 * (Real.exp t - 1 / 2) ^ 2 / 27 ≤
      (1 + Real.exp t) ^ 3 / ((27 / 4) * Real.exp t) := by
    rw [hpoly]
    have hmul : 1 ≤ (Real.exp t + 4) / Real.exp t := by
      rw [le_div_iff₀ hp]
      linarith
    have hnonneg : 0 ≤ 4 * (Real.exp t - 1 / 2) ^ 2 / 27 := by positivity
    calc
      1 + 4 * (Real.exp t - 1 / 2) ^ 2 / 27
          = 1 + (4 * (Real.exp t - 1 / 2) ^ 2 / 27) * 1 := by ring
      _ ≤ 1 + (4 * (Real.exp t - 1 / 2) ^ 2 / 27) * ((Real.exp t + 4) / Real.exp t) := by
            gcongr
      _ = 1 + 4 * (Real.exp t - 1 / 2) ^ 2 * (Real.exp t + 4) / (27 * Real.exp t) := by ring
  have hlog := Real.log_le_log (by positivity) hle
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by norm_num) hp.ne', Real.log_exp] at hlog
  push_cast at hlog
  linarith

private lemma log_four_eq_two_mul_log_two : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
  norm_num

private lemma toyQ1_ge (ε a₀ : ℝ) (hε1 : ε ≤ 1) :
    toyQ1 ε 0 ≤ toyQ1 ε a₀ := by
  rw [toyQ1_def, toyQ1_def, mul_zero, show phi0 0 + phi1 0 = Real.log 4 by
    rw [phi0_def, phi1_def, Real.exp_zero, log_four_eq_two_mul_log_two]
    norm_num; ring]
  exact mul_le_mul_of_nonneg_left (log_four_le_phi0_add_phi1 _)
    (div_nonneg (pow_nonneg (sub_nonneg.mpr hε1) 3) (by norm_num))

private lemma toyQ2_ge (ε : ℝ) (hε0 : 0 ≤ ε) (a : ℝ × ℝ × ℝ) :
    ε * (1 - ε) ^ 2 * Real.log (27 / 4) ≤ toyQ2 ε a := by
  rw [toyQ2_def]
  have h2 : 2 * Real.log (27 / 4) ≤ gQ2 (2 * a.1 + a.2.1) + gQ2 (-(2 * a.1 + a.2.2)) := by
    linarith [gQ2_ge_log_27_div_4 (2 * a.1 + a.2.1), gQ2_ge_log_27_div_4 (-(2 * a.1 + a.2.2))]
  have hle := mul_le_mul_of_nonneg_left h2
    (div_nonneg (mul_nonneg hε0 (sq_nonneg (1 - ε))) (by norm_num : (0 : ℝ) ≤ 2))
  linarith

private lemma toyQ2_at_star (ε : ℝ) :
    toyQ2 ε (0, -Real.log 2, Real.log 2) = ε * (1 - ε) ^ 2 * Real.log (27 / 4) := by
  have hg : gQ2 (-Real.log 2) = Real.log (27 / 4) := by
    rw [gQ2_eq, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hpow : (1 + (2 : ℝ)⁻¹) ^ (3 : ℕ) = (27 / 4 : ℝ) * (2 : ℝ)⁻¹ := by norm_num
    rw [show 3 * Real.log (1 + (2 : ℝ)⁻¹) = ((3 : ℕ) : ℝ) * Real.log (1 + 2⁻¹) by norm_num,
      ← Real.log_pow, hpow, Real.log_mul (by norm_num) (by norm_num), Real.log_inv]
    ring
  rw [toyQ2_def]
  simp only [mul_zero, zero_add, hg]
  ring

private lemma toyQ3_nonneg (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (a : ℝ × ℝ × ℝ) :
    0 ≤ toyQ3 ε a := by
  rw [toyQ3_def]
  have h1 : 0 ≤ ε ^ 2 * (1 - ε) / 2 :=
    div_nonneg (mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr hε1)) (by norm_num)
  have h2 : 0 ≤ ε ^ 3 / 2 := div_nonneg (pow_nonneg hε0 3) (by norm_num)
  have hs1 : 0 ≤ phi0 (a.1 + 2 * a.2.1) + 2 * phi0 (a.1 + a.2.1 + a.2.2) +
      phi1 (a.1 + 2 * a.2.2) + 2 * phi1 (a.1 + a.2.1 + a.2.2) := by
    linarith [phi0_nonneg (a.1 + 2 * a.2.1), phi0_nonneg (a.1 + a.2.1 + a.2.2),
      phi1_nonneg (a.1 + 2 * a.2.2), phi1_nonneg (a.1 + a.2.1 + a.2.2)]
  have hs2 : 0 ≤ phi0 (2 * a.2.1 + a.2.2) + phi1 (a.2.1 + 2 * a.2.2) :=
    add_nonneg (phi0_nonneg _) (phi1_nonneg _)
  exact add_nonneg (mul_nonneg h1 hs1) (mul_nonneg h2 hs2)

private lemma continuous_phi0 : Continuous phi0 := by
  rw [show phi0 = fun t ↦ Real.log (1 + Real.exp t) from rfl]
  refine Continuous.log (by fun_prop) fun t ↦ by positivity

private lemma continuous_phi1 : Continuous phi1 := by
  rw [show phi1 = fun t ↦ phi0 t - t from rfl]
  exact continuous_phi0.sub continuous_id

private lemma continuous_gQ2 : Continuous gQ2 := by
  rw [show gQ2 = fun t ↦ 2 * phi0 t + phi1 t from rfl]
  exact (continuous_const.mul continuous_phi0).add continuous_phi1

private lemma continuous_toyRiskPoly (ε : ℝ) : Continuous (toyRiskPoly ε) := by
  have hc0 : Continuous (fun a : ℝ × ℝ × ℝ ↦ a.1) := continuous_fst
  have hc1 : Continuous (fun a : ℝ × ℝ × ℝ ↦ a.2.1) := continuous_fst.comp continuous_snd
  have hc2 : Continuous (fun a : ℝ × ℝ × ℝ ↦ a.2.2) := continuous_snd.comp continuous_snd
  have hq1 : Continuous (fun a : ℝ × ℝ × ℝ ↦ toyQ1 ε a.1) :=
    continuous_const.mul
      ((continuous_phi0.comp (continuous_const.mul hc0)).add
        (continuous_phi1.comp (continuous_const.mul hc0)))
  have hq2 : Continuous (fun a : ℝ × ℝ × ℝ ↦ toyQ2 ε a) :=
    continuous_const.mul
      ((continuous_gQ2.comp ((continuous_const.mul hc0).add hc1)).add
        (continuous_gQ2.comp (((continuous_const.mul hc0).add hc2).neg)))
  have hq3 : Continuous (fun a : ℝ × ℝ × ℝ ↦ toyQ3 ε a) := by
    refine Continuous.add (continuous_const.mul ?_) (continuous_const.mul ?_)
    · exact (((continuous_phi0.comp (hc0.add (continuous_const.mul hc1))).add
        (continuous_const.mul (continuous_phi0.comp ((hc0.add hc1).add hc2)))).add
        (continuous_phi1.comp (hc0.add (continuous_const.mul hc2)))).add
        (continuous_const.mul (continuous_phi1.comp ((hc0.add hc1).add hc2)))
    · exact (continuous_phi0.comp ((continuous_const.mul hc1).add hc2)).add
        (continuous_phi1.comp (hc1.add (continuous_const.mul hc2)))
  exact (hq1.add hq2).add hq3

end CoercivityAndBounds

section MainTheorem

/-- First part of Theorem 1: for every `ε ∈ (0, 1)`, there exists
`f_ε : Fin 3 → Fin 2 → ℝ` minimizing `okoExpectedHardRisk (toyOkoSamplePMF ε ...)`. -/
theorem exists_isMinOn_okoExpectedHardRisk_toy (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ f : Fin 3 → Fin 2 → ℝ,
      IsMinOn (fun g ↦ okoExpectedHardRisk (toyOkoSamplePMF ε hε0.le hε1.le) g) Set.univ f := by
  let M₀ : ℝ := toyRiskPoly ε (0, 0, 0)
  have hM0_nn : 0 ≤ M₀ := by
    change 0 ≤ toyRiskPoly ε (0, 0, 0)
    rw [toyRiskPoly_def]
    have hq1 : 0 ≤ toyQ1 ε 0 := by
      rw [toyQ1_def]
      exact mul_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr hε1.le) 3) (by norm_num))
        (add_nonneg (phi0_nonneg _) (phi1_nonneg _))
    have hq2 : 0 ≤ toyQ2 ε (0, 0, 0) :=
      le_trans (mul_nonneg (mul_nonneg hε0.le (sq_nonneg (1 - ε)))
        (Real.log_nonneg (by norm_num))) (toyQ2_ge ε hε0.le (0, 0, 0))
    exact add_nonneg (add_nonneg hq1 hq2) (toyQ3_nonneg ε hε0.le hε1.le (0, 0, 0))
  set w1 : ℝ := (1 - ε) ^ 3 / 2
  set w2 : ℝ := ε * (1 - ε) ^ 2 / 2
  have hw1 : 0 < w1 := div_pos (pow_pos (sub_pos.mpr hε1) 3) (by norm_num)
  have hw2 : 0 < w2 := div_pos (mul_pos hε0 (sq_pos_of_pos (sub_pos.mpr hε1))) (by norm_num)
  set R0 : ℝ := (M₀ + 1) / (3 * w1)
  set R12 : ℝ := (M₀ + 1) / w2 + 2 * R0
  set R : ℝ := max R0 R12
  have hR0 : 0 ≤ R0 := by positivity
  have hR : 0 ≤ R := le_trans hR0 (le_max_left _ _)
  let K : Set (ℝ × ℝ × ℝ) := Set.Icc (-R) R ×ˢ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hKne : K.Nonempty := ⟨(0, 0, 0), ⟨⟨by linarith, hR⟩, ⟨⟨by linarith, hR⟩, ⟨by linarith, hR⟩⟩⟩⟩
  obtain ⟨aStar, haStarK, haStarMin⟩ :=
    hKc.exists_isMinOn hKne (continuous_toyRiskPoly ε).continuousOn
  have haMinUniv : IsMinOn (toyRiskPoly ε) Set.univ aStar := by
    intro a _
    by_cases haK : a ∈ K
    · exact haStarMin haK
    · have hle0 : toyRiskPoly ε aStar ≤ M₀ :=
        haStarMin ⟨⟨by linarith, hR⟩, ⟨⟨by linarith, hR⟩, ⟨by linarith, hR⟩⟩⟩
      have hq1_nn : ∀ x : ℝ, 0 ≤ toyQ1 ε x := fun x ↦
        mul_nonneg hw1.le (add_nonneg (phi0_nonneg _) (phi1_nonneg _))
      have hq2_nn : ∀ b : ℝ × ℝ × ℝ, 0 ≤ toyQ2 ε b := fun b ↦
        mul_nonneg hw2.le (add_nonneg (le_trans (abs_nonneg _) (abs_le_gQ2 _))
          (le_trans (abs_nonneg _) (abs_le_gQ2 _)))
      have hq3_nn := toyQ3_nonneg ε hε0.le hε1.le a
      have hbig : M₀ + 1 ≤ toyRiskPoly ε a := by
        by_cases ha0 : R0 < |a.1|
        · have h1 : 3 * w1 * |a.1| ≤ toyQ1 ε a.1 := by
            rw [toyQ1_def]
            calc
              3 * w1 * |a.1| = w1 * |3 * a.1| := by
                rw [abs_mul, show |(3 : ℝ)| = 3 by norm_num]; ring
              _ ≤ w1 * (phi0 (3 * a.1) + phi1 (3 * a.1)) :=
                mul_le_mul_of_nonneg_left (abs_le_phi0_add_phi1 _) hw1.le
          have h2 : M₀ + 1 ≤ 3 * w1 * |a.1| := by
            have := mul_lt_mul_of_pos_left ha0 (by positivity : 0 < 3 * w1)
            rw [mul_div_cancel₀ _ (by positivity)] at this
            exact this.le
          have hrisk : toyQ1 ε a.1 ≤ toyRiskPoly ε a := by
            rw [toyRiskPoly_def]; linarith [hq2_nn a, hq3_nn]
          linarith
        · push Not at ha0
          have ha0R : a.1 ∈ Set.Icc (-R) R :=
            abs_le.mp (le_trans ha0 (le_max_left _ _))
          have hgt : R12 < |a.2.1| ∨ R12 < |a.2.2| := by
            by_contra hcon
            push Not at hcon
            have ha1R : a.2.1 ∈ Set.Icc (-R) R :=
              abs_le.mp (le_trans hcon.1 (le_max_right _ _))
            have ha2R : a.2.2 ∈ Set.Icc (-R) R :=
              abs_le.mp (le_trans hcon.2 (le_max_right _ _))
            exact haK ⟨ha0R, ha1R, ha2R⟩
          rcases hgt with h1 | h2
          · have htri : (M₀ + 1) / w2 < |2 * a.1 + a.2.1| := by
              have h2a : |2 * a.1| ≤ 2 * R0 := by
                rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]; linarith
              have hrev : |a.2.1| ≤ |2 * a.1 + a.2.1| + |2 * a.1| := by
                calc
                  |a.2.1| = |(2 * a.1 + a.2.1) + (-2 * a.1)| := by ring_nf
                  _ ≤ |2 * a.1 + a.2.1| + |-2 * a.1| := abs_add_le _ _
                  _ = |2 * a.1 + a.2.1| + |2 * a.1| := by rw [neg_mul, abs_neg]
              linarith
            have hq2b : w2 * |2 * a.1 + a.2.1| ≤ toyQ2 ε a := by
              rw [toyQ2_def]
              exact mul_le_mul_of_nonneg_left
                (by linarith [abs_le_gQ2 (2 * a.1 + a.2.1), abs_le_gQ2 (-(2 * a.1 + a.2.2)),
                  abs_nonneg (-(2 * a.1 + a.2.2))]) hw2.le
            have h2b : M₀ + 1 ≤ w2 * |2 * a.1 + a.2.1| := by
              have := mul_lt_mul_of_pos_left htri hw2
              rw [mul_div_cancel₀ _ hw2.ne'] at this
              exact this.le
            have hrisk : toyQ2 ε a ≤ toyRiskPoly ε a := by
              rw [toyRiskPoly_def]; linarith [hq1_nn a.1, hq3_nn]
            linarith
          · have htri : (M₀ + 1) / w2 < |-(2 * a.1 + a.2.2)| := by
              rw [abs_neg]
              have h2a : |2 * a.1| ≤ 2 * R0 := by
                rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]; linarith
              have hrev : |a.2.2| ≤ |2 * a.1 + a.2.2| + |2 * a.1| := by
                calc
                  |a.2.2| = |(2 * a.1 + a.2.2) + (-2 * a.1)| := by ring_nf
                  _ ≤ |2 * a.1 + a.2.2| + |-2 * a.1| := abs_add_le _ _
                  _ = |2 * a.1 + a.2.2| + |2 * a.1| := by rw [neg_mul, abs_neg]
              linarith
            have hq2b : w2 * |-(2 * a.1 + a.2.2)| ≤ toyQ2 ε a := by
              rw [toyQ2_def]
              exact mul_le_mul_of_nonneg_left
                (by linarith [abs_le_gQ2 (2 * a.1 + a.2.1), abs_le_gQ2 (-(2 * a.1 + a.2.2)),
                  abs_nonneg (2 * a.1 + a.2.1)]) hw2.le
            have h2b : M₀ + 1 ≤ w2 * |-(2 * a.1 + a.2.2)| := by
              have := mul_lt_mul_of_pos_left htri hw2
              rw [mul_div_cancel₀ _ hw2.ne'] at this
              exact this.le
            have hrisk : toyQ2 ε a ≤ toyRiskPoly ε a := by
              rw [toyRiskPoly_def]; linarith [hq1_nn a.1, hq3_nn]
            linarith
      change toyRiskPoly ε aStar ≤ toyRiskPoly ε a
      linarith
  refine ⟨toyLogits aStar, fun g _ ↦ ?_⟩
  change okoExpectedHardRisk (toyOkoSamplePMF ε hε0.le hε1.le) (toyLogits aStar) ≤
    okoExpectedHardRisk (toyOkoSamplePMF ε hε0.le hε1.le) g
  have hred : okoExpectedHardRisk (toyOkoSamplePMF ε hε0.le hε1.le) g =
      toyRiskPoly ε (g 0 1 - g 0 0, g 1 1 - g 1 0, g 2 1 - g 2 0) := by
    rw [← okoExpectedHardRisk_zeroFirstLogits_eq (toyOkoSamplePMF ε hε0.le hε1.le) g]
    have hg0 : zeroFirstLogits g = toyLogits (g 0 1 - g 0 0, g 1 1 - g 1 0, g 2 1 - g 2 0) := by
      ext x j
      fin_cases x <;> fin_cases j <;> simp [zeroFirstLogits_def, toyLogits_def]
    rw [hg0, okoExpectedHardRisk_toyOkoSamplePMF_eq_toyRiskPoly]
  rw [hred, okoExpectedHardRisk_toyOkoSamplePMF_eq_toyRiskPoly]
  exact haMinUniv (Set.mem_univ _)

private lemma softmax_fin2_eq (u : Fin 2 → ℝ) :
    Finset.univ.softmax u =
      ![(1 + Real.exp (u 1 - u 0))⁻¹,
        Real.exp (u 1 - u 0) / (1 + Real.exp (u 1 - u 0))] := by
  have heq : u = fun j : Fin 2 ↦ (u j - u 0) + u 0 := by ext j; ring
  rw [heq, Finset.softmax_add_const]
  ext j
  fin_cases j
  · simp [Finset.softmax_apply, Fin.sum_univ_two]
  · simp [Finset.softmax_apply, Fin.sum_univ_two]

/-- Second part of Theorem 1: for any family of minimizers `f_ε`
indexed by `ε ∈ (0, 1)`, as `ε → 0⁺`, `softmax(f_ε(0)) → ![1/2, 1/2]`,
`softmax(f_ε(1)) → ![2/3, 1/3]`, and `softmax(f_ε(2)) → ![1/3, 2/3]`. -/
theorem tendsto_softmax_of_isMinOn_okoExpectedHardRisk_toy
    (f : ℝ → Fin 3 → Fin 2 → ℝ)
    (hf : ∀ ε : ℝ, ∀ (hε0 : 0 < ε) (hε1 : ε < 1),
      IsMinOn (fun g ↦ okoExpectedHardRisk (toyOkoSamplePMF ε hε0.le hε1.le) g) Set.univ (f ε)) :
    Tendsto (fun ε ↦ Finset.univ.softmax (f ε 0)) (𝓝[>] 0) (𝓝 ![1 / 2, 1 / 2]) ∧
    Tendsto (fun ε ↦ Finset.univ.softmax (f ε 1)) (𝓝[>] 0) (𝓝 ![2 / 3, 1 / 3]) ∧
    Tendsto (fun ε ↦ Finset.univ.softmax (f ε 2)) (𝓝[>] 0) (𝓝 ![1 / 3, 2 / 3]) := by
  let a : ℝ → ℝ × ℝ × ℝ := fun ε ↦
    (f ε 0 1 - f ε 0 0, f ε 1 1 - f ε 1 0, f ε 2 1 - f ε 2 0)
  let aStar : ℝ × ℝ × ℝ := (0, -Real.log 2, Real.log 2)
  let C3 : ℝ :=
    phi0 (aStar.1 + 2 * aStar.2.1) + 2 * phi0 (aStar.1 + aStar.2.1 + aStar.2.2) +
      phi1 (aStar.1 + 2 * aStar.2.2) + 2 * phi1 (aStar.1 + aStar.2.1 + aStar.2.2) +
    (phi0 (2 * aStar.2.1 + aStar.2.2) + phi1 (aStar.2.1 + 2 * aStar.2.2))
  have hC3_nn : 0 ≤ C3 := by
    dsimp only [C3]
    linarith [phi0_nonneg (aStar.1 + 2 * aStar.2.1),
      phi0_nonneg (aStar.1 + aStar.2.1 + aStar.2.2),
      phi1_nonneg (aStar.1 + 2 * aStar.2.2),
      phi1_nonneg (aStar.1 + aStar.2.1 + aStar.2.2),
      phi0_nonneg (2 * aStar.2.1 + aStar.2.2),
      phi1_nonneg (aStar.2.1 + 2 * aStar.2.2)]
  have hmin : ∀ ε : ℝ, 0 < ε → ε < 1 → toyRiskPoly ε (a ε) ≤ toyRiskPoly ε aStar := by
    intro ε hε0 hε1
    have h0 := hf ε hε0 hε1 (Set.mem_univ (toyLogits aStar))
    change okoExpectedHardRisk (toyOkoSamplePMF ε hε0.le hε1.le) (f ε) ≤
      okoExpectedHardRisk (toyOkoSamplePMF ε hε0.le hε1.le) (toyLogits aStar) at h0
    have hfz : okoExpectedHardRisk (toyOkoSamplePMF ε hε0.le hε1.le) (f ε) =
        toyRiskPoly ε (a ε) := by
      rw [← okoExpectedHardRisk_zeroFirstLogits_eq (toyOkoSamplePMF ε hε0.le hε1.le) (f ε)]
      have hfz' : zeroFirstLogits (f ε) = toyLogits (a ε) := by
        ext x j; fin_cases x <;> fin_cases j <;> simp [zeroFirstLogits_def, toyLogits_def, a]
      rw [hfz', okoExpectedHardRisk_toyOkoSamplePMF_eq_toyRiskPoly]
    rw [hfz, okoExpectedHardRisk_toyOkoSamplePMF_eq_toyRiskPoly] at h0
    exact h0
  have hq3_star : ∀ ε : ℝ, 0 < ε → ε < 1 → toyQ3 ε aStar ≤ ε ^ 2 * C3 := by
    intro ε hε0 hε1
    rw [toyQ3_def]
    have h1 : (ε ^ 2 * (1 - ε) / 2) ≤ ε ^ 2 := by nlinarith
    have h2 : (ε ^ 3 / 2) ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
    have hs1 : 0 ≤ phi0 (aStar.1 + 2 * aStar.2.1) + 2 * phi0 (aStar.1 + aStar.2.1 + aStar.2.2) +
        phi1 (aStar.1 + 2 * aStar.2.2) + 2 * phi1 (aStar.1 + aStar.2.1 + aStar.2.2) := by
      linarith [phi0_nonneg (aStar.1 + 2 * aStar.2.1),
        phi0_nonneg (aStar.1 + aStar.2.1 + aStar.2.2),
        phi1_nonneg (aStar.1 + 2 * aStar.2.2),
        phi1_nonneg (aStar.1 + aStar.2.1 + aStar.2.2)]
    have hs2 : 0 ≤ phi0 (2 * aStar.2.1 + aStar.2.2) + phi1 (aStar.2.1 + 2 * aStar.2.2) :=
      add_nonneg (phi0_nonneg _) (phi1_nonneg _)
    calc
      (ε ^ 2 * (1 - ε) / 2) *
          (phi0 (aStar.1 + 2 * aStar.2.1) + 2 * phi0 (aStar.1 + aStar.2.1 + aStar.2.2) +
            phi1 (aStar.1 + 2 * aStar.2.2) + 2 * phi1 (aStar.1 + aStar.2.1 + aStar.2.2)) +
          (ε ^ 3 / 2) * (phi0 (2 * aStar.2.1 + aStar.2.2) + phi1 (aStar.2.1 + 2 * aStar.2.2))
          ≤ ε ^ 2 *
              (phi0 (aStar.1 + 2 * aStar.2.1) + 2 * phi0 (aStar.1 + aStar.2.1 + aStar.2.2) +
                phi1 (aStar.1 + 2 * aStar.2.2) + 2 * phi1 (aStar.1 + aStar.2.1 + aStar.2.2)) +
            ε ^ 2 * (phi0 (2 * aStar.2.1 + aStar.2.2) + phi1 (aStar.2.1 + 2 * aStar.2.2)) := by
            gcongr
      _ = ε ^ 2 * C3 := by dsimp only [C3]; ring
  have hQ1_diff : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      phi0 (3 * (a ε).1) + phi1 (3 * (a ε).1) - Real.log 4 ≤
        16 * (ε * (Real.log (27 / 4) + C3)) := by
    intro ε hε0 hεh
    have hε1 : ε < 1 := by linarith
    have hm := hmin ε hε0 hε1
    rw [toyRiskPoly_def, toyRiskPoly_def] at hm
    have hq2 := toyQ2_ge ε hε0.le (a ε)
    have hq2s : toyQ2 ε aStar = ε * (1 - ε) ^ 2 * Real.log (27 / 4) := toyQ2_at_star ε
    have hq3nn := toyQ3_nonneg ε hε0.le hε1.le (a ε)
    have hq3s := hq3_star ε hε0 hε1
    have hdiff : toyQ1 ε (a ε).1 - toyQ1 ε 0 ≤ toyQ3 ε aStar := by
      linarith
    have heval0 : toyQ1 ε 0 = ((1 - ε) ^ 3 / 2) * Real.log 4 := by
      rw [toyQ1_def, mul_zero, phi0_def, phi1_def, Real.exp_zero, log_four_eq_two_mul_log_two]
      congr 1
      norm_num
      ring
    have hq1_fact : toyQ1 ε (a ε).1 - toyQ1 ε 0 =
        ((1 - ε) ^ 3 / 2) * (phi0 (3 * (a ε).1) + phi1 (3 * (a ε).1) - Real.log 4) := by
      rw [toyQ1_def, heval0]; ring
    have hlow : (16 : ℝ)⁻¹ ≤ (1 - ε) ^ 3 / 2 := by
      have : (1 / 2 : ℝ) ≤ 1 - ε := by linarith
      have : (1 / 2 : ℝ) ^ 3 ≤ (1 - ε) ^ 3 := pow_le_pow_left₀ (by norm_num) this 3
      linarith
    have hnn_d : 0 ≤ phi0 (3 * (a ε).1) + phi1 (3 * (a ε).1) - Real.log 4 :=
      sub_nonneg.mpr (log_four_le_phi0_add_phi1 _)
    have hbound1 : (16 : ℝ)⁻¹ * (phi0 (3 * (a ε).1) + phi1 (3 * (a ε).1) - Real.log 4) ≤
        ε ^ 2 * C3 := by
      calc
        (16 : ℝ)⁻¹ * (phi0 (3 * (a ε).1) + phi1 (3 * (a ε).1) - Real.log 4)
            ≤ ((1 - ε) ^ 3 / 2) * (phi0 (3 * (a ε).1) + phi1 (3 * (a ε).1) - Real.log 4) :=
              mul_le_mul_of_nonneg_right hlow hnn_d
        _ = toyQ1 ε (a ε).1 - toyQ1 ε 0 := hq1_fact.symm
        _ ≤ toyQ3 ε aStar := hdiff
        _ ≤ ε ^ 2 * C3 := hq3s
    have hsq : ε ^ 2 * C3 ≤ ε * (Real.log (27 / 4) + C3) := by
      have hε2 : ε ^ 2 ≤ ε := by nlinarith
      have hC3le : C3 ≤ Real.log (27 / 4) + C3 := by
        linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 27 / 4)]
      calc
        ε ^ 2 * C3 ≤ ε * C3 := mul_le_mul_of_nonneg_right hε2 hC3_nn
        _ ≤ ε * (Real.log (27 / 4) + C3) := mul_le_mul_of_nonneg_left hC3le hε0.le
    linarith
  have ha0_tendsto : Tendsto (fun ε ↦ (a ε).1) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hΔpos : 0 < Real.log (1 + (Real.exp (3 * δ) + Real.exp (-3 * δ) - 2) / 4) := by
      apply Real.log_pos
      have hexp : 2 < Real.exp (3 * δ) + Real.exp (-3 * δ) := by
        have hpos : 0 < Real.exp (3 * δ) := Real.exp_pos _
        have hne : Real.exp (3 * δ) ≠ 1 :=
          ne_of_gt (Real.one_lt_exp_iff.mpr (by linarith))
        have hrec : Real.exp (-3 * δ) = (Real.exp (3 * δ))⁻¹ := by
          rw [show -3 * δ = -(3 * δ) by ring, Real.exp_neg]
        rw [hrec]
        nlinarith [mul_inv_cancel₀ hpos.ne', sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
      linarith
    set K0 : ℝ := 16 * (Real.log (27 / 4) + C3) + 1
    have hK0 : 0 < K0 := by
      linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 27 / 4), hC3_nn]
    set η : ℝ := min (1 / 2)
      (Real.log (1 + (Real.exp (3 * δ) + Real.exp (-3 * δ) - 2) / 4) / (2 * K0))
    have hη : 0 < η := lt_min (by norm_num) (div_pos hΔpos (by positivity))
    filter_upwards [Ioo_mem_nhdsGT hη] with ε hε
    have hε0 : 0 < ε := hε.1
    have hεh : ε ≤ 1 / 2 := le_trans hε.2.le (min_le_left _ _)
    have hbound := hQ1_diff ε hε0 hεh
    have hlt_Δ : phi0 (3 * (a ε).1) + phi1 (3 * (a ε).1) - Real.log 4 <
        Real.log (1 + (Real.exp (3 * δ) + Real.exp (-3 * δ) - 2) / 4) := by
      have hε2 : ε < Real.log (1 + (Real.exp (3 * δ) + Real.exp (-3 * δ) - 2) / 4) / (2 * K0) :=
        lt_of_lt_of_le hε.2 (min_le_right _ _)
      have hK_le : 16 * (Real.log (27 / 4) + C3) ≤ K0 := by linarith
      have hmul : ε * (16 * (Real.log (27 / 4) + C3)) ≤ ε * K0 :=
        mul_le_mul_of_nonneg_left hK_le hε0.le
      have h2K : ε * K0 < Real.log (1 + (Real.exp (3 * δ) + Real.exp (-3 * δ) - 2) / 4) / 2 := by
        rw [lt_div_iff₀ (by norm_num)]
        have := (lt_div_iff₀ (by positivity : 0 < 2 * K0)).mp hε2
        linarith
      linarith
    rw [Real.dist_eq, sub_zero]
    by_contra hge
    push Not at hge
    have hexp_ge : Real.exp (3 * δ) + Real.exp (-3 * δ) - 2 ≤
        (Real.exp (3 * (a ε).1) - 1) ^ 2 / Real.exp (3 * (a ε).1) := by
      have hp : 0 < Real.exp (3 * (a ε).1) := Real.exp_pos _
      have hid : (Real.exp (3 * (a ε).1) - 1) ^ 2 / Real.exp (3 * (a ε).1) =
          Real.exp (3 * (a ε).1) + Real.exp (-(3 * (a ε).1)) - 2 := by
        rw [Real.exp_neg]; field_simp [hp.ne']; ring
      rw [hid]
      have hsymm : ∀ u : ℝ, 0 ≤ u → 3 * δ ≤ u →
          Real.exp (3 * δ) + Real.exp (-3 * δ) ≤ Real.exp u + Real.exp (-u) := fun u hu hdu ↦ by
        rw [show -3 * δ = -(3 * δ) by ring, Real.exp_neg, Real.exp_neg]
        have he1 : Real.exp (3 * δ) ≤ Real.exp u := Real.exp_le_exp.mpr hdu
        have he1p : 0 < Real.exp (3 * δ) := Real.exp_pos _
        have h1 : 1 ≤ Real.exp (3 * δ) := Real.one_le_exp (by linarith)
        have hdiff : Real.exp u + (Real.exp u)⁻¹ - (Real.exp (3 * δ) + (Real.exp (3 * δ))⁻¹) =
            (Real.exp u - Real.exp (3 * δ)) * (1 - (Real.exp u * Real.exp (3 * δ))⁻¹) := by
          field_simp [he1p.ne', (Real.exp_pos u).ne']; ring
        have hprod : 1 ≤ Real.exp u * Real.exp (3 * δ) := by nlinarith
        have hinv : (Real.exp u * Real.exp (3 * δ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hprod
        nlinarith [mul_nonneg (sub_nonneg.mpr he1) (sub_nonneg.mpr hinv)]
      rcases le_total 0 (a ε).1 with ha_nn | ha_np
      · have hdu : 3 * δ ≤ 3 * (a ε).1 := by rw [abs_of_nonneg ha_nn] at hge; linarith
        linarith [hsymm (3 * (a ε).1) (by linarith) hdu]
      · have hdu : 3 * δ ≤ -(3 * (a ε).1) := by rw [abs_of_nonpos ha_np] at hge; linarith
        have := hsymm (-(3 * (a ε).1)) (by linarith) hdu
        rw [neg_neg] at this
        linarith
    have hlog_ge : Real.log (1 + (Real.exp (3 * δ) + Real.exp (-3 * δ) - 2) / 4) ≤
        phi0 (3 * (a ε).1) + phi1 (3 * (a ε).1) - Real.log 4 := by
      rw [phi0_add_phi1_sub_log_four]
      apply Real.log_le_log
      · have : 0 ≤ (Real.exp (3 * (a ε).1) - 1) ^ 2 / Real.exp (3 * (a ε).1) := by positivity
        have hp : 2 < Real.exp (3 * δ) + Real.exp (-3 * δ) := by
          have hpos : 0 < Real.exp (3 * δ) := Real.exp_pos _
          have hne : Real.exp (3 * δ) ≠ 1 := ne_of_gt (Real.one_lt_exp_iff.mpr (by linarith))
          rw [show -3 * δ = -(3 * δ) by ring, Real.exp_neg]
          nlinarith [mul_inv_cancel₀ hpos.ne', sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
        linarith
      · have : (Real.exp (3 * (a ε).1) - 1) ^ 2 / (4 * Real.exp (3 * (a ε).1)) =
            ((Real.exp (3 * (a ε).1) - 1) ^ 2 / Real.exp (3 * (a ε).1)) / 4 := by ring
        rw [this]
        linarith
    linarith
  have hQ2_bound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      (gQ2 (2 * (a ε).1 + (a ε).2.1) - Real.log (27 / 4)) +
          (gQ2 (-(2 * (a ε).1 + (a ε).2.2)) - Real.log (27 / 4)) ≤ 8 * C3 * ε := by
    intro ε hε0 hεh
    have hε1 : ε < 1 := by linarith
    have hm := hmin ε hε0 hε1
    rw [toyRiskPoly_def, toyRiskPoly_def] at hm
    have hq1 := toyQ1_ge ε (a ε).1 hε1.le
    have hq2s := toyQ2_at_star ε
    have hq3nn := toyQ3_nonneg ε hε0.le hε1.le (a ε)
    have hq3s := hq3_star ε hε0 hε1
    have hq2_diff : toyQ2 ε (a ε) - toyQ2 ε aStar ≤ ε ^ 2 * C3 := by linarith
    have hq2_fact : toyQ2 ε (a ε) - toyQ2 ε aStar =
        (ε * (1 - ε) ^ 2 / 2) *
          ((gQ2 (2 * (a ε).1 + (a ε).2.1) - Real.log (27 / 4)) +
            (gQ2 (-(2 * (a ε).1 + (a ε).2.2)) - Real.log (27 / 4))) := by
      rw [toyQ2_def, hq2s]; ring
    have hlow : ε / 8 ≤ ε * (1 - ε) ^ 2 / 2 := by
      have h12 : (1 / 2 : ℝ) ≤ 1 - ε := by linarith
      have hsq : (1 / 4 : ℝ) ≤ (1 - ε) ^ 2 := by nlinarith [sq_nonneg (1 - ε - 1 / 2)]
      nlinarith
    have hnn_g : 0 ≤ (gQ2 (2 * (a ε).1 + (a ε).2.1) - Real.log (27 / 4)) +
        (gQ2 (-(2 * (a ε).1 + (a ε).2.2)) - Real.log (27 / 4)) :=
      add_nonneg (sub_nonneg.mpr (gQ2_ge_log_27_div_4 _))
        (sub_nonneg.mpr (gQ2_ge_log_27_div_4 _))
    have h1 : (ε / 8) * ((gQ2 (2 * (a ε).1 + (a ε).2.1) - Real.log (27 / 4)) +
        (gQ2 (-(2 * (a ε).1 + (a ε).2.2)) - Real.log (27 / 4))) ≤ ε ^ 2 * C3 := by
      calc
        (ε / 8) * ((gQ2 (2 * (a ε).1 + (a ε).2.1) - Real.log (27 / 4)) +
            (gQ2 (-(2 * (a ε).1 + (a ε).2.2)) - Real.log (27 / 4)))
            ≤ (ε * (1 - ε) ^ 2 / 2) * ((gQ2 (2 * (a ε).1 + (a ε).2.1) - Real.log (27 / 4)) +
                (gQ2 (-(2 * (a ε).1 + (a ε).2.2)) - Real.log (27 / 4))) :=
              mul_le_mul_of_nonneg_right hlow hnn_g
        _ = toyQ2 ε (a ε) - toyQ2 ε aStar := hq2_fact.symm
        _ ≤ ε ^ 2 * C3 := hq2_diff
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)] at h1
    have h2 : ε * ((gQ2 (2 * (a ε).1 + (a ε).2.1) - Real.log (27 / 4)) +
        (gQ2 (-(2 * (a ε).1 + (a ε).2.2)) - Real.log (27 / 4))) ≤ ε * (8 * C3 * ε) := by
      linarith
    exact (mul_le_mul_iff_of_pos_left hε0).mp h2
  have hlog_sq_bound : ∀ (t : ℝ → ℝ),
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → gQ2 (t ε) - Real.log (27 / 4) ≤ 8 * C3 * ε) →
      Tendsto (fun ε ↦ Real.exp (t ε)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    intro t ht
    rw [Metric.tendsto_nhds]
    intro δ hδ
    set Δ : ℝ := Real.log (1 + 4 * δ ^ 2 / 27)
    have hΔ : 0 < Δ := Real.log_pos (lt_add_of_pos_right 1 (by positivity))
    set η : ℝ := min (1 / 2) (Δ / (16 * (C3 + 1)))
    have hη : 0 < η := lt_min (by norm_num) (div_pos hΔ (by positivity))
    filter_upwards [Ioo_mem_nhdsGT hη] with ε hε
    have hε0 : 0 < ε := hε.1
    have hεh : ε ≤ 1 / 2 := le_trans hε.2.le (min_le_left _ _)
    have h1 := gQ2_sub_log_27_div_4_ge (t ε)
    have h2 := ht ε hε0 hεh
    have h3 : 8 * C3 * ε < Δ := by
      have hε2 : ε < Δ / (16 * (C3 + 1)) := lt_of_lt_of_le hε.2 (min_le_right _ _)
      have hmul := (lt_div_iff₀ (by positivity : 0 < 16 * (C3 + 1))).mp hε2
      nlinarith
    have hlt_log : Real.log (1 + 4 * (Real.exp (t ε) - 1 / 2) ^ 2 / 27) <
        Real.log (1 + 4 * δ ^ 2 / 27) := lt_of_le_of_lt (le_trans h1 h2) h3
    have hlt_sq : (Real.exp (t ε) - 1 / 2) ^ 2 < δ ^ 2 := by
      have hlt_arg : 1 + 4 * (Real.exp (t ε) - 1 / 2) ^ 2 / 27 < 1 + 4 * δ ^ 2 / 27 := by
        by_contra hge
        push Not at hge
        exact absurd (Real.log_le_log (by positivity) hge) hlt_log.not_ge
      linarith
    rw [Real.dist_eq]
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hlt_sq hδ.le)
  have hexp1_tendsto :
      Tendsto (fun ε ↦ Real.exp (2 * (a ε).1 + (a ε).2.1)) (𝓝[>] 0) (𝓝 (1 / 2)) :=
    hlog_sq_bound (fun ε ↦ 2 * (a ε).1 + (a ε).2.1) fun ε hε0 hεh ↦ by
      have := hQ2_bound ε hε0 hεh
      linarith [gQ2_ge_log_27_div_4 (-(2 * (a ε).1 + (a ε).2.2))]
  have hexp2_tendsto :
      Tendsto (fun ε ↦ Real.exp (-(2 * (a ε).1 + (a ε).2.2))) (𝓝[>] 0) (𝓝 (1 / 2)) :=
    hlog_sq_bound (fun ε ↦ -(2 * (a ε).1 + (a ε).2.2)) fun ε hε0 hεh ↦ by
      have := hQ2_bound ε hε0 hεh
      linarith [gQ2_ge_log_27_div_4 (2 * (a ε).1 + (a ε).2.1)]
  have ha1_tendsto : Tendsto (fun ε ↦ (a ε).2.1) (𝓝[>] 0) (𝓝 (-Real.log 2)) := by
    have hsum : Tendsto (fun ε ↦ 2 * (a ε).1 + (a ε).2.1) (𝓝[>] 0) (𝓝 (-Real.log 2)) := by
      have hlog := (Real.continuousAt_log (by norm_num : (1 / 2 : ℝ) ≠ 0)).tendsto.comp
        hexp1_tendsto
      simpa [Function.comp_def, Real.log_exp, Real.log_inv, one_div] using hlog
    have h2a0 : Tendsto (fun ε ↦ 2 * (a ε).1) (𝓝[>] 0) (𝓝 0) := by
      simpa using ha0_tendsto.const_mul 2
    simpa using hsum.sub h2a0
  have ha2_tendsto : Tendsto (fun ε ↦ (a ε).2.2) (𝓝[>] 0) (𝓝 (Real.log 2)) := by
    have hneg : Tendsto (fun ε ↦ -(2 * (a ε).1 + (a ε).2.2)) (𝓝[>] 0) (𝓝 (-Real.log 2)) := by
      have hlog := (Real.continuousAt_log (by norm_num : (1 / 2 : ℝ) ≠ 0)).tendsto.comp
        hexp2_tendsto
      simpa [Function.comp_def, Real.log_exp, Real.log_inv, one_div] using hlog
    have hsum : Tendsto (fun ε ↦ 2 * (a ε).1 + (a ε).2.2) (𝓝[>] 0) (𝓝 (Real.log 2)) := by
      simpa using hneg.neg
    have h2a0 : Tendsto (fun ε ↦ 2 * (a ε).1) (𝓝[>] 0) (𝓝 0) := by
      simpa using ha0_tendsto.const_mul 2
    simpa using hsum.sub h2a0
  have hsoft : ∀ (t : ℝ → ℝ) (L : ℝ), Tendsto t (𝓝[>] 0) (𝓝 L) →
      Tendsto (fun ε ↦ ![(1 + Real.exp (t ε))⁻¹, Real.exp (t ε) / (1 + Real.exp (t ε))])
        (𝓝[>] 0) (𝓝 ![(1 + Real.exp L)⁻¹, Real.exp L / (1 + Real.exp L)]) := by
    intro t L ht
    rw [tendsto_pi_nhds]
    intro j
    have h0 : Tendsto (fun ε ↦ (1 + Real.exp (t ε))⁻¹) (𝓝[>] 0) (𝓝 (1 + Real.exp L)⁻¹) :=
      ((tendsto_const_nhds.add (Real.continuous_exp.continuousAt.tendsto.comp ht)).inv₀
        (by positivity))
    have h1 : Tendsto (fun ε ↦ Real.exp (t ε) / (1 + Real.exp (t ε))) (𝓝[>] 0)
        (𝓝 (Real.exp L / (1 + Real.exp L))) :=
      ((Real.continuous_exp.continuousAt.tendsto.comp ht).div
        (tendsto_const_nhds.add (Real.continuous_exp.continuousAt.tendsto.comp ht))
        (by positivity))
    fin_cases j
    · exact h0
    · exact h1
  refine ⟨?_, ?_, ?_⟩
  · have ht0 := hsoft (fun ε ↦ (a ε).1) 0 ha0_tendsto
    simp only [Real.exp_zero] at ht0
    have htarget : ![(1 + (1 : ℝ))⁻¹, (1 : ℝ) / (1 + 1)] = ![1 / 2, 1 / 2] := by
      ext j; fin_cases j <;> norm_num
    have hfn : (fun ε ↦ Finset.univ.softmax (f ε 0)) =
        fun ε ↦ ![(1 + Real.exp (a ε).1)⁻¹, Real.exp (a ε).1 / (1 + Real.exp (a ε).1)] := by
      ext ε j; exact congrFun (softmax_fin2_eq (f ε 0)) j
    rw [hfn, ← htarget]
    exact ht0
  · have ht1 := hsoft (fun ε ↦ (a ε).2.1) (-Real.log 2) ha1_tendsto
    simp only [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at ht1
    have htarget : ![(1 + (2 : ℝ)⁻¹)⁻¹, (2 : ℝ)⁻¹ / (1 + (2 : ℝ)⁻¹)] = ![2 / 3, 1 / 3] := by
      ext j; fin_cases j <;> norm_num
    have hfn : (fun ε ↦ Finset.univ.softmax (f ε 1)) =
        fun ε ↦ ![(1 + Real.exp (a ε).2.1)⁻¹, Real.exp (a ε).2.1 / (1 + Real.exp (a ε).2.1)] := by
      ext ε j; exact congrFun (softmax_fin2_eq (f ε 1)) j
    rw [hfn, ← htarget]
    exact ht1
  · have ht2 := hsoft (fun ε ↦ (a ε).2.2) (Real.log 2) ha2_tendsto
    simp only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at ht2
    have htarget : ![(1 + (2 : ℝ))⁻¹, (2 : ℝ) / (1 + 2)] = ![1 / 3, 2 / 3] := by
      ext j; fin_cases j <;> norm_num
    have hfn : (fun ε ↦ Finset.univ.softmax (f ε 2)) =
        fun ε ↦ ![(1 + Real.exp (a ε).2.2)⁻¹, Real.exp (a ε).2.2 / (1 + Real.exp (a ε).2.2)] := by
      ext ε j; exact congrFun (softmax_fin2_eq (f ε 2)) j
    rw [hfn, ← htarget]
    exact ht2

end MainTheorem

end Papers.arxiv_2307_02245
