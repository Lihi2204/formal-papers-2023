module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangmei Sun, Fangqin Ye, Liuchang Zhou, "A
   Ces\`aro-like operator from Besov spaces to some spaces of analytic functions",
   arXiv:2305.02717, https://arxiv.org/abs/2305.02717v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskBanach.Inclusion
public import PaperLib.Analysis.Complex.MobiusBesov.Space
public import PaperLib.Analysis.Complex.MobiusBesov.Growth
public import PaperLib.Analysis.Complex.MeanLipschitz.Space
public import PaperLib.Analysis.Complex.CesaroOperator.Basic
public import Papers.arxiv_2305_02717.MomentCharacterization
public import Papers.arxiv_2305_02717.KernelCharacterization
public import Papers.arxiv_2305_02717.CesaroRadialEstimates
public import Papers.arxiv_2305_02717.CesaroBoundedness

import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Compactness of $\mathcal{C}_\mu$ and Non-Inclusion (`arXiv:2305.02717`, Section 3)

Formalizes the complete compactness characterization of $\mathcal{C}_\mu : B_p(\mathbb{D}) \to X$
for any analytic Banach space $X$ on $\mathbb{D}$ with $\Lambda^s_{1/s} \subseteq X \subseteq
\mathcal{B}$, the concluding non-inclusion $\log(1 - z) \in \Lambda^s_{1/s} \setminus B_p$, and
joint non-vacuity witnesses for the sandwich and measure hypotheses.

## Main declarations

* `CesaroOpCompactInto`, `cesaroOpCompactInto_iff`: compactness predicate for
  `Complex.cesaroLikeOp μ` from `Complex.DiskBesovSpace p` into an analytic Banach space `X`.
* `theorem_3_2`: characterization of compactness `CesaroOpCompactInto μ p X` iff
  `Complex.IsVanishingUnitIntervalLogCarleson (1 / q) 1 μ`.
* `log_one_sub_mem_meanLipschitz_not_besov`: proof that
  `Complex.DiskMeanLipschitzSpace.logOneSub s` does not belong to `Complex.DiskBesovSpace p`, so
  $\Lambda^s_{1/s}(\mathbb{D}) \nsubseteq B_p(\mathbb{D})$.
* `exists_banach_between_meanLipschitz_bloch`: joint non-vacuity of the sandwich hypothesis
  $\Lambda^s_{1/s} \subseteq X \subseteq \mathcal{B}$ witnessed by
  `Complex.DiskMeanLipschitzSpace s (1 / s)`.
* `exists_nontrivial_vanishing_logCarleson_joint`: joint non-vacuity of both the analytic Banach
  sandwich and a nonzero finite vanishing $(1/q)$-logarithmic $1$-Carleson measure on $[0, 1)$.

## Source correspondence

In `main.tex` (`arXiv:2305.02717v1`):
* Theorem 3.2 (lines 536–600): `CesaroOpCompactInto`, `cesaroOpCompactInto_iff`, `theorem_3_2`.
* Closing observation (lines 602–604): `log_one_sub_mem_meanLipschitz_not_besov`.

## Formalization Notes

None.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2305_02717

private lemma conj_exponent_pos_compact {p q : ℝ} (hp : 1 < p) (hpq : 1 / p + 1 / q = 1) :
    0 < q := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1q : 1 / q = (p - 1) / p := by
    have : 1 / q = 1 - 1 / p := by linarith
    rw [this]; field_simp [hp0.ne']
  have h1q_pos : 0 < 1 / q := by rw [h1q]; exact div_pos (sub_pos.mpr hp) hp0
  exact one_div_pos.mp h1q_pos

private lemma one_le_log_exp_div_compact {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    1 ≤ Real.log (Real.exp 1 / u) := by
  rw [Real.log_div (Real.exp_ne_zero 1) hu0.ne', Real.log_exp]
  linarith [Real.log_nonpos hu0.le hu1]

/-! ### Compactness Predicate and Characterization -/

section Compactness

/-- Compactness of `Complex.cesaroLikeOp μ` from `Complex.DiskBesovSpace p` into a normed
complex vector space `X` of functions on `ℂ`: there exists a compact bounded $\mathbb{C}$-linear
operator `T : Complex.DiskBesovSpace p →L[ℂ] X` whose values on `Metric.ball (0 : ℂ) 1` agree
with `Complex.cesaroLikeOp μ`. -/
def CesaroOpCompactInto (μ : Measure ℝ) (p : ℝ) [Fact (1 < p)] (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FunLike X ℂ ℂ] : Prop :=
  ∃ T : Complex.DiskBesovSpace p →L[ℂ] X,
    IsCompactOperator (T : Complex.DiskBesovSpace p → X) ∧
      ∀ (f : Complex.DiskBesovSpace p) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
        T f z = Complex.cesaroLikeOp μ f z

/-- Equivalence unfolding `CesaroOpCompactInto`. -/
theorem cesaroOpCompactInto_iff (μ : Measure ℝ) (p : ℝ) [Fact (1 < p)] (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FunLike X ℂ ℂ] :
    CesaroOpCompactInto μ p X ↔
      ∃ T : Complex.DiskBesovSpace p →L[ℂ] X,
        IsCompactOperator (T : Complex.DiskBesovSpace p → X) ∧
          ∀ (f : Complex.DiskBesovSpace p) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
            T f z = Complex.cesaroLikeOp μ f z :=
  Iff.rfl

private lemma tendsto_cesaroMeanLipschitz_zero_of_locallyUniform {p q s : ℝ} [Fact (1 < p)]
    (hs : 1 < s) (hpq : 1 / p + 1 / q = 1) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Ico (0 : ℝ) 1)ᶜ = 0)
    (hvan : Complex.IsVanishingUnitIntervalLogCarleson (1 / q) 1 μ)
    (hbdd : Complex.IsUnitIntervalLogCarleson (1 / q) 1 μ)
    {v : ℕ → Complex.DiskBesovSpace p} (hv_bdd : ∃ M : ℝ, ∀ n : ℕ, ‖v n‖ ≤ M)
    (hv_loc : TendstoLocallyUniformlyOn (fun n z ↦ v n z) 0 atTop (ball (0 : ℂ) 1)) :
    let _ : Fact (1 ≤ s) := ⟨hs.le⟩
    Tendsto (fun n : ℕ ↦ ‖cesaroMeanLipschitzOp (p := p) (q := q) hs hpq hsupp hbdd (v n)‖)
      atTop (𝓝 0) := by
  let _ : Fact (1 ≤ s) := ⟨hs.le⟩
  have hp : 1 < p := Fact.out
  have hq0 : 0 < q := conj_exponent_pos_compact hp hpq
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hs_exp_pos : 0 < 1 - 1 / s := by rw [sub_pos, div_lt_one hs0]; exact hs
  rcases hv_bdd with ⟨M₀, hM₀⟩
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right M₀ 1)
  have hv_le_M : ∀ n : ℕ, ‖v n‖ ≤ M := fun n ↦ (hM₀ n).trans (le_max_left M₀ 1)
  obtain ⟨C_hi, hC_hi, hrad_hi⟩ := radialWeight_deriv_cesaroLikeOp_le (p := p) (q := q) hs hpq
  obtain ⟨_, hvan_tend⟩ := (prop_2_3_i_iff_ii (α := 1 / q) (s := 1) (t := 1 - 1 / s) (r := 0)
    (by positivity) zero_lt_one hs_exp_pos le_rfl zero_lt_one hsupp).mp hvan
  have h0_car : Complex.IsUnitIntervalLogCarleson 0 1 μ := hbdd.mono_alpha (by positivity)
  obtain ⟨_, B₀_raw, hB₀_raw⟩ := (prop_2_2_i_iff_ii (α := 0) (s := 1) (t := 1 - 1 / s) (r := 0)
    le_rfl zero_lt_one hs_exp_pos le_rfl zero_lt_one hsupp).mp h0_car
  set B₀ : ℝ := max B₀_raw 0
  have hB₀ : 0 ≤ B₀ := le_max_right _ _
  have hdv_loc :
      TendstoLocallyUniformlyOn (fun n z ↦ deriv (v n) z) 0 atTop (ball (0 : ℂ) 1) := by
    have hdv_raw := hv_loc.deriv (Eventually.of_forall fun n ↦ (v n).differentiableOn) isOpen_ball
    simpa [Function.comp_def, Pi.zero_def, deriv_const'] using hdv_raw
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hvan_ev := (Metric.tendsto_nhds.mp hvan_tend) (ε / (3 * (C_hi * M))) (by positivity)
  rw [Filter.eventually_comap] at hvan_ev
  rcases Metric.mem_nhdsWithin_iff.mp hvan_ev with ⟨r₀, hr₀_pos, hr₀_sub⟩
  set δ : ℝ := max (1 / 2) (1 - min r₀ (1 / 2) / 2)
  have hδ0 : 0 < δ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hδ1 : δ < 1 :=
    max_lt (by norm_num) (by linarith [lt_min hr₀_pos (by norm_num : (0 : ℝ) < 1 / 2)])
  have htail_kernel : ∀ {r : ℝ}, r ∈ Ioo δ 1 →
      ∫ t in Ico (0 : ℝ) 1,
        (1 - r) ^ (1 - 1 / s) * (Real.log (Real.exp 1 / (1 - r))) ^ (1 / q) /
          (1 - t * r) ^ (2 - 1 / s) ∂μ < ε / (3 * (C_hi * M)) := by
    intro r hr
    have hr_pos : 0 < r := hδ0.trans hr.1
    have hnorm_mem : ‖(r : ℂ)‖ ∈ ball (1 : ℝ) r₀ ∩ Iio 1 := by
      rw [Complex.norm_of_nonneg hr_pos.le]
      refine ⟨?_, hr.2⟩
      rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hr.2), neg_sub]
      have h1 : 1 - min r₀ (1 / 2) / 2 < r := lt_of_le_of_lt (le_max_right _ _) hr.1
      have h2 : min r₀ (1 / 2) / 2 < r₀ := by linarith [min_le_left r₀ (1 / 2)]
      linarith
    have hdist := hr₀_sub hnorm_mem (r : ℂ) rfl
    rw [Real.dist_eq, sub_zero] at hdist
    have hlt := (abs_lt.mp hdist).2
    have hint_eq : ∫ t in Ico (0 : ℝ) 1,
        (1 - ‖(r : ℂ)‖) ^ (1 - 1 / s) *
          (Real.log (Real.exp 1 / (1 - ‖(r : ℂ)‖))) ^ (1 / q) /
            ((1 - t) ^ (0 : ℝ) * (1 - ‖(r : ℂ)‖ * t) ^ (1 + (1 - 1 / s) - 0)) ∂μ =
        ∫ t in Ico (0 : ℝ) 1,
          (1 - r) ^ (1 - 1 / s) * (Real.log (Real.exp 1 / (1 - r))) ^ (1 / q) /
            (1 - t * r) ^ (2 - 1 / s) ∂μ := by
      refine setIntegral_congr_fun measurableSet_Ico fun t _ ↦ ?_
      rw [Complex.norm_of_nonneg hr_pos.le, Real.rpow_zero, one_mul, mul_comm r t,
        show (1 : ℝ) + (1 - 1 / s) - 0 = 2 - 1 / s by ring]
    rwa [hint_eq] at hlt
  obtain ⟨C_lo, hC_lo, hrad_lo⟩ := radialWeight_deriv_cesaroLikeOp_le_of_closedBall hs hδ0 hδ1
  set D_lo : ℝ := C_lo * (μ.real (Ico (0 : ℝ) 1) + B₀) + 1
  set M_zero : ℝ := μ.real (Ico (0 : ℝ) 1) + 1
  set ε_u : ℝ := min (ε / (3 * D_lo)) (ε / (3 * M_zero))
  have hε_u : 0 < ε_u := lt_min (by positivity) (by positivity)
  have hK_sub : closedBall (0 : ℂ) δ ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hδ1
  have hK_comp : IsCompact (closedBall (0 : ℂ) δ) := isCompact_closedBall 0 δ
  have hv_unif := Metric.tendstoUniformlyOn_iff.mp
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hv_loc _ hK_sub hK_comp)
    ε_u hε_u
  have hdv_unif := Metric.tendstoUniformlyOn_iff.mp
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hdv_loc _ hK_sub hK_comp)
    ε_u hε_u
  filter_upwards [hv_unif, hdv_unif] with n hn_v hn_dv
  have h0_mem : (0 : ℂ) ∈ closedBall (0 : ℂ) δ := mem_closedBall_self hδ0.le
  have hv_bd : ∀ w ∈ closedBall (0 : ℂ) δ, ‖v n w‖ ≤ ε_u := fun w hw ↦ by
    have h1 := hn_v w hw; rw [Pi.zero_apply, dist_zero_left] at h1; exact h1.le
  have hdv_bd : ∀ w ∈ closedBall (0 : ℂ) δ, ‖deriv (v n) w‖ ≤ ε_u := fun w hw ↦ by
    have h1 := hn_dv w hw; rw [Pi.zero_apply, dist_zero_left] at h1; exact h1.le
  set L := cesaroMeanLipschitzOp (p := p) (q := q) hs hpq hsupp hbdd
  have hL_eq : ∀ w ∈ ball (0 : ℂ) 1, L (v n) w = Complex.cesaroLikeOp μ (v n) w :=
    fun w hw ↦ cesaroMeanLipschitzOp_apply_of_mem hs hpq hsupp hbdd (v n) hw
  have h0_le : ‖L (v n) 0‖ ≤ ε / 3 := by
    rw [hL_eq 0 (mem_ball_self one_pos), Complex.cesaroLikeOp_zero_apply, norm_mul,
      measureMoment_zero, Measure.real_def, Complex.norm_of_nonneg ENNReal.toReal_nonneg,
      ← Measure.real_def]
    calc μ.real (Ico (0 : ℝ) 1) * ‖v n 0‖
        ≤ M_zero * ε_u := mul_le_mul (by dsimp [M_zero]; linarith) (hv_bd 0 h0_mem)
          (norm_nonneg _) (by positivity)
      _ ≤ M_zero * (ε / (3 * M_zero)) := mul_le_mul_of_nonneg_left (min_le_right _ _)
          (by positivity)
      _ = ε / 3 := by field_simp [(by positivity : M_zero ≠ 0)]
  have hsem_le : (L (v n)).seminorm ≤ ε / 3 := by
    rw [Complex.DiskMeanLipschitzSpace.seminorm_le_iff]
    intro r hr
    rw [Complex.radialMean_congr_ball s (fun _ hw ↦
      Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hw, fun _ hw' ↦ hL_eq _ hw'⟩)) hr]
    by_cases hrδ : r ≤ δ
    · have h1r_pos : 0 < 1 - r := sub_pos.mpr hr.2
      have hr_ball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr.1.le]; exact hr.2
      have hkern_le : ∫ t in Ico (0 : ℝ) 1,
          (1 - r) ^ (1 - 1 / s) / (1 - t * r) ^ (2 - 1 / s) ∂μ ≤ B₀ := by
        have h2 := (hB₀_raw (r : ℂ) hr_ball).trans (le_max_left B₀_raw 0)
        have hint_eq : ∫ t in Ico (0 : ℝ) 1,
            (1 - ‖(r : ℂ)‖) ^ (1 - 1 / s) *
              (Real.log (Real.exp 1 / (1 - ‖(r : ℂ)‖))) ^ (0 : ℝ) /
                ((1 - t) ^ (0 : ℝ) * (1 - ‖(r : ℂ)‖ * t) ^ (1 + (1 - 1 / s) - 0)) ∂μ =
            ∫ t in Ico (0 : ℝ) 1,
              (1 - r) ^ (1 - 1 / s) / (1 - t * r) ^ (2 - 1 / s) ∂μ := by
          refine setIntegral_congr_fun measurableSet_Ico fun t _ ↦ ?_
          rw [Complex.norm_of_nonneg hr.1.le, Real.rpow_zero, Real.rpow_zero, mul_one, one_mul,
            mul_comm r t, show (1 : ℝ) + (1 - 1 / s) - 0 = 2 - 1 / s by ring]
        rwa [hint_eq] at h2
      have hlo := hrad_lo (μ := μ) (v n).differentiableOn hε_u.le hv_bd hdv_bd ⟨hr.1, hrδ⟩
      calc (1 - r) ^ (1 - 1 / s) *
            (Complex.DiskHardySpace.radialMean s
              (deriv (Complex.cesaroLikeOp μ (v n))) r) ^ (1 / s)
          ≤ C_lo * ε_u * (μ.real (Ico (0 : ℝ) 1) +
              ∫ t in Ico (0 : ℝ) 1, (1 - r) ^ (1 - 1 / s) / (1 - t * r) ^ (2 - 1 / s) ∂μ) := hlo
        _ ≤ D_lo * ε_u := by
            have h3 : μ.real (Ico (0 : ℝ) 1) +
                ∫ t in Ico (0 : ℝ) 1, (1 - r) ^ (1 - 1 / s) / (1 - t * r) ^ (2 - 1 / s) ∂μ ≤
                μ.real (Ico (0 : ℝ) 1) + B₀ := by linarith [hkern_le]
            calc C_lo * ε_u * (μ.real (Ico (0 : ℝ) 1) +
                    ∫ t in Ico (0 : ℝ) 1, (1 - r) ^ (1 - 1 / s) / (1 - t * r) ^ (2 - 1 / s) ∂μ)
                ≤ C_lo * ε_u * (μ.real (Ico (0 : ℝ) 1) + B₀) := by gcongr
              _ = C_lo * (μ.real (Ico (0 : ℝ) 1) + B₀) * ε_u := by ring
              _ ≤ D_lo * ε_u := mul_le_mul_of_nonneg_right (by dsimp [D_lo]; linarith) hε_u.le
        _ ≤ D_lo * (ε / (3 * D_lo)) := mul_le_mul_of_nonneg_left (min_le_left _ _)
            (by positivity)
        _ = ε / 3 := by field_simp [(by positivity : D_lo ≠ 0)]
    · push Not at hrδ
      have hhi := hrad_hi (μ := μ) (v n) hr
      have hkern := (htail_kernel ⟨hrδ, hr.2⟩).le
      calc (1 - r) ^ (1 - 1 / s) *
            (Complex.DiskHardySpace.radialMean s
              (deriv (Complex.cesaroLikeOp μ (v n))) r) ^ (1 / s)
          ≤ C_hi * ‖v n‖ * ∫ t in Ico (0 : ℝ) 1,
              (1 - r) ^ (1 - 1 / s) * (Real.log (Real.exp 1 / (1 - r))) ^ (1 / q) /
                (1 - t * r) ^ (2 - 1 / s) ∂μ := hhi
        _ ≤ C_hi * M * (ε / (3 * (C_hi * M))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (hv_le_M n) hC_hi.le) hkern ?_
              (by positivity)
            exact setIntegral_nonneg measurableSet_Ico fun t ht ↦ div_nonneg (mul_nonneg
              (Real.rpow_nonneg (sub_pos.mpr hr.2).le _)
              (Real.rpow_nonneg (zero_le_one.trans (one_le_log_exp_div_compact (sub_pos.mpr hr.2)
                (by linarith [hr.1]))) _))
              (Real.rpow_nonneg (by nlinarith [ht.1, ht.2, hr.1, hr.2]) _)
        _ = ε / 3 := by field_simp [hC_hi.ne', hM_pos.ne']
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _),
    Complex.DiskMeanLipschitzSpace.norm_eq]
  linarith

private lemma tendsto_bloch_logTest_zero_of_isCompact {p : ℝ} [Fact (1 < p)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FunLike X ℂ ℂ]
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (T : Complex.DiskBesovSpace p →L[ℂ] X)
    (hT_comp : IsCompactOperator (T : Complex.DiskBesovSpace p → X))
    (hT : ∀ (f : Complex.DiskBesovSpace p) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      T f z = Complex.cesaroLikeOp μ f z)
    (ιB : X →L[ℂ] Complex.DiskBlochSpace)
    (hιB : ∀ (x : X) (z : ℂ), ιB x z = x z) :
    Tendsto (fun t : ℝ ↦
      ‖ιB (T (if ht : t ∈ Ioo (1 / 2 : ℝ) 1 then
        Complex.DiskBesovSpace.logTestBesov p ht else 0))‖)
      (nhdsWithin 1 (Iio 1)) (𝓝 0) := by
  let g_test : ℝ → Complex.DiskBesovSpace p := fun t ↦
    if ht : t ∈ Ioo (1 / 2 : ℝ) 1 then Complex.DiskBesovSpace.logTestBesov p ht else 0
  obtain ⟨C_test, hC_test, htest⟩ := Complex.DiskBesovSpace.norm_logTestBesov_le (p := p)
  rw [Metric.tendsto_nhds]
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨ε, hε, hfreq⟩
  have hseq_ex : ∀ n : ℕ, ∃ t ∈ Ioo (max (1 / 2 : ℝ) (1 - 1 / ((n : ℝ) + 2))) 1,
      ε ≤ ‖ιB (T (g_test t))‖ := by
    intro n
    have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hne := (hfreq.and_eventually (Ioo_mem_nhdsLT (max_lt (by norm_num : (1 / 2 : ℝ) < 1)
      (by linarith : 1 - 1 / ((n : ℝ) + 2) < 1)))).exists
    rcases hne with ⟨t, h1, h2⟩
    refine ⟨t, h2, ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
    exact h1
  choose t ht_mem ht_ge using hseq_ex
  have ht_Ioo : ∀ n : ℕ, t n ∈ Ioo (1 / 2 : ℝ) 1 := fun n ↦
    ⟨lt_of_le_of_lt (le_max_left _ _) (ht_mem n).1, (ht_mem n).2⟩
  have ht_lim : Tendsto t atTop (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
      (Eventually.of_forall fun n ↦ ((le_max_right _ _).trans (ht_mem n).1.le))
      (Eventually.of_forall fun n ↦ (ht_mem n).2.le),
      Eventually.of_forall fun n ↦ (ht_mem n).2⟩
    have hsub : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds))
    simpa using hsub
  have hcomp : IsCompact (closure (T '' closedBall (0 : Complex.DiskBesovSpace p) C_test)) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap hC_test).mp hT_comp
  have hu_mem : ∀ n : ℕ,
      T (g_test (t n)) ∈ closure (T '' closedBall (0 : Complex.DiskBesovSpace p) C_test) := by
    intro n
    refine subset_closure (mem_image_of_mem T ?_)
    rw [mem_closedBall_zero_iff]
    dsimp [g_test]
    rw [dite_eq_left (ht_Ioo n)]
    exact htest (t n) (ht_Ioo n) (ht_Ioo n)
  obtain ⟨x₀, _, φ, hφ_mono, hx₀_lim⟩ := hcomp.isSeqCompact hu_mem
  have hιB_lim : Tendsto (fun n : ℕ ↦ ιB (T (g_test (t (φ n))))) atTop (𝓝 (ιB x₀)) :=
    (ιB.continuous.tendsto x₀).comp hx₀_lim
  have hx₀_ge : ε ≤ ‖ιB x₀‖ :=
    ge_of_tendsto (hιB_lim.norm) (Eventually.of_forall fun n ↦ ht_ge (φ n))
  have hx₀_zero : ∀ z ∈ ball (0 : ℂ) 1, ιB x₀ z = 0 := by
    intro z hz
    have hev_lhs := Complex.IsDiskAnalyticBanachSpace.tendsto_eval hιB_lim hz
    have hev_rhs : Tendsto (fun n : ℕ ↦ ιB (T (g_test (t (φ n)))) z) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      have hK_sub : closedBall (0 : ℂ) ‖z‖ ⊆ ball (0 : ℂ) 1 :=
        closedBall_subset_ball (mem_ball_zero_iff.mp hz)
      have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
      have hM_pos : 0 < μ.real (Ico (0 : ℝ) 1) + 1 := by positivity
      obtain ⟨δ, hδ_mem, hδ⟩ := Complex.DiskBesovSpace.tendsto_logTestBesov_locallyUniformly
        (p := p) (closedBall (0 : ℂ) ‖z‖) hK_sub (isCompact_closedBall 0 ‖z‖)
        (η * (1 - ‖z‖) / (μ.real (Ico (0 : ℝ) 1) + 1)) (by positivity)
      have hφ_ev : ∀ᶠ n : ℕ in atTop, t (φ n) ∈ Ioo δ 1 :=
        (ht_lim.comp hφ_mono.tendsto_atTop).eventually (Ioo_mem_nhdsLT hδ_mem.2)
      filter_upwards [hφ_ev] with n hn
      have hEq : ιB (T (g_test (t (φ n)))) z =
          ∫ x in Ico (0 : ℝ) 1,
            Complex.logTestFun p (t (φ n)) ((x : ℂ) * z) / (1 - (x : ℂ) * z) ∂μ := by
        rw [hιB, hT _ hz, Complex.cesaroLikeOp_apply_of_mem μ _ hz]
        refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
        have hxz : (x : ℂ) * z ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hx.1]
          nlinarith [hx.2, mem_ball_zero_iff.mp hz, norm_nonneg z]
        rw [Complex.cesaroLikeKernel_def]
        dsimp only [g_test]
        rw [dite_eq_left (ht_Ioo (φ n)),
          Complex.DiskBesovSpace.logTestBesov_apply_of_mem _ hxz,
          Complex.logTestFun_apply_of_mem _ _ hxz]
      rw [dist_zero_right, hEq]
      have hpt_bd : ∀ x ∈ Ico (0 : ℝ) 1,
          ‖Complex.logTestFun p (t (φ n)) ((x : ℂ) * z) / (1 - (x : ℂ) * z)‖ ≤
            η / (μ.real (Ico (0 : ℝ) 1) + 1) := fun x hx ↦ by
        have hxz_closed : (x : ℂ) * z ∈ closedBall (0 : ℂ) ‖z‖ := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hx.1]
          exact mul_le_of_le_one_left (norm_nonneg z) hx.2.le
        have hnum := (hδ (t (φ n)) hn ((x : ℂ) * z) hxz_closed).le
        have hden : 1 - ‖z‖ ≤ ‖1 - (x : ℂ) * z‖ := by
          calc 1 - ‖z‖ ≤ 1 - x * ‖z‖ := by nlinarith [hx.1, hx.2, norm_nonneg z]
            _ = ‖(1 : ℂ)‖ - ‖(x : ℂ) * z‖ := by
                rw [norm_one, norm_mul, Complex.norm_of_nonneg hx.1]
            _ ≤ ‖(1 : ℂ) - (x : ℂ) * z‖ := norm_sub_norm_le _ _
        rw [norm_div]
        calc ‖Complex.logTestFun p (t (φ n)) ((x : ℂ) * z)‖ / ‖1 - (x : ℂ) * z‖
            ≤ (η * (1 - ‖z‖) / (μ.real (Ico (0 : ℝ) 1) + 1)) / (1 - ‖z‖) :=
              div_le_div₀ (by positivity) hnum h1z hden
          _ = η / (μ.real (Ico (0 : ℝ) 1) + 1) := by field_simp [h1z.ne']
      calc ‖∫ x in Ico (0 : ℝ) 1,
            Complex.logTestFun p (t (φ n)) ((x : ℂ) * z) / (1 - (x : ℂ) * z) ∂μ‖
          ≤ ∫ x in Ico (0 : ℝ) 1,
              ‖Complex.logTestFun p (t (φ n)) ((x : ℂ) * z) / (1 - (x : ℂ) * z)‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _x in Ico (0 : ℝ) 1, (η / (μ.real (Ico (0 : ℝ) 1) + 1)) ∂μ := by
            refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_ne_top μ _))
              measurableSet_Ico hpt_bd
            have hxz_cont : ContinuousOn (fun x : ℝ ↦
                Complex.logTestFun p (t (φ n)) ((x : ℂ) * z) / (1 - (x : ℂ) * z))
                (Icc (0 : ℝ) 1) := by
              have hmap : ∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) * z ∈ ball (0 : ℂ) 1 := fun x hx ↦ by
                rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hx.1]
                nlinarith [hx.2, mem_ball_zero_iff.mp hz, norm_nonneg z]
              refine ContinuousOn.div ?_
                (continuousOn_const.sub (Complex.continuous_ofReal.continuousOn.mul
                  continuousOn_const))
                fun x hx h0 ↦ ?_
              · exact ((Complex.differentiableOn_logTestFun p
                  (ht_Ioo (φ n))).continuousOn.comp
                  (Complex.continuous_ofReal.continuousOn.mul continuousOn_const) hmap)
              · have hnorm := congrArg norm (sub_eq_zero.mp h0).symm
                rw [norm_one] at hnorm
                exact (mem_ball_zero_iff.mp (hmap x hx)).ne hnorm
            exact ((hxz_cont.norm).integrableOn_compact isCompact_Icc).mono_set
              Ico_subset_Icc_self
        _ = (η / (μ.real (Ico (0 : ℝ) 1) + 1)) * μ.real (Ico (0 : ℝ) 1) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ < η := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ hM_pos]
            nlinarith
    exact tendsto_nhds_unique hev_lhs hev_rhs
  have hιB_zero : ιB x₀ = 0 := Complex.DiskBlochSpace.ext_on_ball hx₀_zero
  rw [hιB_zero, norm_zero] at hx₀_ge
  linarith

private lemma theorem_3_2_compact_of_vanishing {p q s : ℝ} [Fact (1 < p)]
    (hs : 1 < s) (hpq : 1 / p + 1 / q = 1)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [FunLike X ℂ ℂ] [Complex.IsDiskAnalyticBanachSpace X]
    (hΛX : ∀ g : Complex.DiskMeanLipschitzSpace s (1 / s),
      ∃ x : X, ∀ z ∈ ball (0 : ℂ) 1, x z = g z)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hsupp : μ (Ico (0 : ℝ) 1)ᶜ = 0)
    (hvan : Complex.IsVanishingUnitIntervalLogCarleson (1 / q) 1 μ) :
    CesaroOpCompactInto μ p X := by
  have _ : Fact (1 ≤ s) := ⟨hs.le⟩
  have hp : 1 < p := Fact.out
  have hq0 : 0 < q := conj_exponent_pos_compact hp hpq
  have hbdd : Complex.IsUnitIntervalLogCarleson (1 / q) 1 μ := by
    rw [← Complex.isLogCarlesonMeasure_diskRadialEmbedMeasure_iff
      (by positivity) zero_lt_one hsupp]
    exact ((Complex.isVanishingLogCarlesonMeasure_diskRadialEmbedMeasure_iff
      (by positivity) zero_lt_one hsupp).mpr hvan).isLogCarlesonMeasure
  let L := cesaroMeanLipschitzOp (p := p) (q := q) hs hpq hsupp hbdd
  let ι : Complex.DiskMeanLipschitzSpace s (1 / s) →L[ℂ] X :=
    Complex.IsDiskAnalyticBanachSpace.inclusionCLM hΛX
  let T : Complex.DiskBesovSpace p →L[ℂ] X := ι.comp L
  refine ⟨T, ?_, fun f {z} hz ↦ ?_⟩
  · refine ContinuousLinearMap.isCompactOperator_of_bounded_exists_subseq_tendsto T fun u hu ↦ ?_
    obtain ⟨M_u, hM_u⟩ := isBounded_iff_forall_norm_le.mp hu
    obtain ⟨φ, u₀, hφ_mono, hloc⟩ :=
      Complex.DiskBesovSpace.exists_subseq_tendstoLocallyUniformly_of_isBounded p hu
    let v : ℕ → Complex.DiskBesovSpace p := fun n ↦ u (φ n) - u₀
    have hv_bdd : ∃ M : ℝ, ∀ n : ℕ, ‖v n‖ ≤ M := ⟨M_u + ‖u₀‖, fun n ↦ by
      dsimp [v]
      linarith [norm_sub_le (u (φ n)) u₀, hM_u (u (φ n)) (mem_range_self (φ n))]⟩
    have hv_loc : TendstoLocallyUniformlyOn (fun n z ↦ v n z) 0 atTop (ball (0 : ℂ) 1) := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball] at hloc ⊢
      intro K hKsub hK
      have hK_unif := Metric.tendstoUniformlyOn_iff.mp (hloc K hKsub hK)
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [hK_unif ε hε] with n hn z hz
      have h1 := hn z hz
      rw [Pi.zero_apply, dist_zero_left]
      rw [dist_eq_norm, norm_sub_rev] at h1
      simpa [v, Complex.DiskBesovSpace.sub_apply] using h1
    have hL_lim := tendsto_cesaroMeanLipschitz_zero_of_locallyUniform
      hs hpq hsupp hvan hbdd hv_bdd hv_loc
    have hT_lim : Tendsto (fun n : ℕ ↦ T (u (φ n)) - T u₀) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hιL : Tendsto (fun n : ℕ ↦ ‖ι‖ * ‖L (v n)‖) atTop (𝓝 0) := by
        simpa using hL_lim.const_mul ‖ι‖
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hιL
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun n ↦ ?_)
      have hdiff : T (u (φ n)) - T u₀ = ι (L (v n)) := by
        dsimp [T, v]; rw [map_sub, map_sub]
      rw [hdiff]
      exact ι.le_opNorm _
    refine ⟨φ, T u₀, hφ_mono, ?_⟩
    simpa [sub_eq_add_neg] using hT_lim.add_const (T u₀)
  · change ι (L f) z = Complex.cesaroLikeOp μ f z
    rw [Complex.IsDiskAnalyticBanachSpace.inclusionCLM_apply,
      cesaroMeanLipschitzOp_apply_of_mem hs hpq hsupp hbdd f hz]

/-- For `1 < p < ∞`, `1 < s < ∞`, `1/p + 1/q = 1`, any analytic Banach space `X` on
`Metric.ball (0 : ℂ) 1` sandwiched between `Complex.DiskMeanLipschitzSpace s (1 / s)` and
`Complex.DiskBlochSpace`, and any finite Borel measure `μ` concentrated on `[0, 1)`, the
Cesàro-like operator `Complex.cesaroLikeOp μ` defines a compact linear operator
`Complex.DiskBesovSpace p →L[ℂ] X` if and only if `μ` is a vanishing `(1 / q)`-logarithmic
`1`-Carleson measure on `[0, 1)`. -/
theorem theorem_3_2 {p q s : ℝ} (hs : 1 < s) (hpq : 1 / p + 1 / q = 1) [Fact (1 < p)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [FunLike X ℂ ℂ] [Complex.IsDiskAnalyticBanachSpace X]
    (hΛX : ∀ g : Complex.DiskMeanLipschitzSpace s (1 / s),
      ∃ x : X, ∀ z ∈ ball (0 : ℂ) 1, x z = g z)
    (hXℬ : ∀ x : X, ∃ b : Complex.DiskBlochSpace, ∀ z ∈ ball (0 : ℂ) 1, b z = x z)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hsupp : μ (Ico (0 : ℝ) 1)ᶜ = 0) :
    CesaroOpCompactInto μ p X ↔ Complex.IsVanishingUnitIntervalLogCarleson (1 / q) 1 μ := by
  constructor
  · rintro ⟨T, hT_comp, hT⟩
    let ιB : X →L[ℂ] Complex.DiskBlochSpace :=
      Complex.IsDiskAnalyticBanachSpace.inclusionCLM hXℬ
    let T_B : Complex.DiskBesovSpace p →L[ℂ] Complex.DiskBlochSpace := ιB.comp T
    have hT_B : ∀ (f : Complex.DiskBesovSpace p) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
        T_B f z = Complex.cesaroLikeOp μ f z := fun f {z} hz ↦ by
      change ιB (T f) z = Complex.cesaroLikeOp μ f z
      rw [Complex.IsDiskAnalyticBanachSpace.inclusionCLM_apply, hT f hz]
    have hlim_norm := tendsto_bloch_logTest_zero_of_isCompact T hT_comp hT ιB
      (Complex.IsDiskAnalyticBanachSpace.inclusionCLM_apply hXℬ)
    have hlim16 : Tendsto (fun t : ℝ ↦
        16 * ‖ιB (T (if ht : t ∈ Ioo (1 / 2 : ℝ) 1 then
          Complex.DiskBesovSpace.logTestBesov p ht else 0))‖)
        (nhdsWithin 1 (Iio 1)) (𝓝 0) := by
      simpa using hlim_norm.const_mul 16
    have hlim_enn : Tendsto (fun t : ℝ ↦
        ENNReal.ofReal (16 * ‖ιB (T (if ht : t ∈ Ioo (1 / 2 : ℝ) 1 then
          Complex.DiskBesovSpace.logTestBesov p ht else 0))‖))
        (nhdsWithin 1 (Iio 1)) (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hlim16
    rw [Complex.isVanishingUnitIntervalLogCarleson_iff]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_enn
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (26 / 27 : ℝ) < 1)] with t ht
    have ht_half : t ∈ Ioo (1 / 2 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have harg : (if h : t ∈ Ioo (1 / 2 : ℝ) 1 then
        Complex.DiskBesovSpace.logTestBesov p h else 0) =
        Complex.DiskBesovSpace.logTestBesov p ⟨by linarith [ht.1], ht.2⟩ :=
      dite_eq_left ht_half
    rw [harg]
    exact unitIntervalLogCarlesonRatio_le_of_bloch_logTest hpq T_B hT_B ht.1.le ht.2
  · intro hvan
    exact theorem_3_2_compact_of_vanishing hs hpq hΛX hsupp hvan

end Compactness

/-! ### Closing Non-Inclusion and Joint Non-Vacuity Witnesses -/

section ClosingObservations

/-- For every `1 < s` and `1 < p`, the logarithmic function $z \mapsto \log(1 - z)$ lies in
$\Lambda^s_{1/s}(\mathbb{D})$ (`Complex.DiskMeanLipschitzSpace.logOneSub`) yet does not belong to
the Besov space $B_p(\mathbb{D})$. Hence $\Lambda^s_{1/s}(\mathbb{D}) \nsubseteq B_p(\mathbb{D})$.
-/
theorem log_one_sub_mem_meanLipschitz_not_besov {s p : ℝ} (hp : 1 < p) [Fact (1 < s)] :
    ¬ ∃ f : Complex.DiskBesovSpace p,
      ∀ z ∈ ball (0 : ℂ) 1, f z = Complex.DiskMeanLipschitzSpace.logOneSub s z := by
  rintro ⟨f, hf⟩
  have hEq : EqOn (f : ℂ → ℂ) (fun z : ℂ ↦ Complex.log (1 - z)) (ball (0 : ℂ) 1) :=
    fun z hz ↦ (hf z hz).trans (Complex.DiskMeanLipschitzSpace.logOneSub_apply_of_mem s hz)
  exact Complex.not_satisfiesBesovBound_log_one_sub hp (f.satisfiesBesovBound.congr hEq)

/-- Joint non-vacuity of the sandwich hypothesis $\Lambda^s_{1/s} \subseteq X \subseteq
\mathcal{B}$: for every `1 < s`, `X := Complex.DiskMeanLipschitzSpace s (1 / s)` is an analytic
Banach space on `Metric.ball (0 : ℂ) 1` satisfying both inclusion hypotheses of the boundedness
and compactness characterizations. -/
theorem exists_banach_between_meanLipschitz_bloch {s : ℝ} (hs : 1 < s) :
    let _ : Fact (1 < s) := ⟨hs⟩
    let _ : Fact (1 ≤ s) := ⟨hs.le⟩
    (∀ g : Complex.DiskMeanLipschitzSpace s (1 / s),
      ∃ x : Complex.DiskMeanLipschitzSpace s (1 / s), ∀ z ∈ ball (0 : ℂ) 1, x z = g z) ∧
    (∀ x : Complex.DiskMeanLipschitzSpace s (1 / s),
      ∃ b : Complex.DiskBlochSpace, ∀ z ∈ ball (0 : ℂ) 1, b z = x z) := by
  have _ : Fact (1 < s) := ⟨hs⟩
  exact ⟨fun g ↦ ⟨g, fun _ _ ↦ rfl⟩,
    fun x ↦ ⟨Complex.DiskMeanLipschitzSpace.toDiskBlochSpace s x,
      fun z _ ↦ Complex.DiskMeanLipschitzSpace.toDiskBlochSpace_apply s x z⟩⟩

/-- Joint non-vacuity witness showing that for any `1 < p`, `1 < s`, and `1 / p + 1 / q = 1`, there
exists a nonzero finite Borel measure `μ` concentrated on `[0, 1)` (namely `Measure.dirac (1 / 2)`)
satisfying the vanishing `(1 / q)`-logarithmic `1`-Carleson condition (hence also boundedness and
compactness of `Complex.cesaroLikeOp μ` into `X := Complex.DiskMeanLipschitzSpace s (1 / s)`). -/
theorem exists_nontrivial_vanishing_logCarleson_joint {p q s : ℝ} (hs : 1 < s)
    (hpq : 1 / p + 1 / q = 1) [Fact (1 < p)] :
    let _ : Fact (1 < s) := ⟨hs⟩
    let _ : Fact (1 ≤ s) := ⟨hs.le⟩
    let μ : Measure ℝ := Measure.dirac (1 / 2 : ℝ)
    IsFiniteMeasure μ ∧ μ ≠ 0 ∧ μ (Ico (0 : ℝ) 1)ᶜ = 0 ∧
      Complex.IsVanishingUnitIntervalLogCarleson (1 / q) 1 μ ∧
      CesaroOpCompactInto μ p (Complex.DiskMeanLipschitzSpace s (1 / s)) := by
  have _ : Fact (1 < s) := ⟨hs⟩
  have _ : Fact (1 ≤ s) := ⟨hs.le⟩
  let μ : Measure ℝ := Measure.dirac (1 / 2 : ℝ)
  have hsupp : μ (Ico (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Ico.compl, Set.indicator_of_notMem]
    intro hmem; rw [Set.mem_compl_iff, Set.mem_Ico] at hmem; apply hmem; norm_num
  have hvan : Complex.IsVanishingUnitIntervalLogCarleson (1 / q) 1 μ := by
    rw [Complex.isVanishingUnitIntervalLogCarleson_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
    rw [Complex.unitIntervalLogCarlesonRatio_def]
    have h0 : μ (Ico t 1) = 0 := by
      rw [Measure.dirac_apply' _ measurableSet_Ico, Set.indicator_of_notMem]
      intro hmem; rw [Set.mem_Ico] at hmem; linarith [ht.1]
    rw [h0, zero_mul]
  have hne : μ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun m : Measure ℝ ↦ m univ) h0
    simp [μ] at h1
  refine ⟨inferInstance, hne, hsupp, hvan, ?_⟩
  have hsand := exists_banach_between_meanLipschitz_bloch hs
  exact (theorem_3_2 (p := p) (q := q) (s := s) hs hpq hsand.1 hsand.2 hsupp).mpr hvan

end ClosingObservations

end Papers.arxiv_2305_02717
